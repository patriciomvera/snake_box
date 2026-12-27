import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s36042 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8412490002516081475612) (lf 286725) (lf 286725)) (node (lf 129205167022243) (lf 1008918479199895610) (lf 129205167022243) (lf 129205167022243)) (node (lf 184723389907016) (lf 1103483074781839396) (lf 184723389907016) (lf 184723389907016)) (node (lf 2007253) (lf 693635711844433940) (lf 2007253) (lf 2007253))) (node (node (lf 95118293082253) (lf 131953609588776) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550824083) (lf 1008922878454431820) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 134703731048522) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211559) (lf 882787995705966614) (lf 3211559) (lf 3211559))) (node (node (lf 963870385950048390) (lf 8633913990591875072044) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 8634112174264247173210) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101313244) (lf 7453223270889304653832) (lf 15101313244) (lf 15101313244)) (node (lf 3293521) (lf 7305658340891777351716) (lf 3293521) (lf 3293521))) (node (node (lf 15235063971) (lf 1008923976355463220) (lf 15235063971) (lf 15235063971)) (node (lf 127008023109831) (lf 1103490769752735756) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630361895557480490) (lf 7305586270103599759372) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 15033491496) (lf 7969903263730184568880) (lf 15033491496) (lf 15033491496)))) (node (node (node (lf 1335443) (lf 954848888547246108) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 1080983769819332666) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 137999850012710) (lf 14698569923) (lf 14698569923)) (node (lf 16712130777) (lf 6789140490831622602772) (lf 16712130777) (lf 16712130777))) (node (node (lf 1433739) (lf 981896874993221672) (lf 1433739) (lf 1433739)) (node (lf 34638441930791) (lf 8486529206778466173004) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711950553) (lf 7231754255613330292744) (lf 16711950553) (lf 16711950553)) (node (lf 3244337) (lf 6789140494130157486106) (lf 3244337) (lf 3244337))) (node (node (lf 118759605043336) (lf 8634031084182186917932) (lf 118759605043336) (lf 118759605043336)) (node (lf 1556656) (lf 8634112179761805312100) (lf 1556656) (lf 1556656)) (node (lf 8634112179769926238370) (lf 7305676339897124077576) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490139) (lf 7969849213937586257956) (lf 3490139) (lf 3490139))) (node (node (lf 125906229436579) (lf 8634103146174271488052) (lf 125906229436579) (lf 125906229436579)) (node (lf 12101460469257547055112) (lf 1130488178931875862) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175177933) (lf 828739301008474124) (lf 16175177933) (lf 16175177933)) (node (lf 136351656796214) (lf 8781560007372927746104) (lf 136351656796214) (lf 136351656796214)))) (node (node (node (lf 13221568645) (lf 1008926173768138780) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 1026932871938015304) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 1103490772168654896) (lf 121510330671253) (lf 121510330671253)) (node (lf 7449862207) (lf 7231979442191768993812) (lf 7449862207) (lf 7449862207))) (node (node (lf 10134659219) (lf 1035947767908483112) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 1053965472334954580) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675210) (lf 675614713043927048) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277113) (lf 8191327230915257237530) (lf 3277113) (lf 3277113))) (node (node (lf 15944730714125) (lf 1080990365949673516) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 137997836353544) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 8191237149027105013768) (lf 56631493189671) (lf 56631493189671)) (node (lf 3441003) (lf 7305703377987562766374) (lf 3441003) (lf 3441003))) (node (node (lf 1324114369164148775) (lf 131953609736246) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 8634004080183119200394) (lf 1103472078994309146) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080995317913796814) (lf 8191102043237306908684) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 123159530496084) (lf 8191264204709729747014) (lf 123159530496084) (lf 123159530496084)))) (node (node (node (lf 1188989886728839172) (lf 981879282806915112) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 16174686381) (lf 1053962166686400584) (lf 16174686381) (lf 16174686381)) (node (lf 122610110882003) (lf 1130514569895690302) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244301) (lf 6789140491931134230550) (lf 3244301) (lf 3244301))) (node (node (lf 12147925139) (lf 16644964392) (lf 12147925139) (lf 12147925139)) (node (lf 136901614297269) (lf 1053965472469172310) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826911) (lf 6789095448238279049224) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 891809487940616224) (lf 3227975) (lf 3227975))) (node (node (lf 516129) (lf 131953475518516) (lf 516129) (lf 516129)) (node (lf 1026937276964839618) (lf 1130514566271811592) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076870067985174806694) (lf 6124985642184786214924) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3449251) (lf 891803991053746214) (lf 3449251) (lf 3449251))) (node (node (lf 31338833158153) (lf 1053965470321688630) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793800333) (lf 138000118136864) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 8781532961585907662860) (lf 2007267) (lf 2007267)) (lf 16644833419)))) (node (node (node (node (lf 1161964990027153412) (lf 7822230220953321111580) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 8633913990596238000266) (lf 8043735281518988918842) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5839167571) (lf 134701180911652) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 738671705165398036) (lf 974935) (lf 974935))) (node (node (lf 112710479093893) (lf 131953878057000) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387139475112869924) (lf 8412679180088710447180) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48934106603593) (lf 134704670638160) (lf 48934106603593) (lf 48934106603593)) (node (lf 3408169) (lf 972859988790345750) (lf 3408169) (lf 3408169))) (node (node (lf 12416376969) (lf 963864884029227052) (lf 12416376969) (lf 12416376969)) (node (lf 1126002723126591642) (lf 1117021365078933594) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6913040483) (lf 6272640657369000624136) (lf 6913040483) (lf 6913040483)) (node (lf 3424597) (lf 8191102056431446442020) (lf 3424597) (lf 3424597))) (node (node (lf 12013887651) (lf 1008926175378751540) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575865442438) (lf 137998641659924) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411962027) (lf 6051225687487578062860) (lf 131407411962027) (lf 131407411962027)) (node (lf 16107266088) (lf 882806687403638840) (lf 16107266088) (lf 16107266088)))) (node (node (node (lf 1089541) (lf 7896125283639350624284) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 131956429242426) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1130504672948715562) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056411) (lf 8191093040436098662420) (lf 2056411) (lf 2056411))) (node (node (lf 1695919) (lf 963886874261880872) (lf 1695919) (lf 1695919)) (node (lf 65425170161703) (lf 1080992567120445516) (lf 65425170161703) (lf 65425170161703)) (node (lf 1558297154224275530) (lf 5534689829625983565832) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391797) (lf 7231871359099246788634) (lf 3391797) (lf 3391797))) (node (node (lf 102814874558611) (lf 1008926174841880620) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 136355549839460) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 7305703361494888349704) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375461) (lf 7969876235535350530084) (lf 3375461) (lf 3375461))) (node (node (lf 125906229436549) (lf 1080992565509832756) (lf 125906229436549) (lf 125906229436549)) (node (lf 1486246156249423938) (lf 1130496975025029142) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 15906480301) (lf 76971182915596) (lf 15906480301) (lf 15906480301)) (node (lf 136351925231674) (lf 8191327247407931654200) (lf 136351925231674) (lf 136351925231674)))) (node (node (node (lf 11074183301) (lf 1035951070067343388) (lf 11074183301) (lf 11074183301)) (node (lf 12819226791) (lf 123159530078280) (lf 12819226791) (lf 12819226791)) (node (lf 9003002017000365523092) (lf 138000521101360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 8781532965983954173972) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 125359358771240) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 8634103163766457532500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 6493929528659879837704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440955) (lf 882795691481792544) (lf 3440955) (lf 3440955))) (node (node (lf 1279039888305586188) (lf 1008906384169156660) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042054213) (lf 1130494775062216712) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238163494748198) (lf 7969885227341442498568) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162479) (lf 7453313359374526644262) (lf 3162479) (lf 3162479))) (node (node (lf 1035923583015338118) (lf 1117004869988352054) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1130500273828397082) (lf 1679437) (lf 1679437)) (node (lf 1076488969238724782) (lf 7453250294686092181516) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 981902375571374166) (lf 8191327255104513048646) (lf 981902375571374166) (lf 981902375571374166)))) (node (node (node (lf 79174032212100) (lf 136350984929320) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 128657893703752) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 1103490773510832196) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293461) (lf 7231871356900223533078) (lf 3293461) (lf 3293461))) (node (node (lf 14295474325) (lf 7896017206044386557996) (lf 14295474325) (lf 14295474325)) (node (lf 1515701) (lf 1117019165787209814) (lf 1515701) (lf 1515701)) (node (lf 123710025195735) (lf 738665108095631368) (lf 123710025195735) (lf 123710025195735)) (node (lf 3457353) (lf 101160438923296) (lf 3457353) (lf 3457353))) (node (node (lf 778267) (lf 1008918478797242420) (lf 778267) (lf 778267)) (node (lf 8412670172895966150788) (lf 1130522262853320712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081637) (lf 7010429357724455305228) (lf 16712081637) (lf 16712081637)) (node (lf 3359103) (lf 7969903258232626429990) (lf 3359103) (lf 3359103))) (node (node (lf 1400875) (lf 1117019163639726134) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 134703328296992) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023651) (lf 8781559983183671934988) (lf 2023651) (lf 2023651)) (lf 136354878021734)))) (node (node (node (node (lf 1335429) (lf 8633886960198017777692) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 8043744288718243676218) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 1130496976098770982) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 882786895388737556) (lf 7986667575) (lf 7986667575))) (node (node (lf 7526974222789667537028) (lf 117653516124200) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387139475112755220) (lf 8486484170782192386124) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 136903762043093) (lf 1130534363252768862) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244331) (lf 828746997589868570) (lf 3244331) (lf 3244331))) (node (node (lf 14563844233) (lf 131952938647596) (lf 14563844233) (lf 14563844233)) (node (lf 12819325111) (lf 131956697989220) (lf 12819325111) (lf 12819325111)) (node (lf 15772459235) (lf 7305658325498614562824) (lf 15772459235) (lf 15772459235)) (node (lf 3359063) (lf 6789194542823244169252) (lf 3359063) (lf 3359063))) (node (node (lf 29140078370853) (lf 1080983769416679476) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 1130504671472320532) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 7010456379322219577356) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 136350985674796) (lf 7453376419664914595896) (lf 136350985674796) (lf 136350985674796)))) (node (node (node (lf 4630585349) (lf 8633995046589074866204) (lf 4630585349) (lf 4630585349)) (node (lf 792728653582860428) (lf 8634112156672061128762) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531270608053633044) (lf 1130512369530224682) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 7305658332095684329492) (lf 2007277) (lf 2007277))) (node (node (lf 11879456905) (lf 1053958868151468072) (lf 11879456905) (lf 11879456905)) (node (lf 93696104730988573316399126) (lf 8412679184486756958292) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610379350219) (lf 6124985639985762959368) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522869) (lf 8781397861293667696666) (lf 3522869) (lf 3522869))) (node (node (lf 837755303000948874) (lf 1026943871886327852) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 13624713411) (lf 136355549888618) (lf 13624713411) (lf 13624713411)) (node (lf 15369789637) (lf 828737103596027912) (lf 15369789637) (lf 15369789637)) (node (lf 3506533) (lf 7969885242734605287460) (lf 3506533) (lf 3506533))) (node (node (lf 1026919682161262724) (lf 1008908583326662710) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129206509478091) (lf 1103489670912180246) (lf 129206509478091) (lf 129206509478091)) (node (lf 201218077835366) (lf 6789140486433576091660) (lf 201218077835366) (lf 201218077835366)) (node (lf 15033491528) (lf 8781650082664010203198) (lf 15033491528) (lf 15033491528)))) (node (node (node (lf 1122439) (lf 8486529180390187106332) (lf 1122439) (lf 1122439)) (node (lf 167129056116776) (lf 136353669611592) (lf 167129056116776) (lf 167129056116776)) (node (lf 52232775720983) (lf 1130507972423172152) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 6051225692985136201750) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 16644833320) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 1117019165652992084) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 7453160220494521352200) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 765703198936973344) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 1008908583192444980) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 1130500272620437512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007335) (lf 972852292208951304) (lf 15504007335) (lf 15504007335)) (node (lf 3482023) (lf 8781478932684030279718) (lf 3482023) (lf 3482023))) (node (node (lf 26940786663461) (lf 1117009268034928694) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 1103490770692259866) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177905) (lf 7453313345080875483148) (lf 16175177905) (lf 16175177905)) (lf 123159933149274))) (node (node (node (lf 1663115) (lf 123157382332456) (lf 1663115) (lf 1663115)) (node (lf 12282405043) (lf 1053967664244621384) (lf 12282405043) (lf 12282405043)) (node (lf 122609976631447) (lf 1103512763743715396) (lf 122609976631447) (lf 122609976631447)) (node (lf 3490077) (lf 7305703369191469744150) (lf 3490077) (lf 3490077))) (node (node (lf 117108525670533) (lf 8486313016404165951532) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 1035951074228093018) (lf 1531963) (lf 1531963)) (node (lf 1008928926708973774) (lf 891787497707929608) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3375437) (lf 108857020432416) (lf 3375437) (lf 3375437))) (node (node (lf 19327623196) (lf 1117004869854134324) (lf 19327623196) (lf 19327623196)) (node (lf 56630687899719) (lf 1103463281961631756) (lf 56630687899719) (lf 56630687899719)) (node (lf 16644882660) (lf 666609716033650700) (lf 16644882660) (lf 16644882660)) (node (lf 85771235688476) (lf 7453313361573549899818) (lf 85771235688476) (lf 85771235688476))) (node (node (lf 1342130966965354539) (lf 954865381221662778) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 13893198023) (lf 138002265882656) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 7305586274501646270484) (lf 2056403) (lf 2056403)) (lf 774704900767809564)))) (node (node (node (node (lf 1597575) (lf 1116992773615435804) (lf 1597575) (lf 1597575)) (node (lf 1351106279510458404) (lf 1008926175781404730) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916691) (lf 1130507971215212582) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 999880487445200916) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187979) (lf 128649974579240) (lf 1187979) (lf 1187979)) (node (lf 1098979476296319124) (lf 1035951073288568908) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711885015) (lf 630578716770140168) (lf 16711885015) (lf 16711885015)) (node (lf 3457325) (lf 84667764310042) (lf 3457325) (lf 3457325))) (node (node (lf 118757323341960) (lf 8486421102795223040044) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015844192430) (lf 136354878718054) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007363) (lf 8191102041038283653128) (lf 15504007363) (lf 15504007363)) (node (lf 3277145) (lf 7453313358275015016484) (lf 3277145) (lf 3277145))) (node (node (lf 88255274378863047984037892) (lf 1053965470187470900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852101) (lf 1103490770289606676) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726117) (lf 7969687071156861091852) (lf 15906726117) (lf 15906726117)) (node (lf 136351522578484) (lf 8781541992974418231352) (lf 136351522578484) (lf 136351522578484)))) (node (node (node (lf 4630683653) (lf 1117009266290098204) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693858444) (lf 1117021362931449914) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 117112149942421) (lf 1130525563669954602) (lf 117112149942421) (lf 117112149942421)) (node (lf 974943) (lf 7231952420594004721684) (lf 974943) (lf 974943))) (node (node (lf 1812111379) (lf 131955757334568) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 1080983771564163156) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 7305577260705321746440) (lf 121510733373595) (lf 121510733373595)) (node (lf 3473719) (lf 7305739400187512029210) (lf 3473719) (lf 3473719))) (node (node (lf 981886983751221386) (lf 136354475638828) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161600707) (lf 1103464381204840456) (lf 14161600707) (lf 14161600707)) (node (lf 15369543845) (lf 7305793433487435923464) (lf 15369543845) (lf 15369543845)) (node (lf 3424615) (lf 972867685371740196) (lf 3424615) (lf 3424615))) (node (node (lf 56628540153895) (lf 918834384642572342) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509461699) (lf 137998776270870) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192058063) (lf 8191093036038052151308) (lf 132507192058063) (lf 132507192058063)) (node (lf 16644137032) (lf 8781541999571487998020) (lf 16644137032) (lf 16644137032)))) (node (node (node (lf 1122313) (lf 1117019161894895644) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 1053959967663112264) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 134702523088952) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 747680004065984534) (lf 3293449) (lf 3293449))) (node (node (lf 46732801187861) (lf 131956831207464) (lf 46732801187861) (lf 46732801187861)) (node (lf 171527639580712) (lf 8412697199984778100822) (lf 171527639580712) (lf 171527639580712)) (node (lf 14832804045) (lf 8781325793804024987656) (lf 14832804045) (lf 14832804045)) (node (lf 3227973) (lf 909818389160312864) (lf 3227973) (lf 3227973))) (node (node (lf 990878240020267148) (lf 963869282075738164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377247941) (lf 1103489669972656136) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781959) (lf 5534689831825006821388) (lf 16577781959) (lf 16577781959)) (node (lf 3473779) (lf 882796791798988838) (lf 3473779) (lf 3473779))) (node (node (lf 26940786663433) (lf 8412697182392592056374) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871749) (lf 1130525562596212762) (lf 130305886871749) (lf 130305886871749)) (node (lf 679987) (lf 7305793435686459179020) (lf 679987) (lf 679987)) (lf 125359359090788))) (node (node (node (lf 1207006483456303108) (lf 136351521865768) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 12550856883) (lf 136354877718600) (lf 12550856883) (lf 12550856883)) (node (lf 135804653068439) (lf 1103500669249847366) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195173) (lf 828744800177422358) (lf 3195173) (lf 3195173))) (node (node (lf 1252047979033059346) (lf 1008906383632285740) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1414162721943142426) (lf 8486529214475047567450) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610177982670) (lf 6493992579054663139336) (lf 122610177982670) (lf 122610177982670)) (node (lf 3539277) (lf 6272640672762163413028) (lf 3539277) (lf 3539277))) (node (node (lf 2886000675) (lf 8486457135990288580660) (lf 2886000675) (lf 2886000675)) (node (lf 1468229559387742274) (lf 1103472078054785036) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 61030076604459) (lf 5682272791614206427148) (lf 61030076604459) (lf 61030076604459)) (node (lf 136349911965724) (lf 8781541985277836836906) (lf 136349911965724) (lf 136349911965724))) (node (node (lf 102815948431523) (lf 1053944574500208698) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 138004682096672) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 6789095454835348815892) (lf 1728691) (lf 1728691)) (lf 131951864643612))))) (node (node (node (node (node (lf 548869) (lf 8486276978811053899804) (lf 548869) (lf 548869)) (node (lf 6862972516324592599178) (lf 8486421110491804434490) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 22549241932) (lf 1130504672546062372) (lf 22549241932) (lf 22549241932)) (node (lf 2007221) (lf 7969687075554907602964) (lf 2007221) (lf 2007221))) (node (node (lf 112710479126669) (lf 136351656099880) (lf 112710479126669) (lf 112710479126669)) (node (lf 6863008549520194945170) (lf 8486457149184428113996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061472918) (lf 138002265931850) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227943) (lf 891795194960723990) (lf 3227943) (lf 3227943))) (node (node (lf 10134659209) (lf 1116994973712465964) (lf 10134659209) (lf 10134659209)) (node (lf 1126004372998078634) (lf 1080990369036681306) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101313240) (lf 738665111048454152) (lf 15101313240) (lf 15101313240)) (node (lf 3342673) (lf 7453232293481722200100) (lf 3342673) (lf 3342673))) (node (node (lf 11476983971) (lf 8412679166894570913844) (lf 11476983971) (lf 11476983971)) (node (lf 963883583311200390) (lf 134699570298892) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13355938164155175485482) (lf 7453160222693544607756) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 126452897726504) (lf 972874282441506864) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 1597587) (lf 123155771883548) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 1117012566838296634) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 1103503965637296166) (lf 14698569875) (lf 14698569875)) (node (lf 16711884985) (lf 7231862348601457147924) (lf 16711884985) (lf 16711884985))) (node (node (lf 1695883) (lf 1026932871938015272) (lf 1695883) (lf 1695883)) (node (lf 31339772698647) (lf 8634103159368411021388) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454570708) (lf 7305541231908302716936) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309873) (lf 7969732114849716273178) (lf 3309873) (lf 3309873))) (node (node (lf 1269787) (lf 1117009267363840044) (lf 1269787) (lf 1269787)) (node (lf 12752191664) (lf 1117019166726733924) (lf 12752191664) (lf 12752191664)) (node (lf 1876069) (lf 7969759126551875895304) (lf 1876069) (lf 1876069)) (node (lf 3539291) (lf 7305793448880598712356) (lf 3539291) (lf 3539291))) (node (node (lf 99517413499013) (lf 1117018063993864244) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 137998775877654) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 855760899175350284) (lf 16175177901) (lf 16175177901)) (node (lf 102263910105146) (lf 972878680488017976) (lf 102263910105146) (lf 102263910105146)))) (node (node (node (lf 10000375941) (lf 8486484144393913319452) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 1035940071326974024) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406084) (lf 1130512369932877872) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1720439936224313406) (lf 7305793440084505690132) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10403094675) (lf 1053962166686400552) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 131956429455444) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029675162) (lf 6051207670890045292552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309881) (lf 8781650062872800903194) (lf 3309881) (lf 3309881))) (node (node (lf 18143888187405) (lf 1117019162968637484) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1103472077786349576) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 8781532959386884407304) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457387) (lf 7010591501604692099110) (lf 3457387) (lf 3457387))) (node (node (lf 1324114369164140578) (lf 136351656247350) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8634058124478226456714) (lf 1130493676758532122) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1080995317913796782) (lf 8781397853597086302220) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 131955623551060) (lf 972886377069412422) (lf 131955623551060) (lf 131955623551060)))) (node (node (node (lf 1188989886728839172) (lf 123156845396008) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 132503030833297) (lf 136354072313928) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748167) (lf 134702925742142) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326221) (lf 7231862349700968775702) (lf 3326221) (lf 3326221))) (node (node (lf 14295408787) (lf 810742495758942252) (lf 14295408787) (lf 14295408787)) (node (lf 1515703) (lf 131956429471830) (lf 1515703) (lf 1515703)) (node (lf 6376087639) (lf 7010456377123196321800) (lf 6376087639) (lf 6376087639)) (node (lf 3260743) (lf 855785088431357984) (lf 3260743) (lf 3260743))) (node (node (lf 778273) (lf 136351522029620) (lf 778273) (lf 778273)) (node (lf 954875284410613892) (lf 134699301863432) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175128805) (lf 6272559594774731063308) (lf 16175128805) (lf 16175128805)) (node (lf 3187075) (lf 7969885243834116915238) (lf 3187075) (lf 3187075))) (node (node (lf 31339370061833) (lf 131956429209654) (lf 31339370061833) (lf 31339370061833)) (node (lf 130305886822541) (lf 138000520839200) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 7453376395475658784780) (lf 2007251) (lf 2007251)) (lf 131956697292900)))) (node (node (node (node (lf 1106053) (lf 1008905283046899740) (lf 1106053) (lf 1106053)) (node (lf 8633913991695749628042) (lf 1008922877246472250) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6107603027) (lf 1103500666968145956) (lf 6107603027) (lf 6107603027)) (node (lf 974903) (lf 747678904554356756) (lf 974903) (lf 974903))) (node (node (lf 112711552835717) (lf 136351924568104) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387139475112869908) (lf 1117010369022967884) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1549287205854937160) (lf 134705073340496) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3457321) (lf 999881586957221910) (lf 3457321) (lf 3457321))) (node (node (lf 14563860617) (lf 123156845625388) (lf 14563860617) (lf 14563860617)) (node (lf 1564735) (lf 136355549757530) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 6494001586253917896712) (lf 7181475939) (lf 7181475939)) (node (lf 3473749) (lf 8781397866791225835556) (lf 3473749) (lf 3473749))) (node (node (lf 15235113123) (lf 8412697181293080428596) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489704943750) (lf 1103472078591655956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411765419) (lf 6125012663782550487052) (lf 131407411765419) (lf 131407411765419)) (node (lf 16644104232) (lf 7969876246530466807864) (lf 16644104232) (lf 16644104232)))) (node (node (node (lf 872488965) (lf 1008918477186629660) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 136354475753530) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531272257522516036) (lf 1130507971483648042) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056379) (lf 6494001592850987663380) (lf 2056379) (lf 2056379))) (node (node (lf 927837190414745734) (lf 123159530078248) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 93696104730989123407855654) (lf 1117021364139409484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558297154224275482) (lf 5682263782215928414216) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424565) (lf 7453232287984164061210) (lf 3424565) (lf 3424565))) (node (node (lf 120407060603027) (lf 8412697176895033917484) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 1080992568865276006) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 7231952413996934955016) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391845) (lf 8191237164420267802660) (lf 3391845) (lf 3391845))) (node (node (lf 810742502000967812) (lf 1117021362528796724) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1486246157188948034) (lf 1130500273559961622) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 8855504637150434525356) (lf 972854491231813644) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 112159514787912) (lf 8781623057767711047736) (lf 112159514787912) (lf 112159514787912)))) (node (node (node (lf 13221666949) (lf 1053965468576858140) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 1026937269984591944) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834291348) (lf 1103500667773452336) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227907) (lf 891794095449096212) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 126458870415400) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1080989269122383956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305051) (lf 6789077433839769534472) (lf 15101305051) (lf 15101305051)) (node (lf 3473723) (lf 891802890870751264) (lf 3473723) (lf 3473723))) (node (node (lf 86322065875085) (lf 8412535051706494795828) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 1103475376321282056) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012120989734) (lf 8191246156226359771144) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244399) (lf 828753596270444582) (lf 3244399) (lf 3244399))) (node (node (lf 1035927981061849222) (lf 7896161326730020814902) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 1130504671874973722) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194349) (lf 765688907835981836) (lf 16175194349) (lf 16175194349)) (node (lf 123159664713814) (lf 999917870841004112) (lf 123159664713814) (lf 123159664713814)))) (node (node (node (lf 1155211) (lf 98960878764072) (lf 1155211) (lf 1155211)) (node (lf 3691421747) (lf 16107962440) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 134703328395332) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277079) (lf 7305658333195195957270) (lf 3277079) (lf 3277079))) (node (node (lf 12147925125) (lf 8043591158634331406380) (lf 12147925125) (lf 12147925125)) (node (lf 16711622837) (lf 1117021364810498134) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195727) (lf 747672307484590088) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162443) (lf 891817184522125344) (lf 3162443) (lf 3162443))) (node (node (lf 516119) (lf 8412634130898297126964) (lf 516119) (lf 516119)) (node (lf 1026937276964839556) (lf 1103503963624030216) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136355549855972) (lf 7231790286609372577804) (lf 136355549855972) (lf 136355549855972)) (node (lf 3383707) (lf 972868784883367974) (lf 3383707) (lf 3383707))) (node (node (lf 58827831877675) (lf 1117021362663014454) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472097464460) (lf 138001863180320) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023635) (lf 8191327223218675843084) (lf 2023635) (lf 2023635)) (lf 136355146457194)))) (node (node (node (node (lf 1597573) (lf 1116991674103791644) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1008923976758116410) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 1103478676869480486) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 891794094777696276) (lf 16712130791) (lf 16712130791))) (node (node (lf 7527046280383705464964) (lf 15032975400) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 99517816152213) (lf 1080983771027292236) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384981) (lf 5460866824533992112136) (lf 14564384981) (lf 14564384981)) (node (lf 3375405) (lf 855768595756744730) (lf 3375405) (lf 3375405))) (node (node (lf 14564139157) (lf 136350985158700) (lf 14564139157) (lf 14564139157)) (node (lf 12819325103) (lf 136354744500324) (lf 12819325103) (lf 12819325103)) (node (lf 15369789635) (lf 7453232278088559411208) (lf 15369789635) (lf 15369789635)) (node (lf 3424599) (lf 7305703376888051138596) (lf 3424599) (lf 3424599))) (node (node (lf 55528357437477) (lf 1117012566435643444) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852103) (lf 1103486372243030036) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224435015574619766954) (lf 7231817308207136849932) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 136350985707564) (lf 891813886658396216) (lf 136350985707564) (lf 136350985707564)))) (node (node (node (lf 1409392645) (lf 1117004868243521564) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693907620) (lf 1080990366889197626) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522401300) (lf 1130514568553513002) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007261) (lf 6789167512429386874900) (lf 2007261) (lf 2007261))) (node (node (lf 96766755176584) (lf 131955623100456) (lf 96766755176584) (lf 96766755176584)) (node (lf 105015777091763) (lf 1117010369559838804) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350171) (lf 6493920521460625080328) (lf 122610379350171) (lf 122610379350171)) (node (lf 3359031) (lf 6789167515727921758234) (lf 3359031) (lf 3359031))) (node (node (lf 981870491076804746) (lf 1035951071141085228) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161584323) (lf 1130480481410842632) (lf 14161584323) (lf 14161584323)) (node (lf 15369789605) (lf 7969822176946659196936) (lf 15369789605) (lf 15369789605)) (node (lf 3539301) (lf 8191246171619522560036) (lf 3539301) (lf 3539301))) (node (node (lf 8412526040113556504708) (lf 8633913996089433210934) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410282221763) (lf 1103490770423824406) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192090855) (lf 7231862344203410636812) (lf 132507192090855) (lf 132507192090855)) (node (lf 15033524296) (lf 891820483728162884) (lf 15033524296) (lf 15033524296)))) (node (node (node (lf 1237127) (lf 8634103132980131954716) (lf 1237127) (lf 1237127)) (node (lf 167129056116776) (lf 123159664312392) (lf 167129056116776) (lf 167129056116776)) (node (lf 48934106488855) (lf 1103489673193881656) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 6125012669280108625942) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 1053967664244621352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 1117021364676280404) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305045) (lf 675614716265152520) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 828753594659684384) (lf 3547567) (lf 3547567))) (node (node (lf 86321998758028) (lf 1116994974249336884) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289283) (lf 1103483072902791176) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577847527) (lf 999873890375827464) (lf 16577847527) (lf 16577847527)) (node (lf 3359091) (lf 8191210143922015158310) (lf 3359091) (lf 3359091))) (node (node (lf 31338833174565) (lf 1008923976489680950) (lf 31338833174565) (lf 31338833174565)) (node (lf 1495237412451287052) (lf 1130512368456482842) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507124990128) (lf 828739302619283468) (lf 132507124990128) (lf 132507124990128)) (lf 123159933182042))) (node (node (node (lf 1155085) (lf 1026919677798285352) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 131956696973384) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 1103492972668338246) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522845) (lf 792716003158392854) (lf 3522845) (lf 3522845))) (node (node (lf 117110136348821) (lf 8633886968994110799916) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 1053965472737607770) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373654) (lf 74772159660040) (lf 123160269373654) (lf 123160269373654)) (node (lf 3440973) (lf 972886377069330464) (lf 3440973) (lf 3440973))) (node (node (lf 1335331) (lf 8043735278220454035508) (lf 1335331) (lf 1335331)) (node (lf 1468220762355195970) (lf 1130484879725854732) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16644964582) (lf 7969660049559096819724) (lf 16644964582) (lf 16644964582)) (node (lf 123155772399644) (lf 828755795293700138) (lf 123155772399644) (lf 123155772399644))) (node (node (lf 1342130966965346338) (lf 963872580610621498) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 14966972619) (lf 16442327072) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 675621313334919188) (lf 2056371) (lf 2056371)) (lf 810733698323644444)))) (node (node (node (node (lf 1204363) (lf 1008908581581832220) (lf 1204363) (lf 1204363)) (node (lf 1351106279510458380) (lf 8412697184591615311930) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698602707) (lf 1103489671985922086) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 1071938082556870676) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187975) (lf 16106717224) (lf 1187975) (lf 1187975)) (node (lf 1098977826827436180) (lf 1053965471798083660) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136904298930389) (lf 6051162634893771505672) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522861) (lf 972862187813208090) (lf 3522861) (lf 3522861))) (node (node (lf 118759605059732) (lf 1117004869317263404) (lf 118759605059732) (lf 118759605059732)) (node (lf 12819308721) (lf 131957100642410) (lf 12819308721) (lf 12819308721)) (node (lf 15504007331) (lf 8781397851398063046664) (lf 15504007331) (lf 15504007331)) (node (lf 3359067) (lf 828752496758816804) (lf 3359067) (lf 3359067))) (node (node (lf 88255274414891845003001860) (lf 131956429193268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 134700107169812) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726093) (lf 8781343810401557757964) (lf 15906726093) (lf 15906726093)) (node (lf 963870384875814966) (lf 909828285167910968) (lf 963870384875814966) (lf 963870384875814966)))) (node (node (node (lf 9463472261) (lf 1008923974744850460) (lf 9463472261) (lf 9463472261)) (node (lf 11879702699) (lf 136355549495354) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237829) (lf 1130534359763107882) (lf 121510599237829) (lf 121510599237829)) (node (lf 909407) (lf 7305739396888977145876) (lf 909407) (lf 909407))) (node (node (lf 3422724115) (lf 136353803845672) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 1117012568583127124) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 666607517010395144) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178809) (lf 828746999200677914) (lf 3178809) (lf 3178809))) (node (node (lf 1286173) (lf 8486529189186280128556) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 1130485978969063432) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 7453367386077380771848) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457383) (lf 8191327236412815376420) (lf 3457383) (lf 3457383))) (node (node (lf 1324087979945549858) (lf 963870381587365942) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 129207314800843) (lf 1130525562327777302) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192058031) (lf 8781388846397831544844) (lf 132507192058031) (lf 132507192058031)) (node (lf 136353133158476) (lf 7969903274725300846660) (lf 136353133158476) (lf 136353133158476)))) (node (node (node (lf 40134925950981) (lf 1117021360918183964) (lf 40134925950981) (lf 40134925950981)) (node (lf 132503030849709) (lf 131955757334600) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151174) (lf 1130522266074546232) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326217) (lf 891795194289324054) (lf 3326217) (lf 3326217))) (node (node (lf 10182981046450943836164) (lf 136354877718568) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 171527639564328) (lf 1117012568717344854) (lf 171527639564328) (lf 171527639564328)) (node (lf 14832803997) (lf 693629111553441800) (lf 14832803997) (lf 14832803997)) (node (lf 3342661) (lf 91264834125856) (lf 3342661) (lf 3342661))) (node (node (lf 120956816359564) (lf 123157382496308) (lf 120956816359564) (lf 120956816359564)) (node (lf 117111747289221) (lf 1130511267736879112) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 5682263784414951669772) (lf 16577781927) (lf 16577781927)) (node (lf 3506547) (lf 7969876236634862157862) (lf 3506547) (lf 3506547))) (node (node (lf 31338833174537) (lf 1117012566569861174) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713566560397) (lf 1130534358689366042) (lf 112713566560397) (lf 112713566560397)) (node (lf 1666396739890462770) (lf 7453367388276404027404) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 126458870685798))) (node (node (node (lf 1207006484530044932) (lf 100060390408232) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12282388643) (lf 131957099675720) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571270) (lf 1103503967784779846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260709) (lf 8191183113528157863958) (lf 3260709) (lf 3260709))) (node (node (lf 12282159251) (lf 8633895976193365557292) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276715) (lf 8634103167064992415834) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025212121) (lf 6789140484234552836104) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178833) (lf 6494001601647080685604) (lf 3178833) (lf 3178833))) (node (node (lf 11208532131) (lf 8634031088580233429044) (lf 11208532131) (lf 11208532131)) (node (lf 118211393151171) (lf 1130496974353940492) (lf 118211393151171) (lf 118211393151171)) (node (lf 1630363545429098570) (lf 6051207673089068548108) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 9060286504) (lf 7231952435987167510576) (lf 9060286504) (lf 9060286504))) (node (node (lf 129205167038635) (lf 131953878171706) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040845519) (lf 1103473179177041956) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 7010456383720266088468) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136349911154716))))) (node (node (node (node (node (lf 548883) (lf 8633850931400998748188) (lf 548883) (lf 548883)) (node (lf 8633859947400709554314) (lf 8633995063081749282874) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 22549241928) (lf 1103489671851704356) (lf 22549241928) (lf 22549241928)) (node (lf 2023543) (lf 8191048004439824875540) (lf 2023543) (lf 2023543))) (node (node (lf 112711552868493) (lf 981886979388424232) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 8634031101774372962380) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1130525565817438282) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260711) (lf 7969885235038023893014) (lf 3260711) (lf 3260711))) (node (node (lf 12416376981) (lf 918828887084433452) (lf 12416376981) (lf 12416376981)) (node (lf 1126004372998078618) (lf 1117019166055645274) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101296856) (lf 8191093033839028895752) (lf 15101296856) (lf 15101296856)) (node (lf 3375445) (lf 747687703466000420) (lf 3375445) (lf 3375445))) (node (node (lf 12013854883) (lf 8634040095779488186420) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 1103500665357533196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307900334251) (lf 675616915288408076) (lf 130307900334251) (lf 130307900334251)) (node (lf 126453166161960) (lf 7305793459875714990136) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 1597603) (lf 1026906483658915868) (lf 1597603) (lf 1597603)) (node (lf 130304007577771) (lf 1026943872825851962) (lf 130304007577771) (lf 130304007577771)) (node (lf 8043744303020015894674) (lf 1130525563401519142) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1121531563521802424) (lf 7305649324896429572116) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433735) (lf 131955086164008) (lf 1433735) (lf 1433735)) (node (lf 34638307680295) (lf 1117018065604477004) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794139) (lf 7453115184498247565320) (lf 1794139) (lf 1794139)) (node (lf 3326257) (lf 6272640667264605274138) (lf 3326257) (lf 3326257))) (node (node (lf 50031738724379) (lf 8412679162496524402732) (lf 50031738724379) (lf 50031738724379)) (node (lf 1507504) (lf 1080992568731058276) (lf 1507504) (lf 1507504)) (node (lf 195719848542276) (lf 8781415865796572561416) (lf 195719848542276) (lf 195719848542276)) (node (lf 3318163) (lf 7453367401470543560740) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 8634112153373526245428) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 1103472078725873686) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 882782497342226444) (lf 15906676941) (lf 15906676941)) (node (lf 1053944576715079738) (lf 999900278654894136) (lf 1053944576715079738) (lf 1053944576715079738)))) (node (node (node (lf 11074117765) (lf 1117012564825030684) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 1053954470104891464) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406036) (lf 1130514568956166192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162371) (lf 882786896194338836) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 131956025802792) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 136354475966548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 6124994647185017716744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359035) (lf 747687700647411744) (lf 3359035) (lf 3359035))) (node (node (lf 1279039888305635348) (lf 1117021361991925804) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734412161093) (lf 1130493675550572552) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219142) (lf 7453376393276635529224) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506539) (lf 7231952430489609371686) (lf 3506539) (lf 3506539))) (node (node (lf 127005875298467) (lf 1008918478931460150) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058123378647646346) (lf 1130494776270176282) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080995317913600174) (lf 7231889365801174908940) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 136353670029396) (lf 999907975236288582) (lf 136353670029396) (lf 136353670029396)))) (node (node (node (lf 145140367032329) (lf 1035922479140667432) (lf 145140367032329) (lf 145140367032329)) (node (lf 16174686353) (lf 125359358771272) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881991) (lf 138001460625470) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195157) (lf 738672807629848598) (lf 3195157) (lf 3195157))) (node (node (lf 10537312389) (lf 7527082324569524437036) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 136354475982934) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 7231817306008113594376) (lf 778331) (lf 778331)) (node (lf 3293511) (lf 882806686598234144) (lf 3293511) (lf 3293511))) (node (node (lf 221207) (lf 7822338320538517733428) (lf 221207) (lf 221207)) (node (lf 1026932878448541828) (lf 137997836746760) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16711999717) (lf 6493920523659648335884) (lf 16711999717) (lf 16711999717)) (node (lf 3219847) (lf 8191246172719034187814) (lf 3219847) (lf 3219847))) (node (node (lf 10920688686960707141640) (lf 136354475720758) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1062970472097464516) (lf 138001057775648) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007219) (lf 8191246158425383026700) (lf 2007219) (lf 2007219)) (lf 136354743771236)))) (node (node (node (node (lf 1138821) (lf 8412526031313100505116) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 1080980471284400186) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 1103503965503078436) (lf 5704933395) (lf 5704933395)) (node (lf 7986798679) (lf 828743699054985236) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552966797) (lf 112155286896680) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363446580124630417428) (lf 1008926176989364300) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 189121973370952) (lf 138003608223824) (lf 189121973370952) (lf 189121973370952)) (node (lf 3162411) (lf 738675003700281370) (lf 3162411) (lf 3162411))) (node (node (lf 14564139159) (lf 1026915279751938092) (lf 14564139159) (lf 14564139159)) (node (lf 4228341815) (lf 1035953273654001764) (lf 4228341815) (lf 4228341815)) (node (lf 7181492323) (lf 6789149491433807593480) (lf 7181492323) (lf 7181492323)) (node (lf 3490133) (lf 6789167521225479897124) (lf 3490133) (lf 3490133))) (node (node (lf 8338730055520019054755) (lf 8486484157588052852788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 1130493676355878932) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234498250) (lf 6272586616372495335436) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 16644137000) (lf 8191237175415384080440) (lf 16644137000) (lf 16644137000)))) (node (node (node (lf 1409359877) (lf 8412634117704157593628) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 8486529196882861523002) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522515988) (lf 1103489672254357546) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056429) (lf 6789149498030877360148) (lf 2056429) (lf 2056429))) (node (node (lf 9731940489) (lf 1026937269984591912) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 136355549642828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558297154224209946) (lf 666607513789169672) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473717) (lf 747682205907861530) (lf 3473717) (lf 3473717))) (node (node (lf 120409073885339) (lf 8634058105779951190060) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 1117021365884239974) (lf 5033746499) (lf 5033746499)) (node (lf 195719848296484) (lf 7305739390291907379208) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424613) (lf 8781532974780047196196) (lf 3424613) (lf 3424613))) (node (node (lf 1026919682631049378) (lf 136355549446196) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 113813212455107) (lf 1130504671606538262) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 6125057699778824273932) (lf 1957999) (lf 1957999)) (node (lf 117657073008712) (lf 8781650079365475319864) (lf 117657073008712) (lf 117657073008712)))) (node (node (node (lf 13221798021) (lf 131956428996636) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 1035944469373550664) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 1103503966308384816) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 7969885233938512265236) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 128657893703720) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1117018066141347924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 7231799291609604079624) (lf 14832853205) (lf 14832853205)) (node (lf 3506491) (lf 90165322481696) (lf 3506491) (lf 3506491))) (node (node (lf 121506572230805) (lf 8633895980591412068404) (lf 121506572230805) (lf 121506572230805)) (node (lf 46734412128261) (lf 1130496974085505032) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911075) (lf 909801896888844296) (lf 16040911075) (lf 16040911075)) (node (lf 3285391) (lf 7969822193439333613606) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981531652230) (lf 1008922876978036790) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 1130507970409906202) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192107185) (lf 7010591487311040937996) (lf 132507192107185) (lf 132507192107185)) (lf 1035945571099918422))) (node (node (node (lf 1269899) (lf 963869282075574312) (lf 1269899) (lf 1269899)) (node (lf 3959857203) (lf 16644833352) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 1103500669115629636) (lf 119311441649815) (lf 119311441649815)) (node (lf 3375389) (lf 747680006884605974) (lf 3375389) (lf 3375389))) (node (node (lf 14295408773) (lf 1008905284120641580) (lf 14295408773) (lf 14295408773)) (node (lf 16711622837) (lf 136355549724758) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162959) (lf 828737101985218568) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195211) (lf 891820483057057824) (lf 3195211) (lf 3195211))) (node (node (lf 778263) (lf 8486421107193269551156) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 1130525561388253192) (lf 1630279) (lf 1630279)) (node (lf 136355549855972) (lf 7305577262904345001996) (lf 136355549855972) (lf 136355549855972)) (node (lf 3441023) (lf 999890383050244134) (lf 3441023) (lf 3441023))) (node (node (lf 1342104577746755618) (lf 136355549462582) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 8707854107422429315212) (lf 134703462531104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 8781650055176219508748) (lf 2023603) (lf 2023603)) (lf 16644964487)))) (node (node (node (node (lf 1204359) (lf 7527091322972686172188) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 8412679170193105797178) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 1103483074916057126) (lf 14698586323) (lf 14698586323)) (node (lf 16712130775) (lf 81369229426708) (lf 16712130775) (lf 16712130775))) (node (node (lf 7527046286980976582794) (lf 125351037042728) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973625493) (lf 1117012568046256204) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930391) (lf 5534653800828964536328) (lf 136904298930391) (lf 136904298930391)) (node (lf 3391789) (lf 882790193923620890) (lf 3391789) (lf 3391789))) (node (node (lf 14564139145) (lf 1008918478260371500) (lf 14564139145) (lf 14564139145)) (node (lf 12819292335) (lf 1053968771675144294) (lf 12819292335) (lf 12819292335)) (node (lf 15369789603) (lf 747672310303211528) (lf 15369789603) (lf 15369789603)) (node (lf 3490135) (lf 7231952429390097743908) (lf 3490135) (lf 3490135))) (node (node (lf 55528894308389) (lf 1026943872423198772) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453641) (lf 1130507970007253012) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444022773874507946) (lf 7305604284502109274124) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 123157383012404) (lf 7969885253729721565240) (lf 123157383012404) (lf 123157383012404)))) (node (node (node (lf 2483134469) (lf 1008922875233206300) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907596) (lf 1117019163908161594) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510599237843) (lf 134701583564842) (lf 121510599237843) (lf 121510599237843)) (node (lf 1941725) (lf 7231889370199221420052) (lf 1941725) (lf 1941725))) (node (node (lf 1204243) (lf 136353669611560) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 1008926177526235220) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733439179) (lf 6789068426640514777096) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408183) (lf 7010591495007622332442) (lf 3408183) (lf 3408183))) (node (node (lf 981886983818403978) (lf 1053965469650599980) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 15235326147) (lf 1103463281693196296) (lf 15235326147) (lf 15235326147)) (node (lf 15906676933) (lf 8191183105831576469512) (lf 15906676933) (lf 15906676933)) (node (lf 3359079) (lf 8781541981979301953572) (lf 3359079) (lf 3359079))) (node (node (lf 1026919682631049348) (lf 1080966177364590646) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 129206375243971) (lf 1130514567211335702) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090831) (lf 7305649320498383061004) (lf 132507192090831) (lf 132507192090831)) (node (lf 128652189450312) (lf 7969885260326791331908) (lf 128652189450312) (lf 128652189450312)))) (node (node (node (lf 1368199) (lf 1117018062383251484) (lf 1368199) (lf 1368199)) (node (lf 20401496108) (lf 1026938369496236104) (lf 20401496108) (lf 20401496108)) (node (lf 52232641470535) (lf 1103490772705525816) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227913) (lf 693636811356061718) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 131956696973352) (lf 1220629) (lf 1220629)) (node (lf 1405154423445291048) (lf 136355549708372) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15101305037) (lf 7969669054559328321544) (lf 15101305037) (lf 15101305037)) (node (lf 3178821) (lf 882796790993436704) (lf 3178821) (lf 3178821))) (node (node (lf 120956816408724) (lf 918833285130944564) (lf 120956816408724) (lf 120956816408724)) (node (lf 125907840311491) (lf 1130504670667014152) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911047) (lf 8191327221019652587528) (lf 16040911047) (lf 16040911047)) (node (lf 3391859) (lf 7305793449980110340134) (lf 3391859) (lf 3391859))) (node (node (lf 22542605918217) (lf 1117010367546572854) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920055308) (lf 1130514567479771162) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811091) (lf 8191183108030599725068) (lf 811091) (lf 811091)) (lf 136354072715354))) (node (node (node (lf 42334217805837) (lf 1035926877187244072) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170915) (lf 136354743484488) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068487) (lf 1130514570432561222) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244321) (lf 7231952421693516349462) (lf 3244321) (lf 3244321))) (node (node (lf 7822230220957683957892) (lf 1116991675177533484) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814629418) (lf 131956429504602) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269373646) (lf 6125057697579801018376) (lf 123160269373646) (lf 123160269373646)) (node (lf 3457357) (lf 111056043720736) (lf 3457357) (lf 3457357))) (node (node (lf 2617548835) (lf 1008922876843819060) (lf 2617548835) (lf 2617548835)) (node (lf 1468229558448218178) (lf 1130488178260787212) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 16644964580) (lf 8191020978444014092300) (lf 16644964580) (lf 16644964580)) (node (lf 131951865454620) (lf 8191183124523274141738) (lf 131951865454620) (lf 131951865454620))) (node (node (lf 96218878664867) (lf 123157785149498) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 16844980256) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 6051225691885624573972) (lf 1859795) (lf 1859795)) (lf 123155771621404)))) (node (node (node (node (lf 1335435) (lf 1116994972638724124) (lf 1335435) (lf 1335435)) (node (lf 1351104630041640972) (lf 8486484160886587736122) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430134467) (lf 1130512369261789222) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 6125057704176870785044) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433745) (lf 16643588136) (lf 1433745) (lf 1433745)) (node (lf 1098979476296204436) (lf 131956429389900) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101272277) (lf 6124949611188743929864) (lf 15101272277) (lf 15101272277)) (node (lf 3178801) (lf 999883785980084250) (lf 3178801) (lf 3178801))) (node (node (lf 972878684649324680) (lf 1008922876306948140) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12752191664) (lf 136355147153514) (lf 12752191664) (lf 12752191664)) (node (lf 15772442819) (lf 6789167505832317108232) (lf 15772442819) (lf 15772442819)) (node (lf 3440987) (lf 7969822192339821985828) (lf 3440987) (lf 3440987))) (node (node (lf 99517413499043) (lf 136354475704372) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166948361) (lf 1103500665894404116) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 738667307118886924) (lf 15906726061) (lf 15906726061)) (node (lf 123157517230134) (lf 7969903268128231079992) (lf 123157517230134) (lf 123157517230134)))) (node (node (node (lf 10000343173) (lf 8412679153700431380508) (lf 10000343173) (lf 10000343173)) (node (lf 11879702695) (lf 981896874993221704) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237781) (lf 1130507971886301232) (lf 121510599237781) (lf 121510599237781)) (node (lf 909375) (lf 828743700665794580) (lf 909375) (lf 909375))) (node (node (lf 5570207763) (lf 123159932780584) (lf 5570207763) (lf 5570207763)) (node (lf 105015642841255) (lf 1026943874570682452) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 7969660047360073564168) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211577) (lf 7305793443383040573466) (lf 3211577) (lf 3211577))) (node (node (lf 18143888236565) (lf 8634103141776224976940) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 1130488177992351752) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 882780299124572168) (lf 1892455) (lf 1892455)) (node (lf 3359083) (lf 6789167522324991524902) (lf 3359083) (lf 3359083))) (node (node (lf 1324114368224616482) (lf 123157516714038) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 129207314768067) (lf 1130534358420930582) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994831) (lf 6789149493632830849036) (lf 131407411994831) (lf 131407411994831)) (node (lf 136353133191244) (lf 972885277557784644) (lf 136353133191244) (lf 136353133191244)))) (node (node (node (lf 145138219294724) (lf 136355549249564) (lf 145138219294724) (lf 145138219294724)) (node (lf 16174686383) (lf 136353803845704) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151126) (lf 1103490773108179006) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178765) (lf 82468741054486) (lf 3178765) (lf 3178765))) (node (node (lf 10182981059645083369476) (lf 131957099675688) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639157) (lf 1026943874704900182) (lf 12416639157) (lf 12416639157)) (node (lf 14832738461) (lf 6125012661583527231496) (lf 14832738461) (lf 14832738461)) (node (lf 3162439) (lf 1071947978161569824) (lf 3162439) (lf 3162439))) (node (node (lf 270363) (lf 1026919677798449204) (lf 270363) (lf 270363)) (node (lf 125907840311429) (lf 1103490769484300296) (lf 125907840311429) (lf 125907840311429)) (node (lf 15503777959) (lf 666609712812425228) (lf 15503777959) (lf 15503777959)) (node (lf 3539315) (lf 8191237165519779430438) (lf 3539315) (lf 3539315))) (node (node (lf 31339370061861) (lf 1026943872557416502) (lf 31339370061861) (lf 31339370061861)) (node (lf 121509793849485) (lf 134701180551200) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023669) (lf 7969876222341210996748) (lf 2023669) (lf 2023669)) (lf 16107962503))) (node (node (node (lf 86321394720901) (lf 954863182198259752) (lf 86321394720901) (lf 86321394720901)) (node (lf 12282388627) (lf 136355146186824) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 1130525565549002822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309861) (lf 7305793441184017317910) (lf 3309861) (lf 3309861))) (node (node (lf 14429905047) (lf 1116992774689177644) (lf 14429905047) (lf 14429905047)) (node (lf 105015911276699) (lf 1080989269525037146) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709958095064) (lf 7231862342004387381256) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211601) (lf 6789149506826970382372) (lf 3211601) (lf 3211601))) (node (node (lf 11476967587) (lf 1117009267900710964) (lf 11476967587) (lf 11476967587)) (node (lf 127007486173379) (lf 1130507969470382092) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630363545429098538) (lf 6789077436038792790028) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 9328721960) (lf 8781478938181588418608) (lf 9328721960) (lf 9328721960))) (node (node (lf 102816082649251) (lf 136351924682810) (lf 102816082649251) (lf 102816082649251)) (node (lf 1071978770998051014) (lf 1130496975964553252) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2040053) (lf 7231817312605183361044) (lf 2040053) (lf 2040053)) (lf 6641602571436743295004))))) (node (node (node (node (node (lf 548899) (lf 1116987276057215004) (lf 548899) (lf 548899)) (node (lf 8633913991695816810634) (lf 1117004870256787514) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1728595) (lf 1103490771363348516) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 8781343814799604269076) (lf 974951) (lf 974951))) (node (node (lf 95118293049477) (lf 123157785034792) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638464533) (lf 1117009269511323724) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 1130534361910591562) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 909809593470238742) (lf 3309863) (lf 3309863))) (node (node (lf 14563860629) (lf 954857684640268332) (lf 14563860629) (lf 14563860629)) (node (lf 1126004372998013082) (lf 1080992568059969626) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1859683) (lf 8781388844198808289288) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 7969741127546529169444) (lf 3391829) (lf 3391829))) (node (node (lf 15235080355) (lf 1117010367412355124) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575395639430) (lf 1130488178797658132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307900137643) (lf 693631310576697356) (lf 130307900137643) (lf 130307900137643)) (node (lf 128652189450280) (lf 7453367412465659838520) (lf 128652189450280) (lf 128652189450280)))) (node (node (node (lf 7158066364012550996100) (lf 136349911416860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1035951072080609338) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 1103483075184492586) (lf 1744981) (lf 1744981)) (node (lf 2056427) (lf 738671708118220820) (lf 2056427) (lf 2056427))) (node (node (lf 1695879) (lf 136353132675112) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 1117019165116121164) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 630578719991365640) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375413) (lf 6789149501329412243482) (lf 3375413) (lf 3375413))) (node (node (lf 6107389979) (lf 1117010366875484204) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 1117021365750022244) (lf 1597507) (lf 1597507)) (node (lf 195719848542244) (lf 6789194527430081380360) (lf 195719848542244) (lf 195719848542244)) (node (lf 3514795) (lf 882795692287361060) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565637) (lf 1117019163505508404) (lf 125905692565637) (lf 125905692565637)) (node (lf 1486237360156401730) (lf 1130494776001740822) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 15906676909) (lf 891789696731185164) (lf 15906676909) (lf 15906676909)) (node (lf 136351925198906) (lf 1071957873766563896) (lf 136351925198906) (lf 136351925198906)))) (node (node (node (lf 13221601413) (lf 1026943870812586012) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 136353132675144) (lf 16040452267) (lf 16040452267)) (node (lf 9002984002601856041108) (lf 134701986218032) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3187075) (lf 8191237155624174780436) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 136354072313896) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 8486529211176512684116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224362949183415074970) (lf 6272568599774962565128) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391803) (lf 828752495148040224) (lf 3391803) (lf 3391803))) (node (node (lf 1279038238836817932) (lf 136355549380652) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55530505183301) (lf 1103473177297993736) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219110) (lf 891787498379329544) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539307) (lf 7305739406784581795878) (lf 3539307) (lf 3539307))) (node (node (lf 819750800901554310) (lf 8412634131997808754742) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 1130496975293464602) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080995317645164718) (lf 7305676342096147333132) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 136353670062164) (lf 1071965570347958342) (lf 136353670062164) (lf 136353670062164)))) (node (node (node (lf 9731907717) (lf 1053936877918584872) (lf 9731907717) (lf 9731907717)) (node (lf 1080961229026328720) (lf 126458870415432) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653084887) (lf 1130525565012131902) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227925) (lf 6789149499130388987926) (lf 3227925) (lf 3227925))) (node (node (lf 12147990677) (lf 7822230229749414133804) (lf 12147990677) (lf 12147990677)) (node (lf 16711622839) (lf 1117018066275565654) (lf 16711622839) (lf 16711622839)) (node (lf 778327) (lf 7305604282303086018568) (lf 778327) (lf 778327)) (node (lf 3342663) (lf 891813885987192864) (lf 3342663) (lf 3342663))) (node (node (lf 516123) (lf 8043699249423435006004) (lf 516123) (lf 516123)) (node (lf 1026937276495052932) (lf 1103500665089097736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712081639) (lf 6789068428839538032652) (lf 16712081639) (lf 16712081639)) (node (lf 3416479) (lf 8781541983078813581350) (lf 3416479) (lf 3416479))) (node (node (lf 10920724715757726105608) (lf 1117018064128081974) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 990904631520952460) (lf 138001460477984) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056439) (lf 8191264172823892541452) (lf 2056439) (lf 2056439)) (lf 136354743804004)))) (node (node (node (node (lf 1204357) (lf 8486313007608072929308) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 1117009268303364154) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 1103512761596231716) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 855765297221861396) (lf 7986798647) (lf 7986798647))) (node (node (lf 6346382602072256233604) (lf 116553870278696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387137825643986964) (lf 8412697194487219961932) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622509781) (lf 138004682096720) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195179) (lf 747682203089240090) (lf 3195179) (lf 3195179))) (node (node (lf 12416360585) (lf 1035922479140896812) (lf 12416360585) (lf 12416360585)) (node (lf 516155) (lf 1053967672163516516) (lf 516155) (lf 516155)) (node (lf 15504023779) (lf 7231871349203642138632) (lf 15504023779) (lf 15504023779)) (node (lf 3539285) (lf 7231889378995314442276) (lf 3539285) (lf 3539285))) (node (node (lf 1351717) (lf 8634058110177997701172) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 1103478675661520916) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234498218) (lf 6789095450437302304780) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 94567328710700) (lf 8781532985775163473976) (lf 94567328710700) (lf 94567328710700)))) (node (node (node (lf 2483101701) (lf 8486421093999130017820) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 1117018064396517434) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544182333624451366932) (lf 1103490771766001706) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056413) (lf 7231871355800711905300) (lf 2056413) (lf 2056413))) (node (node (lf 11879456909) (lf 1035944469373550632) (lf 11879456909) (lf 11879456909)) (node (lf 93696104703966975552176150) (lf 1008923978502946900) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1558295504352788506) (lf 6051198663690790535176) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506485) (lf 8191102050933888303130) (lf 3506485) (lf 3506485))) (node (node (lf 120409073868947) (lf 1117012565898772524) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 136355549855846) (lf 13356277955) (lf 13356277955)) (node (lf 15906676963) (lf 7453313342881852227592) (lf 15906676963) (lf 15906676963)) (node (lf 3457381) (lf 891802891542118436) (lf 3457381) (lf 3457381))) (node (node (lf 1026915284114751620) (lf 837769591081353270) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 1130507970141470742) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960551) (lf 6272631652368769122316) (lf 7449960551) (lf 7449960551)) (node (lf 119856096297032) (lf 8191246185913173721150) (lf 119856096297032) (lf 119856096297032)))) (node (node (node (lf 7231862348606289805445) (lf 136354475507740) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450033) (lf 1053958868151468104) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 1130525564072607792) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 972858889278717972) (lf 3383707) (lf 3383707))) (node (node (lf 12013756563) (lf 16107962408) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 8634112170965712289876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 7305586267904576503816) (lf 14832853197) (lf 14832853197)) (node (lf 3522875) (lf 972867685371379744) (lf 3522875) (lf 3522875))) (node (node (lf 121506572230797) (lf 1116992775226048564) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926090784102505085681668) (lf 1103478674856214536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007367) (lf 7969903241739952013320) (lf 15504007367) (lf 15504007367)) (node (lf 3309935) (lf 8191183122324250886182) (lf 3309935) (lf 3309935))) (node (node (lf 8486322024707295297670) (lf 8634031089679745056822) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 1130511268944838682) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194289) (lf 7231952416195958210572) (lf 16175194289) (lf 16175194289)) (lf 136353804247126))) (node (node (node (lf 1400971) (lf 981883680853491752) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 1035953265466703944) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 1103503967650562116) (lf 122609976631495) (lf 122609976631495)) (node (lf 3440925) (lf 6789167513528898502678) (lf 3440925) (lf 3440925))) (node (node (lf 14295670933) (lf 8412526040109193527340) (lf 14295670933) (lf 14295670933)) (node (lf 2039993) (lf 1026943874973335642) (lf 2039993) (lf 2039993)) (node (lf 122610245099727) (lf 882780298318970888) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244363) (lf 107757508788256) (lf 3244363) (lf 3244363))) (node (node (lf 778303) (lf 8633995059783214399540) (lf 778303) (lf 778303)) (node (lf 56629748359235) (lf 1130534357481406472) (lf 56629748359235) (lf 56629748359235)) (node (lf 16108011748) (lf 7453151215494289850380) (lf 16108011748) (lf 16108011748)) (node (lf 3473791) (lf 8191327237512327004198) (lf 3473791) (lf 3473791))) (node (node (lf 1342130966025822242) (lf 918836583665827898) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1062970472097415308) (lf 138001997414432) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056419) (lf 7231799298206673846292) (lf 2056419) (lf 2056419)) (lf 16644964491)))) (node (node (node (node (lf 1335431) (lf 1008906382558543900) (lf 1335431) (lf 1335431)) (node (lf 11068262641749675245580) (lf 1117010367815008314) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916739) (lf 1130504672680280102) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 972858889278324756) (lf 16712130743) (lf 16712130743))) (node (node (lf 7527046286980775231620) (lf 126450682888232) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1098979476296319140) (lf 1026943874033811532) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101272279) (lf 5682227753418909384712) (lf 15101272279) (lf 15101272279)) (node (lf 3440941) (lf 891797393312579610) (lf 3440941) (lf 3440941))) (node (node (lf 101165137297544) (lf 8412634126500250615852) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015911309487) (lf 131956832206950) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772475619) (lf 7969741112153366380552) (lf 15772475619) (lf 15772475619)) (node (lf 3178841) (lf 7305739405685070168100) (lf 3178841) (lf 3178841))) (node (node (lf 55528894341157) (lf 1035951071677956148) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 1103489670777962516) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177963) (lf 693631313797922828) (lf 16175177963) (lf 16175177963)) (node (lf 136351522545716) (lf 8191246182614638837816) (lf 136351522545716) (lf 136351522545716)))) (node (node (node (lf 4630618117) (lf 1080980469271134236) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 1080992565912485946) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530389) (lf 138000118448170) (lf 119311307530389) (lf 119311307530389)) (node (lf 137455329968348) (lf 7231916391796985692180) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1543675923) (lf 123159664312360) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 8412697198885266473044) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733439131) (lf 7231790284410349322248) (lf 121510733439131) (lf 121510733439131)) (node (lf 3424567) (lf 7231952423892539605018) (lf 3424567) (lf 3424567))) (node (node (lf 8043618171440365453450) (lf 131956429127724) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624729795) (lf 1130484879457419272) (lf 13624729795) (lf 13624729795)) (node (lf 15906676901) (lf 8781478916191355863048) (lf 15906676901) (lf 15906676901)) (node (lf 3408231) (lf 8191264186018032074788) (lf 3408231) (lf 3408231))) (node (node (lf 1368103) (lf 1116994974383554614) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 134700241387542) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090799) (lf 7453223273088327909388) (lf 132507192090799) (lf 132507192090799)) (node (lf 16644104264) (lf 8191246189211708604484) (lf 16644104264) (lf 16644104264)))) (node (node (node (lf 1630343) (lf 8634112140179386712092) (lf 1630343) (lf 1630343)) (node (lf 20401496104) (lf 1035945568885194824) (lf 20401496104) (lf 20401496104)) (node (lf 65427317907527) (lf 1130514569493037112) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260681) (lf 738672804677025814) (lf 3260681) (lf 3260681))) (node (node (lf 46731190509573) (lf 136354743484456) (lf 46731190509573) (lf 46731190509573)) (node (lf 171527639580724) (lf 1008926177660452950) (lf 171527639580724) (lf 171527639580724)) (node (lf 15101304989) (lf 8191029983444245594120) (lf 15101304989) (lf 15101304989)) (node (lf 3195205) (lf 891803990382395424) (lf 3195205) (lf 3195205))) (node (node (lf 120956816408716) (lf 954862082686779444) (lf 120956816408716) (lf 120956816408716)) (node (lf 125908377182403) (lf 1130507969201946632) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911015) (lf 8781623031379431981064) (lf 16040911015) (lf 16040911015)) (node (lf 3424627) (lf 7453367402570055188518) (lf 3424627) (lf 3424627))) (node (node (lf 31339370061863) (lf 1008926175512969270) (lf 31339370061863) (lf 31339370061863)) (node (lf 121509793849541) (lf 137999044706330) (lf 121509793849541) (lf 121509793849541)) (node (lf 811059) (lf 8781478918390379118604) (lf 811059) (lf 811059)) (lf 125359359058020))) (node (node (node (lf 1206988891270258692) (lf 1053941275965161512) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12148170899) (lf 131956831207496) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 134703462613062) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277089) (lf 7305739397988488773654) (lf 3277089) (lf 3277089))) (node (node (lf 1237015) (lf 819749695013699628) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629402) (lf 136354476015706) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269340878) (lf 6272631650169745866760) (lf 123160269340878) (lf 123160269340878)) (node (lf 3490125) (lf 999917870841004064) (lf 3490125) (lf 3490125))) (node (node (lf 2885984291) (lf 8412670159695316156468) (lf 2885984291) (lf 2885984291)) (node (lf 1468229559387750471) (lf 137998104789004) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1925227) (lf 8781316788803793485836) (lf 1925227) (lf 1925227)) (node (lf 136349911932956) (lf 8781532978078582079530) (lf 136349911932956) (lf 136349911932956))) (node (node (lf 102816082665643) (lf 1026922976333332538) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 138003608223776) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 6125012668180596998164) (lf 1859763) (lf 1859763)) (lf 1026906483658653724)))) (node (node (node (node (lf 1597579) (lf 918820090991411228) (lf 1597579) (lf 1597579)) (node (lf 1351106279510409228) (lf 8634058113476532584506) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430134419) (lf 1130514568285077542) (lf 14430134419) (lf 14430134419)) (node (lf 1117028512710705334) (lf 6493992585651732906004) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1695889) (lf 954875276826345512) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 136354475901004) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 6789032397843495747592) (lf 16711885013) (lf 16711885013)) (node (lf 3211569) (lf 6125057707475405668378) (lf 3211569) (lf 3211569))) (node (node (lf 118759605059720) (lf 8486457131592242069548) (lf 118759605059720) (lf 118759605059720)) (node (lf 1556664) (lf 16644964576) (lf 1556664) (lf 1556664)) (node (lf 15772442787) (lf 7231889363602151653384) (lf 15772442787) (lf 15772442787)) (node (lf 3473755) (lf 8191183121224739258404) (lf 3473755) (lf 3473755))) (node (node (lf 125905692565667) (lf 8486529193584326639668) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 1103503964429336596) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177957) (lf 747674506507845644) (lf 16175177957) (lf 16175177957)) (node (lf 136351656763446) (lf 8191264197013148352568) (lf 136351656763446) (lf 136351656763446)))) (node (node (node (lf 11074084997) (lf 1117010365801742364) (lf 11074084997) (lf 11074084997)) (node (lf 12819243183) (lf 123158993141832) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 1103489672657010736) (lf 119311307415701) (lf 119311307415701)) (node (lf 778303) (lf 8191183112428646236180) (lf 778303) (lf 778303))) (node (node (lf 1812127763) (lf 1026940568519524392) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 1035951073825439828) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 5682272789415183171592) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227961) (lf 8191246166121964421146) (lf 3227961) (lf 3227961))) (node (node (lf 18143888236557) (lf 1117018063456993324) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 134699301470216) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365639) (lf 7969876220142187741192) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391851) (lf 6789194543922755797030) (lf 3391851) (lf 3391851))) (node (node (lf 10847144912192706764834) (lf 1026920777310076982) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8043708269824413548682) (lf 137999044313114) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994799) (lf 7231871351402665394188) (lf 131407411994799) (lf 131407411994799)) (node (lf 963886877550231636) (lf 999906875724660804) (lf 963886877550231636) (lf 963886877550231636)))) (node (node (node (lf 145140366778372) (lf 94562832187432) (lf 145140366778372) (lf 145140366778372)) (node (lf 11879686289) (lf 123159932780616) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038389123694614) (lf 1130512370872401982) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195149) (lf 999881586956828694) (lf 3195149) (lf 3195149))) (node (node (lf 10537312403) (lf 136355146186792) (lf 10537312403) (lf 10537312403)) (node (lf 12416639157) (lf 1035951073959657558) (lf 12416639157) (lf 12416639157)) (node (lf 8265136760400524181660) (lf 6272586614173472079880) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211591) (lf 891806189405683744) (lf 3211591) (lf 3211591))) (node (node (lf 270359) (lf 1053941275965325364) (lf 270359) (lf 270359)) (node (lf 125908377182341) (lf 1130512367248523272) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 6051198665889813790732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3252619) (lf 7453376409769309945894) (lf 3252619) (lf 3252619))) (node (node (lf 26940786647049) (lf 1035951071812173878) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871693) (lf 137999849668640) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056437) (lf 8191237151226128269324) (lf 2056437) (lf 2056437)) (lf 16644833415))) (node (node (node (lf 112709673787525) (lf 123157516566568) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550824099) (lf 16644964424) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 1130534361642156102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162407) (lf 7453367393773962166294) (lf 3162407) (lf 3162407))) (node (node (lf 118209782145171) (lf 837764093523214380) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911211163) (lf 1117018066544001114) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709958095064) (lf 7305649318299359805448) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244369) (lf 7231871364596804927524) (lf 3244369) (lf 3244369))) (node (node (lf 12013838499) (lf 8043744285419708792884) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 1103489670241091596) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545428901930) (lf 7231799293808627335180) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 117656804573224) (lf 891809488611885104) (lf 117656804573224) (lf 117656804573224))) (node (node (lf 129205167055019) (lf 8043699252721969889338) (lf 129205167055019) (lf 129205167055019)) (node (lf 184723389907016) (lf 1103478676735262756) (lf 184723389907016) (lf 184723389907016)) (node (lf 2007269) (lf 7305604288900155785236) (lf 2007269) (lf 2007269)) (lf 1008900885000323100))))))
set_option maxRecDepth 524288 in
private def p36042 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9b414550ff84da0bda865c6270c56422c0dd90cb178d43f61368288a1f701b4313862b041243e60109070972b01b4314862b005600b45be8b950186052c09b50f784de0c3417b50f5978e15e45ea486590ca43ce1278324a1e30fec27a50ef8c5643b615b8318a18f02b486350eb818641c2432c24f10ca2e9a872c5570b912e265c490e516e604f45ba50e5828604fc5c34b8997122efc0a08b7692830494870486590ca0934496c62b10cf0b8c18c4865849e21948738629217e219c5fc81b7212217bc2f3862d0c4e43a42bc85af1202406c2b085d3128124065f8815f1769219e43286290c4e18ac49688671202074409390e521cf04245d050e58c56189c48082d10616177c2f990710042003c06190d9053623cc870c26d21b9436617481aa90cb424431486270c562194496886712020764870812709ca2d3459e817920e207bc010800f004602d40618691035e401459b875f0a722d843258b5b065600e4004486597f206dc84886290bde179c313862b21d215e44328ba100da41c48728021001e02a418c82dd035643848734ba1a1b22e840ae8ba290cb2fe484890e90af206dc31485ef0bce18ac15b90bf063202a4875816902ba2fdc5a084f908ee076443250eb836e18a42f785e70c4e2cf45ea81d9203621962b08864a1d32f840ae815f178e42fc5d450e5836e18a42f785e70c4e15e487281d921cf219429e90198ac2406c80c50e58c52189c59d8b6102ca0f1c59e802320e11a363b1868ca1c705e42a181c28d071d7c34150e183a207645a250df8ebe1952856c1d921592e9e8428ba7217e2f140ae8bde974f42145d3815f17bd4376144905705ed436e3b586c4a1b3057c0b28bbea1af307c2a18c748cbf1d9432f50d58c52189c5e28bd50a86406c5e950d38a4e424e2ed90930e514346022808e8d0305e486481ef0d021a3e3b2868ea18b0fdc8625019983e406486450c780d600ec0474647805642dc03081bd0ca2001c32386dd06e9193686890c90d0e42dc3268b610dca431a868c62b0c52189c5e28c1f0af228c40938b00a16f19fc34386470c9a194437290b700c11b863af86e0a19f1a1c39286e48d3b18ac314862716562c0c51981eb04a61a74323867f2192049c5e250cd87e613e2865c173041543260bc81bca18f0cb41ba50c58c524302861c02104154226122820a97c701ac5f18bab82ba057c5e490891755430623b84f8a17f01b484450bd80ee094432f87650d3d1a8e32686a2a17742e45ec816d174142e60b28169177542de001837491e316bc47850b5979205945d550af8492015415a81c6a10b42bc84248658c4e219c2d78864a10b092484250b380a242c601d8068a12b425433f50af856a0c92856c02d00b942ae14f90a984a2405c0dd50a78ec619fa852c2e30649428e316862b0c4e08d411c806f048a05f410550a18ec61b7284fc6fb07fd42763158629213701b409a50998c56425e18c823f0649421e2f985e700a601541659086a12b1d8c32846658eca1992849c76b0ea542463158627036b01bc0da500380e2400a39fc7670e7d423e0828324a11318ac3149088836b091410341ad835a00440da4bf997f218ac314815d02be2f6c5de908d80da4222845c179037542260648138a10f18ac0528318a10b18ac18c50838c56420604e8318a0ff0154124907d82f6071a83cc05120f141ee02a824902f6072283cc069022a41de0588324a0eb004c01281aaa0e702c413350718c5641be314906d80da04e282bd0570d8941ae0c281870bf541a607e82ca8d531d9c35450658c064192833c60d06e2116a832c2710531418e30b85fd05ca1892830d009004d417e073905c8d671dac359505d8bfa09cc1768298a0b703a40aa50598c02104c24984db01d211123b4c76920af1dac35350558c0209cc07782988eaf102c216471b8eae176a384c7610e11193e327871b0951414e18d85d30c6a413a828c4d72099413e3118504a09b1284282504b89560bdc824c7210e4e1b32823c705208b1dac38d504388b6410638287118ed61c4281fc62b060a0c1c13f8204a07b0bbc192503b8cde1aae3b086aaa0730bbc18f5037864240d6132825d015540ce2e586368a4300840118520a06313740418156a05f17bc2f08fdaa05b0914101502b84860812814c4d90b4a0d641f250278b36133c1db83e4a04b1224811c40908554086007802306c505fe0bf817d0611407e1828309203b01bc0be824504093fa619b8fe8a03701c41f88337078d406612990178cfe1d8c34e43098c560c2280ac09f09e9404e1fb847709e140461c2900f8a9e15642fd500d84e60a5a805c0a3014e009a804c17f030217ea23ec61908fa015c1f88384a00f015c1f88382a00b01c43138b6d20070fcc1e3500187f602aa7ffc0c708493ff626a83ea9ff717a42fa847e9ff313541f74ff78aea15bc30986249feb01447f9c0b100d13fc602880689fdf1b743b186fa9fdb03840ce80269fd709042e34fe980e20fc41df4483890617ac23e4fe78c5e14127f2cb61094e2db27f1c41d083e17e42f182971fc306a40d080269fbf16a47eec5f10bc63f6e26e86369fb3091c1034fd78306080a7eac3a50afd1cae3b3872a9fa7135431b4fd1874a12ba7e7c76b0ed13ec606881329f5f105c20c80269ea73ec47d785431ea53f360c18243039d) (ReplayFast.packedGroup 6 0x435e0b38c64991b45146464c8782ce30648ad862921ae13e48a5844d228e0e545198c86a1af19341fb83fb07e6317c5fc8c610a860cb489e90d722cb1b7c376c7650dd9458e037823b0155458603883c2990f0e54643515f815e02aa8aec2630155435e89683a718560f348878b7c990f0db41b98377064e0cb45f590d7190d456e0b3816918cd310e17182c6983b125c2404a038c5a174c2f785e70c4e30745018c42a2b318a427a84f90c5e17cc2f3862b047e0c64282831b08d20b2a8a3cc5f218a05945d751258c4e18ac12683190b920a7c29e8555224a30740ec911e988b017c001837297eb0e545fa824d14660dcc193832d17d63182326c6292272193427a8c4509f13fbe091862b02ba2e845f38c5785820c62622c62f1867125c2824bf58c4e172451bc53d146d2fae314862716ef01c41e34a3786ee28ce7f78404940715840ec89f991b216bc46e464da2720fdc326815d17dd1936326869d82ba2fd2326c16722720fec5fc83f30c5a189c3158a030c9a174c34e908513f2318234ed13907f618b432685d317f2280c1f983f7024617bc2f386270c56158434e89f98af2049c51b469d988a307c86b81d90d3919360b3913907e602a4091862b0c9a27e46308a0597d60c624fcc12722720fec5fc8a03072a27e2326c16722720fec5fc8a03072a0fcc1fb812300b217bc2f38561024e281460f90d718c219340ed831b18ad281689c83fb17f227e6313862b0af227e2501c1671406281486e90851855281689c83fb0c5a280c2e98bf907ee17bc2f38561024e451c3158a329407280c86e90e8940744e41fd8bf907e60fdc05480a30bde179c2b08127140a280c5bb910f21d12dde0ae8b76940718bc3168073079a0fac5014a058c4e18ac61990d7040e09845194a038c4e18ac50285af1405455e02a823d015545561cd83fea2a701c43148627078e0cc400c83c30c5a08f405580af1ff1439631390e4a2a30fdc1fd8c7e991f0fec647514f841a09428a4c62f0c520fdc27c914909e9439612590e4a29b0fec8a5c627048244328a4c4650a09451e31686270c56174c2d78a36a21f08ec88751238df6448a8a2c641191d450e19880af07dd4506015807a84af076412b513f83b2405a89ec32d22770e541ba513982d205745fb5017a02e422a89bd0350636421a89ac20f10c944ce0578324a26304d4897d0f517b544b62bc83aaa257437c37f512980ba195632a875f224f1a8412b51258aaa310a891c3950809287e2bc8a1ea2430c2c190511f8382405e80b82568eab1d9c3aa85daa23b0754017805ca237044c28251198c56445e11f8318a22b173c2e14c3b98762f6a868c17d21a130ee1798c3a8db31d7c36c5113836244460be82348dcf1b44373510f80d6189c3158223040d44362e785c4a2170114113910382fa06aa873d09d174143760378b20a1a3189c315806f04420822857c17b215d41f6024817b03553fce03b805f18a3437c33048fb80aa23ea5e5d0710186056a5c3c23b04152c86313862b164104d609a898f00b20b8c554d0bf21d6045a363c7670d8d263e554898f170e2f2c6288b3c9797440c09a8aa91792078c1718bca98a3043c1924aa9931e2e1c5548bf180a200f47f94aa9826a440c59e8aa906362f2c0ed8bc517d70b045d04aa9826a17cc2f38aa905c60b22554c98f15522e1a592c7030da2198a4c7c13505c60c9431780d5131e2f2c5928155050e2f0c3138beb09422eac5c4884a975701ac5d54beb8c5e055431387eb10b62e245d5c0af04524342592c0d50c5e177c2f386270be211143128ad301b2055442d498f81aa17cc2ef82990c4e26ac3148627131e177c2f38625093212844c284f309c62f62590c1830486082a4d9c23d038d1a2e3a8868a826b04d44d9830b063e0bbc186862713d52aa6082831e9367189c315813506162aa418f48fb847a41f209ac6270c5604d44d988fb16422eac5928c509757426409a8b258c4e18ac554c2ef147123ee09a85df0be60ba414c88fb21322f3247dc62b0c4e1e943148b24826b189c09a8beb05a223ec0c790e1175523ee554862b026a2fac5f88319048a43ac313831b05a2440c2ef85f30c5a0a6c119894d11f630f6136819121b92fc618d910321ce2e9a5f5c627026a27ac31385df0bce189425089e095532aa418f4bab85d22532554c627026a0bbc4f54135826a1b1684c831e826b1b14881862f0c52189c31582e9187a0c6c18c80a1015209345d390e7217e43ac83881350042003c011815b035606c41e3808d175618b43138bf10a722fac5fa85d307962aa25d5cba722162eac0ec815f1675442e08a862f0c52057c0b18bbb2213141427a50e7979207648738b3c987b0ba43628bcd220e30f4595c06d0c5218ac09c81350c5e008400780c3165606aa883c24f06412cae114815a8d8b177c2f986c505d20a5a592c0e101ce04da362c6c51643440c2ef85e70c4e0b4416989ab0c4a12844cc46c58c1609bc8818627220e0bdc36286c90ed61d8435386b705120aac0ca81b916422c9c596856316612c863138b25164215a45954b258ace159459251078c4e26ac305826f2206189c17b89a90d921d8435b82ab0372159c4d25105979a42fc5d751038c4e440c17788de975b2eb485f8bca8e0f1d9c38351038c4e237c31385df0bce189425088cca203)) (q (ReplayFast.packedGroup 6 0x4e41248319058204d40e08ba107860fcc5dc41c18272421407c413581f204e4315824906320ad419281c101f204e4315824906320b0486e8bb9026a0f0c1fd8bf8838303e409c862b0492281209cc6290c4e18ac1548071038204e401183c707e60f0a0e0c2a900e20a9407c81c10c52189c3158bc5179210345e382450632082c14f80250d3a0f1a206c2a503822f245e281d90c4e18a4154901b17a60e8c2068bf921aa432485b839517ad103661280f8855303e431486270c560aa403681390042422415490bf081a2fe409ac1c1026a43a42bc8900881b03e4875909d054a0c2c31786290c56093418c829f21d2056c5f183c307f613e4892844d17ea44fc61043c3a17e0f0c0af816d17ed0f0e5d1816317750aa615280f90382189c3158bc517920764154806f21220914105820d063205cc85542a9838203e43158b2117de2f1a152c0f9038218a42f985e70c5608fc152831906360b2c85f8bc5177e058c5ec90c517a645345fc8b211786150c323844d072a2f7c27c42a58c4e18a480d807101f207042f985e70c5608fc18c831b053e0b2c07b90bf175a2f145e98bd703b60e5403286510ec619fc86541c3a2320c6c16540f98642070409a86290c4e18ac51b80f9179a44145fc806d0272008c0e1857918c20f1c1f9816d18cd070e07c88c3047630aa07cca370c5e18a43168627140603e486e823d17722c8403883c3078e450c8ab40f99406070431486270c560a9407c807120360f1c5e98023027103e61528a371406070409a86290c560aa403690bf02722ee400a8023016a08ec5ca84f9089a10343358579183e31d45da8179054e070c07c466ba17e05ac5d4440d82d62ef20e1c66b0e9a1a140e1853d07090aa60e08bd317b6452458042a5946e280c0e086290c4e18ac5ca84f9089a2f541d1807107860f1c1e4802500460c9c1989071179e2f6c5e290d500620e441bc86dd0dbe1b943b187650e4a1b54324868706a20d3c5c381c1026a142c5e381792192438c00481d505520a9420690d297ab280c3148b9509f2113427a836d146e179c2f88bc3217e30725e1c1c117b62f145ea8b210a860cb4868837917861b940ba81d50e4a1a1c0de4bb98c5e18a43158bb8964307048984a0394062c845efc0a90146070409a86290c4e18ac64783f317ae320c09c85790042082c61b4b21946e3234501c1c11642221405480a3038204d48a8914907e6280c2bc8c74964328dc590862b0152189c05186290272008410590bf038204d45ca83f302d62ef45da857917512e560e088849643070409a8bdb172a43745904b9583822f6c1ca8135178a150c3238b21a1ea0fcc5804647838243448878bc316ea07543234b018c822f6251bc1c10c5e18a4315824116422f34632806d213a04e400a80c3160207048828bcd172a0fd41fd83f918c2319c62f832d146d2ee6036909d027200540618b01960202aa590d14b03820fec4424b01815e056a51bc39508b2017c1b98a1fa1421942461c1c10c52189c3158bcd185601b44614a03838218a4313862b17a630c4461d0c3027122160b5816f177642fc5ec464d98322fe431485ef0bce189c2b08c5f0a862c020e0c1c10c9a287c5ef8bb917f242145018a370c5217bc2f386270c56221446185af03d615e480c88c094072f7c50f8a0316411a760ec869c964330dc1228b2097732f7c501862b049a0c645f28c21058205945dc4be5943e2f945ef8c258c562fbe1268319053e44fa5f2cbdf049a287c5018b218c560c6414f8627186e01bc590909104163084106817303b242a25efca0321ad287e50181c11891280e0e0864d0c5218b45f285d3143e280c4628a3783b22e9a501ca3703822f9450f908517f2280c0918169216a43146274a1f838218b45f285d3146e193450f90dd02ce30e250fca1f038218b45f285d3146e19343148bdf02ce05945f7915a943f07043168be50ba628dc3268c2521ba287c61cc6290c4e2fe462f8c2b2036321250fd0dd038218b45f285d3146e19340918c7d07ee287c3208c3b187131f6314862b18620bcc5104c25838218b45f285d3146e19345ef83f722b52f7e2f785e717be31fa5f2ca37024618ac5f2824d0632309487282c107f642ea612c1c1224a0fec1fc816918f92f9651b862917ca059c0b2915b18be2fbe8608bae8eab1d5439b4be587f6456a51bc1c10c9a17bc2f3862d06da30942e98a37210a2fba5efc56117c928de0e0862d184a174c5ef83950c9a18a48ad8bf909f22f942268a36984b2f7c1ca864d0c52189c612824d0b8a17242b38a62984b2f7c314816722b613e42268bf497bf070432686290c5a189c5ef90dd184a42142e9816722b62fe461583f3190b31842bc8b0698731934314862b144130965ef80a90c560fec8ad8c5721712f7e1b681c10c9a17bc2f3862d17be174c5f7c56117f22f963148627160e16bc5814bdf8152070431583fb02d2456c6128c4f0632076414f869d202e30e234ec0a90146189c315820b040e05cc10690a88383070411e869c943f18a4313862b18fa30e4648901b05e6287c64247d3865a44b234ec1671fdd07060e08c870c9a18bc31491590a021f4c89b8af483831a740e0815d227245245f741c1990e45145fc823f0c560c6414f831b072a05745ef8be50a86076c85b81c0a28b0fec89c4c87990e) (q (ReplayFast.packedGroup 6 0xa5402481b0a0030dd450f80609fdf145c2c64fed89ae056a6f4c03107220dd450f805e9bc737a42a18de29fcb132c26a8133001e02427ecc03b01213f5e277841b09813f3606481309f6312ec5ad4c91813e02745d785170b892fde11f8bf704cd323e0678273026132360588c8780823fc2642c41b099613a42604c83820211a40904bd3865e11dc5e94be18b322f8263fc1312136034426048438a3e210a63ec4db0c6d31d626e809286770cec19c85fa98cf13541f24c6587c60d8a630c71b18bf1c742544c4f8d320862624c271052d30ee34e82189873014c0554c3780560e6c1e88c3180be314403c4c2b8cb61b442024c258b36164a610c00d1fe1307e01e8ff08cf71b0433d467f848219fa60ec5c70b8a306628b8592982316d40554bf78b4218da5fac0c102012fbe1f1836697cf0fec5d74be585860afc2fd4be3849a40025f0c5110b252f7e333866097af165c2c94bd5a2560ffa5e9c3f707051a16342908a979f09b417a4bcd87a201e25e4c4d908892f1e015805c978b00940d84bc3865e11941c14bbf865e0d8a5dec02506c92eee1cf8064977317f431b4bb582fe06aa5d7c24d0b8d2eb610680929753136431b4ba38caa42b25cad00903652e1e86f806096fb0fe45bdc32f07092dd632586a696df0ca41ba4b6d8b3a08ca342c6850d820b525b4c1ab0302164a3b5c53906cd1c5638a87588ecf437c0324765865e0d9a3b1c59d0469094632c86a304a108be117863687c70cd419985fa845f011411783e301251d8611786368ebf0f8c31b475da29e023a3adc6b30d4d0b3601a821521790b1616285ed05991d4686783748e9f015c808447d88fa11fa3a6c0eb1fd91d26315901e80d3015c03447438c52401239cc0f91fc91c6e3b0871a8e5b1d8439c47138ec21c4a35bc7610d6d1c9e3b0872c8d2b1d9c34a40098ebe002235fc75f0d7d199e3af86668c8b1d8c32246eb8ec61d22369c7630dd51b3e36986ce8d631b4c358469b8da61a6a339c6d30ce51c8639387208e2b1c9c38a470d8e4e1c3237bc7270ded19c639386708e7b1d443a1473b8ea21cea37ac7510de91ba63a886e88e5f1d44397464b8ed6192a39ac76b0e791c0e3b587348da31b4438146db8da21b6a392c7250e9d1b0e39286c28cfb1c9433e47198e9a1c62360c74d0d8119de3a686768c931d9432446d78eca1b5a33cc7650cf1176e3ae85da8eb31d6c2ed47538eb2176a325c7530bb5002632580088c93192400446458c8a00224d9c05513652d96037902a96c301bc81643bf80e20efa04bc06b012d024e03580928537180c14d41c780aa071a1e0c07107810f1603883c48b1f189c2c741cf80aa073a0e5c0550395072602a81c8839b01540e6420b80de082a101c06f040508160378204840f01bc1034b5f80de3f5a104c06f04110c163158304888b180422244c38c52130a2c9c6270b25131631484c4898f18a426344c18c5213021c2c057070904060298100812301ac048408f80d6023a04ac06b012914ee2ff853a8897180422544478c02111a221c6010885112630084488b23189c2c845958c4e16522c6c6270b190a663018298853b180c14e42978c060a5a312c5fd0c490c1e3158306860718ac1814b5b80da3ec2099c06d026504c60368130826f01b409b44c98c5213221c3c057070d0e2602b83888707015c1c14135874604d25abc60320192d5619b900696a301547e64b4d81f22dba5a4c0f916d92d1607c8b68968303e45b24b3d81f22d8259dc0f916bd2cde07c8b5a966703e45aa4b2181f22d42580c0f9169928de07c8b48946303e45a24a0581f22d02501c0f91675240607c8b36918703e4599488581f22cf2421c51d004d1b762cd86368d3b1ab434cc7510d311a1e2d286368cd716a411945df807602b47f8438b8b520f920e1c057071504d609c85f30bce04d485f81c2826b04e488c862f0bbe17cc2f386270d0e0b2c34e8135221e055c081866b1712042c312885b0dba20be1d288328dbb18a442241358d3a179c2f9868705961b7409a862f02ae189c0818b8910b6042c83146dd8272421c05890b0826b179c2f98687059618bc31485ef0c5a055c36e90c5229a15845fc81350af230445f08b7b186204fc2a18843074a0fac41746dd8c5e055c34e85e70be61a1c165862d22722dd41f58bd70a020f34415810317111a7607c8b3d02ba2d02343c31b027119ae317862d07d504e609c8320854b008c1b4413982720a945f3812302be4412326c03f1fe90a9609c831f054a19ac326467f8b9e099a335c0b12165193631782a5021e02c4028806d0c5218ac0ad8137001e01a2152c0f902c22d0209cc321054a04e486e8135047a189c2ab9114854b0a94190464782f606ba152c16718c204e486e8c2b0c8e2fe42bc80f916ae02c45f380550549191e8ad8139047a189c1fd910c881b01bc7ec43c7848e17221e1c051007e01a2154c3f70ac104e609c8320854b42c46328c610c5e18b43138b7d07d6055c1e6813f106104e607c86270c5604e4037823b04160aa41528b3c855318ac09c862700de08ec10580f902ce2d5c152c0b10383005c0088068827317bc2f386270c5604e409a816702ca456c6308c1918562fe45d790c50af2158462f864d0a86049c518413982722f348a68884827345348ad4135a25e263a07cc62b01f2) (ReplayFast.packedGroup 6 0xe5462252658c3a0cea931d0b703794986105925f84f20c1292ec4d102b5496e194838f06e549660ba81bc970f2e1c37f5257a0160e1292ac3f90709494e2ae916498af092462b5251813e02742e4524f87b6493619883be801300d40bb821300121a440f7524b897641b2924d06b038d491e20e9245867e17ea921c09b01320cc40258026a48312f47f44fd7899e0ebc7eb523f86be012429d523d82ae3fb4061906ca4771cf438f52398e6a1a9a91bc05300a2046291ac0550392007405552338a16143455052318c5618da917c413245b18742fd522b869248a62858524a44f135c280522585be4192911c41b098245a42425221868e149290fc635243b055c0aa80430125486e1db83eca4331bdc39852178c3a11ea8b3d1670af54856285872924271cd42bd52118b52023411a42a5801e0a92907c047012d3066038806f1831483679e8f490af23d42905c50b0a4e45468a88732a41301ac03785a7034a08da903c49f0c4947de26a91f6a40b1e6406c8778a407064c296520183721d528ffd1ff1b0a0f2c6bf51ff879a0f3c74042a7854e028418c831ea3fb00740e351fb892a473a8fcc4a10c49436626a90d8a3ef01c4035859b07d547d63ac91f38e1a10aa8f8c42d23df1c343ac51ed8b3e18da706c5930b2a165c2e34df99c1a37e409f8d66854f0bbc15351d3a3a61aba86cc5a121b147ae29391e98e5e1ab28f0c06b00de09848f051e784d60a2a6dbc075074a36da8efc4d3091e44b28eece09027e357a890c24f22414366038806b07d53ad60c98dfb8a16149a6e6c50b1b4707ac2be4d91874a12a21a6c07100da133435b42a785621ea4153834d0ef204943ea8d9109961f826c8c7a905620a9c1a68779024a1f543d080a100e201ac03684c7082a364418c830d1b45364600d800d05d203d21a6c34d09ae1f822c0c3a50b01338e216828b187b1ac438746b7882a131a1a6c06b00da055a153c2a7069a0b443c682e9187a1e62153c34d0f42028400e806d0d6e071c3c682a703220ba43cc46b7841a003400e90d8869b1e843c9830d06990a9e74f82a71ca10d36168806b00de0ba43c6879921c2063c0ca82370b4e1f9a158c0a11bf60d348ee83190036040407b806d23be3b8c3bc87a104de373475a82f70d921adc6c8810319c6182c15881db0f19479627084aa9d6b006c0808071024a1f5464287e09b9b01ac0368dcd1d69477e17791df0ef1478e2a685faa3bf04146c851dd9bf6006c08091df093247728efcdfb0036477c08051e18b4608d28efd1db23bb0c343d051db85de473a8ecc72f0a49472e0c9917e9d27028404c82669c1f0ba418f4d9180d636446d1d1cb1c1e05046d14d9180d601b46c88e928d871b0c32c4cd9865a33628ebc64d064947563018636a3a71c3421651cd8836131a7f9c75b05593dc6035806d09ae055a1a6cdfb003647340809059027601ac036815302ae035407381050206137426891cf0f7a1f543d087c70f320d34169878c869b102c038806b00de4404357870d08620d141a5834d0fce2f843f583a51ba234bc7b881eb1fe54746035806d02a5473e30a8624a39b01ac036810702a5365e0a1813d1b2d37ee6fd801b02023b8c3d44dfb85de1ea26c8cdfb028636428e5c13d027e35a26d5c1411b553b8e30a84990c4937366e6813f1dc5472612181830391471e11e9164915b011c049489f915a227c1a3888ea38b06240c585faa2cb05ec0e44379865a0de48b283aaa38705d432251c1815e088c04951bf85fe04c28decf8b07363e8a8ddc3f9071146e611d820504ce46de2cb858ca36b08ec11091b382fa080a8d5c0532355435e20d90d6a363142c29551af879a0f2c6b551ad8e121d028d5c057090546a601583cd00f1469e0378245015546962cd858e99b319243294cd199b215e466841ed842205e40f651a3809a009a8d0c519233f186c2fd519d813e02742e2519b84be16a40428234a33314ec2d285a7012d0706054809f038207228cbc46d232b0324080519388ca46461fb8388a2d30fc48b4518f85fe2d828c6c23d04cd462e30b82e10c4946260578092a30f0c4413c8302a30b1374046815aa3070fec7f5518189a614128bfc5090a4d45f63818728a1a71424869517b81ce0a628bcc0ef05d20a628bbc4d30c6d45d62698442a2e7106c2615171818604c28b7c415088545b62cb8636a2d70bbc3125169866e0e128b3c52522bb1c9c3a050e38c5218da1b5d0e307a50d861b0801306d5456e02383db22b30cc41b151518d620a228a6c5f70a75452626684150889451e1398308a28b1054224514385d20a7289fc359089144e607e91378c3a1212898c61d059144be2098446a25b104c222512586b214ea88cd0572201445630e80fd059144360fd8308a20b121c27e50f58a221632874c4cf076e1302872c4d121ad438e39a86f0a1bb187407e849308fd435e09684c2a1ab14542898026a1a3105426050cf84b64572865c49d09f943160748444a187086c860c6990d9542f606c8146a177098419050b983f6163a85ac11302a942ce0fd8302a16309842e950ab84da0be2854c17d040942262858580a10f189c31b502d881612ba815c24505fe0c6280fc00f0355406626e9031015601ac0ab5017899e131a808c32f07051d563aa8546a01b011c0485007a2c22ddc1988ff8a00b)))) (q (q (ReplayFast.packedGroup 6 0x1402654ccbd073632a46568cb9251532b665e839b195932f665487bf0efe015c7c281131c8532b63df8057250932a61ca83910f7e1dfc02b929b1c891efe3df877f022632a4656805302da37ca654ccbd072a32b4028805302da32a265eccad197a015c029816d1be132f63df8cb982261dfa3e4c70f0d620a423dfccad00a61efc0b68e788f7f32b43e487bf0efe13841ca850100a2014c66584590f961f4624c87de8f93015c7c9805100ae34b49518ee68f7f014459992990efe32b402b8019001618d421d836309aa133c1eb8fcb0fa21efc7c887c91d711f460288b330c6a0064005843b06c64a642678fcb07ae13546978ce10f93129c3e847bf80a22ccc31a801900161dfc21d83632532133c7e583d709ba32b4270805700a600541ca8e3d1cf23e6c75d80f508b2129c3b582970f9217e42f684848eff32f465684e12356015c00b92a91972140c3bf929122a21efc7e1839b1e623ed23dfc05700a61f341ce839f1f663a0c22084510f7d1dfe2708503235601443bf87cd072e0e4c227838f0f7e110469e477f89c246ac02a8053002e4abc1c883951f7a3dac744900508b23ce40ea877e997b32b4270929d197a393472584fd255d392e72684e12356113c7254e4d80ae014427091ab00a6352466784511c9713f43e54cbd89c246ac02b80531c964544726839f1d063dfc2288cbc9c9b015c0298e8502be3bca725c4e1235601540298397072a3dac7448f8308b232f60ec877e9973015c65c8cbd1c9a0e7c7254cbd872e0e547274cb980ae014465e8cb8a53b4a74954c05725524ac41cb8fa3872a3e8a958cf9525430e7c7c9529d80ae4a8494c929d255a0e541c883971f794ab663b839b18d14a8695092ad0c6d4abe27091ab00a6014466a84590f954ab6177928ca52313848d5805700a601446a48ccf08a21f2a656ccad252e4a4495892af072a0e441cb92b5255a3ef295ad29725221412959d1e90a594abe656929725224ac402b92b3073a0e7c9578fb2a567015c7e1839b255e3ed2958d291252e32b402b8051256235246a38399255e34e2958c051256235441c692af1a7d4ac60288393071e34f4957c505255b00640058441255713541b152a980ae01446968d33072634c2953c5a30c6d4a7602b805116ce2d741c78b58a533006400586010bfe0d9a948d29d195a014494881131a694a466569297253a4a6402884fb25220e34089849d16662d4c94a8d2aa26b44d458052a1814e0154028801917d604d609a8b3ca52332b494e8051252135366a683cf194d4a6694e929919594a76656929d07360d0c02b929aa53b03e494b8cad00ae0064005929d09f6044c24e92a106ce1b0c952c5ff0c6d4a8e02b8053072a057c73b52a19e763e2294fcee9072a3b9a776ceed072a3bba94ec057253a044c7cb529d872a044c7d2529b82264a1294cc05700a2044c696529780c61f7a798d005252e3cc28a8c05700aa3d8c8a88f609e633cc41cf8f2e995b32b402b80531be2057c709529783aa1e02656ccad072a014c6f9815f1c2932b602880531952057c6564cbd997a0e4c65d52958d8618da949c5f50bd21202948c1131a614a3e2ba85730a1e14ea946c0a5013617442ba85a704cd401629c9004a517015c725528989b244b2943c15f1d1d4a167c9928387223e223b5c01900161daa939c05300a2035408b51db887618da5efc14317bd36566ca8e970282369a6cac143027a365289fc4d9227d419e1db858ca08316a404683ee9aab029c00c8d54a0030cb41d34fcb802a3f6c0994cab81ea045a64ccc99195a324c09f8caa99333f2c64c814119b53f2e0a1813d192d3f260cb852c97bf01e45ef80da9aab16842cb83c0885f3cec6964001800e0004800406385de018c24f842f0ad21f72217cd5501aa10ba7d4c5090a493dbe1308324885f018c24387b10f821f5c3ee84990692159c3e587db0812419c820842e9e770e541cd8f849aab014c0288116996f133c8ea477b80ae1dec1ca839b1c851dee02b805119720e3465b46c38032002c29a836685b3169c31b40638d860b64031805700aa014400580171aaa3dbc7e483950ef6076c0ea8fa91e760bb41738fcb036139ee30b82e124e50b6616c82d10f07014c028811e85b3015c02a805320c6476c17782d91e9e18947cb8e7b0c26114c3c14fcb8aca3f2a6f4c3291bd13d0678081df1e81454602b805500a20e4c1cf8d108f9b1ec424487ca80c71f3403186c29d1745448bf46c39d16029c02b805309ee1b0c27a527184d60654284917f0c1e424a7e5c79d03721f6a745c0a70c2a13da3e6c0631f96014c3e68e8aa4d71b5c1a74f6d8f3a1f6c0dc87808f9b015c3e684531f891f36029806300ae120c3e5479b8c2e18923c1c7cd0f3606e43bf46c38836120216cc0a7239e13da031c499014e015427b8f6d00c6029c27b862300ae01447d28d531f8a076c93840638c46029c02b805500a20064005849f093213dc9358fa51aa63db47e281db0f060d9c7df803107220b643618062a4d70154029926aa5030dc4667527f89b613741b1527d89a218da93dcc3d220149e613081aaa4ef07640ea8f10a4eb169c0d2914da29a0a5a939c05500a609c416552718efe0dc43bd526f86e20d247aa526d8c1a1c5483347838aca1e0a935cf6d1f4a0a8c745526989720efa933c6570dc6) (ReplayFast.packedGroup 6 0x2aa8c6c4d72479334e0358cd287b316741ec515183b649da87ac4cf2435435e300922e9fcb135c7f24eeb89a23baa736c4cd1cd932ee0268cba99e300cc678504189ba4102856c2ef240d4016058918c8e87134486b4069816201a207cc0f90e853f6600a907100a601447e5ca0302ca22127d6c27306053e7e2cc90f4845f15441174f8381ce48927bfc2ef1dc52d7e1218b5e9eeb168c2cb85a11e823dd404f809501263b8400983c49eeb168c2cb85a11e8245841e08ee10026025a7a0cecd1e62024a79cd1610782105419884489e6300440098f13840a02a41e04ef58a8638f2775c12d09893b8631a8edf825a3b5e26185f906113b3604e809f040a00941e04e9b87f63a2612380aa97870fdc5e14e73843a39cc1e94e8585fe0c82739c69b0df139c60cb821c9cdb04b45d64e6b82f6071a732c7270a4d1a5613c82c684371a5410d4e5d847a073272ac021001e06c2727c17b039506fe00081be9c9b17e41654e4597ea048271ec00124c537ce0ba81d3037537c602480f49b570d2c8d84d999b3236ac74d4d8589a611126c0c30904421d22679c34b0692223266ccad106962a9a66ac0d12495334e02880ad17c533260568fd89977088429c8c7582fa06ba5d6c41509852d9628d80268ffb0cac1e583a68fef0c2418c47f38aaa49523f8c18316c91dee7a081d919e51dce1f984bd09e91dae2cd851d076a16323afc75f0ed61ff40ca88008ed706440c9880c8ebf1fc43fb81970fe5170e26b92a68b83170405485c287b307ec119422f8bd217842f785f520d608f40e441ed808e023a06ec543037902e604d800b18ea023a03bc05303da037403b80b9072e0e5474440b980a6014466a839319a501de029805101ba07b403b8cc1072a014c72e407780a6014406e8a031be607b43bd8055045e00b41c8839519b201dc1e4875f017239b46c286231c9e33c46f88e72817333640298051140618d42678fcb09b20f2402a8053197639b46c28e5507ae1dac67880b91d0e0f64732475f80ee1d7c6c08cba8ebf0e4466c805300a2280c3af8cba80ef0e4466c8395005a014c0288a030136015400c800b197639b41b183650c4610ec29185391c9e399473981d502ea4474329865f0cf201dc0cc8bad1b0908be11780dd03da1dec06a805300a200640058cc9192a050c71e8cbb06c61dcc21d815a9c7b1dec06e805300a2332464a8143045e03543b98cef89ba056a664c05101ba014c59c822f140637cc0f68cbb1b02188c7278cc90ebe01440298055198a006400583650a72330c0e8878080ef050c03b4cd980a64a645d8422f81ba07b465d8cef2532014c0288a03045d32ee0298cbb07220e54740492d89b211223e8c5e30bba1212361c38d1aa5029e05380a50b961712334c40b08550f6632e832d238508be24e929481bb037433487d1093a37cc1ec86c319de08bc72247d18cd21f440f687cb08b24a5a3dfc4a509e10f6606e86690032002c1ec836306ca127424981ed0f961f741b885630fb50f6606e8019014e2fac94c83d707b218da332c4bd02650dbe0d5853a845f0294496813881bb03740af87be81bb07b43bd8cd902be0e441ca8e3d005a02dc02b80551dda3b6c1178da901ba0dbc76640dd805a006400580170a7203741b281af0cce0f241068661228108be07c809b0cca08bc766466580aa3b6c01680f903aa05d43af866486df05d40ea911d0ca2429c8e1836f037933663bd81ed0cd20e541c8802d016e015c02a80190016057c7768edb08761dac1b18ecd07ae44740ba8cd91de938f694c8c6a9b4f10942fd4d99828604f46cc46698ef6035491b466581360064005836501261994291820d0cd219f40cc4d818032002c1f08e4c997b3eb47cf85791ee91d76029811c8ccb026c00c800b01220d8c09d8e8481bb002c00b876b0a7206c4213828501b901de10a807683db015c6c08ee703da1994770468d8c6e1744133466580ae014c72d831b02d63baa0f6c77b00ae014c6c08e5b00aa3b5c65e8015215a1944346816b1dd6199409d875d1b4e36548df81311dbe0bc40f6475d8ef632f46c080570cca04ec02a8ed7215a196435181d90136002c3ae466580ae014c72d80b701aa015476b90ad02d63bac32986790cca197c01680db084e3bc402a80571dae076404d80190016005c1cd8eed0ed60d8c1b38ecb0792148c0ba80790332369c106820f07c2023c76f918f02a936063bd8cbd00ae01540298d811c7a057c7358e71215a195c33b81709d0b109c06d4e3d9be638f465e8f1307360e7c0af805700a22cec029801900162ecc73e8e850c4649fc7274f1380ae014c7894e3d9b021dec06a805300a2046471e87729b03015c0298d811e27057c7414d818ef6050c09d8cbd00ae014459d809b00aa014c005839b073e057c5d98e771cd6360473e8e850122023c1f08623041a393c73890ad03b20942727d28d0c6d393621d83629c97133c1f54e45a53218da71ec4a10eed37ce939877a9be331448564cf383aa3c4a678c14300f119260bc864899df006400584d3255532f6028805719e2014402b805302be333a5efc03317bd32a62fa84488f7f015c028877f99de33cc1c68cf08ef732a43df805700a21dec6968d2b071a34c23bdc77f0f7e32a4089877a9977014c0288ccd19730e34669477b80a21dec65d4cad8c6a)) (q (ReplayFast.packedGroup 6 0x4b8448a51ab832e0d2c8d552f3a5e617fc9188569099626721b7c02500260dba97ec50d0b5e15ea979c76107464bcc265899512d2142c1a588ed1e2701d478952f38ec218ac1d18bb9134625c447a834b00ea0f4c37987271b564bae0c988789e8301d41e94f1387a61bcc39385248e8f3d04096815686d70dac3a3862b1fbe39ce41c8bb9099620d23a3c36b0ec23c4c9758e730e8e3b3656985fd2462132c560474783d218ac1d18ecd21121d1c34d92f31772132c48e8197043a01d454052f392462a1c8aec19700ea0872766cacd0bfa48c42658abc9ce70dac5c9c97d0bfa48c4265897486d71d8478992eb03d218ac1d1836b1fbe2e4c42d8bb90996212a5c9cfdf0c56202c5c98bb90996211c84487410e4e20ac5cfc75f1b552e4e419885522ba201a405c62b10262ee4265880a86d71d8478992eb1e623d0476681e90c560e8c09d80f506d603645c992f309962e7c54d834b126a065c03a8e72a5e718ac5dc9231128a4bcc55552fb8d620a3a5c9c0d903d20e8c5c984cb09724bc45cf90890e821aac39392f71b564be60ca819710c54bde4e28915032e4bd6135828e973f01c454b87d7126201d46ba863f0c7635a46bb831307ea02aa5c9d2310bc62e7c26182ff0c7e2e4a979c07516e10dae1b589ab1772132c4cc436b87460dac5dc84cb132a42243a286f712d20d2c1e9807511d90dae47a89a306d625c2978c27906220c12977c1971b550dae03a834b06d642228aec50b069642240cb915d0a553c4e01080231e254bb637b83d2a5d73cc4975802506df0cfc198836ea5d70f04805818b02fa4b961b1853a9c37011404847618ec23f7c70d92e48eb70aac3ad91e6a5d347a414752e78e621ccc358870d25c60a3a972c26103ea08cc11a83c1008a0094048809d216217242b181b0a5c7176421852478e1a10ca8d5cdab24320f4a70dc7611c3646ac13081f507820cf456284cb248d386e70d91ab84c207d42b383c72161386e70d826103ea46aa70dc7611fbe386c13081f50782008c009833101ea2c9c4d58aab10b60d2c06c8b9724c34b8458e4e1b9c36132c97085e3248f130c17f90ba9c9344142194e1b83f207dc3b08fdf04c207d41e08023002603d44ce8e1b1c8303644274e1b87820cc40f483a316262a7c285908906961d04723863f0c76390472482fb078e0bfc19e862b0986498431989e504d6182c38d840915ca18649234e079c0e386c09f8d76a5c3132c91852db884604bc26152c5832a45fa95ec34b204549fe31582792341410619b83f107813f7e2688bd9825a49fa1eec01507ba1d8600a84cf246217fc5ec43dd8c560984119823503ea0f743b08b770bca008c5edc13306112f6626783af0c5601c431b82612336179411982350606022c18980ab002e06c255cc30b217528363098560906f18642b0457f866215fa2c1c7410e4e48a22bfc49f0885005600a857f09ba02342c192db20da055a2c1c4dd0c5618dc2fe9041244e2c7a2bfc57f257a426c7ef85831586135456a8837141a2ae40928bb917b218ec5ed45839fbe15fc0f483a30b0626b442e8a3b258a2c2a2c1c57f1fbe4b1c0f483a313362c6c97085650b054b8658890890e8e1b3c514884d15ea04948554fdf8afe4af4858457f8c5615fc7ef8ac309aa2ee456a457f8c5607a47ef83a325c213545dc89ad1662217458580d9081615fc882842ca5c3266c58f8b1b07462bd4426840b01b215fc2168f7f25bf2b8c2448a6a8aff1c2c382873d208a15fc96ec63b09514b6e0108023041602a45bb52d98b5e2be296bc73d21114b5600981b0a5a7008483652d1883a009a820d0b107ea2ddc1989040a59f13545dc52cd8c3211ea965c4952593185423d52c789aa140282bd057179d4a5e2868607252d4b16092902d209242aa961c70d0e614af61fa824725794b0691d84aea57f0fd485852bd841600945bb52bb892e11ea95cc2c9256f032409952b58bb210b2930c31124c1160e9548af5162e2134535840b0a1a181c2c180d925631d04384872d086210b41c78544a55f1aac14852ab8b5e29da954c5af162d4a962448980a547009c1409047883e17ea4a5c40b205a411c215487390e6262c4cf894b08161434900c6070b5e48028ded1bd1a654a6e355871ca50b177431b4fdf83ee09840fa8b770032004c7ef823904c207e48d581b09fbf09840fa8071010a02aa0fac3f50ba500560fa80149c8b391408f41f59fbe0ebc1d98071250a0234267918503ea055a942c017014a082a0fac12b254607d411d929b25094a8e10580ab02fa4a7612f8238a537012411c5299a156415c87e4fdf899e04b47ef84c2a52f492c2c1529586e215122c1c50d0b5e160a948c17d0a75438e1a49024802b005426790e309854a361c18560a1c7133c871528b8bc618da942c20b014a009a93fc4c321c7178c871527786ba49ce0d3853aa4c7217406c8ad4a4971c6c3a0523d894213f291bc2470ba548be1ae83eea3870b8c162518f869246c23e4c7c9086500568c791c30029486e0c182430415470e0078130802b133c31492a5002946ae2e982470ac6172200ac015099e0fbc1d98366a31f005426783af076618a4038812f03f218dc8d5918f004e17fc2fe83ef009a08e41318574a3574a641f74015875e088c0428014a31f07dc055401580e20c8412291bf002a) (q (ReplayFast.packedGroup 6 0x71c13485e50bda1584439923109be140c250897111ea21e46e18075032636ea25fd2fd132d0dae25f836b0de22b4c40a8ac08de30dac2d185a11dc212fc3788839102a20d2378c6f106d612fc1d187ff0a1620240cb880b00ea218c1a38a51102a2922405c5a1150e205454048098b46247440a89228fff167c566881515791bc61b585a30b423b8425f859f1eea0e8c473896512f620244bb80750a160d844ab834707a6377c378863b242519ce0f49088897f0dac2d085a307463b8425f867310b6205442546738b4218d43ff880d0ce6202c54d8815155519ce2d0859f0c6a2a8c03a8673068a29c2406c5a3128a205449a47ff935620544cc44bf86d6168c2d08ee10746203425f880f0ffe065c1a58801105a2054424482d8c6a140442747ff86d6168c2d08ee10b3e1ffc4238855102b18d491e47ff901e203425f836b0b4618d41d180d900ea19cc1a2881510ea159c2cf87ff032222523ffc59f14de1ffc4df482993ba1ffc58648158b3e18d4980480f897e20341b585a30b423b84820859f101e20b42858197105620cc43a881f102a0d24135860b23621ca4325840708124b2c414480f901a12fc1b585a30b42167c1d180d9101e065c400834911e2159c52349198812192a478c5a10b4623c443a89b914861ffe13587ff25f923c62d08635154e2a7c97e874109fa1aac38484871ce5203e82083a3152e2a9443a89c704d6182c407856724664b84550480f880e10249658a889003036497391b0897f20341b585a30b423b8440084bf0ace201a401d2470e6112fe401880f06960dac2d185a11dc22034400863525b6355431884bf0ace03642d18635127223f497f91e70d5e1c34724480f86d6168c2d08ee1101a20042b3891a90070dac2d185a11dc22034400859f0ace24fa400c5a12082167c2d183a31002203c48c88f1100524661a585a30c6a0e8c06c88e50e521cc439a870d25fa10cc882893291cb0d2c914487584f2461c188861705ca1fc4163480f8b42168c48c92fd0e821c9c9158904900316842cf85a3122e200449d80d925fa1d04384893f121a0d148128433086224942438407259120361b585a30b423b841d188e5101a203c2b38812901f0e8c1b585a30b3e168477088e5101a203c43a834b0a163c4a477c011136521d61d1880d0b42159c4b8480f8ace268a406c59f0b4620344778875101e23c697e87410e4e2e7a43ac34b00ea0f4c37986f10e4e1cd46d5819325fa21d2477c80d0b4225b497e87410e4e48ac4aa480d8b42167c4b5899f101a4bf403a87450dee4c2a25fc61b0c5601c49789187097e3cc48e2927f004d23961b585a30b42167c1d188ef11ca0d2c98485a30b3e23bc28588f122cd3b8631a87471dc114961a58524a6170f4c1a2895ca613159c47a4e658a16065c73251d38812474a982c26b0c1e192a3b0c50d0b5e4a521b5c76106d6133c280862b17722b1276bc50b0ace149c76b8abea5ef09ac144476186d6133c3b092f58bfe48c2970d24b25f94ad6267812d098617d42fc87490a760f6c0ab52af8836485a5ecc4bf0bf51d861b584cf0ec22f6428086f9109d212628585670a4e212476bc7290e6a4bf23b0c36b099e1d8437c84cf0a022c72739d2b5051d1d863b0836b1ce6133c97092af25ea065c28084cf0df2142c06c8ed713c94abe06c83a325ea065c9189187062217740f487f121121a543a082d1255d4bd637c850112714b8626786f9260139962bd8e650e813b360f491869ce7133c3158bb90a0226726e1c5af134d2e4e2d7899690c70f4c90c852a90170d2c03a86728fff1d04355828e86d70dac48a862b0ffe39cc3ff8ecd0ffe202c2ff856925c22b12405c7ff0ec218ac1d18b931016142c43181971b8601d473286970e82087c2bd824f25e716b42e94edf808a025a6e1ca8725e62a02431c92325e62472405cacd25e62af23ffc36b122a218c3ff885b0bfa4b8442547ff86d6245443187ff0bfe15a4970884e8fff1d841b5891510c6202c31583a30ffe370c76f850b032e0d2c6d587290e6a15ec31d9261835a0d847954edf908e4bcc42a4dc390564bcc41947ff8c56201c97987fe922b134476f486390c624542ff856924c124563b0836b10c6370c06c862b0746245497b8075230e4c140cb834b0ce60f4c26586f313c21aac97a5305964e4bcc58752f78c56251449a92f389962ee248aca9b122a2aaa922c409085946ae19e92449b8726ac4cc89158bfa4b82431c13b06d61d8443185ff06de0f0404f83f5012a158c2b481f5230e48c472e84cb153e24e403a89e5163223442d781b91b85218e97980d906d61d841d18863122a132c25c830904d209e497b807523562c4c4ee930505161ab439e92fd260f159c586530585a6232297bca9725ee065c356872f23624c0e1a48a3e922b4bcc43183a301b218ac48a807523562ee4980c501162524561b5862b122a142c0cb91871772272476bc26b23d60a3a48ac62b17722a92431c76106d64bcc06c89151dae132c25c830904d209e449888f926020a2c356872f1b560654431530185a6218a76bc76106d64bcc06c862b230e48c45dc88fd1dae1794135860b02460c0c18592ff05161a9c35786b30ce20ab40af8144a5ff0b4c43446f98bfa48c2339c0d907a61bcc37c87090ce610c485e84070246130a48ac91b0bfa) (ReplayFast.packedGroup 6 0x133430092310b42167c3b7849d1625202e24e876f899a1054221914906621cb602583648a8b03548f344558c3217ea1b7c34301aa11221b5d2fd1631073e3a0872d0a8d00560e7801508aa4b1c56041cf86d60f142a281cf067f167c1b741cf802a11545428545124225ec1b583c506620cfc19e8013004a45840548ac90366065c56988e70ace273c56781cf149e22c41a388f28a8b0dac8b083f51091115642985690ede115442980150a8a4b1c1d1891d157a065c76b476f88aa168442985fd102a48c22a2c455002a4b1c4ba445590a600541b5901b074645841e280a907ea00940118013067a0cfc198856711ce15a442482050366226440586350a022afc28685af0c0e4bf43a0873d0e4e1cb43b788f10a8e151491392cb02660c1c184830b04d2190c22a871a90170fd442485690c560e8c5dc893b158e247c5268a83032e0d1c405493b8a1a16bc30392fd0e821cf4393872d0ede23c42a38545244e4b2c3a9813304d20c1c38d830b0c86115622a89cb037222a2479c1b91dfd23c655e891d239622aa473c5fd0c5609e430b85fa913325dc4b2897912ae4bf41a3858290a700541b588530bfe167c918885709aa2b12407c80f0409215e2cf9161078a0fd4858836e90a7005442992c71589214e00a836b22c20f1404f83f5004a004c42481b3012625f45668a871246065c5629227107201d4425cdb90c7636ea424c5a3216120462048805869248ac3ffd1f30e611d4e26b8bda897f053c11b4015802a18d428080150b460dac2d0916101520f1401280130b3e06cc19883f520361ffc2b384bf13322c3c54d8875069624d458a81cf032e3bfc79685431e4512fe1b580150b420f148b083f50ffe159c2d180a9004a0814009859f03660cc47ba83a30ea612fc394899511da25a45c9834b1b563ddc1098de08fff2c7400a85a306d616848b080a9078a0094102859f133a461c5898a9f12722bdc4f2850b0696065c205826b0c160f72378c1c70ac10f7684991b0802b0f742b4836b10920f7400a86f120361ffc9638875244e45841e28811100a214c41883f503ea00940098331032e0d2c4d981b30ace3c8c7968eff0a86215a3ffc36b07ba17f491888150ffd21261ee856906d600541ee85fd0de2239c425882d203645841e2809f004a004c19881b31fe22bcc4cc8b0f109222642718f7f15c1239e1b5801507ba17f480d9231102a45841e2809f004a004c19e833103623fc45798999161e212444c84e315c2185424c847a91333cac7df8fb71a8206541ca889890930d2c1a48a4487bb1bc400a83dd244e216a407c51525210f7658e8015802a17f41ee880f09aa48c2407c36b07ba005480d807122c20f14054809f07ea008c009833d25963fc48588875244e040409980f5207e414c08b43dd802a17f437883a3101e20b41ee8569109121ce16982889093211c3af8848901f00541b583a322c20f141fa802500260cc42b48567101e06c4858875390ea21cc2858753032e149c39487350af64bf431d8a9906963caa439ca970ea623245868a65032216bc1a28f2c905b18ac7ed481589ba0f72407c995097e1ca4914922b0696255225fc735097d0056378836b101e17fc00a836f078a48c496384dd109d203e378836b002a203c963880f22c20f140548025040a20548c392270ebe2064419884510aa36ac135860b0816142c8494829980a18da40ad2271025203e427880f09ba18ac31b899d074620540d689391626065c31d8c0c902b24e47328b12901f26748b083c507ea00940098331036624e454f8b130696065c405cf2d0c763caa00ac26106d607d400a9160901301341b3401587ba005490846f186d61bc4404880b06de0f142b492c71639202e40486f102760dac4058875101e205406c8829258e45841e2809f07ea009401180130662025409981b301ea381c31d8e291c8e06546794829926a27840cb826b119a0a3c356872f2396159c58a4815827623cc4cc92c722c20f144b7809f004a004c198834b00ea02540d98db3032621da407c13b06d6268449e8b0f01b24b1c8b083c51546027c1fa8023002601d404a80f51aee18ec6ba480b86d61bc4404813b135603644a28b27163a4b1c8b083c51556027c011801306620d2c03a809501ea35aa378c36b07461bc406c880b258e203c2b1856916322bdc536850d0b5e181c97e840b2561203e1b5880b10124b1c37880d90746203c43a8753102a142c0cb88010692297c2058567137a224c533826b2401205646481910ace20a23a9c92911f224c4205826b0c16142c3a9871b0e7a1c7496e857a901f24e45898197100220361a48a6c9017202437880d902760dac8b083c5013e0fd40118013012a04cc07a8e070c7638646ba813f1c09202609d836b07ba1ffe95f91608de304ec1b586f107ba202431583a30b5a0fd45bb833d067e0dbc3ff850b0af61d043a28721258e26742fe887512922624305840b09521c6c2718269130218542fd47ff8c561ffc9678994901318ac2e988090a4606b44058bb910ea159c26a8e5d11da21c44cb8b931292064c0dc8f0a9017148c0d6899d11ea21e426a81932462303431d8c0e901318ac3ff8bb90ad213544ca47ff933a268c26a92f48de304ec1b5901b22c20f14054809f07ea00940118013067e04cc04890b106de08140d992f10612))))) (q (q (q (ReplayFast.packedGroup 6 0xfba540c41d0a3211524bdc3dd158924f659283fe8b07160c975469585c61a5249ac5a110590f767bf930107ba21d43a3862b161e277456e8b11157a10249858a9720be26544bd8aef074a138c254871d261a143498343dda6023dfc1ee4929987a10c23b6d1ed0d4d193e5ba828e87bb1d1c3b6905f25de13cc1ee8a9b126a2b04570899915e60d2c0cb84e324c10f7643a876d20be4bbc49483dd138a23e44a489d3139a0e941a5819709c6103c32791b087bb21d43b6905f25de24a428584f318be00543a3860b035a24f413592f91502102c98183dc95032a0455783a51e6d24f61b088ed12d225d498a8f249253142c4948ad7156a275c4c4893d0c2210249844c5f93362c6c5618af50a16102c54e8ae313c60e9462f4fbba12636aa3b6c8750c56137497f8b1b1586142c7dd8af50816417c4cd82ef063e0c94185824f126e2b8c4f181970c22138c98686970e3a1db410c84a90af2190a7ddc62b09ba4bfc5618b1b025a4b3c81884070bd617d42fc8dbb0e920c2449081e90fe2370c1d78eeb07ee0fec2b092a925d61d0438482ef0c4a3eec0aa5319a58636aa792c40b06960e948d88729208a12a4270801506960e940d68f249e6f138c79b5317a3d246c298ac197032621c262fc4e318bd4c0e1a59302a6274b0c8d84ff39fe60a22327c64f0e511ffe3ff8daaa5df17f43a384d1246216ac7bf897aa3df47bc218493d93124bbc546469584f224f434a4c5fa61a317a988c64b0e5237ea987c08919dd487e1a491f490c30654430497b825a17f426892310c5625ec985921f1dd54c0626d9300a61b09ac308871aa60342b42f59300a617137497f530984d6424a980c0e9093e111297fc5a117714bae285857ca5c3134409690e525bb381426352db832e3f2410e869b0e654b3e096901721ca0ebc27b52cb87be055a964c1b90a8d4afe0828154a56b40b4958d23b0af54a460128424a45310c496192288d6f136c09686b6a4ff065c97b4673874a0d2c334894b0e16048c39e86730611492e8228728a20b0cec0e14ed7869619a4541d2c30a591d1e3a38a83122b09cc8bd4747922a48f43a3812d024621d44cf82ef1efe0c9418f9195047e15a41778b1b15ea3b5c205871d0e12099c0588117023e3eee06a848708591d1e43a899f122a3eec3a3856916362b0c57a840b0aca0bbc7bf8325063e08fc13380b1015e054c06a8bf5023e121c216870b0e7a44128f9c47f09020fdc27a4ed795ea3b5c54e4fbb84e60bac8f94ddd868a3ef47dd83cd1bb9338e135840b19c5491e5da9257065e14ea527c025149d48f62b48ac2a467183420491f4a45f027c27b47478e8e2a0c7bf84d10c562ee4096921f89ee027c90f517b85d245ea909c3f322c1480620e85faa3e71d2414b51eda08a12aa439c26b032221ca8cfc2b50605459e3038a56a20b2bd454e8b17074a4bf2541ca83163e13445c950cb87e60f02858c0d502a93dde1a290248e8f04b4268874709893dd60be8a889e630b8c88a4a83933a267c796891513ca386457b8b1d04d62a7c1d2860b163e158c58c8a8306d53cb61718ee09e272a7c70c8af71fa22c72770c311063d3b5e2058fd09ce7004401283629cdb17fc287919e9ccb0d5429d4e4989ba1694044922e9c53274416988b49c332bdc2058ac492f725ec702c3f309ed293e0108425149d377e55183029b87005c0c681fd015536e66dc8ac49b7701b400e89209b7329b42448ae4981f08ec5cfc0af04cd2e4e2ff859f24612c56182830700de2a8a586c06d00de0c1a564c0af11592a8e13f8281004d2a86036806b02b12a66054809f04cd2a2611d8204950714349254a718bfe47b2527c5ff0c5609fc28a85fa922b17fc31584db0c6e167c58f853509b62452526c0e902b5290e0c8828893c30b4414449cb87f20e0a4cfc5ff0b4a20b248ac49f133d1d1e26889150e8e169495a49c79e461164731497986620f12425c205230d15fe021808e802b005444c857f133225ec4bc916107ea212442549b99f7e3f141c88d52909725ec4bc83c5067a004c012901b0afe005419f81b315e62c7449a8b0f1096159c0cb8ae1162a29a427183711e65267e074844a92f7005426690cb002a1334315899f12f22ee42cf897a933f15fc58e480b8b4648c22bfc80b002a267c48f9161078a0fd401280230afe136c0998849124217b4856457f933e0054405891f078a0cf42bf499f802a202c4bc856912f7127c3b7484b89224b22405c01511322674405897922c20fd4424880b12f20f14198833d002a23cc4058979078a004c19f80250366458404f809307ea2c4c54f884f127201d40cb884a92f3247c00a49778c36146c2fd496d808625ae057808e92cb138c572493d8fe20c0a473c5f50bd6239a49dc9210bda158437887f104920c1a490c309060a0914102491f8c02168426c923091e7136c074844890c3065c43048e7838a158244cc4d32195214e2718adc902b17dc181480b802a18041d184cd1cda48c42d1859f0b42202c4d1881312e223d42858075102a0d1c4b14815a5d6218a405c0151cda20544278601099a48c42cf85a11015205600a88150c02133491885a30b42167c3b7849d1271205600a8815032e142c30084cd246216842cf83a30ede214c03a8863068e12745364853893a2a7a1b7c6ab0e4e0a3c1b7852a902b) (ReplayFast.packedGroup 6 0x41be010906ea68b2fac09c5343867a0efa999d10b008a06ac0498025015e174c999859324a147d6315859f0bfe470407885110a7601140d591f502fd4d06163810d059d4cfe07e906922624cf612481c8a677052c0905339849a172299bc3f707094cd624384831b714cce049809f077d4cc6288859f1f3e164c0be931aa53f4a7c676532f8a8637a2996c1f522c14c9e140932715454cae0a88120a653186c98985faa64f402c05285c8a2a3167c104931b1f3d349e6938cfb22a23bf2992c19121f94c8e16580cd0bf54c8698f819111be07ac445531f92a607ac4d5531d8c3a411a98dc5930b6e080a98bc49d0a094c5613a8277004d4c4e13d9312a61349442e95237a46e081a693d3091a4d4c4e13e8026a61b092c0e4530983be074468653078c3a107c13e85faa5df04440a950698c3a41a2974c0fd05894b86073829ca5bf17e41635139a272128a96bcaaf09c62ad2967d2df1585349e79f91511a4d4b2e30f85faa4c3135c5dc40c5818a031c2fd50878b3a421a925c26d04d626c291dc8d103722c62872c59d247643940fd859d011a137411b853907dd48ee2ff84d1246143960fd85110b3a164c2c783f500e217fc1df801903f6167487291ed060e02ac3138259046a47d60a78636a3db0c4c05551e58b3a189c8e0c4d70c6d4396040825f046942c67fe9007075a400a849c0f109ae022482fc4870a093f5e9598288999b3a0466683951cf936ee09684c69aab250c0cb89a690c7065c0ca88688eb30cbc1c34743874a2a2a044c08901e2135c282849d01e10dae03b87b6811303c426b862b011217e413485e504e609e46dd8743126a18dc1b5875910c635544a28aab161227ac0cb834b0cd21c3c358828905a6237a6aac50b1aaa102c37986f123ea065c30588fc8de70d2c3794d55925e2a544ed81970696056416988c690c725c44d5894f13260d2c285840b0c1647d23acc4d7025a131c6aa875886d703c426b89230f8a2b4c543897d032e142c3ac8abb074a29441a38dc310c603541b547599ee2135c09690e509d6313c6d54743811236ec2f280f109ae18ac7eb875915aa2cc407887431616102c4028a7e8eb309e42f282690bf203c426b862b0c6e2b5482f8b3101e2135c2858f3716160f7432587590e0a1c8421680d502aa048c8f29226a0bf04b496584c6a08330f43344fd78b5618da3a1c4e90e85212e59284028113212c0444fd1928e065c4d6491983d2160a425c0f10e3f135c61946f1a62619a2339c4d70a0902260448dbb0e3e212c3398aeb15562c24204834b09c610ac38290450956048c48c467381e2135c285917b1fa219cc1a5892f15b61bc44c94fd1952a2a2c4b883dd09c618248208f2d1391313e85a8504909703c404484d7025a212a38fc0891b762acc5698a870a162464091812d15760f741d28fd10e3a1c7c39e908903d2461c4e8930d22f625f248cc0f109ae212e490830902aa055c00891c10fff446c19246f18812065c3ff408981e2135c6dd8919189e168428084f901520fcc1fd83f707ca0fac2d089350bba40bc04483670ae2009442586f0989f2cc47eb83dd15da142c07884d70c12138c56a894722f626b40cb904113da461c978831103d2048c19084ab049e313c38f5041a61a09ac38e875909561c3409190b108593f5e48c8b0a9e730b4414b4f378c12182c4ea4f2585d60c7a789c6ed0df936ee82880f09877027c27c4b0f894245aa48cc12d060a0c4c3a3cdbb01e204b44909031002e02ac1d784eb1dd51bce1a48a468d2b0d24901457b868e480a1eec40b081e2aca1e9c4db088903c6078874707ba2c4a1b5c07302b503c61ee80f11639056698b828881e31a5426d850b123209e413982690bf20f7449c87e10fbe26744f2819706de1bcc38e8741163e182c48f8b0f153e30ec57b840f074a2b942bd836b0b5a18ec07884ad0892048c1a183d302b130ee1ee8b1f123209cc4ce85f90d2a136c49c82690a16065c1b787410fbe1f8409690e525c2131c27783a3187615ec1b585ad01e1370e0cb92e9236136ae81a8324927715ec91d84ac81e3136c2f2923104f20a0413f85f701e2009c1bf893b05fa17441904c3b89b611240ac83db1e71246648c83dd1639246634a905918760f7449c81970d2a246457b850b15ca103c6d589e50c222c3a6d5c3dd0d2a246457b8ae5081e461c97881e902462c7c4b2891f09562a7c38f83a525ad2c3e1358b0e98bf18642fd8b658a322d924bdc2e3063d24664bd891886a70d4c2244c3b87ba45ec4ce4add804a06ba4bdcdbb025a1d2449083090fe230ea48cc41525c11a561ee874716260f744bd8915163a24e44ce850b032e1a542fc85e50bee09fc13c89e5163e24d462f8a9f1c3236ac09684d1098e1ca41d190410e6a0dac2bd85ad12751a561ee8939122a26740cb8b1d0a1625ec58f89191c32317c4f292f102462b74188869498bf09ac3058b0f8bb61ac414482d311a124661ee8939032e2c7428587e1025a2c3c97883090e92248454f89e50fe230ec6d5826b0c162b9448c872887a701cc1e94c3b825a0c240c5802509a21d0c20d84ef098e370c81883c08d2b177434a4b7583d20bfc18f832105a2093c61d8288961f04b4184892103161fc43a48dbb206224d46e185e31fae4b82570c24f04312b7649a8a9f1e26492c6d54a978b42)) (q (ReplayFast.packedGroup 6 0x1b12108d09110ca08445804b75806e2f32362c5ff1e4103ce05a859f0bfe03cc790425582fa08220b3c273053103ce12a80b502ce03cc2cf8261046a0c8418581e91ede0b440d2818f05c640ac0a980d5133a2794135828d0d4e436c5e78a2a81e7059c26880b501e645ec073827720da054a079c16709ba134412a8b7501ca440c07985630d89315e0f5929896eb02d40a984d102ce0954836894b8042407a0b3c4dd09a218bc12a80b50b3e17fc0b391e121ca06940d38261033e3dbc11a832105a207a4857831105f60bfc0a9810f01be044c4a58db906d6009c289841d0bf6186462b494b84c2134487284dd04aa069442b8b1d153e234457b83a512951d0e56d874315d5252e7b48d4f03b23e020b3c255016a059c48a8db9090e03c426e84d1031e26740799103009200fc0a9811901fa24e45ba89e482cf2454078851109ba134412a80b501e6440c0be804902a6048c17f832104ca173c8dc83a3158a2bdc0b3894a84ab02d42cf85ff04aa3c8631b8bcb9796055a767c331004d095612a8e5785d24b8234fc3c50a260cc429d425589ba13442cf80b50172158c12a831f064a099434f8e571d9e1b1658e8a2b12721b144ce4ecf9d9e3e7a34fc4dd09a2167c078851101e614ec10082ff0b9e46e40a9833f00964b9212ac4dd09a2167c05a80b90ac6095472b869f1e423b3c2e78321267243c412683f921da4cd2790c99d0b3e02e426884dd1cae158c7cf8939163a28ac362ce19153e2c6457b81eb04da1b12767c59f0a224c6c751c011004a4b9234fc59f016a02e426884dd04aa0b4434f4e578b3e215c19f851101e64b941df80111ca302a410142558b3e02d405c84d109ba03c407985110a760b8c12a83210b9e3e7c19f83630096054c4ce89e512723c845bac26b16e90c4e45581b9157d095607884d109ba03cc100859f0a2214ec810862f0ac602d42ff82ff05f6054c025810502264b94923833f07c63e7c30f90f1090503ce288859f0b1e164c2da833f077d02e61308238816b02d405c859f0bfe136c07986370be217cc2248539053502e618980b501720952564c1f516ed02e60d280450b3e17fc05c86370c9317cc8bd40b980d6137405c8093013a027c0578dab06420b7418c4255862602d4324859f0bfe18dc12a85f31e7119260a891428627245405a4167958a2a7c1a28a6c816b17fc05a893502ce3dbc1928ac923e9059e2cf8167016a17fc918814f25e224d4189830b09b6134431591c105a2395c28890e50a7622b4023915b06c6027c2c9832f066613d417d85fb0c0a19244ce933501ee279413582ad0d6a1aa479082888c9339440868f210c91394674e8f211ca13a760b2816d02be3a7272bc0b50b3e17fc918814f126a059c189831b0ac6136c268862b238203c411981e91d453946728815d1cad3a8e9788c57933a27941358b1d1c322a7c58c8af70d8b0e9494b46499d9e057475143138b3e0c1419085f704c202bc456853a82cf02d42cf85ff2462053c978815109b6134431591c1126a177c0358045221605fc1848307035617e42fb83130102439442b85630a72059c08c84a30c9200641a0837b23d91926993884882cf0a042fb85f900a630e40808aa306f60d0205ac5ff0b3e02d426d86370c52189c2f78167224a215c2ff859f09b618dc2f7853b008e449436285ff0b3e136c31b85df027228c4313831b164244d4990864920de43bc5d041678bfe167c05a84db0c6e416c2f884db029614e422440b58bbe167c05a82d102ce315c26b84dd029e3dbc18f8325015e097445680930a7600442fb8511045e0824999932a98af167c0b38563016a0b442ef85ff0c6e17bc29d915b02720c9412e81350392315c8378ba082cf02d4168804502ce13743624167808a02d416885df0b3e17fc31b86270c52059c7b78325035600940bd9227200604d20b3c045016a0b440b386c5a2663dbc04941678bfe167c31b8045016a0b442ef808d035605ec0b38b451b720c7c2f990692131059e2f984a320d21b1205ac59f016a158c12a84d109ae13740a8814f02ce011c8ad8363004a0064289934901020984119932106423e7c2da91a6a693167c8a888ad0b264d1e057930882cf167c2ef853b0bee145428893210412059c18f832504ba08bc0909333894641a43fb532184c208cc19092bf848a082a0b3c5df00e608240b3831b041217dc2e9824d05c61fda0b3c32102ce0464243869f8d3e3c8649c88d1043706444ce416785c6093c07b810d02ce267479089e51272182c13582ad2642086c35a4f2193ca0c345154f0fa63e23d20b3c1671e423c3c67b839d14d93c8649c8b1d03d628aa0b3cea302ce3c8212ac59f0bbe17fc31b85ef166628c429d915b02720c6c5908a0504aa057444251358c4e06d489a4255a2b604e4313907120de40840468209226902d62ef859f0bfe095426b91c10a722ccc88d80b4a08315e40f742558a72177c2cf85ff04aa05440a58637166618a42f385f102264afc5a291f31b7109562b185df016a134426e825504c20c8432488671edd1a7e5628a9f133a29b457b8a2b068a410487e4649849a212212ac0450b3e06ac28a9332816b442c022859f0bfe18dc3138629166e2ccc580890100724d1c0d5820d011a098442b8b2102722cf4857832b146e05548388255016a192434f534782aa) (q (ReplayFast.packedGroup 6 0x4be419089310c6617742f285e326be088c181906d09de13041f8847aa5f3063c318831b25f240ac11952f98bfe24c697c893103222322a05d3f7090e4fbca05541181aa121ca0682e3024148661ea92190a59503e11481aca80f076477a53f7a80e4fdaa06c487281a4fbc9fb540d890e035431985df02b61414a05c5fd0c063906720899ca813180c2ff803f036205f40d686310bbe193411a5407890e4fbaa02ca1f1ec5500e1ce839f18d5500604282388dab428436a53ff87b60da2982c50926094ff606c8970a7f317f430193f8a2b71784318915aa7f7036441353f9930e17f43008ab301b220fa9fbc5fd0c022b129fac84f01b22b12902c5ff0c021d92550c0d50c6617f43008603154248143e353f18bca4fc29f9c5dd0bc6014c02b8480a7e341bc15847f581b21fd29f7c6330a0939ee01c8e7aa583186c167493b92760e947ea85d5258124ee1d2893aa7db09b417cc1eb05f14fae2ce85170b1d4fa60fd8201035d4b2630792c8a7cf09ac30781b905a6290c2a387030d4d31f63008c7ca7cb0654169826b24154f8e2b09249057a17ea0e3c24920fe071c0c28296a7c311945aa5249849249229efc30b05e94f760fc8308977b00445de53db8086025a9ecc249056a49229ebc4d906b2110a98ed31d004d3bae1db8eeaa7ab0fec1f98feea687106c9a153d3837209bc1554e5f82ca05740b48e5ea03f18b4119901e998305940ae8cc0a7a318d40ab4017804a007400b80111bbd4f3e20993cd8c3a03f424053cb8c0218a42668636a793132c26b8132a78f18d411a534980764d229e2d345066204e29e1c1052259437620990dca783477c269848f277f012c2215043a046102482153bd861a09bc17a52df881e36425ecc62b17b20c22876c3fb0b893a4628b90ec9b1f4b7c6c781411d214eee2d98feea77318cc0aa52df8286363a6c5c143027a362a70bc5eb25bd382e12481c69b4b091c105444b89b2112a6c9cd93028204f46d24d939b26050c74a4df79bee35b26d0cda11ac1380e6b98e03027e385a6ffcdfd027e38426fbce13027e37fa6d0cdf7027e382a3a8cd6b1ac235b40ba8329071e1d426c7cda1027a363a9dbc613161d4ed646b8879032e21a29d9c1910326268a8fed1fd01550a5614a8324a74300bc9d053b1805e017a2e2c24d0b890aee0e681c9057641aa9d7c01f06c94eb68e28202a7570fcc25e924ca7530bfc63f53a787e649329d2c4a502654e8e19a8364a743077c02e539fa13a22129cec02b00bd4e6e0668100a72f003c9cb539984de0bda9cbc02306c94e56012802305060f8a36dc4d3262d198e36d8662a727060c12181c6a7230fc419b81c2a71f06b4323827105ba012414c538d845e471c29d538b87260ffa5d6c59917594e262d18232a70f0edc80b5385849607329c1c0d923cd4e0607e811ea67f4c5401380e10531485e16f8271242e4cfa9bfc3f3077d47d630191f4a6fb189c2cd8bb8a6f707d42da858ca6f3107c240537785c60c8a9bac2dd18914dae285872f0e7a4dac2934cb78c5232da9b9c04d1d9d4cfe16f933ea09341242555371894e3a9a9b7d06b039549be2ae8b7a8d4b094c20086d10d49470e0d5816716c1431615181db21153db6229925a9ec70cb41b9418b840e080c0c5858c9d1703243324e7b86520e3c214834e975b14442c747df899a2eb23eec1951d151f6e28b90b88faf0b8c16547cd89a204b485a4411816e104422e47cb89b643123e0c05500a6470a3cecfd90c6d1e562fb85e905951e06136864a80ef45f42a4400b8f02002c03b87b080171f7c02b80551cf61e7416987951efe1ec43e5800b0bda184c8bc87db1eda1f041b887cd0c423d8a005c7df1cf63dfc3e587dd0f62015c02a8019001642b42b385690f820d9c3ed8f6d24de1f5a73dc2d10fbe018c27087dd00ae015402980190016005c73d856920c6185c3ca81b10fae0b2c0ca87b10bf244dc24f87cb0f820d9c1a489c6a6db1cac39f917f26d74bac0c781e904654da685c81fb102942e62ce90b8a6cf157c986527785be0a62876c59721d936ee2688dbaa3f316a493b51258b4a449287ac59b21e944e62659138a2df13348b743e98c2e0b9c8fc43e787d218d41f347518a861d4406e536587364d8e018805ea6c344d4078535f84be0964055535d81b244029adc04b06c5361624e8d84a6b308e411b825904154d5e8c3831104420c8294ec08125394d562c78b5f0ac10fb6035807107d94d4e0368071098d4d4607f934f89024cdc23f534d81fe0b2a98ed31326394d2e07d82caa69302b404953359d9e131a999c5f70bd20b22995c40b0861106620a841920d94c9e2d985bb04154c864b28af6a5a713cc1fe52978a2a3a8a923c02702522c5291cc41d0681480630e920084b708dc11c825b041548b60d5921782f641a28fac271234146e62db88650ba5456e2db858e843307ac10c513989d245ca461c049035515f60f59325247215f2108cb210422230a89ac62b238144ce1ac83eea1df0d5c20b8448a1db16cc2c74e5182fa3942823c619208d41be036806f06113a8e2cf8ea2a0b74b4c1014ecf80e23b3a79cc62926263ce280fcb21027244d45184f818476081a79cc41b24592f3689c921690cb08ec120858e8d8b08ec10140f383d60bd205ac0b50b3e03cc26b86c481e702d4079859f09b6) (ReplayFast.packedGroup 6 0x35bc1f99157212a358412085431aed50fe8e2820aa87b15740e453eb89a611229d8c22104cd31167f88c92972b0fe40e1468182be3572118c557261902966ac816d1aea05946ad853d02d635a411f8d65049a35dc30c80a9014a02845b98b7109020dfc1188c451ade15e43408d5f2012009c067874e846314f40f480a501422dcc5b885770b7e145c9f58681175a17ec6af9315172905de29e8d73008201346498d5f073e4ec432890a702ee358c1218d6103aa49620bbcd5f0a7a07a40bb8d61047a3594118820f03be217a0dec15f02c235641608d6882ef05dc0ea81bca87711dc6ba488d873222327dec03f1abe07446b28fbd2867478c6ae524987863fc46af8013238635840e98d670212478e0af8d58a38715740e08384a347003404c8ff0a23f14f42e785c6a12b014405880aaa1173fb47454f639ae235ac8d78bd5a6ca0e6c5ea4a1f943e01926f9cb551add06ee0dd909500c923be0f081d51ace0ae46b0475187c6468a341c683072635cc0af810b1ab11a0e4778d650d061bfc0af8d5928661d42477c32d00a202c464691af11de35d40b0815f02ba35a46ac8d5b021601b46b98be3271635dc37f86e11ec60dd42268543232a0b046b048ef991a46bc1ff86ff0dc2447a341c6e11ec61a0c4778d748d070cb437083750a7a3d8c226868302c2057c0ae8d691ab2356c8ca8109053e0b046b38d610a8637cc0eb81bb211635dc6af81731ac62f9c01f8f6f2385449e04e809f0b8d448e1fd874aa23f3d8c477c459089e35643a8c10b1ae51c966b281df2392094c1078d6286f311641bc4701a2ae35847de87508df705846ae46eb8dd6448a1bbc8ef1fe1001e2a1901b1926001c0eb8d67022a35cc6ae943307261bfc38086e10e4a0dd41bb85b1064e0cb422785771ade35d41f986fb0781001e88f91270a861b843418375000e037288fd01b1926150c1c98d73022a042c6b38d590546447a80dc1d91deb0e5477a468183a2083c3404c45897a406a3a5cd7502c6357237dc15f02ba35646ad8cef1d151006622874b0dd61b8437d837508020ca41e491e31ad531162d88577188a28cc1ba4c45864e311480151e3a74e311625e86a19ab605746ae42579aba05740b181611ab635d46b49195021204342268477192635cc6b6839704ae11c637090df1889095e8ca847108f22dcc5b886a104ae49246b042578212324c18d82571ac944666ae8161063635a27dec64d1abe04240e98d669c6f446487f4d518aa6478a3e5c4450f9645c269fcd511a7e0e547de4d51871a0e446a84e359c822b126fccd8f1bf111ae7118e35041e38da231c46b08c617eaa1cc46f08ea41aaa1bcc09180a0f445bc5131a62644c2a1ac61d08fd50ae2078e8ca6cf13741f24b87970e50aa751c025030e3a8c1b4455f87f24d9c2af8025038550ce1c984049c5338a46445431808603d29ffc0470bfe18049ff542f879650ac2bc86fd0dda0ea2a16c04b01e94ffe19893fea8570f2c200542980d64ac411b542787360e4463b5425873e1014895805ea84747248e38236a40b011c90254218966426aa0fc6270bf60bec2c9541d819e04c2a0dc40f08b55066092904aa2cf18248b344b18942126427943d787ae12c49d3541788261152a0ac07100de2f5a703c07501b20522701c0d91c0d37262d294149b1b07ac038806b00de01b403a8dc91b1a0e9409287a49b333664701541589b20d641f64d1ba3c201bc83780f10bee3a4468d52b1801a00740d851dd899e1312746c3a5256212a260cc59d183138362d48fda87ab01d41ea4e09983a16426fad1dd1be936766ce8e8d028238226fbd3251b3f1a7410c4d958282367a668cd951bed331e6688cc69a37028c050807100de3832684cd090af2346aa09c43f06cd451e037806d228d0a0e0128023050532a626c835919524492a08c023084204c480b540f804e04bc58a540d8b524d7c1d78ffca817144401181fb050242e45f0830907ea04bc1df53f980de01c45f052738b4e0d7c93953e983f60f648a0c237015e0242638c515033e449261fcb5702ce01249f44adba39208bc2c74aa185a20c948a0828705a217f43008aa11566502c61f4aa1a28217f45508c71280e2b6c9dcc2d313c92b6ea0385fd11a12a865509141050e0b4433b80d50c6617fc2fe860328164fe43e7815b27720c7c18880af02460c2c11f8a17015643fc3648709281e302c2ff85fd15ce18cc3008a5d09460d2428084eb0cd22b6aa05c0d501fa045ca048bdd02be2e928a0c5fd0c06261c8a094078c6630ca9fbc2d1064945062fe860313392ebe1fa8bae98a331448a04c6f98de25f29f8c395180d4fbe1d8858ca5f317fc2fe85749c530e5463c4c7193aa0b4c45d4c6f869625c261fc5fd0c02180c714897c9837179483782a6974707645d14be990e226540c988ec8cef121c31985050ced2f160268bc506cd19de30185fd133a4fdc214848701aa503408c86330bfe180406c941127e2502c0ad93b9232a4fbc97c8677230a02040438c1b08ee2fa4197836897d331bc0b18be89837014c24385ff0bba180c2f1847b282630145ac8c69045206c41908c3f02f60e5c5f18c1b280e31c2a09c5ff0c020d8233bc5ff0c02180c0d68b4317ba30140238c090eca301c0b8867724cd4be6243811927724654064863302b64fc409080530bfe)))) (q (q (ReplayFast.packedGroup 6 0x1a4000824f016500060038d6d177601a46498001005235840ec865500ae35c40038d6d00d2324c00080291ac2076403090111ad5015e6b880071ada015c0348c93000200a46b081d902de35a48d38d6302f214f486490a70ca20294236830e814b01a46498001005235840ec8d71000e35b402b816f1ad2469c6b181790a7a4324853865100c235ac6ac816502da356c6ba806d08de11940558177014905e66b880071ada01a46498001005235840bc8d5902da35d42328d7316f623ba0bccd71000e35b40148d61000201a4649846d1ae60e7c3b386ff080905be0038d6d02d605bc278406180620e6c03040079ae20db400080291ac201a4649901b000e35dc0bc8d6300de091c11d80aa82f300a46b08069192600040ec83951c7a14f480d8d7706da001c0bc81991ad209343408d59187201b40388d5b1ade0cb499c87670aee1a4437781f3024e0eaa0ddc4b3026506660148d6102f201a46498395000200a46b081d9037605ac6ac80291ac20a7c15086a0805301a464980290496090c1248d771ac635a46b8822b1ada0e5437581990a7a16c432085791aea10046b7419980d2324c00080290486358c6b8822b1ada0e540de8d5f033235ac01881f103c6239c6b342518b3e174a0f8c06903e2324a115cd710052090c6b1824b1aee02a40348c9324de15746b591690cfa35ba0f8c655111906f601781df041e0944030419982f6013429c8e4f0ae206c40c1c27105c20a62014cd71000201a464981831ada066429e81bd0052077c0f18d5f1ace42bc15c8e6a805301a4649888d0052000c018802f227635ac6af86e50a7205ec351914f035d06f60348c93072a30aa0ccc1831ada00041278069192645946af802f03be223432c86a30e49060e2ae81830aba0fe491a40019aca00040cc8d610aba06f20ccc069192606640ed8d67223235920cccd650002015c36f81991ade01c4055823f03e106661158d5f07e2358c6b281990dbe000402b83a30df635a411f80ab0f0a153c2aa85951aee15e43c346df9aca2eec00043f19ae23594000805700d2324c8b18cbb07e235ac6b780310e0108ae6b28199045619448539258845701a488e8c92800300041158d6322c608ee0299432845735b40cc8d71047608ac6b046a184ae359a11dc1e91ada06640348c931ae208ec6b7913d0dbe1bb40008055045e08f48fe86a122ae16548c38d7700da15e43e98d5b024e1e9211dcd71000201c48ab8d611ada0664115c06919260e5450f8e3c83df08ec9d840019ada08ac0008d611aba35c40f78d7707f6058c6ba41ef80d2324c50f80691dea324a000c0010c6a508c2ab8d77000209840348c931ae207bc3a54001833202a40348c930cfe099c6bb8d71072a2dc485b800101ba35843468d5f005e30ac4464b7180d2324c5b88d610d1a31125b8c0691926287e0ed8c208d1b471c47d8563271d08ae0548b7316e2287c346806919262e1c1158c459abe0784610d1191acd2e1e5b98b710c6d287e0cc8d6d00d2324c6b88395170e0fd46b78a1f22792e1e5c38d6f07e61d2a5c3cd6d033201a46498d71072a000485b8d7701ba35845b98b7107460ff40f785d10c6d22361ca80608e030e6c5c3467d87360caca1741998e02358429e81990b9e09746bb8543111a35b20ccc7011ac214f40cc867f04ce35dc054823b0a86358c6b68b7b1ad60e148b483271ade35c40348c93073650ba0ccc7011ac209646b8820d0a7a01a4649856f0a4630846b68543072a35dc0cc8d5f04423fac2e083f517c106660ea8175005e01840cc867d0cb1308629e888d911a2eee1fb874a911b015c055801f07091c0629e81bc8d0741ac0e444f1a8763562129c20f04a501a66ae91e31ae213c45dd8d65191a02c48d18683184201a46bb8d7508d20fcc23b8d730e0219346af468389e235746b786831ada11b44468d7280d313845dd8d65191a35ac2788c4508da01a419b8d730a06470c1cc88931f7a3582622cbbb1aca32346b584f1089a35b41c68329146728cc1b94c2187ea090484a44f19aba30846b68d710d0635bc6ae816302ba35d46ad83f3211612f42784c21821635cc5aa8d71111b35bc6ae8bbb1aca32340588d6b07ce46bc924888c977704246b382d121e52dbe1c68b6e800f35b46b08007224635da0c1c183287906f60de8e5c94c3320c6ba41bd837a35723b3c1d90ecd23be6b58031073e07645c391691add239e8578e4f057335a415c91828ebb144429d46e7865e1fca350c24b0aae48d2272cc212129118e028875c830f12f427c4185a866032435041838dce2dcc5b894391aea06140c384631ae6060c0128011070a35dc6b1809f07e235bc2ca8579188a0e7c5348c8509ca2982373c025070d1a3e13d88e712ed0c3e5dd8d7283e31bec6b441ef847a099c10685ad045e0db45b98b7107e607bc6b7913d0dbe1a3c37690410ab61b9c6b185790fa607c4178830f024e35a46ad8cd527c51b9e11e820d07e635bc89e86df0d1e4104373865b072a08849c98183044a357c9ea9359005e0c440308d6911de460e0b58d58a08347240e48d6302e641020f7c53d2882324c1ca91831ac208f48e391c91cba48d40e482671abe358c1fd83f302e608340178d771ade508c2bc85a703de15b434882e521be359c0f08060a30714f42a191831aed51066ae91a30d06) (q (ReplayFast.packedGroup 6 0x151a416c7ff10593c4e30094169deb0ecca084ee38c56407a744c59726f539fe29190928113148c0444d618bc2358237dc6270df532de2d48cb6981f088c607437781620dda1a9c4d906a5084685182109a373dc468d4c678b42319a735c2612711393624993ce9be7113c92d40b98b4602e26e1c4cd21a135de2cb93ba9aeb104c9e04d73a0e2030c84e862f1fb201b4011934502b608fc8af4d7184fa4c8a6b7c5972635096e2d1825a9adb167c9724d6b8c264a323a9c4cb0ea535a62cb91b892ef09ec4bb4d678b4207d26b2cb5507d50fe62c6859307f23a226b1c1ad036205f49e34d4780924182030c22900c134fe1e587fd1e2645520ddc0c3029a06ea69ec4bd200534e62f58e4c847708ec69f839707260e3c69e423b847634e41ce83991a8d34e67d9839f1a7108ee11d8fb4885f10bc7c94d618bd217dc2f786de9abf09240e64d5da586408a6adc0ef033131f62d18c7c905b20b40784d598c220dc428481b90a9120b62d4882c9333183c9e9487790ee26626a4c17d1b49029e2d18261014e02e2679c699043d32ee04080b2992707140c649a98c2645aa43bc877135126ae2d49230934b142496449a1892e120a4afc34b12be4af24c2c60122ed21de43b89aa92df06e47a8487790ee1854587495fa3b21c2a43bc4a112be21dc2b489a090ef261443b896f129b135428248778ace26941b885090c1a488439487030a9221dc0dc83e9129908ee11d8fc2992303642194c838bf209e413d81312669051606c8144988b0d841b380471ff9308629391e917b5307659785af1661243e30c848085bf0b7c99f80eb20c9151e28685af0a8d171e2c9858d048e171a485c4d908851516025941288ab252c6f842ed8a1e1152157c85f05da238c48588f704d60b4c2a286a70d6624442b3890f0372183c157816b0555151617688e3121623dc169854497b709b4147490b87d2242a176d37505d923fe16482cb04921a0a176c2ed11fe3b8c48448ff91ee2d5c47f826f122203bc48380d50812184414b85ed0c4a121c2b48567121a243c28491f097af14d42b74bbb85d62e1e14b85ed0c492dce284852496e34d2408b47ff8b3620b23ebc31104f244523aec5990eb91e761868902875703f483a83ab262648b23b9c41b21d119fe90b93748cc700dc1a7866300f1173603485f5270d172e1a180d51b8511861738ee2814f06b40d885a32221026e4218bd680ab0fec5b9815700da056c02a809b1b56446c1fd824d16e6055c02a809b00da36ac878812d10cd026e04d863100aa2dc45b98157014e1184a03877307d5118661d84bd1c95029e04d85ff0bfa1804318805516e22dcc126815707f60d8423094070ee6029c8784461849a0fec61d84bd014f04b460e831905c60c948da928e813701545b8824d16e6055c0ad80c321d601b41fd809b063204b417e84f921e22eec91886190b9a17ec2308504813701545b88b7302ae056c06190eb00da0fec1888cd5013613dc5dd86370c3617342fd82b31b5643b42cc83e90ae9026e5b9815702b643ac8198b7302ae056c061831120da13a4031cf7f163d01561268b7302ae056c87583fb00c6026c87884f7025a0c6402a87ed0b961e7202ac0550bca0b8c834409b96e6056c04d8be70b9e1ffa04dc24d16e6055c02a805307f6154c04d85e5170e13e409687d70631026e5b9815702b643ac0318bdb0fd9018e04d8b7309c22ee403180a70b3a19fc8278324982313e4096831897b7172c8e04bbb87f62f9c2a59338970f125c9f945cd96ca324401e85cd01652dce26884d721e12dc65f1806d02ae3dc426890f095f7142430685da94c309b47eb4a1f8bfe47e479c40658a2201a42d2875d21ea05f4022822700c924b62ab938485b30fcc16c48a39a7a0f3469d489fa3fe39fa3e9c7d3113e228a477c02b006a00dc67e48e786760e0a44fc89f0fa60d1444a47db80962fba3e9ccf3113d1f2606c87c88f4b0fbc2678b7707cd1e1e17482968f0b0ba40b3471789161c5c85083728ed7055c02181548ecf031c968474b89da140a392c2e91edd1c060fd940b21ca2f6a37dc59d17711bbe2d193ca8dd7030c09946e58086024236fc33b070d1a8621184211fc11a762c9823707ea493a348c59b20cd1a0601282030412091c3b543db832a0f6c148467d8a3e01a2333c021001e06ba32ac59d03f608da320c4d925fd16c62d08fd28ad706a4003454fa5b22bea2a5c62722d913c62d987da896716dc6084401a62a0a6a1f8c35b12590f6e8f485288757012401f811c861f065490542e18b5208e216cc33116ed0ae681093c8854317fc16c425786e2152a0e7d2fd0a1a073a121c261063908ee69f839b1a9108ae28b85110ad5085e316853a83e7189c8768bf883e3165c7cf93a30b1906fe136819727da07ac7388141051d06f620993d68333124c896418581b249ec2194179842e1a7414441778b4e14ea06dc66701b505be0f593bc814b16740fd859280d30edc6124065811e0274813820480c302bc02280931fb62eaa02bc3db12f100a62e085c707ea164a003c27305350006a19800101fa3574034818502c6095c5304001800e00a46b6818502020a7c0348c931ae20e5437d8d6905820adc6b08d6703b6019432890a7037e000404f809d0a86447c6bb40298002027c0348c9320223d8c6f940079aca) (ReplayFast.packedGroup 6 0x3e1c1e88dd08f4f1e9c6a683cb07a2329299acdd31f360f3c7c4485f90be21aa3b7c9fd264e438235bc76f0d6d217e0cb885ea653458c1655327a64e258a141c28311cd43ae2fa85f921d54c9e0cb8912a62f136c98b400782661bac3338006a37302bc04a400b801646e274dc00b1d35470e00591c2a307002c8c14e8780163a1a8d7c00b235d0b7e00582de9b07002c6c1451f8016147a6a3c00b1a8d3ece0058fb2962b002c58a43f980160fe21d5c00b0755320e0058c828137002c04d440180161002350c00b0d411d9e005876696cb002c5b24c5f8016317a50fc00b143d40de00590368967002c259475180161d42991c00b26e544c60059130a63b002ca06531b80164ca298ac00b281d435600590d4a547002c9514ddf8016377a989c00b26bd4b96005933ea48f002c9234ecf80163b3a79cc00b1e7147b600591eca34f002c98a516380164c4a6d5c00b1b552a8e0058aa2a19f002c8b150358016469a80cc00b219d3f8e005901897c7002c5f14fe1801640d23a6c00b0e993ebe0058fe09c8f002c7f140ab801602aa013c00b004d390e0058fae9bdf390c72384591bdd4b8e39b92c8a5b3135c2e1854b01114b462d491d4a5271fb485c529193561ffc73f528d812a02bc2e9528796aa158287aca4714ba29e4413860d0a1243d263fcc7f098949ee2d48bb8a47f180c13888e6a3c70e8c6bb514d83d24a62896c51726a943a626e937c9eb33d646fd4fd987d229aa7acd1e30e653c2618582f69de300849484e2b824a01d40a34cb381b245cc0004be780164e1c09790e9076e165c17f809b0b222f8c03f8e4a902b07ec40a80a488930d7c91f8448968f025c90780450eb9228e45182ff270d228e2cd83b700d2164428b8be6908743a477585f5099e0edc03493a909891bce52886f314e91fb600588428fcb4fec52847cf899e1b723e2c12922591f062d28ff88f7716847fc42b5856a4e4a3d8c2ff21351e9e4518ca08f3f0e447ac479786520d3a3c8c12321691e2e2cd84d523a91e0e2d08ba88eef07840ed8f0886d707445a340538a9603c200cce2b1966075470f400b8032002a028c3911de100661b582d1250e1e2c3f6836b05a21e0c243927b250e1f140288053022e035424b87cf081210b438586990e5e1ec47ec80191ede1e443d3879f05a61e5c30180e70b620c943bb87bb26b6093c2bd80750fca087c0c7859f22991e9e1b582d1250e3dbc3c88783090e49ec3e2805100a6045c06a84970f9e1024216870f0d621f0418887a7251a1e5c0c88bdaa51b0dac16892871ede1e443c1848724f61f140288053022e035424b87cf081210b438586991fb2180c0738c490b620c943bb818f0f76093c3dbc075043d1ec63d8836b05a21edc943c4a10f0549ee24e878286d70dac177805300a2002c250811ea4c3132c282525b8996152a8a2c4cd2289496625283bea44713a49115249a5c60a2a916c08d05c148662d3926099f3075c67c52178b4647528fec201061145e6394873321b61a6c35881be860317ec18093aca0ab103ca0c446385d203bc8a1846320ca45e424980cb064a3856326811688c745e42fc80ef05d2419482a844708c638541588325191a047270ac0ef228645e42fc8447009a09dc2f690ad1c2a009c1ab91fca40f16342c9824727593f0e1228fc2a3fb450c17491fca3ff02a418c51fd809a06bc7b78574a2db4c9c2b8506780ea486270ac27522f137d6284916c97d3125c281493192622fa26c4cd891be936a66d48141027e38526d4c001027a36a26cec84109c620ea4c4c287131136266ce8143027a36224c4d067131147d62c69358a3e303f408d51ef8996134c21251e38d360862648c07500012dbe64880d9203501ee03d84028dab16842e9435187a200dc1c6832916de1b541a851d99876140a8e1c06d23061baa592c84509c620fa03dcb2500f546e67d78448a35f480498e51a38992137a6c1cfb3088d0b7e0388d8305bd460e31485fb1d0f108c21080269b070cf48fa489fa3fe227c6c183d11d0d45d61fd84f883e707cc09c51739be250b429d516d8e5e1ba439d8529074207542a442e785ce185c903515f87c240328a7c0a507ea42e272cc99d17b628aa729c37119a1336e0ae81651cb53306660815d02ca3962660d2871ca532fe6608cdb02be32fa3b1c1fb0ec50b1e5af81b5058d3a6e0378e9aa27b0bf4a0e4e3d872a38f289dc9bd13be0dc44e9506789c626025d4c60117513fee8338ffaa25b037c0a95123899613ac262511da23a054a88fc15302b61344836511da4ba423288dc6350a0944660fd8baca22b33548b89421088944461f9907100462faa0f6c3eb03da0f9287ac0d908120d2c8f750f38a124882875c8e70ac143469eb85f5224943262098493088542de20984930886393486e832f266d147e98980270a3e435a857c00d275d424e011801301e9422e07f80d2a0d707a47485067a66e4a4a81dc32f1c990516092935d20760512824c125081641249cc506181b240fa827d021285941062099174a07f49ec3ab50278bee23fa811c26d061d2f7e1a48184816f02dc5ef501f886630f45ed501b987a0a3a801c4e90a013f5e2348fcd22e53f0e2f685e50be617e4a1f40cb819604027dec131098d116e20784e308b53ed62b18b1e9f67038c07680269ec72c3481f45478c0e))) (q (ReplayFast.packedGroup 6 0xc94127829b128e47d49ba8ee1031e086451d51f5928e0ba44f6816f147609cc5ab8749279214dc8ea429b85d249d42d381a50536097c15083630662457c7398b5723e9487e1a4921f236209a40c787868ec32bb43048a7f0ec22cba5c3c2e9064a0fa42508b870c9a51aa84bd097163d487e285921ea12f0ba484b89a90b824aa49678faaa12f0ba43018487212e4dd491282710c2e0444083832516660b2c8e385510aca17ec2038a6b1586201458850979e4a0ba4a3785650c26180ca3a82e9212d51de57184e315e951d6315905d228e09cc5ab87db01c203ac5b283250bf62eac6c0902b02662f6421084b70e9a2ee41f385aaa8e7180c2b093e311f617e414b546f85d251bc82e914704e62d5c07080eb064a360409994718c0618842b781a10a66460aa37c2e927813cee79d838d1a554efe8ff84f6a1df3aec09f8dd291ab0e6c77248119166235440888b8959f43bc43b49cf983a4efa458c9cf116206e456750efa1de2cc4a36c48705d23dfc8318bbb23ae51ae1748e44a1df43bc598527d82ce0a74a288bab1bf143be17490ef13522eec2b7853923ae46f453d50ef89422c6a541c3491506438a6e4c2e926ea489413881a1020e50cc99e82ca8683464c1a04c718c5249f2516d0d522c6435a005cca91b920d6426c85a521de0fbc022800b18e2023c04f8b77205128564fb8a150ec228b28d0d1a128bf2d9498d52099b9232a489280e301da435214dc29b2412069493a829701d6517aa27c50d0f01111e2fa84469ccb1754218440180de01ac11b429b834a16a414d84010bee3992200c1a524120a6c20085f723f1323e647944ea8d3124c209890aa8cf125c4a652c98a1a16bc96454298b4601bca14527d8b4e17fc93e54658c5249f269bcd2f1a6e15e468e54638bbe323411c546186b24512a2fc355234d433625e90cca8bb065497b53859cba4e142e9545ba0fe4e4c7d653bf8b823eaa9a2c50f277d4a462d093449f87137494847cf8c521f3a22dc60908b53a8e0bd8ea28d1b0984346478b8c4e1e2a5e5c62f1795105e17d8fc281970afc0654353882e0d4a98ac62f007600f40ad469d8d3a163a951c62b2545320e13e8c82839f16bc0e74ea380223a8a3e5c4190f952c365869314a7d316749f44ddf961a377a56cc3451eee19a456c54598b46261295cc08b00960fba957d2af078245c495c436980960da2a2bc5fb07c610e49ad5455810633baa29c4d71fda030c0ab42f984de0be29ebc23f173d462635588729d1f08a48c44da18242030408f49b584d626d2029c62b00a536562d193d71cd51c86139872102cd362e6d08d8b1b2a3a3a6c8c40b1b214cd65ab82732669514689e944fa2e20a62a26c09d013e0c6481b544b8baa14aaa24d3d70465511e9579148a88b104c26684c7283a485aa21c49d12995106091807302ad50f6136876ea87709b45b7543985d236aaa19c113063d3bde8e48ef6a84702141f55419a6260c82066c0cd0591505e022804902b5268607e89a0a827107c9a84e4386ae390aa08c12327d949de13880ef24ed503e18a82c49def072411e82329c87143c1af8e429d8317fc3138511260d37ae6f58ec1027e3bdaa06d1c9261a163a9fdc5b524994fce06c8980a6a318749a853d79c3608d208ec04102394f5624981bca77f144c7fd4e8d8a1a3a3296cc62b25b114862909306a6e7132c31b534b801e024a993c85315dd4ae63ef83f3255d062e0c58590a55f10542668fbd0186131a437c86110dd485e3008629082a17ea108c1350421390e3008e4326350c5e18b80aaa3c708cc9b98234a2b7003c043911e888b4efc22250419aea123c1b29040a1ef030c09b50f584f20c4495c92f08a3f189c28f503f89d24aba3b6c76d2201406e13e934a98bf13ac9134c4f843243045e747e581f6009a3b7c40901b2406c21647218e9a0a5a38dc41d18bd1b3653f89c30ede29b44fe8a750db6209c137830d14a21b34531871b12c61f943908913264e0a3c35390db21ee2f3c09181e903d644e453e85cd1d2243d2390c72115f70b447b747218d9a298c26586290b4618dc2f085dd0bc61c6c4b1826f061a182c9c186a70d623f3c35990db055643dc5e781b7024607a489c84c31cd62974270818f08122bec321920b14f216b49c48a7c8e371b3453184cb0c52180c2d892170a96291c4898a7d03d6142c9de86c90e4e1492366c26f0c16049420590f70d921b3438d87210a12142c627902c8edf1dbc5364c4f94f2478c53e476f94fe29d43b79317207d1dbe4fe93c105d2258c16884d713860c348ad876f0246313a8adc62913fa4f04174896305a2270c13790bb0b860c641228e6b22b6063c9058a7ca07f29444fe93c105d2258c1688a6327aa40fc9e98487129a1bca9eaca7f14ea27f49e082e912c60b4426b89c3061a03540aa81230ede42ec836902b1caa39aa9e9c40b125244029e7c48f20814f061929117063d4eee2438672a763297c2718a52a75f120c23e837f22d14ea604684dd02ad4e8e26a92d08b7f16f42df80aaa7134a1c7f7537b846a40249b9c04503614d7e8e28208a6ab4adc167534584ca174a99fc8731129014e63e860109b6014a99ac0070e911db6092876c9cdf1ca439a92ea9ba306440c9895c9afb327c68e821319f535366be8e61042639ba652d335194a0f341e58dce994b) (q (ReplayFast.packedGroup 6 0xba410c86210e42199c64a429591ee26fc7ac89ae84330ba40ce86210ad2159c3f1872111f6063c30180d500920a4ca198107035e0f8463a8295004a06042e885cf1756086431592310e924cd425b85fa843351441c3824f0c060a148ff87a5078204d42fd84071022086452589f11eb2241a10cc42d22ce1c2c39786990e7637ec50a8219121920462178cbf194e00ac01888108fc70ba47b7819c8f3f0ba4565419d85d206743f188ef033915365758ad3091229f20d1c79f0a9906760ce81a30f6f0ba46e446799bba2a6a0cec19d1661068e0d182e90cf11ce62508a688a331a643db43e195ba0d9a0d1c2e912d648ac0ce86030a721d942b7857506c20d9c28c8025004606bc0d18cb7026e1ce42f98271052623ec5068da5192a0f8239cc367066212843098bef131e12c439c8af292d7067453d819d166225ac142819d159e0ba42b28cdd064925ae62485750ade184c33382e90c063284315905d228e09cc3a4804928664cd48df81af16ca0c945ec900912d612dc9184ca185d215d42b7861319374f04390c2e9244a09c49c781070595068e30981a305d2180c315905d228e09cc070872116ca17ec192842116b6360264bc3ef22c131260d28c490ae932560808e148d7b180c14980e10d7923ee47d907f06393126250819d163515662ac88e695971f8c477c2e923ad1aee174832481bb0a8c16a86850d76349469090a701b91c1e651870705a920466e28ddb0af23782383c6c10cae1c1c66693651d051c1e360865702be059477693651d310a6e1108f74833b0a6c168819d0e0e1f8e14e803d0e5741dc7f8470785360b448eb819d85360b4433c819d1a451af62ac86898676402c473467b84e2180c91f833b201506760ce829b05a219ec2ba81a50a6e15cc2878603163e383c11f901d2506099c14980e1013e467434493c10ea648c2344c61b059615840838fe7247d19ee5d58575035214dc0d081a50a7215cc28782d10c06157411e855b11f61fc41338271230e026404f8c8f230630ec33d8e0f1ff2401c1608aad113e057c0b28d871d320f4474a467b9b72128c11d8827276237aa0cec29b05a206748eb921e833b067433d41e383c607840ed8efa8cf70a6c1688679989215465ab93c085b733fc6838c9b19ea340c67e854306a1066e0f081db1d8a36b47828eff1d3e04fc61b403580ba15441988d090c8e05d40e982db0d7a19e40cd80351929191e6808d070af233da2a8cca10a9a23bc0f2817503a6066c33d82da83cb33fc681838d19f901762a8833103ca017416d802b005e1aec6bd8daf1b5a429c862455199460174015802f192d15362a88d1483df3c041ca8f0483cb07840ed8f0b1df215e4781419d9e4a348c5c3829b05a2462c30986250aca180c11f92830526041c07080eb0a9a1ecc5b281e50aae467416581ef04ce1fdc0ce91830dd50796168928301c203ac5c387b316ca079404f825f0c8e06bc0128d6a83cb0b449418b870f66063c44d8293047e2eac12781ef04ce067405582d1250603ac07080d50c261894243853d0c060a14051900b16ca460c193837d026628343fb81b7053e0b5c35d86c12142195c1ba8b3b17de17ec20387070d1207949ce93631bb1153614d82d11a464a0c07580e1231615942a68099013e097c5b28647035e00948ce8d6a8b8b48546fd45519a1e0e34688454d85360b448c586130c4a348c9418107052608fc0f78267033a068c2a8854d0aae0b2c84c86030bf61714051918316b61fda2a8cd23047e099c0d1819d05360b4494180e12316184c3128107052603542b2881126ae0b2ca28855124a63f2c39547c382ca280a395cb870c26189424382df0e56455c3e187610fc51cae30180a323064b4a383c72b0e0e37ec2168aca902308fc13381a3033a184c83f88110bde4a1c09a481185a2184c31284870c062fbc95088e7141a2d940368cbf0f3e076c40852a18c06028c8058b65067651ca941c2990196045a1f0c36125a20f849e3518b85360b446918f251aaf355c6e4d18b1c89355e2b781a10352069411f826701324b940118bab170e14dc29985390c06355a66ecbab170e15bc0d4853703420694299853905a2180c792823f04ce026404f92e519ba008c6abc6211b9242640808bb9022e0a4ca3885fb1a9f137c19e83e6994f0174651c1db0f3f1e7c1cd83951ea91e7e3cf8f6099433284653838d1945348e9fb829a9a27348c6ab85791a9d33761c4823a998b33140b28cdc9a1334246894d439a3e350c2bc8d3aa4fb333493ac39b1d070e44741405d85b61b0432b805ca457012c026829ca43f2eec088829c86830d042644c97806236ca64acc9502ca325a4b5c5ab12d60f9a5a0cb41166e0e3459d4f3b95ce138c57f442f885e3cec9418d309ee73e9c7cd85791ee5425e84b8d31072634b284bc3972541316e2d28ba8939f4bc44fe4803914e0e9446347618692200c915429ba12e2e1c3b08a7f1c1e0ba419290ed170e21745768ad524fa1024244860901aa03840758c5b139e10b438587050e5e1a6486d921f05362ca2876d0ed0a051d863b09096a3eb07ac4914761890e2e1c707830b05d20c9453f885d15da2b5493e840901aa03840758111085a2ccc38587050e5e1a6439d8fcf21b618243b0921f16520a6c2d690ed0c86140427184cb16150a6e3f78b6505d2) (ReplayFast.packedGroup 6 0x2eb42b8400985d2002401a82df0f0e450c5ab827704ea03ac2cb8f6f064a173c362833c855f0ba42cb82610b9e0cf4037817d18ea433c15792e485bf0ba42cb80bf1ede0c9402480e10b9e0cf4037817d18ea4b94a1c82af87723e7a151d1b50ba508667ca8fa31a6500d600482190aea4fe43018627006a1e1c2f685f90b3217dc1748b5704ea450c07582770eba3b3c90385731f3e16f498986ba843300d48a18bbb28660abc11f937505d207be5ab831883533c7c69a81d51e9d060e7a383951e9501760e98d18805300a42c7403585d208640c181a1035214cc0f7857300ba00d4722405d82ce09cc301861b23864bc201ac6030012060c0f78573043209cc0d4914703424b9416f862702ce1af429e85370a72069429182850946041c3c58e0f23aa13ec26580971dc2067417f8035113a0a8c02e8c9f1a5634c41a88d2c80bb14f41758de900b90bae74e8e7485470bfc29e82eb06f227041518a6314ba138c66b43799a1e327468a83511a210bae0ed8cc083df060c2b28f251aae0aba0c1c21904e6002431385770c060a142ba856f05d614f428b861302ce30fc2fd8049018a1f6c7d68309230e4e6c7d8813320fe210c5c381ef094a2f6421080970b2a272c0c1889306f21e9c51f437986f2076c25a8f8d1bd23e5a25ac4b51bd23e4c69f8f90896b058c772437986f23d746f48f6486f30de46f48f611a7e3d7a1bccf551cd20de47ab4183885e060c3bf816307c335043618d4a8307068c6538183005600c41518d7e879f091c101433d8b1e164403887ec85bf189c5f08bad067a3542157c2eb06490866174832505d2002431391b504320abc2ba857317c2068416f8e44855f0ba479289a91aad08668da82e90012189c10c85750ae62f840d082df278108668da82e90012189c3018f250c4202fc6ab82930a2e15942fd8c9b03df145c2ce8c190e9a0cf42c9419d9366382c190417580960d9a05fc2e925060c7a004c2e915960ba419282e900124dd414b82770202047c1748009053a4dd40ce8b5704ba0c64a19400985d20c94174800920ca0a6413b8c94801306742e8800901c205d405f810705d20c7c722831128a105d60ba819d04c2012406e829301c20974854868d0b9e002417486030432041c18f8e45058607bc5aa8135247e0cec05183f71a8e22742818fff1b7229a42528d1307c2076c7b98f8b1a7e3e720f7c19d04c2086408382e91c8a0c7c16182930e9205d402480dd01c20974854868d1756173c0048603079e141428187bb1fce132c44e921303de0b548f78327096a0abc3d38a46896b12d40ae8ed91daa3b7476d942f1da112d67558ea91d623a94a178eac879f098402480dd05261a345d585cf0ba2180c6dc87b3168a475416a85f50ac215c47d786a11a9d0b5602490090bf6351c28981ae84330a4c0ce82610e9205d402480dd04ba42a43468bab0ba20024174811f05aa128c5aa87bb026a475444e84fb0996330410c87a7148a24144f7881f147a07ac0928cde8433076c72f82191d750b560ce826102ea012406e868d1756173c0048cc1113a32fc17482af83b608647c48fa7265e3e4a10cc4050dfe437c9ce93651b9d07be3da87ab0f461e3c3b88d8d0f5d05d60ce826100920374070868d0b9e1744004817516aa04d48ea8219020207bc05fc2e9023e02fc25141ef801206742e7868d04c2012406e817516aa2eac12e90a905d20a146608cbf096a07bc16a82af07ce3e247cd8f7321de0f3c41844b587ce076c0c182a3113e229a10ccbab16aa0f9c09a829301c201240ce826104ba42a41748603050a0a7c8c38c8f0432041c18f82c3067619ec8048fff23de12946dc91bd07c2060c68987a70cf22a121f0cd171eb63dac69f8f6884330a7c6608cbf0306086416ac8d51dd1086610c82af87360a560af8e7484333aec0b28e7883df373c1cd8dd28307076c34282d50d82195c5e38dc50736372a0bac19d04c2012406e80e10d1a174400482e9050a08ec2518107017e00d206ec53907c100d601a842e817f42749e491d4806b32fc0d18707054649f2004c2e9033a180c1428b870ace15a40c19375052e2d5c14e8bbb0bf217cc2f6827704ea0a9c07584872866041c9b780271ede0c9420b913d049e09942e7808f01ba00d4534832702ea23340f7929f0432332c68e8c9f19c233ec05f8008843307540af8e6083df076c65f417582ea399c0b28ea682eb233466281e103dd00d606e80d5006a0abc44993bf02ea0d841988ef5276232f43bb82191a1105d60ba82191a9a35f40ea815f1d8d08660ed81d319860a8c14a4175998a066c77e8dbd04263cf206ed1ff071100d606e833102ea00d47b98d37072a017666d8eb8806b017401a8cc70c8e1d8415181d310f905d6684805d241903760d1842f00ba00d40f2876103a605d445788a901ba4a020c1c2e9064a06742b482e904c2199c10c8183192908660ce8261170e0864a3685690ace01240d783e1004a0e1c534856904c201240d78025003a199c2b391c70ba20ba411d81a3085e1884a19872111621edc25a862b23fe2faa25ac60323aa351c25a8ffe8f6f098402481af004a007406a86671756063c301813507ce351c203842d0e161cbc54d83450f4e14b40ed88d28433086424387b684330ba46e482e904320c9225bc1d9225108660ce85690fc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfd498945bf8b3a07ec85c85bf0051337e313859d22ed3376748857099b70b8c6d8448fa41e4f6c04a9145091d335e8f48fc8999f38849ed8db0898b01b403884c4999b125c27f4cc79c9a15748344cc581fa4f3489b84972029330e2ff8629069a10548b789771c85330630e80ff083e47ca105c0ff11fd010e021820a997f4fe43ae8ec11459325e2498c96997b104c2498d82997314442cc859327f62eb25f5c4090f0127c630e84cb17d63f5c81f477b8ef627c467f4ca78bea17bc813468fa30e4bc48e4868e99430b8c1214c9f88260d5c9a88a2d86be0d5c5164c9d8eb225e41fe4c9ba88e45248b78331255d325e20990dd1c9a03f499b934506ae0922149c415099a0a4a526c4db14992dc626d82e301d205540ad908d16e1324e9a5918c97e3135c90e47cb81fa1f2c24b8bf1023d1a3e95b82c4891f134c2808505091e30ea239c27b1925082630d81b50fe20824103840d26be0624054868f258211cc8754c95816a15ca647c61d08263f5c813944498a31b6c58f4c49a16e133460c4c3989ee0fec2e94c198826124c30e80fd23e52fbe18892be97d7132c91147cb892e47c2149c7cb05252f6609084a301fa045a360ce730d812f1e2cc86270bfe47025ddc4cb200524a606c892927052ea667986ac972b06446db45c7876e1a4426780a50b8e0fec63f469d83f61a725c3cc51178d2df69f480470ca92d5e1db8691224e07b25a2c61d0bf6120415b813884171eac372809d04152bce8e4919e95bb0254928928c8cf7165c33d4acf950e01d44914acb975a3e7c10180a924992a6e3138a9a915316944544a9b8b3214444544a8595ce2bfc59392df154929ee1a29042831b43540c69182948b07ac4c74a3da7f23ebc3ae4a15892644ba501c7fb114e01d443449f18ef634440e88d2893df145c9c449af954a2bfc1d28b2684ef4e4413b498f9cde37ea13bcb950b21001e13980070611039e8bd80e705d2450c13b8325223e25ae0228e8e9277049449d40778c1e06e403b91ca925b0e8c5f049078a164db49714905824a3aca005d461001523de4938075151523be562834b153d22a6454853a91ab2acc568837114a11bce3d186f28d830ed405486c084eb09d455647bb8f762c9a469c923150e01d441c48cd9b2637fc00048b18a5646c42848b2c915f009c3b380c108fd2236017888c91530f8c6d3489fa68e023a2c7c4b30b1d207e40f941490fb009c1de809a90230d34408483187f6171a40fc5f526a51d2e2cd874a90231fb490b477f8dd60c22028c77f1dda0e6c02847e394fa291c1d28a628fb745a45be858c8f1f122441c467fa2d21e3c012867e8f7728bc0f5893e8f6f102c56947b595a647d450746818a3a1a04153467f8a3a19fa3d7c58b04111eae8a082328f471e8c3d58acc868317dc2fc8b5506820e1a1e7c59b184a0f3c2c647ab868a0d2455247a3868e0d2454346dd8c4e1b723cfc62926e51e3e1c2925522d202a40c5474b8c4e2ea233fc5971ade1632324cecf1ade07c22a8c023099a0ef47de44798aae163a1dac20300510b5630f80c4854f0ed46124293a5ba130a13ac34b15a90026174800881c3167c29d400995960022030c33b09010026070864901c20ba40308f6f00120694970406181c22454174832501c20ba413a860305260a7429b811700c24472149c0e701c1073e30581b9039d09d6070917b054e0a4c13a81af008a09dc13982d4801300247bf857485ab447c07042a79cae038607081c78f3e2812070c0e1038e0ba4004849727010386174832501c20a9c132825d038e0ba40048497023e1d2c61c40e185d200240e391fb0aa219fc1748325038e0ba400480e1092e0482070c551054e071c17480090c060a4c0248e0f047e1e3c723849701c2047c281847905a91e3e63a8667092e1e3c3fb455185d21542390c48f2301071e0e38a0502ba4e7a35dc62f0c5218b43138139278a325a33fc1a50ae912162778df8838f00247bf81c686f70dec24244ef9932076c6c541c7838e2c7a1bdc10708f507be1c88f2e838f00247bf82e900121aec13081c70c3a4dd49c0867f0ac61c820e3c2e9063e1eac35d8009054e0974174911703de059c0e3838106f603847d78570838f0ba435d8009054e1eac88b816704ba07bc0248273038e03843d784ef0f461bac3f68d808f5f1aec3d581c7055f173c1fe41c785d21aec00482a70f56445c0b3825d03de012413981c707ea03843d782af0fee1bac25c8a710ae10abe1328261055e40723d7c61916ca15823d5c6bb054e3f823d1c3fb09de1bac8db8d808f3f05740af8885217e280a3c7d3c90a091d862768fe08cf319e464c471b8c1e06e438d474d9006237a3a4cbe30ba51c6e1d281ce8d7b334464c83911b26000435e813f1bf91c1e823871b004d1b0e8b492551f3d1b0692685c68d7b38441c88e128d43189c28b8f128d1b32bc0e88cb08d0b1b9c2e942bb80460d9a124c4430c6a14ea05fc2490575002600482e9017e475c14e400981ce00220f7d37503dd02fe00480e7017d002623180088cf716cc89646799b1207546c54219a12e086232bc5970b664e22323d393125a2eb20c1c1831a190d46666927506a112d654584e315290a9e8a382a6877341ec8e3831c86f308fc13343519972333a175cca303c90b7e9558a7a80131e7c00440359d22) (ReplayFast.packedGroup 6 0x189c2cc8029149234e49d647779ba224320f1d32700bb078c3bb805c949329240e4475f8ebe36244234a499de21a0a479c34313362b0c5358b1715c628a458d850d04da37223e5c35506ba458a2a6cb11023b002408e41d7874a379a08ec1d70a460474036800d003601ac3c68799256206542a68f710ef2362436d80f48a9b075c3f0811c83174f6c090411d823a075c0c582d105ef3dbc4d6411d83ae062c47a811d05a221e40c989630db625f46878a83130d06fe973852c831704740eb82d103163dbc36d832511c22b540ca8a7f0f962a0c576418b823a075c16888630316148c0d68f2d064a135c18f9317049e0c2c17b850104ca36ac5f184eb07ee0fcc8c68c9318ce177c2d08d6f1b0628c48e08d6b0ae2008c2b0906d05822e920c5cd0f1e5a06fc479861b0cf6218c79686db03161534524418b9bf61ccc0c58a4d158237145074ac18a16308468c8aae949b20fc4028838949328e442d8aeb287a2b4a479c5230ae10ec651c885b15d62c241a9c26d20a906fe4318f2d147623844a3885d0db62b5406c8bdb0d5a1cbc901834914fd062e36786b10d36209c4898a7d037e27f208ec1d7133a2b040eb82d1023a42947b78f2d04ba09947f0835310c6093c49c8ac511a228ac7ac8b1d0b2e12cc0c583a307760ec457b8e1911de2a7c9018ed70e524b9c243904501aa12a48f8896486a742941328f2d1ede136c0748a4d06a605542d08419115a23ca08ecac103ae0b447b78f2d023920368a28ac4823b24e442788d110c628ac08e8ac501b22f6c356872f101a480a08ec523023a24e44278a2b1a322c742918a4899f3216c06c8ad297d72b4406c8858949329242b8468f86221a3c30d90f49583075c58f4ab581b222d2557c92301b2201a524c61b0cf5075e1f481d6926f4704499c5d10649238e0ca819311c5075e00481d715f6118417388cf15862b8c4cd8a6b11d70654541486f810a02ca41dc37121c637d4385483593022a0c4ba454990de21840c988ea83af185c2fe9063090e3dfc856800903ae42947968cf90a92159c2e89465106a24cc284917f0c0e1ca4398870d1076294c4ad8beb13e920ee1a48a830cd22b5a41aca0b157e2abc4ba8a49156a09b428492d71bc115267bf893683af33e479690630012185c8568f7f090e24dc2b381d70867208c529895b13ea50f452441d783ae0d2429687310e1a0d24871843327e620ea0ebc523035a20d45058abf11562abc4ba891d11e2142430383711a321ca43998c2115821c0c34d85970cfe152476581d70286087a49bc009126d33e60048523126124de49b8ac299eb185c2fe8021039235c20f1c7771a0907760ee81e299d33b140ed8ce883c7078c67c8cf4938f271c79541dd83ba074c0f08d0a8ebf0d843af88cd1a0e362a657ce1f195e3894713851b1c393786207926c85ef135c4d689471476065c1368ddf17b603547f6815500e6048c10f90c105ed377e35686a70d32436c10f944121fd376e13e934c9bb3165c05584b303ea062a6e7c49b20c532b698c8d1493df145c2de856113de0fdc6564dcb899613ac2804d19832e34626e4c489246520162048489100937165418a16926f24dc571899b1b8a29aa499ca67132e2b7c4998dc5832e2a0a28ec51d1ff536de7918f27072a07926b3c5a10156359c0f64da795160dc45534b718762062a1a9cf2d27962dc426d80e902aa29346ab83530bbe045c84683111a5203c26d2c5a1010642c20e2c27b038a41a233dcd7716aa19ea6cac41f2115317e62f918c9b27177c7f8804107dd363607e9381183e046a3f2c61b22c64d0416481c50fc9361e2ef83ee998f09842ba411d81fa124c7268571198e0dfc13d9163197a3ecc08e4bc180da01bc03593d1046d2e965e0816517490fb6006801f06ce0fb26c1c36702ea4c3a6c0c59b1ffa163461280831d3520c6418858c9aff03940134d4d811a2f2c9d14cef99de35326bec38307ee489a6bdcd371a8d35be2d0902e9ad7179c9424d5781ca4c3a6a8c3b71b7533be2cd902f282a35446ab809f010609940598dab021e33ba6abd4150b3647b425993ee9aa30c84132859b205e505425993ef206d353e26e808d02ae16a425e8ffc848b137404685a9205e055ca298f711a4a0914836931d0641091618c8245049a46926a6cf71289a4f0462f90b520b6163a69bc02525a934a6694924699272fc4649906c9a6743643484d298402377a692c6270b5213548fb86370bca178461f46918b52133c1db87cf0bc21a44a1184b29a47478426a854b109217942f085b7187e348618c90ba9a3b16cc2b841f783ee02aa40ac6d3213d1fb61db80a5102a17d43f64c3f83f642cc8a7919b23d9059e0b38c3f04e61dfa68cd1791bf526d613689b48087010c9ac4d1789c650aa68ac34b0861326e24e8c9a9a2712947f44d11868e2982687c7cb064934260cb80751b6527c6642916913e1341e0e987d2997f189c65f40e7922a039a03bc50900ed154620a85509a070b4ca2e4d018046504a28dc1d91c7911ce28d8472854f14741534cf38c4e481a5f3c4d702a9228e04c9418860343ec180484384c236523f6cbe71146210a32ac06f23da06d21ecc59d07b2195494e806b010e33cc8f6914f0bee1fb4094910c98bf3dc462f80aa99ff02948a783be99ef16b49b54cdf8c02337a679c81526d2)) (q (ReplayFast.packedGroup 6 0x13b48c680af015503168c88c1d0319013e0b582d11a1e05ac1da81d30a1e0eac2ff82d10ac61b6c06290a5055e013c31a862f251e0c7c83a894b0c9a11548f7835397ca045a027c16b076a0eac0e982d10ac61b6c06290a5055e2a64282850105b6013c8498107070629fc028815f06a10b6e80290950216503a027c56309f2117c77081171f9a013c83a8383041329fc35e885c809f18a4770850f0c3617fc027875d04120c7c23982bf23050abe2b182d11dc2413c6468121090e0d0c47089ad128e2b5451d885d032250ea062c2d102d60ed40e985630db60eac2d290a5018a4a3c5d587c0818b158c54c85a509aa143c2ff835506ba0e0c0628ff5055d031630d942d12da406c06291531ff90abe30d8121022e1f941608637229615820e9c16b05a2343c21982d102d60ed42cf90a508f2097436d81c91fc20eac77081d308aa413c8498dcb063e14ec3ae83870616173c3ca88570206041c1fe823b09c22974413896313fa0d4c53141d388660b440b583b50b3e12c4852847904ba1b6c0e48fe1012a3b841d585370996426c15783c31fe2321c2a780130eba0e1c2e78857081a0b6c0e9883f1072122441342db9b3220e44138ddd10650abe77086db09960c7c3178fe10bfe048408b84fb01f60b0c15f86df05b6215c15745899176229c4638d1711bd0b6e2ff82db153507262cf938d1d46072229bc50123221414168859f214a1b6c04a8ee11fc20fcc1fd84eb0a9e426c29b454f8786042c64381c10f2a14ea29bc25d0b3e17fc29b9297039204d431b45379f3e0b4429c9165081a1214413883319461e9a206c8690ff6236c46f840d1006378c6c544ef8a22167c94b8d6d0a76008c3244479876a10cc2cf816b09aa4b1c25881ed08f20fcc7f044b185a210cc04f8daa88f313549bb83151acd117e8dc832488670eac2b9440d8ff601d445343c184fa36521dac16b05a2343c1da861b023a0b441d589a3127e235c0c88ee1145e15d433d8b270f760c9418f824f0616313a1dac57107570fa40b543a19326204c47a897112a621dc98f893a842f16642c641e394f22ba45688f77154d063653f894715da2cbc51d8b3106e2078a0c5d0c7031505ae0b5818d14d905ae0c6811d162617fc58f859f1272267416880b5109e05ac30e83c116320eac31488d1042e064456283a101fa1f5c06c8ca71456396498386ad0d5e45cc39e870d076a10b458e85d50b5e368a1e0c18d023a158c58943ab831a2bdc08e8b13016a213c49c899d05a22344347819107562b141d080d90eae30f472c416b831a2c7c08e8b13016a213c49c899d05a22b942b1816b11a206441e08ac51b721dbc1368ee114550f062cf93ca82d706345728af7081e4c8458f811d162602d4304884f133a0b4458c83710d1e28ac09284ab0e3a1c8c38986cf08be05ac87f4217883618742cf85ff0c52133410b9231191e3f5c19f8ca708923ce21dac61d0c52106c07e88ff04f6329c3eb8cf3281a0ef41dd92e91fc23ce418a8dd900ce2f621d5cc9709260eaa1d0c59f090e03f42b193451a0245cc08d42db8a22167c83a9331077e02a404f91b30b1d08be20685890f5e454210bc62922de330c64f41db83b60e820f1c1eb1ef105ee0bd940c831b06342b385650a99066e28b8b5f08f106360c6819b0ad206b20cdc18d035a14e429b8533129641d416890630c2e3b848568f7f090e17f40cd907b062a46cc01481e3064a2a6413380af0f4a0f0409a821728ca447c2128d46842f41d41c3894b031e04c46f888cf09de10cc65187a71055078e01f810b2651066e168831e831b418c30b85fd023a0b440c6856903363dfc8568ee1214a25ec132825d0ba2173ca3284b1042e08bc80d81e30bbe044488f41e383c62322117d33d1492004487c862f0126055a10bcf7f261643a46ab8bf91fe2153c4298b4883370b4430b818d0ad2418c08e8f7f215a3b841178361063e0c942e78fe12372066c088810b03820b2c89e875e83370474464861705a2211c10b901b026219e4849819b070e0b6c36081a30eed08be168818d0ad2047430b90ad20c63b847bf85fd063e0c941328fe1108e08bc31484cf17ed08be08e88c90962426c11790c7022207040e9cd8903a6362a117c11d11920b440f18217a67a0b040088021195506361689063090e185c2fe811d031a3dfc8568ee1214a25ec2b783b515323fac18a838909ee099c84a80af11e6085c314946524ba14d406a88cf045e1b040d18a6a845f1a0c203822e949b0d140c8901e845f266c561842d162e28a458d87050c0e513a10bc56f119e293499e822f149239cc10b4a4da8ee0172479c4dd0b4a3c82360c1d303b60b6a343c4dd0d0d0ed62fe859921d21d7428894650d81078667481d303c233aa0c6c2d120c6185c2fe856f1efe42b477093f715323fac27b831f062a099c84a80af149a18a41da818d194e045c67a909322e618d42d283c118fd06361688f7f0c2e42b48318ee127ee2a6418f85fd0ade0c547f5909504ce02bc52683b5036a0afc08380fb05820634479804e876b14441da4a4d89ee0e2430b85fd023a0b4484d8ac1194e045c5269093119e2ddc5d2935b0a7618b4524805d03364ec416d8c6783a6068a5d2c5a507d645cc31780c49583041c16088cf0cf2367402e43b58b321d743e78e73076929362fe8617194e) (q (ReplayFast.packedGroup 6 0x1d7492693a7066232e405484bb02662d6c81083010c3e476c24144b18a6612c425d8023026513262cf911903f6173c11a44bb878a33fc84d44b1929604ca242c1a7033e009a23cc79d11f911be26584bd0a01117e22f88db113a1fec72988ba88bf19e440c8807102620fc413885903220dc40dc8f008867167c219853b191a174a219c64d0ba510360ee8d2687c301340239358840f03c410343c191c6217a117c22f1595059e1748166876b34bc69a84a719c10df658289db0372231a1aec37d016a0d721d6c46f0e9d0df62b4835d801206b215dc35d057602d44f6435d86ba16a404692c7231a3494858435d86ba353c963435d8c52031415dc9e713da16846b784dd13ca253415d8d6919dd0aee47e837d13a20d74301894f13ca253415d84dd13d639fc4db93c103d60b443c8929886fb4c5c4f2435d8576137436e8fc313ca27b44f589b70b62253496385a103d618a424389db21621bc40398343043a4d9c34983a30e6a42221a6c4cf0b36171c5ab42eb876e354477585f51b010b0606c812517b64a6c81642bb8326220a141c283070503162ff80c4837b104c4858343037a13649448b1311a203546ad899d032a14b439986b11a060a44157c01f13c90aa62aa91ba84130f2c8aa41e188ee46520e1c00f057504760998920818b16947e9406399320b241ca8cd0809f0fec154401f8012013c08e801f0ac615943f7401f823a17fc027806d0146028404c8071003e003400e82d1246a031407e8f7f1a1e022c69c8259041213d480b806323c206ac6b640c5809e04749fc806d25e201ac006806f003a03148f085690356070c7b890d90f7a1ea43cc87eb0f1a1de43c9807503d606446d741c3823a013c2b487e0818b013c08e93f9018a0fa47b886db055d031658f804f023a0264038806b001a0b4483182e7090e3fc40f085a7080214e41f381c318e203120e1c099014600347f880a1246a01ac00d806d01ea070c3be84850ee1070e03580a3003e070c03686bd0ee90476027811d0fce185c58787d8855f006c00680f5014602842e4806b00da1e643e38c1d1c061de212cc34d1831082600f801b001a007492b8bcc83c3026405180a1246a003400e878904ce06ac0ee41d391b6237c2868588809f002402740cd907223543da8acf1b8d031e5458489148d022e2f48ca6809f013c0e985a7019a17fc3cf82d1063e0c9412f82591e5a022c62f91c123ca0bac2ef82290d3e2aa409a888505821f0a045c2d1009e03340e9831f0b4e17fc3cf8f2d21360d74045850f0c360c9412f82af1ede1b6c68783e9075a078494781a70c9a08a411083b5018e03ec160802706fa158487681070411031e28785ff022e424c8b980c721ce4c6a1dac5bd17590eb630d85a70a7239cc646900d209e4d6408b82c113dd022e192825f1e5a135404582a11fe2071a1aecf6f07d215ca0e9c0cd05a2013c7b783e9023a2ca2066c1d3019a0d747da40cd819a0d7464a81d286bb11841ae82d1009e3dbc58f43ab8bfe1a1a1aec04f03a617fc06685650ad2418c2438c7126020bac062cac3153a51dc58b8ae314d6181c06242eb8b52023426e8f2085b73dbc2b742d7919a33441c682c99b523a646d48d971c01071616b89b8819b013c1688f6f009e074c16d81c504220b240e280cd05b6074c02782d10aca169c1ae928f23ae03f42b282eb21262f62175c1a70a1e17fc01382eb260e030c7e5435da09e14e42b285a728c62f62164c2c901990bae8b18027235e42741e041c5819a0b6c168804f03a60b240e280fd0592143c8fc835d06aa0bac0138a1f19810d763eb82c90a1e47e42b285a7251e0d7420e837f21263bd46628ff117b10d762d3850f01fa47e42ff9163226241a4383862f210a08a41f742eb8a1e47e42ff87cb0e0e41e43e1939e85933dfc2b942119ce60782066c0cd03a6159458f40cd8ae60b6c066909303a6144c0118025009e0b442d385ff1dc20b24175831f02620d7429c91d71dc2008c098831f00260eac9c8919107120ce4264809f09be02441088bb88757004c01283ab0c523a1c1a943ab89e6137c5dc8b4916824ec21aec513002600942d387ab0a762fbc19883330df620c48d142eb87723bda164c2d1009e074c2d380cd0a260d5429d8325055e08a41d683e6819b15cc1c382db009e0b440e986171dc203341648011034e0bac827835c85d7169c77b875d26b2177c4678a6b18ce0baa1aec2d11dc2003c2d38011034e3bdc098804700820b44467848510990b268b1836305910336168861720c63b8402781d30116033407a943300424cf480d408b8b4e00440d3835d01160eaa066c61705a2013c8b180cd0593078401380fb20364cf416440cd831a13cc2d382d10a72518c06689011692262451840cd8a6214e430b85ff1152033418a8cf487571d749ac420b8c3a458c105802685b70b9c58f42d787c20e541cd8fb6855f4c4c19241e18b4e14540cf853a83a715341688f6f009d063631484cf24f505c630e8dda82d729e42448ad0819b03342fd40c586e229ea027c3b50bfe05ac168829f0756013c09d84d70ce60c9418f8ee1090e0c54913818d016a127454c826705b613e4057862928ca49740ab88f300aa166406a80e5097606d40628e6d12ee0af40d588e103c205c433a86bf05ae251c56a8a7f14762934556418d89d2) (ReplayFast.packedGroup 6 0x1a41db81231f9a17dc2f4859121c20c2c98682ce84ef3cb451a801f21fa1a9c82286cb0b36216409290e104ee164c1d1863f095909de00f8f2d146a216409290e1061643f435390450d6209b4365859b0a0e17dc1718f3126662ba413b8fcd081e3ae425584570bb50b060ca88da80cb1b2c31388591e5a28d400f87e90bfe144400489a7058212bc57493070a3e1d74032818f090a2c1415381252299147e00f87e906860d641aa8ad117d6287c9e98b04895f2164257834306b22b440b58184895f21643ae8065031e2c1487e8125081e1a9c94c9045089307a449684ae85831b2c42c88db003e3cb451a8943134e4c94353904503221a04288859b0fd21b8c0f48be100d20e8c5828125058212bc5688407081e1364224912515d2252c28f46e391b6007c7968a35032217fc94c81250f9e2c12365c6fb12861b2c37189a7165a0b8c7968a35003e0c7446d824f04411bee3658ca1165d1bc60c888da8dc70b7418f86cb965e1b2c59688591e5a28d400f85a10dc6250c0f586f12522174c18d8c2718522fdc2678b0521362412378d25126720fd40f684d516311b8e3f48315061621647968a35003e466c73588490156063c5f183f50dc6438435f46e3824604948ee8b048d972cb47968a35003e07a414d89a7165e1b8c18581b5179e1b2436588490d561cf42d6910125d603545f5800b16451b8e59782e30b423cb41218f81246d0a6e16e937502fa0a6c95f83228d83051c03a90bb12850bce17986bf8012269a179c4d70bfe1b74596899f146a09b417586c90d560aee46d8191051221cc00f82ba85d709b40f593ed05ea048c18582f2848b135c05c9417014d00a626b86270b361e2c062902f134e2c8c175808d1a4a055c1228a350246007c46d819521c24a6418581e9064242ec432802885d71e2c31380c51646355406a82eb0d021d2c56884d70dba29e40ba8349035a3012175c78b134e189c0628b231aaa1d2c5688f2d05d627a4582826b08160a3c357870d277610b234bc9a7063e0b44190824f09ae056c8c2807312861afc31380c51646355410f86970d564bdc87e82bb1e5a28d235fc943165a1af451a81eb21864fb235ec99f1cfe2c8a179c321063e135c0aa80d502ae01cc168824f05e6098446d894303221afa179c321063e135c0aa810f01aa055c05780730ed60b4412786bd1286024c1798b23032e1afe5d4829085e7267c0628a35110a443c1798b008d7b135c0ab808d0ada17fc1508c7123ca04e490992268d7717fc29d862d0bf51a7629c83608497155c12591648d27437c9ce468f903203644e8468795762a541a28a628d0703640df448d889e123233cc2d3130d12361c78df30dc61c64246405597c601ac02a4675894a13ca324c01f052b0a5477245c78b3607b22e0caaf11e916f69da85892766218c47a458991ae4ecc49f454f97fe2d0c5fd8ba3195d15367258ffd202914de00981c70a6318ac2ef8ff1013e420435d4527803e26f416988928977415c88044b194fe0b7e53582df094226a42b7445f881e138c630443985ca3b8216fcfd908be270416f89fb05de00244b0856514ee12c48b585e911360b1435a86a925ee479c992818f01aa244409085a70871117e22f89c085bf270416f845f80122584169889a85bf0b7c127903c85bf117c4e0800912c20b7c48882ef0aca29dc44d819103723c4472e8efc89631284535445f9efe0bbc53584a1064a193472242df85de27042b28a77096223ec44d82df0372117c79f85c11fd614448a7445f93820bbc2b2845f1ea112c64e082ef0aca29dc16f84830b823df472e896f1135120e2d3851121ca07ec3ae869d00d22df222fc1b914ed0b7e2d6911905bd06060c0800912b10b1618689988303297452d81810ad229520c0c181032a22420c0c2c5030227cc22f8a5708fb14248f590fc83030b1422f8a570a12060452c85af11220654293898f0e5207a438192c9230e26ea0c0c89114ba296c2cb862b0a460a1422f8a570f5a2ee404d890923961ccc358927f14a60fa44dd409b8b2e07ec1308e6b0ec6478c72a8d37008a060413f817f0136453c61f926888bf29749db8a528873518c0bb42c59122007c16989ba844306446fb4219803e117a0d4c075220e087a0d1d0bb0153018c19f83c526fe0efc171809f0a2201c42cf858f015215a405a8627003e17fc70b82c5256e497c8d98203275a1d7494b861d190e22644689321035105e62e782211759018e031809f077e42ec19f4063843214cc29c818f060215a405a856322d201c42cf83c31c3610e483a83c5077e02a41fa858f03d2440c8d98049060a09a418f82d10ba6093c0bc80630346206442c81b90ff5117e4e1889d05a6258a0bcc91312c6291c413807502f110e62b480b50b3e215c42182610b16174a10cc569016a167c34f875d249a027c80680b90b3e1a7c3ae8569016a493404f8c871972144431383010ac617fc241822f03124a5c19893a722d2117c21c9457087e110430f847d278614044688a6d13ca08644ce445fa49a027c80691690962104c22f44b19b0a12c210cc2d3043112c64688679109d120e2cf869f0eba15a405a924d013e40346438331274e189c180856322d22c54025835f060a17e42f685690ac629c426f92bb08bd0c062b480b50ac645a42cf85ff213a4adc258869f0a22)))) (q (q (ReplayFast.packedGroup 6 0x38b403c82f9027604fc25286eb1d4d07ee0568dbd1e960f449c586ff0dc21b647b68e7b1cce040c71640dd81ba36f41aa842b1e8a3d2c1e881fa88573b4c06e8dbd1e960bd422b842a891f0574753442b86aa03746de81fb9da63d2c16783ff0dfa197c0fd435585ea03747698dbd1a1a3d2c167842b0dfe0d547a283ff08af05741e483cd08333a9c9d58f4885f333c403c900105f10d561e883fe81bb115c7a382cf1e9602b40578d0d091e3d1402383550832017c0168e2d087e1a7404280dc895b11a416a448f815a3434167803106aa017a22bc2f5013e305460b84650ab24642215c2cf0d251066686840d111a3bf21aac65b0da20d520e8c1d11da50d5616784051e950d365aa8f48859f3b4c167831d82c63d3a167cf4b059e3d341c98f4707323d147698bd305a90be671681f51e910bd67a782f382c63b4a167c2cf013e0bcc7a782f51e8a4044236816d1ccd0bd67a5839b1a1a02b46de8ed307a2212c0fd42f39e960b3c5e18f4507360b0468642eb9da60b560af8e66859f060c160ced30577057c0858e6683f733c40888e2c83eb04ec09f8ea7018619920e8ccf11c5906166cf90fc826b09b40cb8dfb03d63d649058729049e0b4486d93df0639049e9168d49242103e65598a17030a261a02bc62f0b4e07d402b8539044e0fba02bc62b0c4e07d490d81450be617bc2f385f10b4e1aec1aa9463273e28c402b8239026a05a407c40578c56189c90d8a3700de18a402b8085044604e459081d1024e2d345f181691691049e2d685d3118a049c44441f58bde47e40a285a703ea08dc8cc866b191a071a0fac62f0b4e14e41f78145175642745d081c702120c920a2c4dd0bfe02342d38f2080cb121c96c402980522cbc4248065163101a6169938280cb051451a82bb00ca0bfc0f48b2f00d216d459683fb0052168c13081f50b5a0b0400489a70c562614281912315a22fac2438b050eae1c2c39e936b1faa2c8c0628aa680cb2cbc03485b5165a027c2d68029028a28d400489a7058201944f485a304c209ac3158e6b2892063c48f8beb051e1ab49b58b23018a2c62034c7e90052051451a8b2f057616b400489a700ca27a4305830b0b46098431591ed267207ec5b6919b031e3dbc16892f70d4e1abc7e7870d0c86138458c8503130a01a215dc02921762cba097c12f10f9051635f80290ae2169c2ff814505762c120a2c06513d22cbc16080290ae2236c169830d10b2169c2ff8125028a438458c8ad1031e45dc05c85df273d0516160885900ca27a446d82d327061a9c8228125028a102c0b184aa858315c405a8b2e85771e7c58c402980522c62153d1df0b964f3a014c0290ae1078e295816b8e1a3992014c009134e00a442c894300ca17fc16082cf05aa2cb4313851102d648c406284d3154e2d1c5f5807503c505ae16a8b2d0a220b3c0b58b0505822ba4207802910b201944f48009134e250c51a812505762a9c5a3807505d6226427084ab054e1c72175cb0510b228d4092840f134e2b445f590bd000219bc33690f722e61c2482280c10eae12ac2288d78857700a416a8b2d05822ba403289e90012269c15d84ae85ab05ac582806513d200244d3802910b2250c16a8a35024a0be415386c885ab250c16782c115d200a442c816b160a17fc00489a700ca27a43159231018a134c5538beb00ea236c43986a70d5e411433892df02c60522167c59f165d0b0624b911b02d62c14a338aa7058228d401488590bfe00244d3806513d248c42698ad10816236c1698929068a29e2160c9430052216403a8009134e01944f481250582134c56890bd054e19ba160c02910b201944f48ccd09c20c3482486db15a10aee16988da83c7000416a917282d71b6c4a18bbb15d201944f48009134e09ac014885915a205ac378876e80531afc58c84d712861fa414281e305e62c8c15d86ad0d4e1a6486d82c10052166c7f68155205e01cc04181231ce21a5c0f4858f0b262ebc8d242c19632250c59686bd05d628d215dc06513d209ac15d41e3963219cc16082cf15d20bd45688b23154e01944f48943090e4af438786b103c50b3e14282c1164635544a18b19059e1064356872f11622a9c4a182c116460a146aa844d16320b3c17a8ad108320d3426b854b165d106603281e313d10d3635686af0e5e1c3429585d51a2a19dc21542f5a62e2c62167c343279e3362160c94305822c645e38b2d1286135c36482eb146a18ac5388b2e858301944f482a78d56078e43988da80d3125c0f140659e5a28d40328f83134e0b8c00f87e912f60c941858315049e2cbc1308dab04ca250c46d81910442438459681230b2e12cc5b88bf1163101965978f2d146a21640328aa70012269c13682a705821a9c86d86af0ce201a40928b0502461c3458c91390db6078a153cf2d10b200244d38065054e007c06a8beb05c62c642478d850832363a160c2a712863cb451a8009134e09b400f8a4311b50a9e597827784c24292034cf090d81019636580650f162c62032cf2d146a216413b8b05024a269c0328b230d96007c160929903d20a9c034427784ee1b2c3f48691069a17843e742779e5a28d44d3826d00ca2c8c3658859003e1a046aa90fd0d4e436c03481e916be4a6417a8123024a0c2c58293870bd617e462140698d96166c7968a35003e09dc582867d0b9a) (ReplayFast.packedGroup 6 0x25d40c988730d5a1cbc2b3917f157d036e2b48ac4818321b40c988e8817b21a446f888b0b7a315c43c40bb8b4e08da056c32506f20c7a02fc99d2772234201bc505163d00ce011801b00424b92001c0031da500ae1fd9338800b0bfc95f400382c6000c7a6802b1c5a3d2c0028d0d005a5092002c0330009000e7a78037000600cc0c180058bbe36f2001c2d51e9e03040198dbd008e01ac2568181006e3d1c0028f49065a00ac71682bb1a1a00b402f865121420dd430684870006305460b815d015a05847538f43019246545f182c31ea20f8c29f802702e6191405d80bd0e2a1042060cf45000a3d247a5806d0576343201bc02b08ca2f0c1fb8383067203049f58036818311941fb84f6800b3b4c00283f306390016769800505ea12b417a8ed302ba061c753403b9992170c9a44039894a2dda002ced3091e0bac1798f4f000a36f4745933b000a36f41798f4f1d1612f484680c907e6493c7a2800300e202ac7a58f4d007603041e483df007234f40ff8d2917c60cf201cc399005638b42148039064e0cdc1a78f470db21bfc9c540c1800a36f401d8f4d1e960bcc7a784bd211a03241f9924f1e8a0e640158e2d085201c49a4937f248245841938f4725261c5c2269174800b00ac71680051da500ce0158e2d000b050c7a5802b1c5a00cc0608f4d01ba3d141cc842916ea07d4330800501b5030616080c081bb03040018c8681833d2c68680c118564e72060cf4b1a1a30dc7a2818301823d248d483cd1095030600180c101ba052a060cf4f16aa000c0b68e67190e030206ed3e101d23d3201bcf4b006e0cbc5aa8f4901ba0e0c1fb84030dfa197c0e881031b79074601581d082070cbc02392c706c503761e483cd06c6011c6de4037806e3d147a58ed3057634341a6806da6ca44ac104403785d619cc2818ed31e8a3d2c7a68399005638b42148121104200ac7168003028604f46de8ea7007602447f28e8b05f100ae0158f4501ba399c7a5810300d900ae15f803103c200dc0158f4907ae140a01bc0371e8e0afc7a683931e9500de01881e109aa1104197935a805700ac1498d0c805700ac00181e122be36f49ce865b0da23d2c01b835507fd078615f85050061052e6438d0c806f00ac7a580030dca0afc7a6839f006d03a61cf8f4a80db3434015829717a900ae015814b1b7900de1e483fe805700c409d80371e8a01b46868ed31e9603a4015831c81d3135c28292271786060a060cf4b1a1a0e7c0c1846d1e9901b601881110ce500de01b8f4d022204ec6868c371e9500de19480dd1cce04ec0368f47071e03a401b8c3103e101b6769806d01ba399c0608003182a305c0b181611e9e3d0c23b83f703c2032c161831701ca441419d8cd528bd0d561e68dbc805700ac9ce86530cbe01e48d4815d0792106214bc00307920f443728dbc806300c476940e987a23d2a018c37300623d147a682931a1a0e7453680311e8a000c07491cf1e96307c27984a51a1a4d9432886d30ffa38147a440e99e9e473c7a680311e8a12347a38b551e9203a4686839d2762129469f8f4a81d300c47a281031cce3d2c2288399030100c615f8031052e3d346dc80e91e8e3d2c1c9818106aa1e6c72242df8ad20b7a1b9c10705a90a5e14b82bf820e0baa14bc44d01d23d1c7a682971a1a0afc1e48f4b072e4e2c23886fe857f03a47a3803100064d6c1988f49057e36f4806814b82960ca62478ed2852f012c0018ff081d300c414b8ea701d20ca406081651ccd0ca6004942c852f00c40258765065e0d8c2d28c15182e030c14b8fdb01e90a5e036832f234e3ebc14b40e98062012c3b2832f06c6169460a8c171fb500c601880e9023e0a4e0018c1e81d300c47a68f4b01d20e7c0f8c1031a1903a601881f11e8e0dcc074832905262d521b9cbd322de404a194cf491e9e370c52f92b726e10a4e0f88f4708ee0bd20f8c29303e2104c0188f4d1e960e4c1b684810c2a29b2149c1f1089a00c47a68f4b0726109c24581030e32499c68641f180623d347a583930006305460b8181089e114c7a78e6701da038c0748bf50f6613cc8b784cd082a320c8d08a6709ee0a4c1f983fb1ea216bc53484b103e21fb42e342f987ce0e2c863403180620f2424982f880633d2c21f8f450652109c24981111a1a00c49b286530dae1e5c1a78f4706560d32194c39b0222343217cc43f1e8a3d2c21383291e8e04445aa8d0d1e920e6c018936507960cac17c4329887e3d147a5842700060e3419480e902221b946868dbd00624d941e882f9a4d6194a167c215170d0afe1cb9405273907ee9588d7a83eb0f4433140ad82c2057c7a180cb1ccd000e05680031da6037473382bf02ba3a9c17e908081bb057c76940ad83f63b4a001c0dd1e9a02b46868f4b284a000c0fa844d1da63d2c17a82cf080a057c37f8e670dc211dc1b98f4683eb03740fa82f483f705847a141f5813e30ec93084f6815b0bd41678f4b015a36f476981fb1e8a0f4417c813b028604fc7168ea703ea1bac7a484a5102a1ff217cc0ad1b7a3d2c0fd8f4507a20b3c49e8b7483f707ec7a382f5013e305460b832f075a0e0a0fdc0ad1b7a3b4c06e8f4d05ea3d2c0fd8f4508ae3d2c76980ad1b7a03747a682f5059e4e2c37f86fd0dc21bb432f8cf11c5a0be4001837306ab114c0818e6685f302b46de8ed319e2)) (q (ReplayFast.packedGroup 6 0x67c8e084e1025e068e2cf85ff2462134c130825d00fe01440d180a51ec60ae440741a38b3e158c132826104ba01442ff86370636134c27d83110c3e293c1028e451fe210cc00785f70ea5067e02884e10c5615a42b18fe1005202d400484ed025e034a0bcc5ad04a104c616989ea825f16bc31e83b081a716bc43b407f8ad202d496384d500a2167c2ff807f0ac61e7c31b8d6b0be217bc2f980570d760b640e840a98d1e253a03fc4d500a2167c2ff863700ae01fa052c303060e0a049e4409180ae0a82033c69f07fa32746b0853a80c7144c29d405180a217fc26a86dc80a301440318067007e01149fc80910151018e033851100a2167c29d80410ba6011c069405180ce018c31385ff00a23fc4052819f02f230ea052c12f00a2019c7f886db0ad202d42888d690bfe189c01d856300c63a241c4859f001202948b981a31876498408a810b034a04c4277853906460b5c18c883910660d1432441a580a23fc403181a31876132c5c941a380a2019c0cfc503022a0c92097c0510db615a405a85ff0c4e00ec2888009148e244c413807514a2167c0528cb312c50146028856900ce02d409740d3a7f20242028c0510bfe189c2e1856901a6063c0d2819f21763dbc18582d10346209c4fe89631282298a0d1c0670b3e17fc313917701a606940c785c300c606042b485111d121c0413484f90a06121c52888270ede258a0cfc6270bfe05e2069c59f0bfe189c2e18063030215a4288853b0906209c4fe80d302f3132c95340d394c632e409284e3081e07a425587230d9e0024855896280a3019c288859f01a6135c028853b025e120c11c915f06424294840412f8b3e174c9fc8b47012302cc259405180ce0244069806309f6158c2888e89071214e402881630389034e2ff854a8153019c12840918a0a132c03380630a223a2427c850280cf002404880630a22189c2cf85ff04c20cfc2b485630b9e2b6c0338bad0022003c3628f2d2462496c8f780a905f64b2a033c0910012098419f85110c4e167c2ff806722ee35b2033c5cf175a05e4881406380c6019c048c5cf1f3d019e033846f2271019e031800900ce13b45f440678a22167c1df924d067e05e429d40638bfe167c097913500121444744806700c6034c1df8013067e024426440d38bfe496a031c56300ce45a42888e89033e17fc2cf812f226a00242b4809d0ba64e142c58bbb00c60efc926830106161fdc011833f0a764f3c7b782691be213240c782d11992125c08c823b01ee00a44b189c30c0e3fca033cf9f27f2019c25940a5801e008c4a58d6c80cf17fc9fc85110ad20024097859f226a067c7448c850b2608047cf80a5168e02cc0d185ad089a0c846d5830b0f620beca0f810f02120454302806701a6140c01384e108ea0c9c0f08cd1059236641c98a3283c3201c40c88130ff6190c3b48872834717ac20e80672545067e796812f8a22167c097853b033e0a8c5d6419f8ac6067c2cf85110c4e17fc2e781a30d8619fc900832105663dba0d1c59f0a2204bc2e785b50ad202d42b1819f13e23b0430e853b02f6002431385ff03c24d0c2fd81a305660c920f0c5110b3e14ec9fc9331247212120cfcbbb0a2235a4288859f025e14ec2b1817b00124fe418c80631f3e4cc42da88a3096504be39085110b3e14e45dd8d691972158c3ed93f9252e08bc5f484ed203202ac11c80471ada0ccc6628d2081eb17fc1764015833e00542d08629099e475497a81ac80ff168429c8563152e011444f4015899e168497a84cf0b4203d403f812f0c52475400a83b31a7a069c91841b38b7a3002097c5a1099e0fac1f280f5033e01fc0d981ed015e174c0e885570ace14f437390c70c52475431b85bd18122d0c5ff8c070a362fea03fc5a1099e0edc40f85cd0cfa30942c8812f0bea12cc260807f0a9907462d083eb268e07b20d9c12d26c2069e2f2830881eb18a43c184cf0b4247540d383b7033e06cc31b85e5124207f43a383af25fe0ecc2f28305206a4a442f289210022008407a87f10b9e0f1c29e855506ce2a5c86385bd0a9d06ce31484bd0c6e180c00a41a78b42069c2679230834f168472585e31b76405c0cf82ff099e16840f680af0641067e2d081a704c2067c11c8233010a3a6c2e9419f833e168426786290c6e29c465b81a70366089c72541b384c21794a1485a1046a0c0c0428748833f069c2d084cf0c5212f41d781b30c6e17941308305061240d4042819e8367069c1d983af097a01c42d08021001e0a045868309206a40640428239099e18a45388cb71ca9069e26784c5034e133c31485a1251613020d3c7ed196e00520cfc5a1046a08e454b81f92645064e00f8009129d061e28880a5033e069ca0583bd004d060e1718d0e82e720fc1b88826829703644234103803a01bc0068071036616742c940dda39e3fc4007803d0202046a06dc0db157a48f456240db8a462b1406d85671585036e56280dd01b6247417282da81d3472420640dd91562734004897505a609ac0818abf01ba1f7455e40dd81ba273445582d3139a040c18980db123a2b1407482ef0006072c5a88e5d0cd60842081cac30ace2b12074c8ab139a0c4c7278ac505de000c16980dd801225d206dcac3158a036c455820d001225d406e89cd003e10e42b38a0b157e4c948f488f081bb036c55e88ab0012) (q (ReplayFast.packedGroup 6 0x316c73581770eba2a7c0f485070b022c720d1c99d00ff266c438895b039a265c3038f7f130215a44ca81a300fe42b44b485e70c81068e06d834913024a9441d407f8a12488439487030192356406d82e7129101de4cd81cf132e068c4ce88ed0b2e15a44ca895b10e214248e587290e0601dc0e485930b1a091c2d681a500fe11844c041c9933a15a44ca893112b617a40e44077839e26748b48569035a24c403b895b132e0bbc7bf8f1706e226020e7c99d039b159c4cd41c99efe42b441a41a38346266a03bc01f1292267447688710ace265c7bf898112b60dc403b81c8834726740d18567132d068e4ce81a3039315a44ca41a58c1a4a520d1c52310ee267447685af0346252443a812f126229120d1c87711da21c48e5917d259101fe4a485230a7a23b44388931035a073403b807f03720e34782419f81aa036440640f384da065c87e86ad0d4e1cf486d8dcd0c7a03ca0c3c01f00bd05a600f82d313d904c60c38482825f28ac5148569145604c42fe812f05de3fda098ca250262185c0b44173868e06549598d028263221c00489511456159c0988a2682d304bc8b541319362492c16987dc825f3dfc5098487093e27d406d8131025e289c385860d06e2221c0b48a250ad228a20b4c3491be904be24380db081210b406a812e826300244a889f501b605a4443412f910e0bbc7bf812f0262284c24f89f50012036c4a88169144e05cc4d88d5f02f30b4c0dc800282e73dfc509812f13ea221c177849f01b600244a88169144e0dc43068487003e05cc270922f2326410c71d8343068a0d2406c842f1402289440d8e491fe105ce09883150c2e007c7bf8a13025e27d444382ef093e036c004895102d2289c1b885fd02e642940bc8f9709c62864a32925d045a17445cf4179803e0e241c38d61013e004c19c8ff116660d4a0b9ca1313ea289c1b8881b01b22e4471d8e3f0eb21b7c271941d06822862098cf7f142604bc4fa8887093e036c004895102d225ec09841698aca23ac5124131910e00244a889b105a60bbc51381b900063974191412f85de221c831916b135226c42f68a27053206e44a8811d85a6000c07cce5d1abe0c8a066c8f7107d032687192c321e5031e26a89aa80ff26948be8fa880d74e4c83f823280d3007c46f813110ed019e567807527f900ae2ff859f0f3e00aa028c569016900ae06685630ad200ac03f8051005202d4033885b1066209c41c8845018e0d1497e87410e120322033c56900a201fc2b180cd00520474035806900ce29f41b88aeb00562fa2034c069157622d438d89d080d301a43438345074a22740e789c280d304bc07c837d13b6151c39b86a9001201a44c940f98b5e14341d280f8825f16bc286874d118e03e697e92b502d21d140a092ec80d715a42b1806706da0334015806b13422352035c11d00a215a42b180cd00ce00a405a807f025e16bc286806b14c61f8c95a8123024a273a035c0510ad2158c06680670052047403f802b00d6002442b801f06da0dc41a28f2d13420b8c07c8743072e34ba0b4c3a5265646b497e412f8012007c5848a7d15a621dc1b8834501b24f4c5758a390c3a09e4978831121ea2bcc9aa411d8012033403f8569150e2a5420585630052014455585af0a1a229c3038971023a27240dc826b0ea904762b4807f00ce158c5238da706da00ac4d040c98cd2121c281406780560324097850300fe158c08e80510b3e125c1c38389004a004c0d28066825f094408ec02b17d20aa2064c5690ac60334035802b00fe014408e85cf025e1f8c3a68169019207120b4c5391ce64c343bd412f823a173c03f859f00a24cb401580c91f810476015807f00a2047409780c91f823f144bc80d31f6d04be035802b025d0476015806b023a04be0648d4a823b014403f85690e9a1f8c06685630b3e174c0bc806b005604740e28f650a720754799411d80fe03342b1859f0ba605e402885690fc61d34097802b0a06125c08e8028825f3d9c7e381d507363cd429c8fb8823b15a43a184e30b5e2c22064c59f0bfe058c0b4816d1d2e396c064906d226a4ada069d365073630aa066c02b1131031e42d882f108901ae028859f0ac601ac1e1864d261101ae0158503022a01ac045cc8d064901ae01585030222045414e810b092e01fc36d9297244e158c2b4802900a2167c34f85df0bfe14ec28385f71ac2022c05c8325016201ac0078ff080d72a2408e80cd026e01ac652821905ae0d1459281731f6d01ae45389711236272425a812f27cd00ae015806b22ea2122052d1750ba501ae01580d300fe0144909859f0bfe01ac2b48563016a2b748c880a517f2174c18d8637130a13ec063801f0346445a063cfa11bae3e647d38fab079a031c46a40a58ad2158c01480d300a201fc01581d30b3e02d456e806b001217fc18f82d1033e0c84918825d1ec604cc05280211511067e270909b0742067c28681c90afa246c4938d17125d072650b8a232856281a035d175005701ac3b0856300a2167c190802b0ba5067e5558b091472216c4a28075024a366a035c05100fe484c2b480b5013201bc421806b001a007400481ab0faa1ef43f5878d0f321de45ca879281a7034c2b1856900a2067a0d2c00924f1067e3f485af0fd505e611e81c881a715a40bc876100a216b400481790b3e158c01480d30bfe) (ReplayFast.packedGroup 6 0x2742161c22f01ba007c16189d10db608bc06e8186858708bc06e8193003e279c0ca8a83043108be00f848705863dfc24f84a105aa0b644ee81a301b626f44e981950692438c117870b102e1cbc29485d70edd0b6616184a105ad0b5616184a105aa0b5e16981a285ab0b0c2b484a1003e278a161c187058607c4169801f093a125c4e8820b05aa23ac4f342d5805605a2161c99d092e082c24e821905a225f4161802b13590b0e2ba89a31ede16f4541425985860b4c00482590593037425081a28067003c01942c3803e276c00f80dd0942275a155c5df05550ade4c589d915f205e445f427d8b160f9a13dc24f0a3109c655a887884b7231c12cc01f13b60b4c4c9425184ca0c8a108c01f12e2229c16989c882d305a44d6420b842219e445d416982d223820fdc08d1fd907be2cb91cb00523a442d981e915c2174a0f6c35d1809049e26e8261126a21242a5812683cb25c4409807511e905c60c881d08207062436240ff9d863abc2a18ebe81c737046f685431bc9028e25080dc81430c54055409989aa4df2037c2510345018603780710142028c7044057865e1cb2011d37b0465006e0138aa327b9003600d8023001a393424990dd24ee0fdc02b837f00c218a427a894d20810186726837f0c3a104c3009009256239543a88cbc80af437472683f70c0242dc1c2862f24c9006e02b801b0926416407e800d0c3a104c300912f088603b431a862f08021eac03091c51f65015e00d8e4d092603f40118bbd272e42bc1978fb3004e010408c401b892603f420985a928d22f241ad84010046003430e8413087e1204a1a832f07ee4cdc1b2801b0c52253427a401b8826180400d91a0808736dc0f2839b03dd008e006802321ae03f424993448047124c31785ef24e6015c314800d0046007c2098601088625e409c8043009a2d1415b8381221250d2026c72b1665010e31790b6801b11842fb800d008649cc9e78e4d092601342b18c48809b15cc1bf916301320b8c6c64043a0b2003413e827b04f209c42f980230c3a104c300849328d2285422181fb0c6a010a006c183001a09ec13e82592076009a006c27b04f2008c6ba804d008e003412d8491163d0036009800d0826111431a83e11979008e011827b04fa040c0718071004e0cdc72640e381fe18040718441210d038e011859d0bee164c037858d01fe09e430e93cf20b2437407190f0820703b407fc59d279639342ce80230bee104c07f83f11fd2163400987f281ff008c13d827d0b3a03fc20080272076285207fc0230bee49dc07f93f9020503fe50a802304f609f493b8627145a06c2011c62721ae03f424981ec80370b8c10580ff02e2008c0078021003618749bc88af07ee49ba105c27d0042006c011841f001e007c2a281110bfe2ccc07a820a858304cc0bf42bf83723d9215dccd724fd037617780dc857314942ea8d14852f0d841b3804705c10a360ca8191122d078e0ca834b051a1ab4357872f03c5030614b80c113050a5e0ca829685671fcc42442ab847200fc6b1405d89124912018c05d00623c7c0ea8d34854730ec7f8429f823604848ca829e823b06e408e40dda39e418c72283250162037214fc5df1b310a7666e857485331a9c8228a84852f0644492429380562cc2128d101025d006600c868d03be076470e424783be0b3a117c22f05de473c31289d30c26277c12389e300a6036c54189bc848f04bc117850922fe3084394873301aa1ac430390fd0f020b4420391cf07a6274c20480da845f26f424f849901b62a0c4e942278c6a12fa108c01f13a90826135875a803b007400681aa83ff1424681819523d507f600f82e5166507d606c816b832a0a441ed816b0d5d038e07680e30aa2458c40841d183a2233a098d3f9026107c6142821883db145c28e403385d200ca0f0c2e30fad018620e806083a70264a2641d191c241443c487f911c23dfc17783e9161e12844d488b9110217a446c86db1166102482684d509960c9418f88a5118a4764185823f09c6412413388890b7e23744fc8e8c839f22740e784a11125073e004886b113a418c43d826b0c160bbc7bf89a90302225c44d8569034a224c7b783c121a6102436d888e839312c40158526835300ac53641a5834a007c4df800912ba0b4c44a41a5834a27dc0e4890d0012257453a8439137e4cfc53a8a65094206944fb862b14ea17f453981c9121a00244ae8a650b62290435386b30d5a1a6421c89bf04d6182c2b38a6f112a06e46e882ab061606a43398824839329d417781d0834b0694004895c834b29cc1428a750bfa07240e789bf05ca06940e881ad180624dc53241d19ede29ca0e7c29f14ea0bc40e6c2ef278107264128a75039243f4353826d039a26fc359830d14e6159c5378999112907365329063090e0b946e791fb14961dbc0c041c9850a07244868dd1112907260d2818f14e6098405c8e6b112a177c9c982ef081906960c78a7305ca22542b38191121a03a613080b91cd6177c074419fa47627920bbc1a30ad2158c4f288d10052061c307826b037242ec18582ab0d6a1ae4363873b02ee14e473581e9179e04bc24192c9163905de13085630ad2279401488d10372061c85d8ba70346158c2b4802913ca183c46881b904d60c2c15586b50e7e1aa40bb8051109d05de8f3938325ee067c06d818f15ee))))) (q (q (q (ReplayFast.packedGroup 6 0x16403986330c620fbc2ff85fd0c021bca0d9cc07042630ba02ccc05042630b2021c0430bfa00f4a0388d08087010c07e8059008602642ee85e505960c6c9604059808603f402c81b300860b8c600864d16a5016602185ff0bfa180c02c81b305c6045c6008cc720f906ce2ff85fd0c06331c2de41a98c6618c46c941a586920192021d2f901321784130825d04ca306c2e78043106e0e04055404380ca17fc30181ad013217f430089b306ee1574008802506ce16f402141818bfa06ca04dcc59072a315204cc5ff00ef17f42b8406580ca028c03280770ace29aa03bca6700ca0b7c00481a50a12019403b8099030201fa04cc1cf034a06540d28099039e00f496281ff0e661ac487e809b00c90266051806480ef019406e80990352128403b41a9834a026415381cf07824b140ff87330d6243f403280dd0942026e09784391379026625881ed04c2026417092f303ed026603281cf007a478406e8487079217f42a590e901321d2c04d80db025e06a4411906100fd0b86032873901b907de0d2826103da01940e78907007a03740fb807f137a408c21c812e823b14f408e42a7807a073a0d4ca3f099e297a0c0c06501ba125424d81a9030107de250806483e300f499286a721b605ba0f6c06509620bbc49941a980ca0374243800912aa257c4ab411f96aa0fe428b8d6080cb12c408f8f2d03ee29b40d481a5039e06544e1826b03da168c305811f0c560194531898514a2102c938802909e229f4285931083db06a40d289131386182c0328a630012258c135819703da29f428581f1148e1f8c22f818105c229441538a6c85c3142c2058fba83e306a40d2891303da29f4285800912c6065c4e1826b0c16047c0328a63123e39fc52888270816036432741ed835206940048963032e270c13581cf03e2290c098c6ad0e5e1a640f7411f8262047c13b8912823f27f40048963023e06a40d2819705d904c60d486cc80cb07dc098891305c20bac0d2819705e629b400a80650de60d840f682f5a26a4b64243911a80cb005430080650d6d0bce098891305d606940cb8285023e27f43668a6d01e629f492d81ad05c63002175c2e109a218a453842e18352209c170801f0262244c0d2819705d627f4176d0fd01e61ab453e872f0d3207bc0e742eb9e5a0b860988913034a065c4e186cd04d6005452381f125ee1ab4397869922ba07a40e791cb00523a441878a7c826304c401e889c826304c40fbc00912c504c6098817704ee1b32098c13114fa05dc0d282e1148e168c0fb86ef1fbe2944379882711ca036439887330e1a1ac4924413185c204c4278857085c3005417081770d9a27f4004896304da007c53e81a5061e2272170cd3314d907de0fb84e914d907de0fb85e514fe168c130879f187107de53f800912c607c400a85a303021ee40bb82610dde30e452886f306c2132c275879f0812314c0fb83111386141449487cd104d07de18188a303ed0b6e13f91fc85b32ca442e8fd10edd0b5e21d84a285ab24c4169c1a321fa04ba14bc809052d098e131940085874824251417784c242940bb42af8bbe02e20bbc02b001205da151cadf014600a214fc3c3190e038212cc35700c5095e11d8113085d024626a809084871694899422f8a2e195a10ccbad053907769638be30da906be383850f035d076e111832483930d2c0ca803d03c6175c2ec852b258634520c9d0db208a049422490aa831b064462b411f803e258c0e486cc80bf234401ec18d023e002402f803d099641344d6418d823e002402f899a80d70bfc88e405f8012047c0c6805f059215c202fc18d05a2017c7b781ac80bf0b442b3811f0f3200f402f8d77077636aa02fc11f00be01ac47a818d0b7a08644d1803d0c520b4443b8dfb0e52436c0b78953002a08441a38193064a1b6c26585d106c220a2035c01f05a2090c13085a3017201ac2ef81dc8327047c4ce418d8012047c01581a280bf0634051805e831b017c08f800900fd017e02f8192823f017c142803d01ba0b4c00f8f7f0242128406d811f11f2278c0c882d3003e26f44e9862901ba121c2b389df227606344e280152616492c3b78816831b18241a28f7720861c2c31d86e90e76076c12b411f81ba128409080db05a6007c4de8f7f13a60a140c689c51eee1c2c39789e30ace05dc4ef8b7313b9017e142816905a6007c02f8afb11f9017e00f828500be0b4c00f89ed03220a1401589e7023e274410c83490d2a4b9c541868f0e3e082a090c49f01b9047e231801f0db6017a01ec22f01ba0a8c169899d045e0374090820b05460b4c10c82af12fa122412c82c310261844207801f05a20a7c06a87570e0a1c44271845d01ee047c01e91d91fe10abe36d82ae85870a8c11782d30585048611780dd05460b4c0908813058719cc0d14121824208bc4a682ae82430a8c11780dd04220b4c10c82c312fa0d1409d82d1055e04841b082f703ca062c0d685bd1b650b0e39082af85ae0a8e11780dd003e017c1178503045e0374151820b09da037400f82d10f4236ac00f89ec82430b4438f802b0962140c27682af0242047c6d084770db650b411d42af863e0c9411f80b109c90a8e11782af0a060b0c157822f05a20b54226801f0ce6037440c829f1c8a00f415142af845e037415742d581ba007c02f80dd003e00ac25884890db6) (ReplayFast.packedGroup 6 0x2bfc0cb90fd0d5a1cbc34c807b01e62c2203dc02b15fe24bc0f788c680ef01dc585807f00f601dc04c8aff15ee01dc4228abb014a24bc0cb80b1834a1a0a052c077108a03644ed80090b46098412d93830d5a1abc397870d05722a5469186d519ee2c2204dc34b2896345204cc07f00f601dc4ed8aff01322bfc4638af719be4f94584409980ee276c004892f032e096c46392f70d5a1cbc34c81971d6a07bc584407f80ee2c2c03b804080f700244c9807781ba12840908f7f00ca002403f884113ae036c56b826b01b2017438786b1051600f445e40438a962c22020c02b15ed00be021802f0c6201dc02085df047101dea0480428083010c2ef804300ee043c084811500ca18cc2fe860102b6010403d809917ba2de460581430f1e19da04cc5ff0bfa180c2de407b805e2e2c5c782150001010603280430bfe17742fe86010c06178c49f89230b820d245ce8b97091201043b28481124d01de017832480874be4032804300ee01ec021806500ee0e5c1cf8c7680f700bc31885d30dce500a03bc04300ca4be401786310ba62d8c1c9839916ba1b9c5ac404380ca010c5b3809916ba01dc5ac838d16c501de0218b6700ee17fc30081c300f62ce42348101021a03da03dc181008701dc01785ff0c02010c1fb807b0132312c6368361240a0cbc5bd83c9170a202404d82cf1815026603b92f9005e18c423282a90ba501ee0218065073601dc97c802f0c62174c64484650551010e0328043284e01942ff860106c206ca021c0650086509c0d980648087026463c860100ee17f402184a308d22ecc0af8bec808700bc62086010bfe01945f680a518e60cc49ff817510122e045cc807b0286077c02140a580ee2fb463b92f9005e18c42e985ff0c02070c31983ed07920e8c2018c450dfa0c9c3768161074e0ea462e84a50aee2f8c0528da5026611a45e88165176502662ff86010c6218cc1f6806525f200bc1ca80990daa02c46228c81004a0c9c0d480b3181106a62ff86031a6d02ce5f9802f188e0f2403b81df27420584328865918c61b4c3518be3049a0ea4129886f0aee081461a40b197e600bc03b93ff01662f8c0b08c62813318042ff8065072a0f240178c470132320419893ff10122e0c1238c08813300bc97c86310ba617fc30081c30c660fb41d183eb013201dc1fd92f90c66178c2dd84f5015600540418fbc813715740584077835201dc0e7844d01362ce45b381d516a62a840838b3483ab026c03b8b39035204345b3409b805e4be431885d300ee073c0ea844d03520764644846d021a041c032809b15422e6a0ecc065005e4be431885d300ee073c0ea844d035217742f1839507360764373837b08f62e640868aa101350766636846d036507565db87d100ca1b9c1cd8bb0839f06a497c802f0c62174c31985fd0c020aa40ea81cf16cd075603286330bfa180471481cf8a02128a0d9cc6918d60e545ac40f7803e2d4a03bc0f725f200bc31885d30bfe17f403b87d1034f15542b84077a5f200bc31885d30b5a17fc2fe860300ee063c0d68e550366082c0e78d1d0bfa17fc5738603130e00bc31986310bc62bac81185c5131e285c1d181e9034e130411a8133011a1d0a0e7c5fd117506ce01792f90c62174c30185ff00ee34dc4e581ad041a092c0d485fd0c0205b46458b6b189a31ec611839503b2146c352854103aa257c45a4077a5f200bc31885d30bfe17f430181b300ee02c42ab91c90abe08cc2de8c0d08b2301a03bc5ff039e01da0eac5ff0bfa235a0e7c02f0c62174c2ff85fd0b66019446b85fd0c0222d440288de83674be401786310ba617f404c8557016222ea0d4c6330bba17f430085e3090e13f40d480f708fe36e20d4c1cf0c66121c27e85fd0c022edc0d481b31735073e319848709fa066c59c81cf03522cd20e7c5fd0c0206ce33b844d1b7106a6017908e83370e7c032418182be2cfa058c0b103022d0c0ec8bfa8303077c1b540b1805e2d3c5ff81d5182501ee9f88c0880b30e540324043805e31041668b80805f00bc2ff85fd0c0615d413081ad039e17fc30181ad0bfa02c464685df03520162017c043005e18cc2ff85fd0c0218c4301857504c206b40c08d6506c2016602c85bd286d016602c85fd123500be02c80650bfe17f43008603033631dc9568361079215d413081ad180e06cc017807a833701942ff85fd0c060e542ba8261035a066a02cc5ff0c0608340d680590bfe17f430081ed016232342ef81a90de62dfa0f6c20d00b206cc2ff85fd0c06073e2de8b428367019402186330bfe1804318818117060e541cd8b8116fe35941b041818bfe17f42ba85cf0c0606040cdc5bd1811060603285ff0bfa180c1ca839b073e06042de8c06830302bc02186330bfa18043188b55240a0f946368093251a128c0098d7c80b3016410680430c6617fc2fe86010c0614146dc85bd181501662ff85fd0aea15c4106805900e6010c30086030946066c0c080430c6617842ee801f2726140418f8265045e013c32a419b8bfa180402184a30c6617fc30181130a02056c0cd83610b7a1bcc602419b8bfe17f42ba85cf0ae2010c31985e10bba179430086311aca0fbc1f58561038619943f8819b056a0c1202cc633008618c403985ff0c0201641b08d650366019464681cf072a30d41098c08839f2d2c1098b4280b3)) (q (ReplayFast.packedGroup 6 0x28bc42a82cd159a036402e8041024a102c06382cb0c7e1db202ecb1300ba2eec573405d818e215400a82cd159a03640038a2f26ba00ce357870d00ba019200ac0091345001e16380070c561f9c0f089e7002a09cc48a80330f0a0ba446b87870efe03ac01e945b02fa000c01381b90409005600380410fce268c0b3885516260b3c00a8ccd16520ab43b0832082cf092c58940159346134c26a8acd08162b3400381e113ce031c16a40078c560b3c49f80071e5a279c5898015165206cc0e684d7154a215446b81671346162443982ad0d5a09ec1904007859e001c42a824b01e1001e166800713460b1c79d862b159a03645898b291e5a031c0e689e70532479a16ec48900c90b3636d8b12800f0b1c1678273122a1e143c3800701d631d2163cb13002b1b6c1678b29018e005456681d310aa2eec573806500121bcc2c484890f92268a15cc5a101e5074e58982b90c52092c51781d316510ae60408b1284af035425d424b922a268c0408221127e279c46b88730d5e1c341668b288443092c00f84d7127e095c09381fd1ad628bc3138b270f760ae416e89a30b1206b446b822117fa093c8488320857317cc313801f058e30a20e9c1cd03a5095e3168b29039a074c7968a2e849709dc59440c7807a235a040c08105722ca2021cd4d0085020612584d71652095c2d190bb04c2428c0638087010226bc9968ff11679074e17882df04ca42940e942df927e0bc43f38bf11926048c91384eb206e028418589e727321b24355800911ae21cc4d14205840a00a2167c62b16262ca40fb88550c560b3c5668b13056e2ca446b8f2d02661c9401e89e70996268c020840b05ab1bcc49442cf8c562c4ca2c8b28855b0c444f3826b0c160c2c315893f1626073446b8aa5007a21cc35386af0d6619c438682ad059a215416786db15990b3e0af8e06859b18ac0e68aa5262e2b340328f770e3e2b9a165c0d91c6d0ae62d1822e856f16a426a80f2856b27ac1868a38854f3e347c384a71d6d0a6e0cb8290841f33f41078d1e835f33942538d3a805f00bc0d74023805e008a01dc02f00750a0e017903284bb00bc141425b805e23ca12bc02f254d094e0179086849700bc8f24247805e46aa11dc02f0dbd08e6017900e846700bc3cf422f805e519210ac02f0db902fe01780be842700bc3444205805e2a020ffc02f0a4107f601791c083f700bc96c41f7805e170a0f6c02f17c9077e0178d4683b700bca1f41d9805e1ffa0eac02f1355073e01788e6839b00bc2d841b3805e152a0d4c02f27c50606017939482eb00bc9ec4161805e38320acc02f2269050e0178c64826700bc4054127805e48c2084c02f067503de017900881e700bc31b40c9805e17ea059c02f105902961ac946900ca40a45aa8256811b133c020407784760192021c02f09ae47942d480a503f6383404693a9257243e40d893588083010401e80c8808301dc02080430242036a021c0430166032603b88bc808701dc02189d6816702cc0328345084e0f24004804100860bbc19280c906c203cc1308567035a03e415b85491e2903ce03b8af4819301dc02080430aca03e400181b915e101de020905100ed02ce020807720a202cc0208043039902ce0178077105a2a32021c077008201ec059843905ca03241d58325231a486402140c9808202cc2b48af4816702cc29e8077008201ec00480650ade4c2c064898b12ce0d1c87987310e1a03cc4b990251efe25fa079c065001203244c580b3008201dc03d853d0ade4c2c4b390f30e661ac421c801f1b9e31f416a40c9808201dc03d80b30a7a15bc985843901e6286c4ff80c91412373c09740c9808210e4059806501923dfc50840f3808201dc03d80b30a7a15bc98580dd090e007c03280f3151e03dc87e86af0e1a042455b8f7f15b104260208dcf15dd03de45f80b30a7a01042b782e5031e064407b892a81e7010403b807b016614f42b7930b05ca007c03280f311420d1c530818f10c203de73581db017103ce059801f032a11f2059c077008201ec21c8009003e02cc07990e926162c1c57e89911442408c0e840f3808202cc21c8009003e019407b856715f2263450e88c101e62a4207bc041016610e4004801f00ca2bf44c88a2103a22a4c079c1951a2102ce02085690aca2c0a03dc0dd03fa4c5483c4043815e324a020c00904b6010c0208aff0012264c0ca88c6808700bc0218009132601ec54a804115fe01dc0328347161602cc511826d02b22c248f28af6816700bc315804300ee170c57b404395ee24bc0598a23161600bc03b84d70012264c0208aff01ee03cc02140f78012096a059cb0b005e01dc02082f515fd02661a3806480830104585407b96160264017807b144602cc4ed826f1616168403b84dd0a963f74584850b018e24bc0b786c90e4e01940048993032e0dbc8c78aba818f00bc09340b3805e2c2c2d0807709ba18dc059892f011a09848519376816700bc03b84dd1616152c58485a10c6e007c03d8a2303d604d44c9829b05ba30a203dc02f00ee3f0c4cf8afe80ef01dc03d40a5805e031a03bc009014a068c052812100ca01dc06e84870872007c42080db15ea04bc2b48bdf15dd02961f4807680f701ec585827700ed02660208afe80ff144417182511ad2376203dcb0b125e00244c98077003e3cb45118af70056) (q (ReplayFast.packedGroup 6 0x121c01581fb025a001c24a82c080e703547f6805d09ae0554913804d064a0c8412581cd01260b8c840402fa44e035426b8155009a0c940868fed00ba0c8412581cd036600ac7b886db0042003c067812900e6024c04f908105820b9491281ff005e16f4042424b805618b483890fb2222199c7718cd30ba5013626b81551ee23f841f9824b0c5641c409c800f063647fc00f804c8497135c0aa8673090e3dc47f0827704ca00ac02e8fed039a024c00782ab03f6128400340ad864a03cc057822d0159086e7d284a71d750586003819502c216f2033c02b11a1012e1088569005214442cf802b049605dc05a8279001e004c361804b024e08d40469173168e019c3fd8a0304e20002033cb470a22003c8b9864704361d7401f899d00ce0a0c54389c9106606e406c8cb1059a38c2141c0c71589019e4f281b91c5e019c6df421b8a720a0c10d8938850727940dc8e1d1b5a019e2e08067109d012e009800f0ad6012c51e42798a2205dc14182970526167c0048127046a09e45da8d6c850705dc3138f9f050608d404682e120421d74004894a85c315a49fc85110422092c0bb80b50c4e3e7c5f08283011a2d1c11a82010b9e191c014802b004e00248498321237e23444f281b91b16213a125c61d04950b7e4b8802b0132001a16ac00711ea21e42de81ee85a7058447a8813258e25c44d6802b000e1404281823309a6121c4be8c6f0cd21c2c39786f51e820e8c1d288771aee00a48e5887880cb0e3403242cf87260192166c39100c9016e02d806485970e7403242c786e20192162c4a509bd0b0625284f8856b129421242af894a13d2156c4a507890aae252906c826f129409b40418986010214cc4c700810a5e1db804085270ef4020427b8766010213cc4b9008109de275804084e712f4020426389d20102096c12d008109362108040848b108c020424389a2010211ac4cd008108ce26580408423106c020420d8c5201020f3c01f05a5078e00f888283bb00f40f141c7807a408a0c6c03d0319071601e82c4836300f40f341a789b2090a0b9c03d148505b627b91cd09e9019e106806682c3008c4d6412b975a01a208cc9710422479a087cee70c463bca055c8ad223d029e136826b136d021603283610f46398c0af8ec880ab4b9c995852b0e1e175c97d402384c247840118055056e42ec851808503b9015685d817701621bcc011805d0b4608cc00482610ba6093419280551cd608d402281b11caa0b04433405584c2168c2e985ad02ee001c0f485831a3a01a2011c26100460c942d1832102ee02c4040816106c202e403285d31976043c02a8571021a15541a8816d0389008e05c80b1001205dc00382610b46029c3798361166e03cc26f85d3021e16b42b884a30b66154c20d80691232008a053c0ab0162002413081770b460a5c01280131a6e478c053826322be174c099916c815702e40328177000e02ac1a480b1158902e600481770b46091415740ab82ee478413085a3017202142e985710b7616e405540b98b462cdc07984cf001209840bb8235017234dc2e983e704fa2b22087c5d3034e01da058c2770162516485d82612146177c0e340b18dde09840bb85a32176174c12685710aaa02c40998318816343c400482ab09b201940589321038a10ec220939702020462058c41309264b32039c12b008101a658e806916620984004887700e628e4058804100ba216c9fb810f0db633e2087c125157238da039c06900e62c74004887700d218ac15b8aab02e6237c13c810f000d05ce3158069163a5164598410f82ee2cc2058cb3100d2168c1198b1c80e7017458e4069821e05cc0398b1d00d2010464d80b0821f2c74a2180b1928a002443b8273000e065c039885b01622b4a034c00910ee25141398007032e05cc51c806921fa1a9c8228073163a216c09290e10c7e12ac36d87b680d300240344073963a01cc598800910ee25141398007032e05cc51c87eb09ae005487e90e10d5a377c091872f049e043c555827b11bd043e190903103b901ce598800910ee25141398007032e05cc51c830b056a007c87e86ad0e5e1a6446f81ad163a0c84127821f00e63fb413d831f021e2aac51881cc84f715ec0324173801205ca139c293163905ce58e8293166209cc42d88df000e21dc4a28b1d0c560734555807502e6019213ccad319f207220b9c173068e27ac76692da84e7001c58e8089a776022212bce7f133e001a125c62b04f2032210ac4d50429005e9c981cb1abe005a122c5df0c9a00fc889422f80562672114c83d01b22ac2110c4d5024d0816040816083ef1dcc02041d3a28a01020b3c4dd0429055e1178040828b130402040eb8fbe0102063c34500c902060e380810bbe18bc31686270c564d6487c8156810318bc2f9917b010208a459581568103071c31790a5282e14c202ed051262e020402186f301024c5c02183610012414402e85748103019498b84d70b4e0a840a28c71024e463404385df010214dc1b18fe71682125c6be4081803e0b8c026405d83ee09142ef8b36802b005401e80070ce6121c0fd88e0802b0b4400f93c0800f031c589805d000e4c5c56640079626017426b8007145e08844f3830d002a02040e9804104da102c075904b1652048c0d981550f76095a075cb1300ba074c26b84e1199a3cea02ec015000e) (ReplayFast.packedGroup 6 0x24e0d2852c806f08cc01d400d81ee00dc00684630359003608d80c308c600dc00386db01de030c231803700461b6c003800d01260b4409a8159123e041408180688127024c36d80c30046124c2318037000e00340bb817f026a3c740ac82cf28d2168478b8c8d0d0905fe36d817e82ef024c36d849302ee05fe01e80c311a105de78e819b19f505660618a9e826b04d44f24103818600dc2b880230b2e0a7435085b30206174a09ac09903460aec49c40938186024c2498134820b2674053920a81df267458f819701db008c49c4093818600dc003905901264f3c50a80ef01da03dc04b884f1272267454f80991a1103de01b80c3016215d2049c0090686030c82c8037000e1b6c42780931272267454f819720cd024e06180b1163d015e0498818806f030c01b80f70012003401b91df0b3e158c9c2849302ee030c02b8539127227944688029037226740c888730d5a1a2c0d88f0703363c1202bca15006f00dc02b8539219100de01b81050926015c2cf841304b2158c6b5934e806f030c2498057006d041602b8105219214d4093411b8186314202bc00d082618d4220843d00ae046c12480630bee14540ac82b11f6505668378cbc8237136c11a815902da046c26980c302ee2c7a0acc057020b041400693c080af0034061843d268a056426c823509a6104c2b98619121e11fc68983810376015a0acc4410c6a14ec11a84db02ee056408d816d80424e940bf4159888218d429d84db09b205dc0c7823509a6035408d81a1133a24e454f884f01fa01d43578671028e0494097411b81de230a07ec291051e00f4135888281ef477c58f40c38922037202bc2af046a05b2006d0dd1c9a0fdc0c1800d21920abc11a400d8926015c0c190dd1c9a0fdc82c81e1222a0b8c07e93d506be0d5c08d800d219611040b6400d80ae002430e800d0826189c65f80f7035501ce7c48d31059a3e4a02bc00908c200340d6807300ae08d426d861d08260784a1081371f9a11fc061843b142901ce02b84d9001a136c039920f27b62852039c05709b6134c427805709a605640038073032e26720acc00d127101ce02b84d9001a08d40ac92f1003e01cc66d4159803e04941718ea080af0b9c0cc90c90926393402b8135929a06f2095d3ed00d1039e12681448113013c2cc805280e3207406c8a0e80a7014c31581fd163d014e05a804f809e02cc0278007025602241428f2d13ca01c402988ef030e0aea044c04f122a2672038cb1f009f1c7c044807109ae06cc796856d0a2e039c2f6827f033a489c02782c081cf035c0ac81350112135c0d9856d0a2e01c4073922709ae06cc16090cd07f62a64742859482df0b1c22d413d804e080419e859302530fd492c40e789ae18ac079922720de0c2431580d7011201c416d858509ae05543b5921d0a0a027c160876708ce0322038c4d7025a04a407382db00e241bc1848587053209146bf8be680e304b416d84d701ce17e4140829900e21dac0134089800e035c044413581ae166c12b412b81ae251c09584d70c5607f406b859f03660224003412b81ae24e2030c62b03fa346c03080f0825318ac086c24301e5039e12682930531035e02e8023163d033e10d8f9a80fb115403e8000815f083411980f2815300240028233147609bc18680a911c2138427f82d3090e06443b78aec81533cdc57689ad05ba10244da8a3b085a0b643828fcf21b6190c9de816f0b5a07a4095407d80fa2172049c8fd00ea2722042c0a7051501f64a38075155901ce4818075140d01360d281be808f32d41668e3a8027364403440058db6028c002804701b2004c56a40478012028c00989ac800b0014051801310b900ee1318ccc80271b6c0028009014600bc01e802b0046001c2de85c1035a004c4a683610de63ca42968f150e621ccc17186f70d361ac405492f7102625f40f2897101ae0f5410f8db3043a50942ef81e9041d00be13887fa8027125c24380090056028c01181ad000a1b6c2e085bd000e004c01e81cd06c21bcc78a802f05c602a2017c2bb0a5a25f46ae8986802700bc0098005213a179c06a8b0f17122172017c0090056004c002909d0bce1b6c06a8b0f0046001c5c4802f0b81004e2f38013005600242ef8b0f004606b42de8a30805f189c034862b103a04d440940138bbe001484e88850bce281409e8b0f10b9001626b850101aa3fb400280af0642027c04e867309ae055424b90a51821001606a80050ce6135c0aa8fed0db6004c828812300ba135c2ef802f015a0c6c24b90a5205601747b88be304320024270803b04ee0f744d6894713da12ac38e918911c100ee034800923da26b44a38a3b031a2382017c62721f644440f98b01167a15e40344013a0a2001406a84d702aa3fb4339805d0642099c54c8d730482303c127831f05a2125c174897b00260b04139802f0bd2165401d89ad128e0644470403b80d226b44a38185147500be02e8267048208f454c825d005e15842b9402f83fa00bc0628574805f0174115852f0b55004e160812c800b135c0d9802b00ba03547f68155244e013419283210496073401d8f710db619cc243802f00e600440098047282e01f400290cb17c6414c034800703f60aac13180e70de635f42de8f271a860164791407381aa3fb402e84d702aa489c026832104960734049809f00e6)))) (q (q (ReplayFast.packedGroup 6 0x540d685bd000a00842d084d5005e2e34079402f82262532010c013005600240118015035a16f4003800505a21bcc1b08e2327b636cc46981e502d6280a00ac0090026008c01081ad005e004c0118037009600540158f2d13ca04742b18028805f00840048013004600e422a802b006e063c01786a712722b144688e41109e00f40199331025e010c14b8b4719222a7a019c93900d209540198e32807300840048013004602d40d640378026002411780130012008401181ac8043002401c899d007200dc00980230042064449c4021806e00f40098c030076008426e82b88043004c01d85a1007200dc01e800900462b144278e411c4200846d880411d8e04fc8b88ea08083012c093808d12ca19d478f4021a18e15fc4b69431252210340108230807700e401b803d0012004c011803b12722b1454f884f1c8201d4667403b802601440098039153e2b140448037007a008c00381c9069603541928f1504ca0a940554039806e0024009802b02c200e4020871f0076010401b8009002600ac0b0803d0046125c4a6818b03ca36c2020c039006e00f400480130056058460180051c42001c0208987009a01a42cb81fd2126204c0298c6f06d23c52029c0130b2e00240158161000e08844a982dd0126040a026c039001200dc009802b02c200f40028041130e102401188f5000e15dc65689710b4208844a98f0f1eb23c3412781b50645010600480130056058401dc02b000e00140264039806e0024009802b02c200f40028023000e25f4491829b0d5a1cbc01c8eb500d100e601580070046248c002803d02620a6a01bc013006e019c4688013004600242de8007002a012c44588b510f200140d2901e806f005445a80090026008c243806711a2001443c804b111609b400385bd0136229c4a688d0802b002443c8013004622d445d88d1005600142de801505ba00da00ac02b004621a426b8325009e00540d9824f111606140344037881221e43fd842d0ede1c3c13586b103c60a42019c1eb025d004e58f801315aa001426a8009135a00dc04885a5128e088451d803b178e0eac913902f1fba01a46b585f3041a07ac0b4803327a612ec5768343061613b435d813920ea00e201dc5a5044228ec0488947001226b426a800515aa2174020801f0076010c382905f0ead00ee4f6885d128e2b5401d80a8808316941108a3b0122251c26a800522021a9c86d803315da010c02a821104c601a4a0880408087436c2058125032604aa019c0050066440201bc013001226b426a8ad5000e00dc021885d00a628ec11081d50b363f4403481a51001014e5768007135a05a4204800522021abc38681a50861010e00389ad000a010c06b801502ce251c7e88a3b00d207ac0c29121097500de0038009135a13540028ad500a628ec01b9227002a098c0d293d2806f00244d68ad509aa014c51d826d000e217401b820d04c60adc0d280f71fa2121c5b7403795aa13540298a3b0012102c01b84e1199900de42e89ad000a05a43b640138012046c58f800515aa2ab44d6801300ba169c42e8169015e102c06380cf125200da009c0130bae17544a389ad163e001456a8aad11c205cc357870d018e10c2009c947135a05c44d6801304da09ac01bca3b1e5a27b2009caad15aa251c4d6811b163e001414786a70d5e4114338813315da012c01b8a3b081638ac3c0885d0c722f1c009413388121824325411b963e001c0028aad15aa23840e480091359024e6bb83a3052e0494816871d0e4e024a08cd3bd005241ac0344103800e06943048029058e139c82140f7842201040a28fcd275d01562888627052e07dc5f083cf1062062402a40d181a20ad2038c42d187a01ba017c071003e00f401780fc80e343f4038829081af076412b40cf818e4f4a044c08901ae03c2061c0cf054e034c1da4073818601ca07ac0cf076a01647cb8eb9094e3e42077c4e30545030e0618d2b00b23e12061c06501a634b2023c0471c7101f6011857280ab084407a40538096094c034862b0542001c00282b702660034666826304ea102c914404b8096014c04480f10c6a30ca025c07d009601542d0822080ab01f4025802b000e07840778285001a001401b805513922a1c08c840b0d5a1a9c3979305018600a202ac0050056001c0068055124607244344055800a001c006819701ee09ac4e8834b00a903de0038197000a003404d828f10722b3c3578671029205740a3409b86960a3c97386af0e1a026a025c0f7001a18ac07781e100fa0a14562804b14e2001c2de93f50205012e07b800d058a012a081c0fd0d5a1abc397870d01362a7a025c00d158a03dc07781e100fa27941358939109e234454f80d910e6077435680070e76158c014804b033e151c03440f781de003431581e100fa279415c808d27ea0316142884f01b6061c20591e719c624a4356868b034a24e446882cb000e06440d88563033d01f60f089ed163e182c0068ad5006e102c077826b10ba498c142862b00fa01a40b491e712521a9c325850b000e03140638aac80fb003456a8b1f006e102c0f089ed01de0854556826b10ba2b54931828502d2074449481dd0686001c3ae8b4700f903be004862b001a23d4409897d135a26740158005039a00dc4b882df26561c2c39786990dea3d041d282d500d1030e2b180070b7a) (q (ReplayFast.packedGroup 6 0x3d2014c0010aca0c940068a990052007c0398f7f071100a63ae8001014603c49e040279a6a058c67640219dde057c740401180e600448b480c2801f00040078f7f01ca045c88f84390201005e00b81af00b239f40b28ebc802f034c0328d45094e339a009c001063e0c9411f820521d2028c10380b31aae3dfc26e800d00122a641338e931fc6515404180df04b60aac0d680130ade13dc239802704f6039a009c001014602cc9e0400d8002003426e930b00f6004a008d19300e5003600680011efe028c19285d1002200f445b401180023dbc7bf80a30ad2055c00481ad002a0d8433a802f0fa6030478f80db2606214a006cf6f000200242b481ad089a00541b0856701460c9413285d10b9e00843158061087203c400b810d023e19d4006803d0fa60044271800a8023000400e80dd0222042c6f78287138d003600080a301ba121c004800300e60034017810b002239dc0af810e8043000419285d12072028c0048569035a0374310844d002a0d842b393c1003e01ec08680210056406c155802300e600bc11d87d3019600a2017c1ad12623c52015c01f057a070411d80728053113433a901b0556008c08b84e30061008e2ef92ee8043000400f832504ca40e42b380dd07120284039811123a1007600080090591004e00082ef0c5a004a00cc0a30001005609080008027000437c93c0802319d4032854301de3e92006cf8f1f4e01947cc400b801635046a980651a95002e00580d300b23eda005cfbf059a3f12003c0010c26042415a82388003000436d8b1f00160044000800d016200542b1891f0026186c33d8069000e23444ce81c7025d004e076800b00020054008891f003201a46bb83a3052e004c20780231339006600080b10022002c00a85630b7a001c48f88d1007a041200ac011002a0004058801d0112006426d81b30b7a01a40038dfb0e661ac40f3401d953e00540038011000202c42de801901da02642968733133a00bc35892db1d9a079a00cc011000202c400a800711a200f409a8a9e802b158c005401380020034572400b80fa15c40088001001a004c015800b003241d41c388d1007a005421f8113022201ca00ac0110ae2004c01580010032007400580510052167c461801502fa01244a590d5001a41d41c38033053e193404e809f245e174c8b885c901d600845b440338a7201da014c019002215c40008013001a41d41c3859f09b20d646c380770ae200041ac80130b3e0064008801d001613646c3894b001a41d41c38029086e00cc1638b3b03be187c00f80a480670044000800d0416029200cc571002600ac000800d00320b0c8684019802615c400080b5001a167c12c8387001600ac01493db15ca0b1c008893911a226740c8802f1b69002e00085710026167c005820d046a03ca005c00b002615c400080190066111c0704033800200342b88013005619d44b2859f001609641c38ca900a200a490788d1007a00cc1718029270a00d46e081b913c900d6000800d019a015c16382be803300040068571002600ac33a89650b3e002c12c8387195201440148019241e0b5c468803d006604545a480f2806700040068f971baa0b1c0664019800215c4009802b0b3e002c12c8ca900a21d741568add0031002e00880130ae200042cf802b005200340c79075003a252c29c8533070e074c00586270066247c7968127027a187c01f8077133a000400689650c0e121c21a80c904d2017c14486a70e222b94163941a8067002c000800d0ae2004c015853903a619d44b2801120ea0e1c299894b031e01442cf8029026e4cc41d1802109b244fc2258d87080e17e424384a90e3a1aac3898033006a46942db81a7008a023c01b801f05c601ca01bc7f7014e278412840358ae2004c2cf853302f60004006801120ea0e1c29c801d031e0144014910b02fa09f43628b6101c603fc03f8f5308f2029c07e817302821fea019c001001a05bc4c34023800200344b284a90e3a1aac053817311a1008609492591ca200d2005c0010ae2004c015853903a6004483a805100160ab476f801980d20004006867512ca00bc0eb8a9e802b049c0b6823480273144000401188c6000600880210002022400a82e3014e004c011893911a206440b986ad0e5e1a6400c8069016a07bc0034019811227940f8812e8003008400a80090026008c00080d505c611540088939158a006446893db153e00bc0c881c9000e4a5c2b181cb033e36b2008c00900422672000c009004238d40008011003300240098023002a0b44010899d0b4200640468127010a1a9c86d86b312722344010801313ca04bc0e281f10231006600980090042267401180c513c900461718014800300dc01980090026008c010801505a22674017801100024d248dc8edf06420c2c1888f3713ca08240db801911a100de00480211c6a004c011804b00230084009802312722b1454f802f0002483c8dc8097012a3b7c008809d0406031c23540338042002471a402f9272213c03a8a9e8043004c015802f009e0082017c013005600240118015035a16f4002802109ae00bc15c894d02262e32017c0210026135c0d9802b0012008c00a81ad0b7a0014168802f171a3fb40aa81fd2692048c05e85d1244e0c8400c8cd502ea156c05f402f8042005408986728043004c01580090046) (ReplayFast.packedGroup 5 0x240d68e55178a34dc05c8df1056600140234003807a003c003801d001200540ca856f002200640d68e55178a02e41308df11c7234ac1dc8f7b005a12dc0014019800200f400e81950022003c7bf8f150eb23c5c78d8059011633ea008c00101ba0d0c04c81a50022005c08885df02163b1c7108db1016e398200bccfb01a63c6a009c00f01d10046007856f001206b469b80b9056601ca007c001000e007400a85670aca074401e80a301b6213458881a503e90016002801d002a052c06d400d8002007400a8f7f0451002e0028007003a00543fa80da800f00640068031001a07440008325000e19340058d3100b6004c4b58dd31dd204ec7bf800f00e63e245aa8ca51f3601e4195865d0da6058c1d38fa507ee1efa007c013000e005434e400b8026001c00a869d00020c94009800712d6193406e80730016041c88e81530872465a005c00b01a60a52005cced02be332a003c001004600340098025064a020418f80151efe002c1168223010e02b40ab814f02a2045c0658309001e001c07d93c0800f0004065801501ba040400f8073000e0042007d02106c60cd419981ed0201002e0008f7f0046004c012832504be2f04040831f0012005406e800f004e035406f800b002e08945dc8157029a006c1b08e73177e0d8c8ac93591f3e18845f18181003e03d200dc001064a0094112815700460034040831f047e005406e81d1007a01cc00882a916aa18840038fef0bf2076a00bc00d004a017418f830b003a08dc9e881d1024600f471b812e8017000418f80250046009c06f8f7f001a004c0408015001608dc05d93d106c204b417e81d1007a01cc003856e8017000401283d9002a10e406e831f0046009c08380df001e3dfc009805d17820c940408225082e40ac0fc8157003619d431081430426091c0318073001600f400b87d30041009e0ad8153022e01ac113402380020c94012825f063e037408885df1fe2008c0ad915b05fe089a012c31f064a08fc006907300020054009802906c20c940068a99063e4f5c00e80091efe028c27b8025003e01cc0178b550fa6329414680271e3601b478c40258002003418f832500264f5c00780a31efe2a6411f8267005200ac00a83611d26420c84087c501e22d9401282a900e600c601e81d0804b00043098025039e2d5417d8594804b00043098a0d03524e4c70585f906120094068812c805700342b74029801a0c7c19293d700520004192800d00260c7c11f82670aca2a645bd802b002a408474980a3001e43548ac93c101e2449c10b402b8002004c00a90211ce62f2c006801f0872447c5eb924303fa055c7bf922f0556))) (q (ReplayFast.packedGroup 3 0x102400f843900e10016000800301463dfc45b40038002001400380030ad2028c4f1400580020034002803d002a028c7bf800f003a037424381790546036c8e991e6801b001c00780f8800f001400180010ad210e401e801501463dfc06e84870012036c03786af0e1a10b42048ae2800b001c00180010ad2028c00240078002000c2b480150146007406c8ac2800b001c42640038002000c01e8f7f001e001c00e80dd090e002400a856f0022004c00c800506861d640e18f17285a388400682c710a21f2456340058002004400380dd002e04440028e208033000405180091261005e00b8f148023003c2b78015000e) (q (ReplayFast.packedGroup 1 0x22dc000800500060054051800f003a037424388cb0016036c204842d0e0a4c14464856903a100160008003002a028c06e84870012001400580db10fe) (ReplayFast.packedGroup 0 0x105de00040018f7f0146)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36042 : (runProg 6 (evenMask 217) (s36042,get4 s36042 0) p36042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h15 h63 h64 h76 h80 h84 h94 h96 h100 h104 h116 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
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
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have good : Claims4 f s36042 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4931,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1067,(R Z5535 u48 48),Z1067,Z1067⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6362,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7063 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z287,(R (R Z5099 u56 56) u84 84),Z287,Z287⟩,⟨(R u121 Z1280 121),(R Z5710 u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,(R Z6654 u104 104),Z2239,Z2239⟩,⟨Z3500,(R Z7267 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z545 u79 79),Z5231,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1490,Z5828,Z1490,Z1490⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6800,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3694,Z7494,Z3694,Z3694⟩⟩,⟨⟨(R u65 Z847 65),(R Z5383 u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1808,Z6074,Z1808,Z1808⟩,⟨(R (R Z2744 u54 54) u61 61),Z6910,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4162 u48 48) u84 84),Z7719,(R (R Z4162 u48 48) u84 84),(R (R Z4162 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4992 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,(R Z5563 u56 56),Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z6432 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3105 116),Z7085,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5140 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1346,Z5738,Z1346,Z1346⟩,⟨(R u76 Z2287 76),Z6723,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3547,Z7310,Z3547,Z3547⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5273,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z5853,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2556,Z6822,Z2556,Z2556⟩,⟨Z3739,Z7535,Z3739,Z3739⟩⟩,⟨⟨Z899,Z5404,Z899,Z899⟩,⟨(R Z1842 u52 52),Z6172,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z2812 126),(R Z6936 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4364 u60 60),Z7758,(R Z4364 u60 60),(R Z4364 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5029 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),(R Z5657 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,Z6506,Z2180,Z2180⟩,⟨(R u63 Z3231 63),Z7137,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5167 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R Z5770 u48 48),Z1384,Z1384⟩,⟨Z2342,(R Z6749 u80 80),Z2342,Z2342⟩,⟨Z3585,Z7392,Z3585,Z3585⟩⟩,⟨⟨Z657,(R Z5304 u56 56),Z657,Z657⟩,⟨Z1706,(R Z5972 u80 80),Z1706,Z1706⟩,⟨Z2629,Z6860,Z2629,Z2629⟩,⟨Z3805,Z7581,Z3805,Z3805⟩⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R (R Z5451 u56 56) u100 100),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨Z1920,Z6238,Z1920,Z1920⟩,⟨(R Z2872 u127 127),Z6968,(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨(R Z4562 u48 48),Z7820,(R Z4562 u48 48),(R Z4562 u48 48)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R Z5065 u84 84),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R u96 Z1223 96),(R Z5683 u100 100),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2216,Z6580,Z2216,Z2216⟩,⟨Z3375,Z7205,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5190 u56 56) u60 60) u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1424,(R Z5798 u48 48),Z1424,Z1424⟩,⟨Z2401,Z6769,Z2401,Z2401⟩,⟨Z3645,(R Z7437 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R (R Z5360 u56 56) u100 100),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R Z1759 u100 100),Z6008,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2665,Z6888,Z2665,Z2665⟩,⟨Z3861,(R Z7613 u104 104),Z3861,Z3861⟩⟩,⟨⟨Z984,(R Z5490 u48 48),Z984,Z984⟩,⟨Z1968,(R Z6304 u80 80),Z1968,Z1968⟩,⟨(R u121 Z2951 121),Z7015,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4668 u48 48) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4942,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1074,Z5543,Z1074,Z1074⟩,⟨(R u57 Z2086 57),(R Z6382 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7068 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z291,(R (R Z5112 u56 56) u84 84),Z291,Z291⟩,⟨(R (R Z1310 u30 30) u58 58),Z5719,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2244,(R Z6674 u104 104),Z2244,Z2244⟩,⟨Z3509,(R Z7283 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z580 76),(R Z5249 u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1498 u94 94),(R Z5833 u60 60),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2509 57),Z6806,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3710,Z7498,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z854 65),(R Z5390 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u100 100),(R Z6112 u80 80),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2758,Z6918,Z2758,Z2758⟩,⟨(R (R Z4180 u56 56) u84 84),(R Z7743 u104 104),(R (R Z4180 u56 56) u84 84),(R (R Z4180 u56 56) u84 84)⟩⟩⟩,⟨⟨⟨Z35,Z5003,Z35,Z35⟩,⟨Z1114,(R (R Z5569 u48 48) u56 56),Z1114,Z1114⟩,⟨Z2151,Z6456,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7092,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5148 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1359,(R Z5747 u56 56),Z1359,Z1359⟩,⟨(R (R Z2316 u46 46) u61 61),Z6731,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3564,Z7324,Z3564,Z3564⟩⟩,⟨⟨Z631,(R Z5285 u48 48),Z631,Z631⟩,⟨(R u1 Z1663 1),(R (R Z5860 u56 56) u60 60),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6832,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3775,Z7542,Z3775,Z3775⟩⟩,⟨⟨Z910,(R Z5412 u56 56),Z910,Z910⟩,⟨(R (R Z1894 u5 5) u39 39),Z6188,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u126 Z2818 126),(R (R Z6941 u80 80) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4416 u60 60),Z7763,(R Z4416 u60 60),(R Z4416 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5037 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),(R (R Z5665 u48 48) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2187,(R Z6516 u104 104),Z2187,Z2187⟩,⟨Z3319,Z7151,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5172 u48 48) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,Z5775,Z1390,Z1390⟩,⟨Z2347,Z6753,Z2347,Z2347⟩,⟨Z3593,(R Z7403 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5320 u48 48),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1726,Z5980,Z1726,Z1726⟩,⟨(R Z2637 u52 52),Z6865,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3818,Z7591,Z3818,Z3818⟩⟩,⟨⟨(R Z966 u84 84),(R Z5462 u60 60),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,Z6252,Z1924,Z1924⟩,⟨(R Z2877 u127 127),Z6976,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z4590,Z7827,Z4590,Z4590⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5071 u60 60) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1235,(R (R Z5689 u48 48) u100 100),Z1235,Z1235⟩,⟨Z2222,Z6602,Z2222,Z2222⟩,⟨Z3418,Z7219,Z3418,Z3418⟩⟩,⟨⟨(R u76 Z479 76),Z5199,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5809 u60 60),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2428,(R Z6779 u80 80),Z2428,Z2428⟩,⟨Z3656,(R (R Z7448 u80 80) u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R Z5366 u48 48),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1763,Z6016,Z1763,Z1763⟩,⟨(R u116 Z2703 116),Z6892,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3880,Z7619,Z3880,Z3880⟩⟩,⟨⟨Z1023,(R Z5501 u60 60),Z1023,Z1023⟩,⟨(R Z1973 u104 104),(R Z6318 u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2955 121),Z7026,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4704 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4948,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,Z5551,Z1079,Z1079⟩,⟨(R u57 Z2099 57),Z6404,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3034 57),(R Z7074 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z295,(R (R Z5129 u84 84) u100 100),Z295,Z295⟩,⟨(R (R Z1314 u30 30) u58 58),Z5727,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2271,Z6708,Z2271,Z2271⟩,⟨Z3521,(R Z7297 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5255 u56 56) u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u96 Z1580 96),(R (R Z5840 u48 48) u56 56),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2538 121),Z6811,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3716,Z7512,Z3716,Z3716⟩⟩,⟨⟨Z875,(R Z5394 u56 56),Z875,Z875⟩,⟨Z1822,Z6132,Z1822,Z1822⟩,⟨Z2769,Z6923,Z2769,Z2769⟩,⟨(R Z4246 u60 60),Z7748,(R Z4246 u60 60),(R Z4246 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5008,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1123 u94 94),Z5577,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6468,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z7100,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5153 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1367,Z5755,Z1367,Z1367⟩,⟨Z2323,Z6735,Z2323,Z2323⟩,⟨Z3570,Z7331,Z3570,Z3570⟩⟩,⟨⟨(R Z646 u79 79),(R Z5292 u48 48),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u65 Z1692 65),(R (R Z5869 u56 56) u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2589 116),(R Z6843 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3782,Z7548,Z3782,Z3782⟩⟩,⟨⟨(R Z914 u84 84),(R Z5424 u48 48),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1900,Z6202,Z1900,Z1900⟩,⟨(R (R (R Z2848 u23 23) u39 39) u56 56),Z6949,(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R (R Z2848 u23 23) u39 39) u56 56)⟩,⟨(R (R Z4486 u48 48) u100 100),Z7795,(R (R Z4486 u48 48) u100 100),(R (R Z4486 u48 48) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5042,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1203 u8 8) u23 23) u32 32),(R (R Z5670 u60 60) u100 100),(R (R (R Z1203 u8 8) u23 23) u32 32),(R (R (R Z1203 u8 8) u23 23) u32 32)⟩,⟨Z2196,Z6536,Z2196,Z2196⟩,⟨Z3351,Z7174,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5176 u48 48) u60 60) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1394,(R Z5781 u60 60),Z1394,Z1394⟩,⟨(R u126 Z2384 126),Z6758,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3613,(R Z7411 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z696,(R Z5333 u48 48),Z696,Z696⟩,⟨Z1735,Z5988,Z1735,Z1735⟩,⟨(R u116 Z2643 116),(R Z6874 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3830,Z7596,Z3830,Z3830⟩⟩,⟨⟨Z971,(R Z5471 u60 60),Z971,Z971⟩,⟨Z1937,Z6266,Z1937,Z1937⟩,⟨(R u116 Z2917 116),Z6995,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z4622 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5081 u48 48) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1265 121),(R Z5694 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2228,Z6626,Z2228,Z2228⟩,⟨Z3456,Z7241,Z3456,Z3456⟩⟩,⟨⟨Z484,Z5203,Z484,Z484⟩,⟨Z1447,(R Z5818 u48 48),Z1447,Z1447⟩,⟨(R Z2449 u79 79),(R Z6786 u80 80),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3671,(R (R Z7469 u80 80) u104 104),Z3671,Z3671⟩⟩,⟨⟨(R (R (R (R Z784 u8 8) u12 12) u32 32) u48 48),(R Z5371 u60 60),(R (R (R (R Z784 u8 8) u12 12) u32 32) u48 48),(R (R (R (R Z784 u8 8) u12 12) u32 32) u48 48)⟩,⟨Z1773,Z6030,Z1773,Z1773⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6896 u104 104),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨(R Z4076 u100 100),Z7646,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5522 u100 100),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u71 Z2016 71),(R Z6328 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),Z7046,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4964 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5559 u48 48),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z6416,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),(R Z7079 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5134 u84 84) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1337 u94 94),(R Z5733 u48 48),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u76 Z2278 76),(R Z6716 u80 80),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3531,(R (R Z7302 u80 80) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5263,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5845 u48 48) u60 60),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2547 121),Z6815,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3729,Z7525,Z3729,Z3729⟩⟩,⟨⟨Z887,(R Z5399 u48 48),Z887,Z887⟩,⟨Z1829,Z6142,Z1829,Z1829⟩,⟨(R u126 Z2803 126),Z6928,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z4308 u60 60),Z7753,(R Z4308 u60 60),(R Z4308 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5019 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1128 u94 94),(R Z5582 u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2171,Z6484,Z2171,Z2171⟩,⟨(R u64 (R u63 Z3217 63) 64),Z7129,(R u64 (R u63 Z3217 63) 64),(R u64 (R u63 Z3217 63) 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5162 u56 56) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,(R Z5765 u56 56),Z1375,Z1375⟩,⟨Z2330,Z6741,Z2330,Z2330⟩,⟨Z3577,Z7355,Z3577,Z3577⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5296 u48 48) u60 60),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1700 65),Z5962,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2602 116),Z6856,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3787,(R Z7557 u104 104),Z3787,Z3787⟩⟩,⟨⟨Z926,(R Z5443 u100 100),Z926,Z926⟩,⟨Z1909,(R Z6216 u104 104),Z1909,Z1909⟩,⟨Z2857,Z6956,Z2857,Z2857⟩,⟨(R (R Z4508 u60 60) u100 100),Z7802,(R (R Z4508 u60 60) u100 100),(R (R Z4508 u60 60) u100 100)⟩⟩⟩,⟨⟨⟨Z141,(R Z5049 u60 60),Z141,Z141⟩,⟨(R u96 Z1210 96),(R Z5676 u100 100),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2207,(R Z6550 u104 104),Z2207,Z2207⟩,⟨Z3357,(R Z7189 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z459,(R (R Z5184 u56 56) u84 84),Z459,Z459⟩,⟨(R (R (R Z1419 u12 12) u32 32) u60 60),Z5790,(R (R (R Z1419 u12 12) u32 32) u60 60),(R (R (R Z1419 u12 12) u32 32) u60 60)⟩,⟨(R u126 Z2391 126),Z6763,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3635,(R Z7417 u80 80),Z3635,Z3635⟩⟩,⟨⟨(R Z703 u94 94),(R Z5354 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1755,Z5998,Z1755,Z1755⟩,⟨(R u116 Z2647 116),Z6884,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3839,(R Z7607 u104 104),Z3839,Z3839⟩⟩,⟨⟨Z976,Z5482,Z976,Z976⟩,⟨Z1956,Z6284,Z1956,Z1956⟩,⟨(R u57 Z2947 57),Z7009,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4652 u48 48)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z5086 u60 60) u84 84),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u121 Z1274 121),(R (R Z5700 u60 60) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2234,Z6638,Z2234,Z2234⟩,⟨Z3489,(R Z7252 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5215 u48 48),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5823,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6795,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3679,Z7489,Z3679,Z3679⟩⟩,⟨⟨(R u1 Z823 1),Z5377,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1791 u3 3) u39 39),Z6046,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2735,Z6901,Z2735,Z2735⟩,⟨(R Z4116 u60 60),Z7672,(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩,⟨⟨Z1054,(R Z5528 u100 100),Z1054,Z1054⟩,⟨(R u71 Z2022 71),(R Z6348 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z7058,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4918 u56 56) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4932,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1070,Z5537,Z1070,Z1070⟩,⟨(R (R (R (R Z2054 u8 8) u39 39) u48 48) u56 56),Z6364,(R (R (R (R Z2054 u8 8) u39 39) u48 48) u56 56),(R (R (R (R Z2054 u8 8) u39 39) u48 48) u56 56)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7064,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z288,(R (R Z5100 u60 60) u84 84),Z288,Z288⟩,⟨Z1282,Z5712,Z1282,Z1282⟩,⟨Z2240,(R Z6656 u104 104),Z2240,Z2240⟩,⟨Z3501,(R Z7273 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z574 76),(R Z5233 u60 60),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1495 u94 94),(R Z5829 u56 56),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6801 u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3696,Z7495,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z849 65),Z5384,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u100 100),(R Z6082 u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2745 u61 61),Z6911,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4170 u84 84),(R Z7723 u104 104),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4995 u48 48) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R Z5564 u60 60),Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z6438,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3117 116),Z7087,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5142 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1349,Z5739,Z1349,Z1349⟩,⟨(R Z2289 u100 100),Z6724,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3550,Z7316,Z3550,Z3550⟩⟩,⟨⟨Z599,(R Z5275 u60 60),Z599,Z599⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5855 u60 60),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2560,Z6825,Z2560,Z2560⟩,⟨Z3741,Z7539,Z3741,Z3741⟩⟩,⟨⟨Z907,(R Z5406 u60 60),Z907,Z907⟩,⟨Z1871,(R Z6176 u80 80),Z1871,Z1871⟩,⟨(R u126 Z2813 126),(R Z6937 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4376 u100 100),(R Z7759 u104 104),(R Z4376 u100 100),(R Z4376 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5031,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R Z5658 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2183,Z6508,Z2183,Z2183⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7145,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5168 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R (R Z5771 u48 48) u56 56),Z1386,Z1386⟩,⟨Z2344,Z6750,Z2344,Z2344⟩,⟨Z3586,Z7396,Z3586,Z3586⟩⟩,⟨⟨Z663,(R Z5305 u60 60),Z663,Z663⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨Z2632,Z6862,Z2632,Z2632⟩,⟨Z3806,Z7588,Z3806,Z3806⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5452 u60 60) u100 100),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1921,Z6240,Z1921,Z1921⟩,⟨(R Z2873 u127 127),Z6970,(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨(R Z4580 u56 56),(R Z7823 u104 104),(R Z4580 u56 56),(R Z4580 u56 56)⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R Z5066 u48 48) u84 84),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1224,(R (R Z5685 u60 60) u100 100),Z1224,Z1224⟩,⟨Z2217,(R Z6582 u104 104),Z2217,Z2217⟩,⟨Z3380,Z7207,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z470 76),(R Z5196 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z5799 u48 48) u56 56),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u63 Z2413 63),Z6770,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3647,(R Z7444 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R (R Z5361 u60 60) u100 100),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R Z1760 u100 100),(R Z6010 u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2693 116),Z6889,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3866,Z7614,Z3866,Z3866⟩⟩,⟨⟨Z987,(R (R Z5491 u48 48) u56 56),Z987,Z987⟩,⟨Z1969,(R Z6308 u80 80),Z1969,Z1969⟩,⟨(R u121 Z2952 121),Z7016,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4684 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4945 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1075,(R Z5544 u48 48),Z1075,Z1075⟩,⟨(R u57 Z2089 57),Z6386,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7069 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z292,(R (R Z5113 u60 60) u84 84),Z292,Z292⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5723 u60 60),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6678 u104 104),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3512,(R Z7284 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5251 u48 48) u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1553,(R (R Z5835 u56 56) u60 60),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6807,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3712,Z7500,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z856 65),Z5391,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1817,Z6114,Z1817,Z1817⟩,⟨Z2761,Z6919,Z2761,Z2761⟩,⟨(R (R Z4182 u60 60) u84 84),Z7744,(R (R Z4182 u60 60) u84 84),(R (R Z4182 u60 60) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5005 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1115,(R (R Z5570 u48 48) u60 60),Z1115,Z1115⟩,⟨(R (R Z2157 u46 46) u58 58),Z6460,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7096,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5150 u48 48) u84 84),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1363,(R Z5748 u60 60),Z1363,Z1363⟩,⟨(R (R Z2318 u46 46) u61 61),Z6732,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3566,Z7326,Z3566,Z3566⟩⟩,⟨⟨Z632,Z5286,Z632,Z632⟩,⟨(R u1 Z1666 1),(R Z5863 u56 56),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6840,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3776,Z7543,Z3776,Z3776⟩⟩,⟨⟨(R Z911 u84 84),(R Z5413 u60 60),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6192,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨Z2821,(R Z6942 u80 80),Z2821,Z2821⟩,⟨(R Z4472 u100 100),Z7765,(R Z4472 u100 100),(R Z4472 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5038 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),(R Z5666 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2188,Z6518,Z2188,Z2188⟩,⟨Z3321,(R Z7153 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5173 u48 48) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z5776 u56 56),Z1391,Z1391⟩,⟨(R u126 Z2377 126),Z6754,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3594,(R Z7404 u80 80),Z3594,Z3594⟩⟩,⟨⟨Z683,Z5321,Z683,Z683⟩,⟨Z1729,Z5982,Z1729,Z1729⟩,⟨(R Z2638 u52 52),Z6866,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3821,(R Z7592 u104 104),Z3821,Z3821⟩⟩,⟨⟨(R Z967 u84 84),Z5464,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1925,Z6256,Z1925,Z1925⟩,⟨(R u116 Z2905 116),(R Z6977 u104 104),(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨(R Z4594 u48 48),(R Z7843 u104 104),(R Z4594 u48 48),(R Z4594 u48 48)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5076 u84 84) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5690 u48 48) u56 56) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,(R Z6610 u104 104),Z2223,Z2223⟩,⟨Z3427,Z7220,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z480 76),Z5200,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u96 Z1433 96),(R Z5812 u60 60),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2429,(R Z6780 u80 80),Z2429,Z2429⟩,⟨Z3661,(R Z7454 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),Z5367,(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R Z1764 u100 100),Z6018,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6893,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3881,(R Z7623 u104 104),Z3881,Z3881⟩⟩,⟨⟨Z1032,(R Z5504 u60 60),Z1032,Z1032⟩,⟨(R Z1974 u104 104),(R Z6320 u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2956 121),Z7031,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4716 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4950 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z5552 u48 48),Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z6406,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),(R Z7075 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z296,(R (R (R Z5131 u48 48) u84 84) u100 100),Z296,Z296⟩,⟨Z1322,(R Z5729 u56 56),Z1322,Z1322⟩,⟨(R u76 Z2272 76),Z6713,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3527,(R Z7298 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5256 u60 60) u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u96 Z1581 96),(R (R Z5841 u48 48) u60 60),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2541 121),Z6812,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3719,Z7515,Z3719,Z3719⟩⟩,⟨⟨Z877,(R Z5395 u60 60),Z877,Z877⟩,⟨Z1823,Z6134,Z1823,Z1823⟩,⟨Z2770,Z6924,Z2770,Z2770⟩,⟨(R Z4248 u60 60),(R Z7749 u104 104),(R Z4248 u60 60),(R Z4248 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5010 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1124 u94 94),(R Z5578 u56 56),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6472,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z7108,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5154 u56 56) u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1368,(R Z5759 u60 60),Z1368,Z1368⟩,⟨Z2325,Z6737,Z2325,Z2325⟩,⟨Z3572,Z7333,Z3572,Z3572⟩⟩,⟨⟨(R Z647 u79 79),(R Z5293 u48 48),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1694 65),Z5956,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2590 116),Z6844,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3783,Z7549,Z3783,Z3783⟩⟩,⟨⟨Z915,Z5427,Z915,Z915⟩,⟨Z1902,Z6206,Z1902,Z1902⟩,⟨Z2852,Z6951,Z2852,Z2852⟩,⟨(R (R Z4488 u48 48) u100 100),(R Z7798 u104 104),(R (R Z4488 u48 48) u100 100),(R (R Z4488 u48 48) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5043,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R Z5673 u48 48) u100 100),(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R (R Z1205 u8 8) u23 23) u56 56)⟩,⟨Z2198,Z6538,Z2198,Z2198⟩,⟨Z3352,Z7175,Z3352,Z3352⟩⟩,⟨⟨Z436,(R Z5179 u84 84),Z436,Z436⟩,⟨Z1396,(R Z5784 u60 60),Z1396,Z1396⟩,⟨(R u126 Z2386 126),(R Z6759 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3620,(R Z7413 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5338 u60 60),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1743,Z5990,Z1743,Z1743⟩,⟨(R u116 Z2644 116),(R Z6875 u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3833,Z7602,Z3833,Z3833⟩⟩,⟨⟨Z972,(R Z5474 u48 48),Z972,Z972⟩,⟨(R (R Z1949 u46 46) u54 54),Z6268,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6996 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4624 u48 48)⟩⟩,⟨⟨⟨Z247,(R Z5082 u84 84),Z247,Z247⟩,⟨(R u121 Z1268 121),(R (R Z5695 u56 56) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,Z6630,Z2230,Z2230⟩,⟨Z3458,(R Z7243 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z485,Z5204,Z485,Z485⟩,⟨Z1461,(R Z5819 u48 48),Z1461,Z1461⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z6788 u80 80) u104 104),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3674,(R Z7470 u80 80),Z3674,Z3674⟩⟩,⟨⟨Z811,Z5374,Z811,Z811⟩,⟨(R (R Z1787 u3 3) u39 39),Z6032,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6897,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨(R Z4094 u48 48),(R Z7647 u104 104),(R Z4094 u48 48),(R Z4094 u48 48)⟩⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5523 u100 100),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u71 Z2018 71),(R (R Z6330 u80 80) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),(R Z7048 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4905 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4972 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5560,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),Z6418,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),(R Z7081 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5135 u56 56) u84 84) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1339 u94 94),(R Z5734 u48 48),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2280,Z6717,Z2280,Z2280⟩,⟨Z3534,(R Z7303 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5266 u60 60),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u96 Z1637 96),(R (R Z5847 u48 48) u56 56),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2548 121),Z6817,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3733,(R Z7526 u104 104),Z3733,Z3733⟩⟩,⟨⟨Z888,(R (R Z5400 u48 48) u56 56),Z888,Z888⟩,⟨Z1831,(R Z6150 u104 104),Z1831,Z1831⟩,⟨(R u126 Z2806 126),Z6931,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z4334,(R Z7754 u104 104),Z4334,Z4334⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5022 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),(R (R Z5584 u56 56) u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2173,Z6492,Z2173,Z2173⟩,⟨(R u64 (R u63 Z3219 63) 64),Z7130,(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z5163 u60 60) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1376,(R Z5766 u60 60),Z1376,Z1376⟩,⟨Z2334,(R Z6743 u104 104),Z2334,Z2334⟩,⟨Z3581,(R Z7357 u104 104),Z3581,Z3581⟩⟩,⟨⟨Z652,Z5298,Z652,Z652⟩,⟨(R u65 Z1701 65),Z5964,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,Z6857,Z2611,Z2611⟩,⟨Z3789,Z7561,Z3789,Z3789⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z5445 u100 100),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z1911,Z6224,Z1911,Z1911⟩,⟨Z2858,Z6958,Z2858,Z2858⟩,⟨(R Z4546 u60 60),Z7804,(R Z4546 u60 60),(R Z4546 u60 60)⟩⟩⟩,⟨⟨⟨Z157,(R Z5052 u60 60),Z157,Z157⟩,⟨Z1212,(R (R Z5677 u56 56) u100 100),Z1212,Z1212⟩,⟨Z2210,Z6556,Z2210,Z2210⟩,⟨Z3359,(R Z7195 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5185 u60 60) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1420 u12 12) u32 32) u60 60),(R Z5794 u60 60),(R (R (R Z1420 u12 12) u32 32) u60 60),(R (R (R Z1420 u12 12) u32 32) u60 60)⟩,⟨(R u126 Z2393 126),(R Z6764 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3641,(R (R Z7418 u80 80) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5356 u48 48) u100 100),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1756,Z6000,Z1756,Z1756⟩,⟨(R u116 Z2648 116),Z6885,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3840,Z7608,Z3840,Z3840⟩⟩,⟨⟨Z978,(R Z5486 u60 60),Z978,Z978⟩,⟨Z1957,Z6292,Z1957,Z1957⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7010,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4654 u48 48)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5090 u84 84) u100 100),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u121 Z1276 121),(R (R Z5702 u56 56) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2236,Z6642,Z2236,Z2236⟩,⟨Z3493,Z7254,Z3493,Z3493⟩⟩,⟨⟨(R u76 Z522 76),Z5218,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1484,Z5824,Z1484,Z1484⟩,⟨Z2481,Z6796,Z2481,Z2481⟩,⟨Z3689,Z7490,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z840 65),Z5378,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1802,Z6056,Z1802,Z1802⟩,⟨(R (R Z2740 u54 54) u61 61),Z6903,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4142 u84 84) u100 100),Z7689,(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨Z1058,(R (R Z5529 u56 56) u100 100),Z1058,Z1058⟩,⟨(R u71 Z2023 71),Z6350,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),Z7059,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4919 u60 60) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4933,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1072,Z5538,Z1072,Z1072⟩,⟨(R (R (R (R Z2055 u8 8) u39 39) u48 48) u56 56),Z6370,(R (R (R (R Z2055 u8 8) u39 39) u48 48) u56 56),(R (R (R (R Z2055 u8 8) u39 39) u48 48) u56 56)⟩,⟨Z3018,Z7065,Z3018,Z3018⟩⟩,⟨⟨Z289,(R Z5107 u84 84),Z289,Z289⟩,⟨Z1288,Z5713,Z1288,Z1288⟩,⟨Z2241,Z6664,Z2241,Z2241⟩,⟨Z3503,Z7274,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z575 76),(R Z5247 u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1496 u94 94),(R Z5830 u60 60),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6803,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3707,(R Z7496 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z851 65),Z5386,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u100 100),Z6086,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2752,(R Z6912 u104 104),Z2752,Z2752⟩,⟨(R Z4172 u84 84),Z7741,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4996 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1106,(R Z5566 u48 48),Z1106,Z1106⟩,⟨Z2131,Z6440,Z2131,Z2131⟩,⟨(R Z3120 u128 128),Z7088,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5145 u56 56) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1352,(R Z5741 u60 60),Z1352,Z1352⟩,⟨Z2295,Z6725,Z2295,Z2295⟩,⟨Z3551,Z7320,Z3551,Z3551⟩⟩,⟨⟨Z609,Z5279,Z609,Z609⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z5857 u56 56),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6828,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3756,Z7540,Z3756,Z3756⟩⟩,⟨⟨Z908,Z5408,Z908,Z908⟩,⟨Z1879,Z6178,Z1879,Z1879⟩,⟨(R u126 Z2815 126),(R Z6938 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4408,(R Z7760 u104 104),Z4408,Z4408⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5034 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),(R Z5659 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2185,Z6512,Z2185,Z2185⟩,⟨Z3317,(R Z7147 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5169 u56 56) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R (R Z5772 u48 48) u60 60),Z1388,Z1388⟩,⟨Z2345,Z6751,Z2345,Z2345⟩,⟨Z3589,(R Z7398 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5308 u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1723,Z5976,Z1723,Z1723⟩,⟨(R Z2634 u52 52),Z6863,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3808,Z7589,Z3808,Z3808⟩⟩,⟨⟨Z958,(R Z5457 u48 48),Z958,Z958⟩,⟨Z1922,Z6244,Z1922,Z1922⟩,⟨(R Z2875 u127 127),Z6974,(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨(R Z4582 u60 60),(R Z7824 u104 104),(R Z4582 u60 60),(R Z4582 u60 60)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R Z5068 u84 84),(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨(R u96 Z1228 96),(R (R Z5687 u48 48) u100 100),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2220,(R Z6584 u104 104),Z2220,Z2220⟩,⟨Z3413,(R Z7210 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z477 76),Z5197,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u96 Z1427 96),(R (R Z5800 u48 48) u60 60),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6771,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3649,(R Z7445 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z5363,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R Z1761 u100 100),(R Z6012 u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2694 116),Z6890,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3868,Z7615,Z3868,Z3868⟩⟩,⟨⟨(R Z993 u52 52),(R (R Z5492 u48 48) u60 60),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R Z1971 u104 104),(R Z6312 u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2953 121),Z7019,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4686 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4946,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R Z5548 u56 56),Z1076,Z1076⟩,⟨(R u57 Z2093 57),Z6390,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3032 57),(R Z7072 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z293,(R (R Z5127 u84 84) u100 100),Z293,Z293⟩,⟨(R Z1312 u58 58),(R Z5725 u48 48),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),(R Z6680 u104 104),(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,⟨Z3517,(R Z7293 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z582 76),(R Z5252 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u63 Z1566 63),(R Z5838 u48 48),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2518 57),Z6808,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3713,Z7502,Z3713,Z3713⟩⟩,⟨⟨Z859,Z5392,Z859,Z859⟩,⟨Z1819,Z6116,Z1819,Z1819⟩,⟨Z2766,Z6920,Z2766,Z2766⟩,⟨(R (R Z4184 u60 60) u84 84),Z7745,(R (R Z4184 u60 60) u84 84),(R (R Z4184 u60 60) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5006,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1118,Z5572,Z1118,Z1118⟩,⟨(R (R Z2159 u46 46) u58 58),Z6462,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),Z7097,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5151 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1364,(R (R Z5750 u56 56) u60 60),Z1364,Z1364⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6733 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3568,(R Z7327 u104 104),Z3568,Z3568⟩⟩,⟨⟨Z635,Z5288,Z635,Z635⟩,⟨(R u1 Z1672 1),(R Z5864 u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6841,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3778,Z7545,Z3778,Z3778⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z5415 u56 56) u60 60),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1898,Z6196,Z1898,Z1898⟩,⟨Z2825,Z6946,Z2825,Z2825⟩,⟨(R Z4480 u100 100),Z7767,(R Z4480 u100 100),(R Z4480 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5039 u48 48) u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),(R Z5667 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,Z6522,Z2189,Z2189⟩,⟨Z3326,Z7154,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5174 u48 48) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z5777 u60 60),Z1392,Z1392⟩,⟨(R u126 Z2380 126),Z6756,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3595,(R (R Z7406 u80 80) u104 104),Z3595,Z3595⟩⟩,⟨⟨Z685,Z5323,Z685,Z685⟩,⟨Z1730,Z5984,Z1730,Z1730⟩,⟨(R u116 Z2640 116),(R Z6869 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3823,Z7593,Z3823,Z3823⟩⟩,⟨⟨(R Z968 u84 84),(R Z5466 u48 48),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1928,Z6260,Z1928,Z1928⟩,⟨Z2908,Z6992,Z2908,Z2908⟩,Z4602⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5079 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5691 u48 48) u60 60) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z6614,Z2224,Z2224⟩,⟨Z3451,(R Z7222 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z481 76),(R Z5201 u48 48),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1436 76),(R (R Z5814 u56 56) u60 60),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2432,(R Z6783 u80 80),Z2432,Z2432⟩,⟨Z3663,(R Z7461 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),Z5368,(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z1765,Z6020,Z1765,Z1765⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6894,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3883,(R Z7624 u104 104),Z3883,Z3883⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R (R Z5506 u56 56) u60 60),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1975,(R Z6322 u80 80),Z1975,Z1975⟩,⟨(R u121 Z2957 121),Z7035,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4722 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4955,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,Z5553,Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z6410,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3047 121),(R (R Z7077 u80 80) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z297,(R (R Z5132 u84 84) u100 100),Z297,Z297⟩,⟨Z1328,(R Z5730 u60 60),Z1328,Z1328⟩,⟨Z2274,Z6714,Z2274,Z2274⟩,⟨Z3528,(R Z7299 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z592 76),(R Z5261 u48 48),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u96 Z1584 96),(R Z5843 u48 48),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2542 121),(R Z6813 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3722,Z7523,Z3722,Z3722⟩⟩,⟨⟨Z879,(R Z5397 u48 48),Z879,Z879⟩,⟨Z1825,Z6136,Z1825,Z1825⟩,⟨Z2771,Z6925,Z2771,Z2771⟩,⟨(R Z4286 u48 48),Z7750,(R Z4286 u48 48),(R Z4286 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5014 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1126 u94 94),(R Z5579 u60 60),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2163,(R Z6474 u104 104),Z2163,Z2163⟩,⟨(R u126 Z3207 126),Z7110,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z387,(R (R Z5155 u60 60) u84 84),Z387,Z387⟩,⟨Z1372,(R Z5761 u48 48),Z1372,Z1372⟩,⟨Z2326,Z6738,Z2326,Z2326⟩,⟨Z3574,Z7353,Z3574,Z3574⟩⟩,⟨⟨(R Z649 u79 79),(R Z5294 u48 48),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u65 Z1695 65),Z5958,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2598 116),Z6845,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3784,Z7551,Z3784,Z3784⟩⟩,⟨⟨(R Z916 u84 84),(R Z5428 u56 56),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1903,Z6212,Z1903,Z1903⟩,⟨Z2854,Z6952,Z2854,Z2854⟩,⟨(R Z4500 u100 100),Z7799,(R Z4500 u100 100),(R Z4500 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5045 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R (R Z1206 u8 8) u23 23) u32 32) u56 56),(R Z5674 u100 100),(R (R (R (R Z1206 u8 8) u23 23) u32 32) u56 56),(R (R (R (R Z1206 u8 8) u23 23) u32 32) u56 56)⟩,⟨Z2200,Z6542,Z2200,Z2200⟩,⟨Z3353,(R Z7183 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z440,(R (R Z5180 u56 56) u84 84),Z440,Z440⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R Z5786 u56 56) u60 60),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R u126 Z2388 126),Z6760,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3632,(R Z7415 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5352 u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1744,Z5992,Z1744,Z1744⟩,⟨(R u116 Z2645 116),Z6878,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3835,Z7605,Z3835,Z3835⟩⟩,⟨⟨Z973,(R Z5479 u60 60),Z973,Z973⟩,⟨(R (R Z1950 u46 46) u54 54),Z6272,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6998,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4644 u60 60)⟩⟩,⟨⟨⟨Z267,(R Z5083 u84 84),Z267,Z267⟩,⟨(R u121 Z1270 121),(R (R Z5696 u60 60) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2232,Z6632,Z2232,Z2232⟩,⟨Z3471,Z7249,Z3471,Z3471⟩⟩,⟨⟨Z491,(R Z5206 u60 60),Z491,Z491⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5820 u48 48) u56 56),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6793,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3675,(R (R Z7474 u80 80) u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z814 1),(R Z5375 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1788 u3 3) u39 39),Z6040,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6898,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨(R Z4112 u56 56),Z7649,(R Z4112 u56 56),(R Z4112 u56 56)⟩⟩,⟨⟨Z1050,(R (R Z5525 u48 48) u100 100),Z1050,Z1050⟩,⟨(R u71 Z2019 71),(R (R Z6332 u80 80) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z7054,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4914 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4977 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5561,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),Z6424,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z7082,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5136 u60 60) u84 84) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1340 u94 94),(R (R Z5735 u48 48) u56 56),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u76 Z2281 76),Z6718,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3545,(R Z7304 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z596 76),(R Z5270 u48 48),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5848 u48 48) u60 60),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u121 Z2550 121),Z6819,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3737,Z7527,Z3737,Z3737⟩⟩,⟨⟨Z895,(R (R Z5401 u48 48) u60 60),Z895,Z895⟩,⟨Z1833,Z6154,Z1833,Z1833⟩,⟨(R u126 Z2807 126),(R Z6932 u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R Z4342 u48 48),Z7755,(R Z4342 u48 48),(R Z4342 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5023,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1161 71),(R Z5655 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2175,Z6500,Z2175,Z2175⟩,⟨(R u64 (R u63 Z3220 63) 64),(R Z7132 u104 104),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5165 u48 48) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1378,(R Z5768 u48 48),Z1378,Z1378⟩,⟨Z2336,Z6744,Z2336,Z2336⟩,⟨Z3582,Z7370,Z3582,Z3582⟩⟩,⟨⟨Z653,Z5299,Z653,Z653⟩,⟨(R u65 Z1703 65),Z5968,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6858 u104 104),Z2613,Z2613⟩,⟨Z3801,Z7568,Z3801,Z3801⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R Z5447 u48 48) u100 100),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z1914,Z6232,Z1914,Z1914⟩,⟨Z2863,Z6961,Z2863,Z2863⟩,⟨(R Z4548 u60 60),(R Z7808 u104 104),(R Z4548 u60 60),(R Z4548 u60 60)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R (R Z5054 u56 56) u60 60),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R u96 Z1217 96),(R (R Z5678 u60 60) u100 100),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2212,Z6574,Z2212,Z2212⟩,⟨Z3372,(R (R Z7197 u80 80) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5187 u56 56) u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u96 Z1421 96),(R Z5796 u48 48),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u126 Z2394 126),Z6766,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3642,(R Z7422 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R Z5357 u100 100),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨Z1757,Z6002,Z1757,Z1757⟩,⟨(R u116 Z2649 116),(R Z6886 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3841,Z7609,Z3841,Z3841⟩⟩,⟨⟨Z981,(R Z5488 u48 48),Z981,Z981⟩,⟨Z1959,(R Z6294 u80 80),Z1959,Z1959⟩,⟨(R u121 Z2949 121),Z7012,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4662 u48 48) u56 56)⟩⟩,⟨⟨⟨Z284,(R Z5092 u84 84),Z284,Z284⟩,⟨(R u121 Z1277 121),(R (R Z5703 u60 60) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2237,Z6644,Z2237,Z2237⟩,⟨Z3495,Z7265,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z529 76),(R Z5220 u60 60),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1485,(R Z5825 u56 56),Z1485,Z1485⟩,⟨(R (R Z2501 u104 104) u128 128),Z6798,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3690,Z7491,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z843 65),(R Z5380 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1803,Z6068,Z1803,Z1803⟩,⟨(R (R Z2741 u54 54) u61 61),Z6907,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4144 u84 84) u100 100),Z7696,(R (R Z4144 u84 84) u100 100),(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨Z1060,(R (R Z5530 u60 60) u100 100),Z1060,Z1060⟩,⟨(R Z2024 u104 104),Z6356,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7060,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4935 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1073,(R Z5540 u60 60),Z1073,Z1073⟩,⟨Z2083,Z6374,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7067,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z290,(R (R Z5108 u48 48) u84 84),Z290,Z290⟩,⟨Z1302,(R Z5715 u60 60),Z1302,Z1302⟩,⟨Z2242,Z6672,Z2242,Z2242⟩,⟨Z3505,(R Z7278 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z576 76),(R Z5248 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1497 u94 94),(R Z5832 u56 56),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2507,Z6805,Z2507,Z2507⟩,⟨Z3708,Z7497,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z853 65),(R Z5388 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u100 100),Z6108,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2755,(R Z6917 u80 80),Z2755,Z2755⟩,⟨(R Z4176 u84 84),Z7742,(R Z4176 u84 84),(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5000 u60 60) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z5567 u48 48),Z1108,Z1108⟩,⟨Z2136,Z6454,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7090 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5146 u60 60) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R Z5745 u60 60),Z1358,Z1358⟩,⟨Z2310,(R Z6726 u104 104),Z2310,Z2310⟩,⟨Z3563,Z7322,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z615 15),(R Z5283 u60 60),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1659,(R Z5858 u60 60),Z1659,Z1659⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6829,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3763,(R Z7541 u104 104),Z3763,Z3763⟩⟩,⟨⟨Z909,(R Z5410 u60 60),Z909,Z909⟩,⟨(R (R Z1893 u5 5) u39 39),Z6184,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u126 Z2816 126),(R Z6939 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4414 u60 60),(R Z7762 u104 104),(R Z4414 u60 60),(R Z4414 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5036 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R (R Z5661 u60 60) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2186,(R Z6514 u104 104),Z2186,Z2186⟩,⟨Z3318,Z7149,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5170 u60 60) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,Z5774,Z1389,Z1389⟩,⟨Z2346,Z6752,Z2346,Z2346⟩,⟨Z3591,(R Z7401 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5310 u56 56) u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1724,Z5978,Z1724,Z1724⟩,⟨(R Z2635 u52 52),(R Z6864 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3809,Z7590,Z3809,Z3809⟩⟩,⟨⟨(R Z964 u84 84),Z5458,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,Z6248,Z1923,Z1923⟩,⟨(R Z2876 u127 127),Z6975,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4584 u60 60),(R Z7826 u104 104),(R Z4584 u60 60),(R Z4584 u60 60)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5069 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1231 u84 84),(R (R Z5688 u48 48) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2221,Z6592,Z2221,Z2221⟩,⟨Z3415,Z7217,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z478 76),Z5198,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u76 Z1430 76),(R Z5805 u60 60),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6772,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3651,(R Z7446 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),Z5365,(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R Z1762 u100 100),Z6014,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2697 116),Z6891,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3875,Z7617,Z3875,Z3875⟩⟩,⟨⟨(R Z994 u52 52),(R Z5497 u60 60),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R Z1972 u104 104),(R Z6316 u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2954 121),Z7024,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4688 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4947,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R Z5549 u60 60),Z1077,Z1077⟩,⟨(R u57 Z2095 57),Z6398,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R Z7073 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z294,(R (R Z5128 u84 84) u100 100),Z294,Z294⟩,⟨(R (R Z1313 u30 30) u58 58),Z5726,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2269,(R Z6688 u104 104),Z2269,Z2269⟩,⟨Z3519,(R Z7294 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z586 76),(R Z5253 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5839 u48 48),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u121 Z2535 121),Z6810,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3715,Z7504,Z3715,Z3715⟩⟩,⟨⟨Z864,Z5393,Z864,Z864⟩,⟨Z1820,Z6126,Z1820,Z1820⟩,⟨Z2767,Z6922,Z2767,Z2767⟩,⟨(R Z4208 u100 100),Z7747,(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5007,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1121,(R Z5575 u60 60),Z1121,Z1121⟩,⟨(R Z2160 u58 58),Z6466,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3198 126),Z7099,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5152 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1365,(R Z5754 u48 48),Z1365,Z1365⟩,⟨(R (R Z2320 u46 46) u61 61),Z6734,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3569,Z7329,Z3569,Z3569⟩⟩,⟨⟨Z644,(R Z5290 u60 60),Z644,Z644⟩,⟨(R u65 Z1689 65),(R (R Z5866 u56 56) u60 60),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2587 116),Z6842,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3780,(R Z7547 u104 104),Z3780,Z3780⟩⟩,⟨⟨(R Z913 u84 84),(R Z5419 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1899,Z6200,Z1899,Z1899⟩,⟨(R u63 Z2836 63),Z6947,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4484 u100 100),Z7779,(R Z4484 u100 100),(R Z4484 u100 100)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z5040 u48 48) u60 60),Z87,Z87⟩,⟨Z1182,(R Z5668 u100 100),Z1182,Z1182⟩,⟨Z2194,Z6524,Z2194,Z2194⟩,⟨Z3341,(R Z7163 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5175 u48 48) u56 56) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z5779,Z1393,Z1393⟩,⟨(R u126 Z2382 126),Z6757,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3596,(R Z7407 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z687,(R Z5325 u60 60),Z687,Z687⟩,⟨Z1734,Z5986,Z1734,Z1734⟩,⟨(R u116 Z2642 116),Z6870,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3824,Z7594,Z3824,Z3824⟩⟩,⟨⟨Z969,Z5469,Z969,Z969⟩,⟨Z1931,Z6264,Z1931,Z1931⟩,⟨(R u116 Z2911 116),Z6993,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4614 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5080 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5693 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,Z6618,Z2226,Z2226⟩,⟨Z3454,Z7228,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z482 76),Z5202,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5817 u48 48),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2438,(R Z6785 u80 80),Z2438,Z2438⟩,⟨Z3665,(R (R Z7463 u80 80) u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),Z5369,(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z1768,Z6028,Z1768,Z1768⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6895,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3884,Z7627,Z3884,Z3884⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5521 u100 100),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R Z1976 u104 104),(R Z6324 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2958 121),Z7045,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4724 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4959 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1097 u30 30),(R Z5557 u60 60),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2117 121),Z6412,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R Z7078 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z298,(R (R Z5133 u84 84) u100 100),Z298,Z298⟩,⟨(R Z1336 u94 94),(R Z5732 u48 48),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u76 Z2275 76),Z6715,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3530,(R Z7300 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5262,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1590,(R (R Z5844 u48 48) u56 56),Z1590,Z1590⟩,⟨(R u121 Z2544 121),Z6814,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3725,Z7524,Z3725,Z3725⟩⟩,⟨⟨Z882,(R Z5398 u48 48),Z882,Z882⟩,⟨Z1827,Z6138,Z1827,Z1827⟩,⟨(R u126 Z2800 126),(R Z6927 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨(R Z4306 u60 60),Z7751,(R Z4306 u60 60),(R Z4306 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5018 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1127 u94 94),(R Z5581 u56 56),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2166,(R Z6476 u104 104),Z2166,Z2166⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7120,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5158 u48 48) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z5762,Z1373,Z1373⟩,⟨Z2328,Z6740,Z2328,Z2328⟩,⟨Z3575,Z7354,Z3575,Z3575⟩⟩,⟨⟨Z650,(R (R Z5295 u48 48) u56 56),Z650,Z650⟩,⟨(R u65 Z1698 65),Z5960,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2599 116),Z6847,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3786,Z7554,Z3786,Z3786⟩⟩,⟨⟨Z917,(R Z5429 u60 60),Z917,Z917⟩,⟨Z1905,(R Z6214 u104 104),Z1905,Z1905⟩,⟨Z2855,Z6953,Z2855,Z2855⟩,⟨(R (R Z4506 u60 60) u100 100),Z7800,(R (R Z4506 u60 60) u100 100),(R (R Z4506 u60 60) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5047,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R (R Z1207 u8 8) u23 23) u32 32) u56 56),(R Z5675 u100 100),(R (R (R (R Z1207 u8 8) u23 23) u32 32) u56 56),(R (R (R (R Z1207 u8 8) u23 23) u32 32) u56 56)⟩,⟨Z2206,Z6548,Z2206,Z2206⟩,⟨Z3355,(R Z7188 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z458,(R (R Z5181 u60 60) u84 84),Z458,Z458⟩,⟨(R (R (R Z1417 u12 12) u32 32) u60 60),(R Z5789 u48 48),(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R (R Z1417 u12 12) u32 32) u60 60)⟩,⟨(R u126 Z2390 126),Z6761,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3633,(R Z7416 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5353 u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1746,Z5996,Z1746,Z1746⟩,⟨(R u116 Z2646 116),Z6880,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3837,Z7606,Z3837,Z3837⟩⟩,⟨⟨Z975,(R Z5481 u48 48),Z975,Z975⟩,⟨Z1955,(R Z6276 u104 104),Z1955,Z1955⟩,⟨(R u57 Z2946 57),Z7000,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4650 u48 48)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5084 u84 84),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u121 Z1271 121),(R (R Z5699 u56 56) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,(R Z6634 u104 104),Z2233,Z2233⟩,⟨Z3472,Z7250,Z3472,Z3472⟩⟩,⟨⟨Z493,(R Z5210 u100 100),Z493,Z493⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5821 u48 48) u60 60),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6794,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3677,(R Z7483 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z817 1),Z5376,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z6044 u80 80),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2719,Z6900,Z2719,Z2719⟩,⟨(R Z4114 u60 60),Z7666,(R Z4114 u60 60),(R Z4114 u60 60)⟩⟩,⟨⟨Z1051,(R Z5526 u100 100),Z1051,Z1051⟩,⟨(R u71 Z2021 71),(R Z6340 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z7055,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4915 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4991 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5562,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),Z6428,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3069 u127 127),Z7084,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5138 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,(R (R Z5736 u48 48) u60 60),Z1341,Z1341⟩,⟨(R u76 Z2284 76),Z6721,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3546,Z7307,Z3546,Z3546⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5272,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R (R Z5850 u48 48) u56 56) u60 60),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R u121 Z2551 121),Z6821,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3738,Z7528,Z3738,Z3738⟩⟩,⟨⟨Z897,Z5403,Z897,Z897⟩,⟨Z1836,Z6158,Z1836,Z1836⟩,⟨(R u126 Z2809 126),(R Z6933 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4362 u60 60),Z7756,(R Z4362 u60 60),(R Z4362 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5027 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),(R (R Z5656 u48 48) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z6502,Z2177,Z2177⟩,⟨(R u64 (R u63 Z3221 63) 64),Z7134,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5166 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R Z5769 u48 48),Z1379,Z1379⟩,⟨Z2339,Z6748,Z2339,Z2339⟩,⟨Z3583,Z7380,Z3583,Z3583⟩⟩,⟨⟨Z654,(R Z5301 u60 60),Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z5970 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2625,Z6859,Z2625,Z2625⟩,⟨Z3803,Z7578,Z3803,Z3803⟩⟩,⟨⟨(R Z941 u3 3),(R Z5448 u100 100),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1919,(R Z6236 u80 80),Z1919,Z1919⟩,⟨Z2864,Z6963,Z2864,Z2864⟩,⟨Z4554,(R Z7809 u104 104),Z4554,Z4554⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z5061 u84 84) u100 100),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R u96 Z1222 96),(R (R Z5680 u48 48) u100 100),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2215,Z6576,Z2215,Z2215⟩,⟨Z3373,(R Z7199 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5188 u60 60) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1423 76),(R Z5797 u48 48),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2396,Z6767,Z2396,Z2396⟩,⟨Z3644,(R Z7427 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R Z5359 u100 100),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1758,Z6004,Z1758,Z1758⟩,⟨Z2658,Z6887,Z2658,Z2658⟩,⟨Z3854,Z7612,Z3854,Z3854⟩⟩,⟨⟨Z982,(R Z5489 u48 48),Z982,Z982⟩,⟨Z1960,(R Z6300 u80 80),Z1960,Z1960⟩,⟨(R u121 Z2950 121),Z7013,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4666 u48 48) u60 60)⟩⟩,⟨⟨⟨Z286,(R (R Z5095 u48 48) u84 84),Z286,Z286⟩,⟨(R u121 Z1279 121),(R (R (R Z5705 u56 56) u60 60) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,Z6652,Z2238,Z2238⟩,⟨Z3498,Z7266,Z3498,Z3498⟩⟩,⟨⟨Z535,(R Z5223 u100 100),Z535,Z535⟩,⟨Z1487,(R Z5826 u60 60),Z1487,Z1487⟩,⟨(R (R Z2503 u80 80) u128 128),Z6799,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3691,Z7493,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z845 65),Z5382,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z6070,Z1805,Z1805⟩,⟨(R (R Z2743 u54 54) u61 61),Z6909,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4154 u84 84),(R Z7713 u104 104),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩,⟨⟨Z1064,Z5534,Z1064,Z1064⟩,⟨(R (R (R Z2052 u8 8) u39 39) u48 48),Z6358,(R (R (R Z2052 u8 8) u39 39) u48 48),(R (R (R Z2052 u8 8) u39 39) u48 48)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7061,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4930 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36042 ok36042)
