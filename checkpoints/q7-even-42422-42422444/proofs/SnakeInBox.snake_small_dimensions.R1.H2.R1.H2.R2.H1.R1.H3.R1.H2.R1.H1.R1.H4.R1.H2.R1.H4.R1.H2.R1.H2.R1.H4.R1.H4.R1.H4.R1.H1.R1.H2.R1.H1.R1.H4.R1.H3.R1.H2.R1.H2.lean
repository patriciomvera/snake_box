import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s26845 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6641584557038233780252) (lf 90117) (lf 90117)) (node (lf 127005875314855) (lf 8265123228703135580212) (lf 127005875314855) (lf 127005875314855)) (node (lf 16107962577) (lf 5682263782215928414216) (lf 16107962577) (lf 16107962577)) (lf 3162371)) (node (node (lf 94568470126724) (lf 8634112140179386712092) (lf 94568470126724) (lf 94568470126724)) (node (lf 1450151) (lf 8634085132875273601078) (lf 1450151) (lf 1450151)) (node (lf 51133398212635) (lf 7010456383720266088468) (lf 51133398212635) (lf 51133398212635)) (lf 3408193)) (node (node (lf 118209782145171) (lf 6715425585324827770924) (lf 118209782145171) (lf 118209782145171)) (node (lf 335897) (lf 126458199326806) (lf 335897) (lf 335897)) (node (lf 55531981545509) (lf 8191327237512327004198) (lf 55531981545509) (lf 55531981545509)) (lf 3441009)) (node (node (lf 2214846491) (lf 8634085127377715462188) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106338197510) (lf 8486511196778003169364) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 130857655943338) (lf 8043555118842196099096))) (node (node (node (lf 1597603) (lf 98966515908636) (lf 1597603) (lf 1597603)) (node (lf 3288670217) (lf 9150620987438333214772) (lf 3288670217) (lf 3288670217)) (node (lf 14497259716) (lf 8560009900915381501960) (lf 14497259716) (lf 14497259716)) (lf 3326223)) (node (node (lf 1204243) (lf 8412526037910170271784) (lf 1204243) (lf 1204243)) (node (lf 7583703081) (lf 119859250413626) (lf 7583703081) (lf 7583703081)) (node (lf 6510321749) (lf 7010483406417541988374) (lf 6510321749) (lf 6510321749)) (lf 3490125)) (node (node (lf 5972959257) (lf 7822239236948668891180) (lf 5972959257) (lf 5972959257)) (node (lf 4094124061) (lf 131956697071716) (lf 4094124061) (lf 4094124061)) (node (lf 57731273252903) (lf 8781650074967428808752) (lf 57731273252903) (lf 57731273252903)) (lf 3219847)) (node (node (lf 123705863938201) (lf 8043600170231632674868) (lf 123705863938201) (lf 123705863938201)) (node (lf 129206375243971) (lf 8634058128869695373398) (lf 129206375243971) (lf 129206375243971)) (lf 62129856716849) (lf 8043600154838469885976))) (node (node (node (lf 11074117765) (lf 9150404801462079504412) (lf 11074117765) (lf 11074117765)) (node (lf 1044931881915957384) (lf 131953610063926) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 122060287959190) (lf 8781623031379431981064) (lf 122060287959190) (lf 122060287959190)) (lf 3178789)) (node (node (lf 83417800140907063963435012) (lf 7822257249148155150376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1532067) (lf 8855392020763685584954) (lf 1532067) (lf 1532067)) (node (lf 123160269373654) (lf 8191327230915257237530) (lf 123160269373654) (lf 123160269373654)) (lf 3244383)) (node (node (lf 972865490711134344) (lf 119858310889516) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 516129) (lf 9150548943038434689100) (lf 516129) (lf 516129)) (node (lf 66528037642343) (lf 8781650082664010203198) (lf 66528037642343) (lf 66528037642343)) (lf 12080021511)) (node (node (lf 55528894275589) (lf 117659824472116) (lf 55528894275589) (lf 55528894275589)) (node (lf 12249052440094493409292) (lf 8412724223781565628506) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 974931) (lf 131951596797976))) (node (node (node (lf 92369178402948) (lf 8043735265026314502172) (lf 92369178402948) (lf 92369178402948)) (node (lf 24741897609229) (lf 8855392018564662329398) (lf 24741897609229) (lf 24741897609229)) (node (lf 136903762043093) (lf 8559955859918876213260) (lf 136903762043093) (lf 136903762043093)) (lf 3244337)) (node (node (lf 117110136283269) (lf 8486421100596199784488) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503480342) (lf 125358016593996) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12986944727638820388896) (lf 7674593222366639472676) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3424615)) (node (node (lf 119859250946194) (lf 8486457131592242069548) (lf 119859250946194) (lf 119859250946194)) (node (lf 11953868503918561476612) (lf 8855491109851092566092) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 132506789388457) (lf 8264843990133075312664)) (node (node (lf 125906229436549) (lf 9150503893848021368884) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989319) (lf 9150621011627589025888) (lf 6375989319) (lf 6375989319)) (lf 8121032793) (lf 8634040080386325397528)))) (node (node (node (node (lf 155659) (lf 8043537106642709839900) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 8855419039062914973748) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839151171) (lf 5903633718300100444168) (lf 5839151171) (lf 5839151171)) (lf 3482023)) (node (node (lf 918828892453707908) (lf 6715389554328785485864) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1564843) (lf 8634103147273783115830) (lf 1564843) (lf 1564843)) (node (lf 12765570287955625000986) (lf 7231844334202947633172) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227973)) (node (node (lf 117659959222418) (lf 7822230229749414133804) (lf 117659959222418) (lf 117659959222418)) (node (lf 1531963) (lf 123159932829786) (lf 1531963) (lf 1531963)) (node (lf 13134550210374361710628) (lf 7674728333653995716650) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3359091)) (node (node (lf 2080595991) (lf 8855464070661142249516) (lf 2080595991) (lf 2080595991)) (node (lf 14362927298) (lf 8486529211176512684116) (lf 14362927298) (lf 14362927298)) (lf 7584211047) (lf 6715425574329711493144))) (node (node (node (lf 1409359877) (lf 8264952078723155656732) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824421) (lf 102266795671606) (lf 97318121824421) (lf 97318121824421)) (node (lf 118761551593620) (lf 8191093033839028895752) (lf 118761551593620) (lf 118761551593620)) (lf 3227927)) (node (node (lf 5570224147) (lf 6863008542915004121128) (lf 5570224147) (lf 5570224147)) (node (lf 11879686313) (lf 128655343566906) (lf 11879686313) (lf 11879686313)) (node (lf 6241820701) (lf 8191210135125922136086) (lf 6241820701) (lf 6241820701)) (lf 3342673)) (node (node (lf 119307280507029) (lf 8412535047308448284716) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 136354877866086) (lf 4094074925) (lf 4094074925)) (node (lf 108203214755541699262988326) (lf 8781532989073698357310) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3441021)) (node (node (lf 2617548835) (lf 8633895980591412068404) (lf 2617548835) (lf 2617548835)) (node (lf 128656552321218) (lf 8486511197877514797142) (lf 128656552321218) (lf 128656552321218)) (lf 1657386792661942320) (lf 102264782405656))) (node (node (node (lf 13221798021) (lf 117658213859356) (lf 13221798021) (lf 13221798021)) (node (lf 10994520700901422022666) (lf 8043699250522946633782) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1777753) (lf 5903624713299868942348) (lf 1777753) (lf 1777753)) (lf 3227943)) (node (node (lf 99516339626131) (lf 117659019165736) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074917) (lf 8412724206189379584058) (lf 4094074917) (lf 4094074917)) (node (lf 14967062742) (lf 7969786161343779700768) (lf 14967062742) (lf 14967062742)) (lf 3408225)) (node (node (lf 32437539397651) (lf 128654404042796) (lf 32437539397651) (lf 32437539397651)) (node (lf 401441) (lf 8634058123372137234508) (lf 401441) (lf 401441)) (node (lf 66527500738601) (lf 8560226106682844512324) (lf 66527500738601) (lf 66527500738601)) (lf 14227767307)) (node (node (lf 125905424130211) (lf 126455917625396) (lf 125905424130211) (lf 125905424130211)) (node (lf 114912724033677) (lf 9150593986731289870426) (lf 114912724033677) (lf 114912724033677)) (lf 8121147495) (lf 8486421091800106762264))) (node (node (node (lf 11275534473) (lf 9150539909450900865052) (lf 11275534473) (lf 11275534473)) (node (lf 11068316684945203691532) (lf 8412679167994082541622) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 136904298930389) (lf 7010456379322219577356) (lf 136904298930389) (lf 136904298930389)) (lf 3424565)) (node (node (lf 7822230220957683957892) (lf 8634031081983163662376) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 450613) (lf 136353133035596) (lf 450613) (lf 450613)) (node (lf 123710025113761) (lf 8191147092427720228900) (lf 123710025113761) (lf 123710025113761)) (lf 3309929)) (node (node (lf 15944730714125) (lf 8265105209906579554348) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 8265105231896812109908) (lf 125908377182403) (lf 125908377182403)) (lf 1117024664621465768) (lf 9150287705672744402968)) (node (node (lf 8412526037914533249156) (lf 8412670159695316156468) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62127843434573) (lf 9150621013826612281444) (lf 62127843434573) (lf 62127843434573)) (lf 761917) (lf 8634058094784834912280)))) (node (node (node (node (lf 548883) (lf 6715389547731715719196) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 8634085131775761973300) (lf 26940786663433) (lf 26940786663433)) (node (lf 51133264076869) (lf 8191029983444245594120) (lf 51133264076869) (lf 51133264076869)) (lf 3260681)) (node (node (lf 1140957193) (lf 6715425583125804515368) (lf 1140957193) (lf 1140957193)) (node (lf 1958079) (lf 8855473083357955145782) (lf 1958079) (lf 1958079)) (node (lf 122610245001371) (lf 8191210134026410508308) (lf 122610245001371) (lf 122610245001371)) (lf 3260743)) (node (node (lf 2214797335) (lf 8412526040109193527340) (lf 2214797335) (lf 2214797335)) (node (lf 11584834534455803985946) (lf 136354072559706) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15571132612) (lf 8191210149419573297200) (lf 15571132612) (lf 15571132612)) (lf 3252619)) (node (node (lf 6375858207) (lf 9150620983040286703660) (lf 6375858207) (lf 6375858207)) (node (lf 126458200121538) (lf 8634112170965712289876) (lf 126458200121538) (lf 126458200121538)) (lf 132507192090855) (lf 7896017195049270280216))) (node (node (node (lf 4630618117) (lf 9150395794262824747036) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 112162400469046) (lf 128104447402121) (lf 128104447402121)) (node (lf 52232641372183) (lf 8191102041038283653128) (lf 52232641372183) (lf 52232641372183)) (lf 3244315)) (node (node (lf 1220755) (lf 7896026211044618059816) (lf 1220755) (lf 1220755)) (node (lf 131953275011240) (lf 8412634134196832010298) (lf 131953275011240) (lf 131953275011240)) (node (lf 6510338139) (lf 8781650060673777647638) (lf 6510338139) (lf 6510338139)) (lf 3359063)) (node (node (lf 88520954912905) (lf 102266124582956) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228341815) (lf 8043735291414593568844) (lf 4228341815) (lf 4228341815)) (node (lf 130857454854342) (lf 7969930293024530235454) (lf 130857454854342) (lf 130857454854342)) (lf 3359103)) (node (node (lf 11476967587) (lf 7822257255745224917044) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 8634103164865969160278) (lf 1679437) (lf 1679437)) (lf 16175194321) (lf 112160387203096))) (node (node (node (lf 319495) (lf 128653330300956) (lf 319495) (lf 319495)) (node (lf 15772000427) (lf 8633995060882726027318) (lf 15772000427) (lf 15772000427)) (node (lf 66526963769431) (lf 6493920523659648335884) (lf 66526963769431) (lf 66526963769431)) (lf 3195179)) (node (node (lf 99516339658901) (lf 126455112319016) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148056213) (lf 8855464078357723643962) (lf 12148056213) (lf 12148056213)) (node (lf 53332690018385) (lf 8191210140623480274976) (lf 53332690018385) (lf 53332690018385)) (lf 3375461)) (node (node (lf 85232590831888008332066826) (lf 8043699245025388494892) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 8486511192379956658252) (lf 5033730115) (lf 5033730115)) (node (lf 13282196226605860044840) (lf 8781650087062056714310) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 6198808653873847435288)) (node (node (lf 95119098552453) (lf 7822338320538517733428) (lf 95119098552453) (lf 95119098552453)) (node (lf 112713499443340) (lf 8855491117547673960538) (lf 112713499443340) (lf 112713499443340)) (lf 974935) (lf 8412670144302153367576))) (node (node (node (lf 614411) (lf 9150566931048665137180) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 9150548930943806783542) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008925627905638552) (lf 7231844329804901122060) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3424567)) (node (node (lf 84022336846697872777953286) (lf 8265123222106065813544) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 450585) (lf 125358553464916) (lf 450585) (lf 450585)) (node (lf 1013431976446263456) (lf 8191327236412815376420) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3441003)) (node (node (lf 88521223397525) (lf 9150548925446248644652) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182341) (lf 9150548947436481200212) (lf 125908377182341) (lf 125908377182341)) (lf 61030076604459) (lf 7822176175558769311768)) (node (node (lf 10846928731713944436742) (lf 9150539922645040398388) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 62127843418129) (lf 8855491124144743727206) (lf 62127843418129) (lf 62127843418129)) (lf 210014640652382) (lf 8634085116382599184408)))) (node (node (node (node (lf 1335429) (lf 8855211860285916020764) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 8634103146174271488052) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544200349672429731860) (lf 6125039683181291503624) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3211535)) (node (node (lf 5435957257) (lf 7822230227550390878248) (lf 5435957257) (lf 5435957257)) (node (lf 26941055115281) (lf 9150666024534118629430) (lf 26941055115281) (lf 26941055115281)) (node (lf 6510321755) (lf 8560289130689348747284) (lf 6510321755) (lf 6510321755)) (lf 3195211)) (node (node (lf 2214797333) (lf 9150395803058917769260) (lf 2214797333) (lf 2214797333)) (node (lf 104466155389082) (lf 131956428636256) (lf 104466155389082) (lf 104466155389082)) (node (lf 127558718357668) (lf 8191291214212866113584) (lf 127558718357668) (lf 127558718357668)) (lf 3449251)) (node (node (lf 53328528777241) (lf 100067638165556) (lf 53328528777241) (lf 53328528777241)) (node (lf 99739700883462732043010058) (lf 9150639019429028773972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131957436268774) (lf 8855247886883911794712))) (node (node (node (lf 10000343173) (lf 7822239228152575868956) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289417) (lf 123157516910646) (lf 128104984289417) (lf 128104984289417)) (node (lf 122610110881943) (lf 7969849198544423469064) (lf 122610110881943) (lf 122610110881943)) (lf 3522845)) (node (node (lf 1220629) (lf 8633895973994342301736) (lf 1220629) (lf 1220629)) (node (lf 1482899) (lf 7896161328929044070458) (lf 1482899) (lf 1482899)) (node (lf 6376087639) (lf 7969849208440028119066) (lf 6376087639) (lf 6376087639)) (lf 3391835)) (node (node (lf 720660063086346376) (lf 9150422824656682041388) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228341815) (lf 8634031101774372962380) (lf 4228341815) (lf 4228341815)) (node (lf 130857387475110) (lf 8191327250706466537534) (lf 130857387475110) (lf 130857387475110)) (lf 3473791)) (node (node (lf 55528894275619) (lf 8855274923874838855732) (lf 55528894275619) (lf 55528894275619)) (node (lf 51132727140365) (lf 9150621006130030886998) (lf 51132727140365) (lf 51132727140365)) (lf 16175145137) (lf 123155503644696))) (node (node (node (lf 9740061023700435124228) (lf 8043699236229295472668) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 8265096208204882935862) (lf 1417261) (lf 1417261)) (node (lf 53332287332377) (lf 7453151215494289850380) (lf 53332287332377) (lf 53332287332377)) (lf 3391789)) (node (node (lf 117110136316053) (lf 7822338313941447966760) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309015) (lf 116561923440716) (lf 4228309015) (lf 4228309015)) (node (lf 53332287299617) (lf 8191237162221244547104) (lf 53332287299617) (lf 53332287299617)) (lf 3506533)) (node (node (lf 120409073868947) (lf 7896161321232462676012) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 8634103159368411021388) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803303) (lf 8560289163674697580624) (lf 136905372803303) (lf 136905372803303)) (lf 6862891440528599253016)) (node (node (lf 125905424130181) (lf 8412634130898297126964) (lf 125905424130181) (lf 125905424130181)) (node (lf 7449747535) (lf 8855464099248444571744) (lf 7449747535) (lf 7449747535)) (lf 7986667575) (lf 8043744270026546003992))) (node (node (node (lf 95118293049477) (lf 8855446047466539712540) (lf 95118293049477) (lf 95118293049477)) (node (lf 96768634470540) (lf 8855419040162426601526) (lf 96768634470540) (lf 96768634470540)) (node (lf 1794139) (lf 8781650055176219508748) (lf 1794139) (lf 1794139)) (lf 3473723)) (node (node (lf 84023517546408279781031942) (lf 8855446054063609479208) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 434217) (lf 136353669906516) (lf 434217) (lf 434217)) (node (lf 6913024067) (lf 7969849215037097885734) (lf 6913024067) (lf 6913024067)) (lf 3309935)) (node (node (lf 87971467575444) (lf 8855419034664868462636) (lf 87971467575444) (lf 87971467575444)) (node (lf 1026937276495052932) (lf 8634058127770183745620) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1630361895557480490) (lf 6862963498122637312024)) (node (node (lf 10847144912192639614982) (lf 8486466143189543338036) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 132506252353741) (lf 5460866824533992112136) (lf 132506252353741) (lf 132506252353741)) (lf 2040049) (lf 9150611964845915668504))))) (node (node (node (node (node (lf 155653) (lf 6715371533333206204444) (lf 155653) (lf 155653)) (node (lf 15503646887) (lf 8412697181293080428596) (lf 15503646887) (lf 15503646887)) (node (lf 5839167571) (lf 5903624711100845686792) (lf 5839167571) (lf 5839167571)) (lf 3187075)) (node (node (lf 112160656171140) (lf 9150620974244193681436) (lf 112160656171140) (lf 112160656171140)) (node (lf 1564849) (lf 8855446061760190873654) (lf 1564849) (lf 1564849)) (node (lf 52232909905995) (lf 7231817312605183361044) (lf 52232909905995) (lf 52232909905995)) (lf 3522881)) (node (node (lf 100065759912082) (lf 6862999537914772619308) (lf 100065759912082) (lf 100065759912082)) (node (lf 991273) (lf 128657222615126) (lf 991273) (lf 991273)) (node (lf 57731139018789) (lf 8560262118987189125158) (lf 57731139018789) (lf 57731139018789)) (lf 3457393)) (node (node (lf 2214846487) (lf 8855446056262632734764) (lf 2214846487) (lf 2214846487)) (node (lf 12027736550504854511622) (lf 8634085149367948017748) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1957999) (lf 8264916047727113371672))) (node (node (node (lf 106663500726404) (lf 7527082315773431414812) (lf 106663500726404) (lf 106663500726404)) (node (lf 7046832169) (lf 8855491096656953032756) (lf 7046832169) (lf 7046832169)) (node (lf 14497259668) (lf 6125057697579801018376) (lf 14497259668) (lf 14497259668)) (lf 3277077)) (node (node (lf 1543675923) (lf 8633886966795087544360) (lf 1543675923) (lf 1543675923)) (node (lf 62125695639569) (lf 123157785346106) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510321741) (lf 7969714098252183502870) (lf 6510321741) (lf 6510321741)) (lf 3178833)) (node (node (lf 5972893705) (lf 7896026213243641315372) (lf 5972893705) (lf 5972893705)) (node (lf 499765) (lf 136354743648356) (lf 499765) (lf 499765)) (node (lf 61029808136231) (lf 7674728344649111994430) (lf 61029808136231) (lf 61029808136231)) (lf 3375485)) (node (node (lf 15033704604) (lf 8264961099116549947444) (lf 15033704604) (lf 15033704604)) (node (lf 129207314784459) (lf 8855419057754612645974) (lf 129207314784459) (lf 129207314784459)) (lf 62129454063665) (lf 8264961083723387158552))) (node (node (node (lf 13221601413) (lf 102265050841116) (lf 13221601413) (lf 13221601413)) (node (lf 1044931881915941000) (lf 136351656640566) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 118761685827734) (lf 8781650052977196253192) (lf 118761685827734) (lf 118761685827734)) (lf 3195173)) (node (node (lf 86321931657363) (lf 9150422822457658785832) (lf 86321931657363) (lf 86321931657363)) (node (lf 1532051) (lf 9150539925943575281722) (lf 1532051) (lf 1532051)) (node (lf 123160269373654) (lf 8781650062872800903194) (lf 123160269373654) (lf 123160269373654)) (lf 3277151)) (node (node (lf 972865490711117960) (lf 123156845821996) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228259873) (lf 8265123241897275113548) (lf 4228259873) (lf 4228259873)) (node (lf 62129454243881) (lf 8781695118660283990078) (lf 62129454243881) (lf 62129454243881)) (lf 12080021515)) (node (node (lf 88253503491431971867082756) (lf 119858847760436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724082885) (lf 8486511200076538052698) (lf 114912724082885) (lf 114912724082885)) (lf 811091) (lf 136349643374616))) (node (node (node (lf 10201669764) (lf 8265096193911231774748) (lf 10201669764) (lf 10201669764)) (node (lf 33538393350181) (lf 9150539923744552026166) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311441764505) (lf 8781316788803793485836) (lf 119311441764505) (lf 119311441764505)) (lf 3326257)) (node (node (lf 6641530511650192507012) (lf 7896161319033439420456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819292311) (lf 126457528238156) (lf 12819292311) (lf 12819292311)) (node (lf 123710025179345) (lf 8191102056431446442020) (lf 123710025179345) (lf 123710025179345)) (lf 3457383)) (node (node (lf 1286173) (lf 8855392013067104190508) (lf 1286173) (lf 1286173)) (node (lf 11953940561512599404548) (lf 9150639015030982262860) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 136904835899561) (lf 8412417942723020161048)) (node (node (lf 6641602578041397330052) (lf 7896161325630509187124) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449731143) (lf 8855491120846208843872) (lf 7449731143) (lf 7449731143)) (lf 1693419988264484952) (lf 8855401009271242670104)))) (node (node (node (node (lf 286731) (lf 8264898035527627112476) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 9150566944242804670516) (lf 2751782949) (lf 2751782949)) (node (lf 5839151123) (lf 7010438362724686807048) (lf 5839151123) (lf 5839151123)) (lf 3178761)) (node (node (lf 647185) (lf 94569274638376) (lf 647185) (lf 647185)) (node (lf 1958059) (lf 8855464076158700388406) (lf 1958059) (lf 1958059)) (node (lf 12765570287955624935450) (lf 7674566191972782178324) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3162439)) (node (node (lf 1253401) (lf 7896017206044386557996) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 125358956118106) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603336999258325028) (lf 8560226092389193351210) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391859)) (node (node (lf 4228112411) (lf 9150611975841031946284) (lf 4228112411) (lf 4228112411)) (node (lf 15436669122) (lf 8634103163766457532500) (lf 15436669122) (lf 15436669122)) (lf 7449960551) (lf 98966247473176))) (node (node (node (lf 2483101701) (lf 8412526031313100505116) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 7822257256844736544822) (lf 92919941079177) (lf 92919941079177)) (node (lf 1761367) (lf 6494001586253917896712) (lf 1761367) (lf 1761367)) (lf 3277079)) (node (node (lf 5570256915) (lf 100066832859176) (lf 5570256915) (lf 5570256915)) (node (lf 16174686381) (lf 131953878499386) (lf 16174686381) (lf 16174686381)) (node (lf 6241755165) (lf 7674728322658879438870) (lf 6241755165) (lf 6241755165)) (lf 3391829)) (node (node (lf 88520954929289) (lf 8633895976193365557292) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094074909) (lf 131957099724906) (lf 4094074909) (lf 4094074909)) (node (lf 131407277777095) (lf 7969885257028256448574) (lf 131407277777095) (lf 131407277777095)) (lf 3473789)) (node (node (lf 2885984291) (lf 8855256909476329340980) (lf 2885984291) (lf 2885984291)) (node (lf 128657491853515) (lf 8855446079352376918102) (lf 128657491853515) (lf 128657491853515)) (lf 1657386792259289136) (lf 7822257240352062128152))) (node (node (node (lf 7231862348606289805445) (lf 119857237147676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994736873683535806474) (lf 8265060179407863906358) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53332287348821) (lf 6051198665889813790732) (lf 53332287348821) (lf 53332287348821)) (lf 3260711)) (node (node (lf 117108525670547) (lf 119858042454056) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094074901) (lf 8486511182484352008250) (lf 4094074901) (lf 4094074901)) (node (lf 1843297) (lf 7231979448788838760480) (lf 1843297) (lf 1843297)) (lf 3440993)) (node (node (lf 50031738724379) (lf 131952938975276) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441185969645944864) (lf 8855419052257054507084) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 66528037642281) (lf 8191327254005001420868) (lf 66528037642281) (lf 66528037642281)) (lf 15301640199)) (node (node (lf 125905692565667) (lf 128654940913716) (lf 125905692565667) (lf 125905692565667)) (node (lf 114362968260804) (lf 8634103167064992415834) (lf 114362968260804) (lf 114362968260804)) (lf 8121147479) (lf 8855355973274968883224))) (node (node (node (lf 106507) (lf 8043744272225569259548) (lf 106507) (lf 106507)) (node (lf 11068316686594672459788) (lf 8486466144289054965814) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 123709622493337) (lf 7231817308207136849932) (lf 123709622493337) (lf 123709622493337)) (lf 3473717)) (node (node (lf 1237015) (lf 8043744278822639026216) (lf 1237015) (lf 1237015)) (node (lf 3691421721) (lf 117661971955796) (lf 3691421721) (lf 3691421721)) (node (lf 15101321377) (lf 8191210142822503530532) (lf 15101321377) (lf 15101321377)) (lf 3342697)) (node (node (lf 18143888187405) (lf 8412679162496524402732) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377247941) (lf 8486466160781729382484) (lf 125908377247941) (lf 125908377247941)) (lf 1117024664621449384) (lf 6715371531134182948888)) (node (node (lf 8412526040113556504708) (lf 8486457135990288580660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 62128917192783) (lf 8855491123045232099428) (lf 62128917192783) (lf 62128917192783)) (lf 25502122044) (lf 8855419023669752184856)))) (node (node (node (node (lf 548899) (lf 6862963500321660567580) (lf 548899) (lf 548899)) (node (lf 57727649128487) (lf 8855446060660679245876) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933972254741) (lf 8559964864919107715080) (lf 48933972254741) (lf 48933972254741)) (lf 3293449)) (node (node (lf 2214731789) (lf 6862999535715749363752) (lf 2214731789) (lf 2214731789)) (node (lf 1071961176731369638) (lf 9150620988537844842550) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14899962058) (lf 8781505944386189901844) (lf 14899962058) (lf 14899962058)) (lf 3293511)) (node (node (lf 1677910025) (lf 8486313016404165951532) (lf 1677910025) (lf 1677910025)) (node (lf 1414163272302936090) (lf 125359358771296) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 15571132580) (lf 8781505959779352690736) (lf 15571132580) (lf 15571132580)) (lf 3375481)) (node (node (lf 86441664369572614550798358) (lf 9150638997438796218412) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1663051) (lf 8855473099850629562452) (lf 1663051) (lf 1663051)) (lf 16175194347) (lf 8043591147639215128600))) (node (node (node (lf 2483200005) (lf 6863008536317934354460) (lf 2483200005) (lf 2483200005)) (node (lf 97318121808009) (lf 116560447045686) (lf 97318121808009) (lf 97318121808009)) (node (lf 103367511432038939215151174) (lf 8560036922513145774088) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277083)) (node (node (lf 10403111059) (lf 8264961092519480180776) (lf 10403111059) (lf 10403111059)) (node (lf 1499317) (lf 8486421110491804434490) (lf 1499317) (lf 1499317)) (node (lf 6510338135) (lf 6125039693076896153626) (lf 6510338135) (lf 6510338135)) (lf 3424599)) (node (node (lf 119307817394325) (lf 7527109346167288709164) (lf 119307817394325) (lf 119307817394325)) (node (lf 516155) (lf 8265096220299510841420) (lf 516155) (lf 516155)) (node (lf 130857454854310) (lf 8191291221909447508030) (lf 130857454854310) (lf 130857454854310)) (lf 3383707)) (node (node (lf 1351843) (lf 8264979113515059462196) (lf 1351843) (lf 1351843)) (node (lf 44535388921925) (lf 8855464093750886432854) (lf 44535388921925) (lf 44535388921925)) (lf 16175194289) (lf 116558433779736))) (node (node (node (lf 581639) (lf 131951865233436) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 8855355989767643299894) (lf 129204227498147) (lf 129204227498147)) (node (lf 53332287348761) (lf 7010429357724455305228) (lf 53332287348761) (lf 53332287348761)) (lf 3244331)) (node (node (lf 117108525703317) (lf 128654135607336) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148048020) (lf 8634112156672061128762) (lf 12148048020) (lf 12148048020)) (node (lf 53332690018337) (lf 8781505950983259668512) (lf 53332690018337) (lf 53332690018337)) (lf 3391845)) (node (node (lf 85232590957989897410068490) (lf 8265060173910305767468) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 8634085144969901506636) (lf 5033746499) (lf 5033746499)) (node (lf 132506789404901) (lf 8191327257303536304202) (lf 132506789404901) (lf 132506789404901)) (lf 6346382606463792283672)) (node (node (lf 125905692598437) (lf 7896125296833490157620) (lf 125905692598437) (lf 125905692598437)) (node (lf 114362968211596) (lf 9150639022727563657306) (lf 114362968211596) (lf 114362968211596)) (lf 974903) (lf 8486457120597125791768))) (node (node (node (lf 1155085) (lf 8412724189696705167388) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 8265123229802647207990) (lf 97318390243469) (lf 97318390243469)) (node (lf 1117012018962530456) (lf 8191210129628363997196) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3277113)) (node (node (lf 84023517438318590189256710) (lf 8855419032465845207080) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 991287) (lf 126458065109076) (lf 991287) (lf 991287)) (node (lf 6913040483) (lf 8560289139485441769508) (lf 6913040483) (lf 6913040483)) (lf 3457387)) (node (node (lf 88521223397517) (lf 8265123224305089069100) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276964839618) (lf 8265123246295321624660) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1630363545429098570) (lf 8855193843688383250456)) (node (node (lf 10847144904496058220550) (lf 8043744285419708792884) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12396644407632502292496) (lf 9150639029324633423974) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 210014640652350) (lf 9150593950447406153752)))) (node (node (node (node (lf 1597573) (lf 9150359765465805717532) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 8855464075059188760628) (lf 3288670245) (lf 3288670245)) (node (lf 12544200348022960848916) (lf 7010483398720960593928) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3244303)) (node (node (lf 3288604689) (lf 7896017203845363302440) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672361) (lf 112162668904506) (lf 62125695672361) (lf 62125695672361)) (node (lf 6241869909) (lf 8781650059574266019860) (lf 6241869909) (lf 6241869909)) (lf 3244363)) (node (node (lf 1677893641) (lf 6863008545114027376684) (lf 1677893641) (lf 1677893641)) (node (lf 499771) (lf 136354475212896) (lf 499771) (lf 499771)) (node (lf 1892455) (lf 8191327243009885143088) (lf 1892455) (lf 1892455)) (lf 3473785)) (node (node (lf 6509830173) (lf 7527091336166825705524) (lf 6509830173) (lf 6509830173)) (node (lf 99740291179273090748661770) (lf 9150666041026793046100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1974385) (lf 9150395792063801491480))) (node (node (node (lf 11074084997) (lf 8043600157037493141532) (lf 11074084997) (lf 11074084997)) (node (lf 792726454291169416) (lf 125356540198966) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119311441649815) (lf 8191210127429340741640) (lf 119311441649815) (lf 119311441649815)) (lf 3522847)) (node (node (lf 46732801122323) (lf 8855256902879259574312) (lf 46732801122323) (lf 46732801122323)) (node (lf 1532087) (lf 8043735281518988918842) (lf 1532087) (lf 1532087)) (node (lf 6376054815) (lf 8191210137324945391642) (lf 6376054815) (lf 6376054815)) (lf 3440987)) (node (node (lf 7969714099905612644488) (lf 112161729380396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819316918) (lf 8855392030659290234956) (lf 12819316918) (lf 12819316918)) (node (lf 1908841) (lf 8560262132181328658494) (lf 1908841) (lf 1908841)) (lf 3506559)) (node (node (lf 55528357437477) (lf 9150422829054728552500) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249052440094493458500) (lf 8855491115348650704982) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 132506789224625) (lf 125354526933016))) (node (node (node (lf 9740061028098481635332) (lf 8265060165114212745244) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941055131685) (lf 8412670160794827784246) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426865689) (lf 7674512144379207122956) (lf 66526426865689) (lf 66526426865689)) (lf 3457325)) (node (node (lf 99516339626117) (lf 7896125290236420390952) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691307031) (lf 117661435084876) (lf 3691307031) (lf 3691307031)) (node (lf 12986944728738600517712) (lf 8191327234213792120864) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539301)) (node (node (lf 102265051635858) (lf 8043735273822407524396) (lf 102265051635858) (lf 102265051635858)) (node (lf 111063963566275) (lf 8855464088253328293964) (lf 111063963566275) (lf 111063963566275)) (node (lf 132506789404841) (lf 8781650092559614853200) (lf 132506789404841) (lf 132506789404841)) (lf 85772107743256)) (node (node (lf 99517413499013) (lf 8486421107193269551156) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302214727) (lf 9150612004428334268512) (lf 5302214727) (lf 5302214727)) (lf 2039929) (lf 8265105198911463276568))) (node (node (node (lf 112710479093893) (lf 9150593952646429409308) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119165653132) (lf 9150566945342316298294) (lf 95119165653132) (lf 95119165653132)) (node (lf 52233044189267) (lf 5903633724897170210836) (lf 52233044189267) (lf 52233044189267)) (lf 3506491)) (node (node (lf 100615582834835) (lf 9150593959243499175976) (lf 100615582834835) (lf 100615582834835)) (node (lf 434201) (lf 119861129461846) (lf 434201) (lf 434201)) (node (lf 6913024035) (lf 8191210143922015158310) (lf 6913024035) (lf 6913024035)) (lf 3342703)) (node (node (lf 87971467575436) (lf 9150566939844758159404) (lf 87971467575436) (lf 87971467575436)) (node (lf 1026937276964839556) (lf 8855419056655101018196) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15973834954) (lf 94568200896536)) (node (node (lf 100616656707747) (lf 8634040095779488186420) (lf 100616656707747) (lf 100616656707747)) (node (lf 131956429430988) (lf 5682227753418909384712) (lf 131956429430988) (lf 131956429430988)) (lf 2040033) (lf 8634112137980363456536))))) (node (node (node (node (node (lf 286725) (lf 92369446043676) (lf 286725) (lf 286725)) (node (lf 1035927981128999074) (lf 8486484157588052852788) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6107603027) (lf 7674512142180183867400) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 112161729912964) (lf 9150638988642703196188) (lf 112161729912964) (lf 112161729912964)) (node (lf 1958065) (lf 9150593966940080570422) (lf 1958065) (lf 1958065)) (node (lf 50033349713947) (lf 6125039689778361270292) (lf 50033349713947) (lf 50033349713947)) (lf 3547567)) (node (node (lf 117657945956498) (lf 98967589650476) (lf 117657945956498) (lf 117657945956498)) (node (lf 991257) (lf 131955757547606) (lf 991257) (lf 991257)) (node (lf 1603338648727339076) (lf 8781650069469870669862) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3482023)) (node (node (lf 4228128799) (lf 9150593961442522431532) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 8855446078252865290324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856929895) (lf 8855211858086892765208))) (node (node (node (lf 1089541) (lf 7822230220953321111580) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 9150639001836842729524) (lf 57727649128457) (lf 57727649128457)) (node (lf 118761551593620) (lf 6493992579054663139336) (lf 118761551593620) (lf 118761551593620)) (lf 3162391)) (node (node (lf 1812111379) (lf 8855247895680004816936) (lf 1812111379) (lf 1812111379)) (node (lf 7583703057) (lf 125356808634426) (lf 7583703057) (lf 7583703057)) (node (lf 6510321693) (lf 8191075027137100775446) (lf 6510321693) (lf 6510321693)) (lf 3211601)) (node (node (lf 88520954929301) (lf 8043600165833586163756) (lf 88520954929301) (lf 88520954929301)) (node (lf 499757) (lf 128658296356966) (lf 499757) (lf 499757)) (node (lf 108203214782563847118798918) (lf 7969876249829001691198) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391869)) (node (node (lf 15033704600) (lf 8412535051706494795828) (lf 15033704600) (lf 15033704600)) (node (lf 129207314768067) (lf 9150566962934502342742) (lf 129207314768067) (lf 129207314768067)) (lf 1657386792662138960) (lf 8633895965198249279512))) (node (node (node (lf 11074183301) (lf 112160655638556) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 7822338321638029361206) (lf 1400875) (lf 1400875)) (node (lf 999917878962077846) (lf 5534689831825006821388) (lf 999917878962077846) (lf 999917878962077846)) (lf 3162407)) (node (node (lf 99516071190675) (lf 112161460944936) (lf 99516071190675) (lf 99516071190675)) (node (lf 837769598329962642) (lf 8265123232001670463546) (lf 837769598329962642) (lf 837769598329962642)) (node (lf 15034212570) (lf 6125057710773940551712) (lf 15034212570) (lf 15034212570)) (lf 3318163)) (node (node (lf 1269787) (lf 125355869110316) (lf 1269787) (lf 1269787)) (node (lf 499761) (lf 8412697194487219961932) (lf 499761) (lf 499761)) (node (lf 66528037642341) (lf 7969930296323065118788) (lf 66528037642341) (lf 66528037642341)) (lf 12214255623)) (node (node (lf 95119098552483) (lf 123157382692916) (lf 95119098552483) (lf 95119098552483)) (node (lf 114912724082829) (lf 8634085152666482901082) (lf 114912724082829) (lf 114912724082829)) (lf 203417570787410) (lf 8043699234030272217112))) (node (node (node (lf 11275411588) (lf 8486457122796149047324) (lf 11275411588) (lf 11275411588)) (node (lf 11068316686594672508964) (lf 8043744286519220420662) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 123709622509721) (lf 6125012663782550487052) (lf 123709622509721) (lf 123709622509721)) (lf 3375413)) (node (node (lf 7822122132367603810436) (lf 8043735271623384268840) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282290327) (lf 128656551526476) (lf 12282290327) (lf 12282290327)) (node (lf 15101321433) (lf 8191120070829955956772) (lf 15101321433) (lf 15101321433)) (lf 3178857)) (node (node (lf 18143888236565) (lf 9150539918246993887276) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 9150666036628746534988) (lf 117111747289283) (lf 117111747289283)) (lf 1117024664621465828) (lf 8486204919017992585240)) (node (node (lf 8412526040113757855906) (lf 8043735278220454035508) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449862223) (lf 9150639026026098540640) (lf 7449862223) (lf 7449862223)) (lf 16712016089) (lf 8265123213309972791320)))) (node (node (node (node (lf 548875) (lf 9150341751067296202780) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 8412724202890844700724) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132995625029) (lf 7674521149379438624776) (lf 51132995625029) (lf 51132995625029)) (lf 3211529)) (node (node (lf 647199) (lf 8043555127638289121320) (lf 647199) (lf 647199)) (node (lf 1564839) (lf 9150611981338590085174) (lf 1564839) (lf 1564839)) (node (lf 12765561280206010400794) (lf 8191075026037589147668) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3211591)) (node (node (lf 1677910037) (lf 8043591158634331406380) (lf 1677910037) (lf 1677910037)) (node (lf 1414164371881812010) (lf 128657491050586) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 1603338648727093284) (lf 8560262121186212380714) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3424627)) (node (node (lf 4228112407) (lf 8634112148975479734316) (lf 4228112407) (lf 4228112407)) (node (lf 126458200121538) (lf 8855464092651374805076) (lf 126458200121538) (lf 126458200121538)) (lf 7449960527) (lf 7527082313574408159256))) (node (node (node (lf 4630585349) (lf 8486313007608072929308) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402149) (lf 8412553067204515938358) (lf 128104447402149) (lf 128104447402149)) (node (lf 52232775721031) (lf 7674593206973476683784) (lf 52232775721031) (lf 52232775721031)) (lf 3293463)) (node (node (lf 10134659219) (lf 7527091329569755938856) (lf 10134659219) (lf 10134659219)) (node (lf 16174686377) (lf 136351925076026) (lf 16174686377) (lf 16174686377)) (node (lf 1826911) (lf 8560226081394077073430) (lf 1826911) (lf 1826911)) (lf 3424597)) (node (node (lf 119307817394327) (lf 8855256905078282829868) (lf 119307817394327) (lf 119307817394327)) (node (lf 4094009373) (lf 136355146301546) (lf 4094009373) (lf 4094009373)) (node (lf 128108608413863) (lf 8781541996272953114686) (lf 128108608413863) (lf 128108608413863)) (lf 3506557)) (node (node (lf 2886000675) (lf 9150404814656219037748) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173263995074) (lf 9150593984532266614870) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 16175194345) (lf 7896044216647034552344))) (node (node (node (lf 73735) (lf 123155772080156) (lf 73735) (lf 73735)) (node (lf 10994736881380117200906) (lf 8412634131997808754742) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526426882133) (lf 6124985642184786214924) (lf 66526426882133) (lf 66526426882133)) (lf 3309863)) (node (node (lf 117110136283283) (lf 123156577386536) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557072917) (lf 8855446063959214129210) (lf 3557072917) (lf 3557072917)) (node (lf 53332690051161) (lf 7674701306558673305632) (lf 53332690051161) (lf 53332690051161)) (lf 3490145)) (node (node (lf 50031738740763) (lf 136350985551916) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 9150566957436944203852) (lf 1597507) (lf 1597507)) (node (lf 13282160193960349040680) (lf 8781650085962545086532) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 15301640203)) (node (node (lf 125906229436579) (lf 131953475846196) (lf 125906229436579) (lf 125906229436579)) (node (lf 936861435992506508) (lf 8855464095949909688410) (lf 936861435992506508) (lf 936861435992506508)) (lf 8121147447) (lf 9150503878454858579992))) (node (node (node (lf 221195) (lf 9150548916650155622428) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 8634040096878999814198) (lf 97318390292645) (lf 97318390292645)) (node (lf 136903762026649) (lf 6125039685380314759180) (lf 136903762026649) (lf 136903762026649)) (lf 3522869)) (node (node (lf 30238650343447) (lf 8265105207707556298792) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120623157) (lf 119860995244116) (lf 8120623157) (lf 8120623157)) (node (lf 123709622460577) (lf 8781505953182282924068) (lf 123709622460577) (lf 123709622460577)) (lf 3359083)) (node (node (lf 85837127663781805736280084) (lf 8634040091381441675308) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747289221) (lf 8634040113371674230868) (lf 117111747289221) (lf 117111747289221)) (lf 1925227) (lf 92369177608216)) (node (node (lf 8412526040113757855876) (lf 8634031088580233429044) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 62128917192781) (lf 9150639028225121796196) (lf 62128917192781) (lf 62128917192781)) (lf 7986864223) (lf 8412724187497681911832)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94568469331996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 9150593965840568942644) (lf 2751782921) (lf 2751782921)) (node (lf 51132995510293) (lf 5903651732698609958920) (lf 51132995510293) (lf 51132995510293)) (lf 3244301)) (node (node (lf 2214731785) (lf 98967321215016) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 8855491097756464660534) (lf 1450033) (lf 1450033)) (node (lf 14899962010) (lf 7674755343157132083220) (lf 14899962010) (lf 14899962010)) (lf 3342663)) (node (node (lf 48929945346057) (lf 8633886968994110799916) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325099) (lf 126458870415456) (lf 12819325099) (lf 12819325099)) (node (lf 127558718357668) (lf 7674728336952530599984) (lf 127558718357668) (lf 127558718357668)) (lf 3408249)) (node (node (lf 1318945) (lf 9150666019036560490540) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 9150621005030519259220) (lf 58829979623499) (lf 58829979623499)) (lf 16175194343) (lf 8264952076524132401176))) (node (node (node (lf 4630814725) (lf 100066027552796) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289445) (lf 117659958689846) (lf 128104984289445) (lf 128104984289445)) (node (lf 103367511432038939215151126) (lf 7969786148149640167432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293467)) (node (node (lf 1237139) (lf 8412535045109425029160) (lf 1237139) (lf 1237139)) (node (lf 1532085) (lf 8633995063081749282874) (lf 1532085) (lf 1532085)) (node (lf 53332690001951) (lf 7010483408616565243930) (lf 53332690001951) (lf 53332690001951)) (lf 3490135)) (node (node (lf 119307280490633) (lf 7822257251347178405932) (lf 119307280490633) (lf 119307280490633)) (node (lf 516151) (lf 8412670172889455689804) (lf 516151) (lf 516151)) (node (lf 127558852591782) (lf 8560226103384309628990) (lf 127558852591782) (lf 127558852591782)) (lf 3408255)) (node (node (lf 1400995) (lf 8412553066105004310580) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 9150611998930776129622) (lf 42336231399437) (lf 42336231399437)) (lf 132507191877809) (lf 117657945423896))) (node (node (node (lf 79790579942186610048679940) (lf 136349911810076) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167038635) (lf 9150503894947532996662) (lf 129205167038635) (lf 129205167038635)) (node (lf 66526426882073) (lf 7231790286609372577804) (lf 66526426882073) (lf 66526426882073)) (lf 3309867)) (node (node (lf 99516071190661) (lf 131952670539816) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 9150620990736868098106) (lf 1499191) (lf 1499191)) (node (lf 53332689952801) (lf 7674728328156437577760) (lf 53332689952801) (lf 53332689952801)) (lf 3424613)) (node (node (lf 120407060603027) (lf 8412634126500250615852) (lf 120407060603027) (lf 120407060603027)) (node (lf 13356277955) (lf 8855446073854818779212) (lf 13356277955) (lf 13356277955)) (node (lf 136904835916005) (lf 8781650089261079969866) (lf 136904835916005) (lf 136904835916005)) (lf 6641530511643681980440)) (node (node (lf 99517145063557) (lf 8043699249423435006004) (lf 99517145063557) (lf 99517145063557)) (node (lf 5436465227) (lf 8486529217773582450784) (lf 5436465227) (lf 5436465227)) (lf 7986798679) (lf 8634031073187070640152))) (node (node (node (lf 42334217805837) (lf 8486511165991677591580) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 8412697182392592056374) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1117015867454570648) (lf 8781505939988143390732) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3359035)) (node (node (lf 84023517546404981246148614) (lf 8486511172588747358248) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120623145) (lf 128657088397396) (lf 8120623145) (lf 8120623145)) (node (lf 7181475939) (lf 7969786164642314584102) (lf 7181475939) (lf 7181475939)) (lf 3162479)) (node (node (lf 86322065875085) (lf 8412697176895033917484) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284410613892) (lf 8412697198885266473044) (lf 954875284410613892) (lf 954875284410613892)) (lf 1630363545429098538) (lf 9150341748868272947224)) (node (node (lf 88859811120682653817520134) (lf 8265105214304626065460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12396716465226540220432) (lf 9150666050922397696102) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 210014640521278) (lf 8486529178191163850776)))) (node (node (node (node (lf 1335443) (lf 6715425576528734748700) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 9150611980239078457396) (lf 26940786647049) (lf 26940786647049)) (node (lf 12544200349672429617172) (lf 7969714090555602108424) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3260687)) (node (node (lf 5436088337) (lf 8043591156435308150824) (lf 5436088337) (lf 5436088337)) (node (lf 7583703085) (lf 116560715481146) (lf 7583703085) (lf 7583703085)) (node (lf 6241869901) (lf 5903651740395191353366) (lf 6241869901) (lf 6241869901)) (lf 3391821)) (node (node (lf 5972893717) (lf 100067101294636) (lf 5972893717) (lf 5972893717)) (node (lf 4094124085) (lf 126459138850916) (lf 4094124085) (lf 4094124085)) (node (lf 61029942616135) (lf 8781623053369664536624) (lf 61029942616135) (lf 61029942616135)) (lf 3506553)) (node (node (lf 6509830169) (lf 7822239241346715402292) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233317385855918090) (lf 8412697199984778100822) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 62129856913489) (lf 6863008534118911098904))) (node (node (node (lf 13221568645) (lf 8264961085922410414108) (lf 13221568645) (lf 13221568645)) (node (lf 1044931881915957412) (lf 126456051843126) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 122609976533143) (lf 8781505937789120135176) (lf 122609976533143) (lf 122609976533143)) (lf 3178785)) (node (node (lf 46732801187861) (lf 9150404808059149271080) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499299) (lf 8265096210403906191418) (lf 1499299) (lf 1499299)) (node (lf 105784551419033653416149022) (lf 7674728324857902694426) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473755)) (node (node (lf 972865490711134356) (lf 116559775957036) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 516157) (lf 9150539935839179931724) (lf 516157) (lf 516157)) (node (lf 62129454243941) (lf 8781623061066245931070) (lf 62129454243941) (lf 62129454243941)) (lf 3539327)) (node (node (lf 55528894308389) (lf 112162266251316) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249052440094493458444) (lf 9150639020528540401750) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1085498367650955440) (lf 126454038577176))) (node (node (node (lf 9740061028098951421958) (lf 9150503880653881835548) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 33538393350187) (lf 8486457137089800208438) (lf 33538393350187) (lf 33538393350187)) (node (lf 66526963769369) (lf 7969660049559096819724) (lf 66526963769369) (lf 66526963769369)) (lf 3522861)) (node (node (lf 117108525670533) (lf 8043699242826365239336) (lf 117108525670533) (lf 117108525670533)) (node (lf 7986405399) (lf 119860458373196) (lf 7986405399) (lf 7986405399)) (node (lf 12986944728738600517664) (lf 8781650066171335786528) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359079)) (node (node (lf 119857237680274) (lf 8265096202707324796972) (lf 119857237680274) (lf 119857237680274)) (node (lf 1613893) (lf 8634112166567665778764) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 8781650096957661364312) (lf 136904835915945) (lf 136904835915945)) (lf 7822122132363240767512)) (node (node (lf 125906229502117) (lf 8633995059783214399540) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989323) (lf 8634112177562782056544) (lf 6375989323) (lf 6375989323)) (lf 8121147497) (lf 8412679151501408124952))) (node (node (node (lf 112711552835717) (lf 8486529180390187106332) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768634421388) (lf 8412724203990356328502) (lf 96768634421388) (lf 96768634421388)) (node (lf 52233044189259) (lf 7674521155976508391444) (lf 52233044189259) (lf 52233044189259)) (lf 3522875)) (node (node (lf 118207768879251) (lf 9150611973642008690728) (lf 118207768879251) (lf 118207768879251)) (node (lf 991285) (lf 123159664394326) (lf 991285) (lf 991285)) (node (lf 1876069) (lf 8781505954281794551846) (lf 1876069) (lf 1876069)) (lf 3375473)) (node (node (lf 86321998758028) (lf 8412724198492798189612) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 9150566961834990714964) (lf 1630279) (lf 1630279)) (lf 15973834922) (lf 7822194189957278826520)) (node (node (lf 12282306727) (lf 8855401024664405458996) (lf 12282306727) (lf 12282306727)) (node (lf 15034097868) (lf 5903588682303826657288) (lf 15034097868) (lf 15034097868)) (lf 1974497) (lf 9150620972045170425880))))) (node (node (node (node (node (lf 548869) (lf 7822176177757792567324) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 8634058110177997701172) (lf 1384489) (lf 1384489)) (node (lf 6107619411) (lf 7969660047360073564168) (lf 6107619411) (lf 6107619411)) (lf 3318163)) (node (node (lf 112161730035853) (lf 6641602578033813061672) (lf 112161730035853) (lf 112161730035853)) (node (lf 1400999) (lf 8486529194683838267446) (lf 1400999) (lf 1400999)) (node (lf 12765570287955625001034) (lf 7010483405318030360596) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178821)) (node (node (lf 963870386017198226) (lf 7527082324569524437036) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11511308763640348606488) (lf 136353804124246) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 1603338648727339044) (lf 8781505956480817807402) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3506545)) (node (node (lf 6375612447) (lf 8634103141776224976940) (lf 6375612447) (lf 6375612447)) (node (lf 127008023044291) (lf 9150593983432754987092) (lf 127008023044291) (lf 127008023044291)) (lf 7584211051) (lf 9150359763266782461976))) (node (node (node (lf 872488965) (lf 8043591149838238384156) (lf 872488965) (lf 872488965)) (node (lf 7046766601) (lf 9150666023434607001652) (lf 7046766601) (lf 7046766601)) (node (lf 14295793812) (lf 7674584199774221926408) (lf 14295793812) (lf 14295793812)) (lf 3211543)) (node (node (lf 1812127763) (lf 9150395800859894513704) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914660876304) (lf 126456320278586) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6241820749) (lf 8560009908611962896406) (lf 6241820749) (lf 6241820749)) (lf 3244369)) (node (node (lf 84122774184073) (lf 8264961094718503436332) (lf 84122774184073) (lf 84122774184073)) (node (lf 499741) (lf 131956831289446) (lf 499741) (lf 499741)) (node (lf 108203214782563847118798886) (lf 8191237178713918963774) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3416479)) (node (node (lf 123156108116120) (lf 8486322028001467220020) (lf 123156108116120) (lf 123156108116120)) (node (lf 119860459299010) (lf 8412724221582542372950) (lf 119860459299010) (lf 119860459299010)) (lf 1657386792662138928) (lf 9150404799263056248856))) (node (node (node (lf 13221666949) (lf 116558702215196) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 7896125297933001785398) (lf 58827831877675) (lf 58827831877675)) (node (lf 122060220711062) (lf 5682263784414951669772) (lf 122060220711062) (lf 122060220711062)) (lf 3211559)) (node (node (lf 117108257235091) (lf 116559507521576) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 9150566947541339553850) (lf 1482805) (lf 1482805)) (node (lf 15034212566) (lf 8191093047033168429088) (lf 15034212566) (lf 15034212566)) (lf 3375457)) (node (node (lf 32437673631771) (lf 126455380754476) (lf 32437673631771) (lf 32437673631771)) (node (lf 499745) (lf 8486484170782192386124) (lf 499745) (lf 499745)) (node (lf 62129454227497) (lf 8191291225207982391364) (lf 62129454227497) (lf 62129454227497)) (lf 14227767303)) (node (node (lf 99517145063587) (lf 125356405981236) (lf 99517145063587) (lf 99517145063587)) (node (lf 112713566560397) (lf 8855446081551400173658) (lf 112713566560397) (lf 112713566560397)) (lf 991351) (lf 8412634115505134338072))) (node (node (node (lf 92369178402948) (lf 8855392004271011168284) (lf 92369178402948) (lf 92369178402948)) (node (lf 11068316686594672508940) (lf 8265105215404137693238) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 136903762043033) (lf 6272586616372495335436) (lf 136903762043033) (lf 136903762043033)) (lf 3391797)) (node (node (lf 7822230218758660702340) (lf 8265096200508301541416) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 104465886920854) (lf 131955086458956) (lf 104465886920854) (lf 104465886920854)) (node (lf 123710025179297) (lf 7969786163542802956324) (lf 123710025179297) (lf 123710025179297)) (lf 3228009)) (node (node (lf 18143888236557) (lf 8043744281021662281772) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311491) (lf 8043744303011894837332) (lf 125907840311491) (lf 125907840311491)) (lf 1080992019110461608) (lf 8633778871607937433624)) (node (node (lf 8412490009117514285188) (lf 8265096207105371308084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712209) (lf 9150666047623862812768) (lf 1712209) (lf 1712209)) (lf 16712007896) (lf 8412697165899917639704)))) (node (node (node (node (lf 286739) (lf 6641602571436743295004) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 8486511179185817124916) (lf 3288670247) (lf 3288670247)) (node (lf 46734814781461) (lf 7969669054559328321544) (lf 46734814781461) (lf 46734814781461)) (lf 3227913)) (node (node (lf 9961593097067841011718) (lf 8264916056523206393896) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1958055) (lf 8634112154473037873206) (lf 1958055) (lf 1958055)) (node (lf 12765570287405265141786) (lf 7969849205141493235732) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227975)) (node (node (lf 18143619768329) (lf 8264952087519248678956) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414164371881811994) (lf 131956025983066) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 128108474179749) (lf 7969849220534656024624) (lf 128108474179749) (lf 128108474179749)) (lf 3506547)) (node (node (lf 6375596055) (lf 8855473077860397006892) (lf 6375596055) (lf 6375596055)) (node (lf 15436792007) (lf 9150611997831264501844) (lf 15436792007) (lf 15436792007)) (lf 13503521126143666995278) (lf 7822230218754297856024))) (node (node (node (lf 2483134469) (lf 8855247889082935050268) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289447) (lf 9150422830154240180278) (lf 128104984289447) (lf 128104984289447)) (node (lf 48934106488855) (lf 7969741112153366380552) (lf 48934106488855) (lf 48934106488855)) (lf 3195163)) (node (node (lf 10403094675) (lf 7822239234749645635624) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 8043699252721969889338) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332690034775) (lf 8191327228716233981974) (lf 53332690034775) (lf 53332690034775)) (lf 3490133)) (node (node (lf 119307280507017) (lf 9150404810258172526636) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 136355548954736) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 8781560010671462629438) (lf 131407143297191) (lf 131407143297191)) (lf 3539325)) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (node (lf 128657491845314) (lf 8486529212276024311894) (lf 128657491845314) (lf 128657491845314)) (lf 132507192074449) (lf 9150422813661565763608))) (node (node (node (lf 188423) (lf 125354795368476) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 8486421108292781178934) (lf 11611234467) (lf 11611234467)) (node (lf 48934106603545) (lf 6272559594774731063308) (lf 48934106603545) (lf 48934106603545)) (lf 3326247)) (node (node (lf 86321931657349) (lf 125355600674856) (lf 86321931657349) (lf 86321931657349)) (node (lf 1387141674136010772) (lf 8486529196882861523002) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 53332690051153) (lf 7969849211738563002400) (lf 53332690051153) (lf 53332690051153)) (lf 3514795)) (node (node (lf 85231410240267290920763402) (lf 7822338316140471222316) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 8412724216084984234060) (lf 4765294659) (lf 4765294659)) (node (lf 13282196222757368004648) (lf 8191327255104513048646) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 1080989262411497483)) (node (node (lf 99517413531813) (lf 136351522422836) (lf 99517413531813) (lf 99517413531813)) (node (lf 114362968260748) (lf 9150612001129799385178) (lf 114362968260748) (lf 114362968260748)) (lf 974951) (lf 8043735262827291246616))) (node (node (node (lf 352267) (lf 8265123215508996046876) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 8855401025763917086774) (lf 97318390292621) (lf 97318390292621)) (node (lf 1117015867454570708) (lf 7010483400919983849484) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3408183)) (node (node (lf 47832447000599) (lf 9150548923247225389096) (lf 47832447000599) (lf 47832447000599)) (node (lf 450601) (lf 123159530176596) (lf 450601) (lf 450601)) (node (lf 15101206689) (lf 8191291207615796346916) (lf 15101206689) (lf 15101206689)) (lf 3391851)) (node (node (lf 85837127663781805736230924) (lf 8855401020266358947884) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125907840311429) (lf 8855401042256591503444) (lf 125907840311429) (lf 125907840311429)) (lf 61030076801099) (lf 7527028270378879615000)) (node (node (lf 1368103) (lf 8855392017465150701620) (lf 1368103) (lf 1368103)) (node (lf 53331750395921) (lf 9150666049822886068324) (lf 53331750395921) (lf 53331750395921)) (lf 7449862207) (lf 8486511163792654336024)))) (node (node (node (node (lf 1204357) (lf 8486276978811053899804) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 8486529193584326639668) (lf 7046766631) (lf 7046766631)) (node (lf 12544200349672429731908) (lf 6051252706886319079432) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3162383)) (node (node (lf 3288473609) (lf 7527082322370501181480) (lf 3288473609) (lf 3288473609)) (node (lf 3288703017) (lf 9150639002936354357302) (lf 3288703017) (lf 3288703017)) (node (lf 14698496154) (lf 8191291198819703324692) (lf 14698496154) (lf 14698496154)) (lf 3162443)) (node (node (lf 5972893719) (lf 8855247897879028072492) (lf 5972893719) (lf 5972893719)) (node (lf 12819325083) (lf 128657893703776) (lf 12819325083) (lf 12819325083)) (node (lf 15369535652) (lf 8781532981377116962864) (lf 15369535652) (lf 15369535652)) (lf 3424633)) (node (node (lf 2214830105) (lf 6863008549512073887796) (lf 2214830105) (lf 2214830105)) (node (lf 58829979639883) (lf 8855491114249139077204) (lf 58829979639883) (lf 58829979639883)) (lf 16040943847) (lf 8412526029114077249560))) (node (node (node (lf 9463472261) (lf 7527091322972686172188) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 119858981978166) (lf 128104447385737) (lf 128104447385737)) (node (lf 122610110881991) (lf 8560081958509419560968) (lf 122610110881991) (lf 122610110881991)) (lf 3490077)) (node (node (lf 1269907) (lf 8486322021404397453352) (lf 1269907) (lf 1269907)) (node (lf 1482915) (lf 9150503897146556252218) (lf 1482915) (lf 1482915)) (node (lf 6510338079) (lf 7231844337501482516506) (lf 6510338079) (lf 6510338079)) (lf 3359067)) (node (node (lf 119307817394313) (lf 8412553061706957799468) (lf 119307817394313) (lf 119307817394313)) (node (lf 516127) (lf 8486457149184428113996) (lf 516127) (lf 516127)) (node (lf 1071984270166769830) (lf 8781587032269226901566) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3441023)) (node (node (lf 1351717) (lf 8486340042399976734772) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 8634112172065223917654) (lf 44535388872717) (lf 44535388872717)) (lf 16175145169) (lf 119856968712216))) (node (node (node (lf 9739988966106397196292) (lf 7822338307344378200092) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053944578930204834) (lf 8043735279319965663286) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 66526963769429) (lf 7305577262904345001996) (lf 66526963769429) (lf 66526963769429)) (lf 3326251)) (node (node (lf 117108257235077) (lf 136350717116456) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228309031) (lf 9150639005135377612858) (lf 4228309031) (lf 4228309031)) (node (lf 53332555735073) (lf 7969876233336327274528) (lf 53332555735073) (lf 53332555735073)) (lf 3457381)) (node (node (lf 120409073885339) (lf 8855355984270085161004) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624713411) (lf 9150593979034708475980) (lf 13624713411) (lf 13624713411)) (node (lf 128108608659625) (lf 8191327260602071187536) (lf 128108608659625) (lf 128108608659625)) (lf 6715317487938654404632)) (node (node (lf 125906229469349) (lf 8265060178308352278580) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436465223) (lf 8634103170363527299168) (lf 5436465223) (lf 5436465223)) (lf 7986798647) (lf 8855392002071987912728))) (node (node (node (lf 80999653353768227677749252) (lf 8634085118581622439964) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634470564) (lf 8634058111277509328950) (lf 96768634470564) (lf 96768634470564)) (node (lf 1117015867454554264) (lf 8781623033578455236620) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3391803)) (node (node (lf 84023517546408279848181766) (lf 8634085125178692206632) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120623129) (lf 131955623329876) (lf 8120623129) (lf 8120623129)) (node (lf 7181492323) (lf 8560081975002093977638) (lf 7181492323) (lf 7181492323)) (lf 3285391)) (node (node (lf 88521223348365) (lf 8634058105779951190060) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878448541828) (lf 8486484175180238897236) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1630363545428901930) (lf 6715389545532692463640)) (node (node (lf 10847144912192706764806) (lf 8412679166894570913844) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12396716473473078771728) (lf 9150666053121420951658) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 210014103650366) (lf 8855464059666025971736)))) (node (node (node (node (lf 1597587) (lf 6862999529118679597084) (lf 1597587) (lf 1597587)) (node (lf 2751766537) (lf 8855473082258443518004) (lf 2751766537) (lf 2751766537)) (node (lf 119311307415701) (lf 8191075019440519381000) (lf 119311307415701) (lf 119311307415701)) (lf 3293455)) (node (node (lf 5436219409) (lf 8264952085320225423400) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 117660227125306) (lf 62125695672337) (lf 62125695672337)) (node (lf 6241869853) (lf 7010456384819777716246) (lf 6241869853) (lf 6241869853)) (lf 3457357)) (node (node (lf 2214797321) (lf 7527091331768779194412) (lf 2214797321) (lf 2214797321)) (node (lf 4094124077) (lf 128658162139236) (lf 4094124077) (lf 4094124077)) (node (lf 61029942616103) (lf 8560289146082511536176) (lf 61029942616103) (lf 61029942616103)) (lf 3187075)) (node (node (lf 87046200935750735069642768) (lf 7896026217641687826484) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 120410282221763) (lf 8486484176279750525014) (lf 120410282221763) (lf 120410282221763)) (lf 62129856913457) (lf 100065759117336))) (node (node (node (lf 10000375941) (lf 8486322014807327686684) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 128655075131446) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 122060287959238) (lf 8191327221019652587528) (lf 122060287959238) (lf 122060287959238)) (lf 3244321)) (node (node (lf 46732801122309) (lf 102265856147496) (lf 46732801122309) (lf 46732801122309)) (node (lf 1499283) (lf 8412670162993851039802) (lf 1499283) (lf 1499283)) (node (lf 123710025195735) (lf 8560226083593100328986) (lf 123710025195735) (lf 123710025195735)) (lf 3490139)) (node (node (lf 972861642219094152) (lf 117659287601196) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516145) (lf 8043744298613848326220) (lf 516145) (lf 516145)) (node (lf 66527500755045) (lf 8560289153779092930622) (lf 66527500755045) (lf 66527500755045)) (lf 11274616839)) (node (node (lf 55528894341157) (lf 116560312827956) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249052438445024641036) (lf 9150666042126304673878) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 974947) (lf 128653061865496))) (node (node (node (lf 92919001325701) (lf 7896161312436369653788) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538124898341) (lf 8634031089679745056822) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709622509781) (lf 8191020978444014092300) (lf 123709622509781) (lf 123709622509781)) (lf 3178801)) (node (node (lf 117110136348821) (lf 8265060171711282511912) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 123158993305676) (lf 34638307581975) (lf 34638307581975)) (node (lf 12986944728738332016672) (lf 6494001601647080685604) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3408231)) (node (node (lf 981886983818403986) (lf 8412670155297269645356) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 55531042086981) (lf 8855473095452583051340) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803301) (lf 8781695136252470034526) (lf 136905372803301) (lf 136905372803301)) (lf 8043483061248158040088)) (node (node (lf 125905692565637) (lf 8855355988668131672116) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731147) (lf 8855473106447699329120) (lf 7449731147) (lf 7449731147)) (lf 8121147481) (lf 8486466127796380549144))) (node (node (node (lf 112711552966797) (lf 9150611967044938924060) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450155) (lf 8486511180285328752694) (lf 1450155) (lf 1450155)) (node (lf 51133398278219) (lf 6125012668180596998164) (lf 51133398278219) (lf 51133398278219)) (lf 3350935)) (node (node (lf 118209782161559) (lf 9150638995239772962856) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120606745) (lf 125358687682646) (lf 8120606745) (lf 8120606745)) (node (lf 57731139264581) (lf 7674728331454972461094) (lf 57731139264581) (lf 57731139264581)) (lf 3408241)) (node (node (lf 87971467526284) (lf 8486511174787770613804) (lf 87971467526284) (lf 87971467526284)) (node (lf 12027664488512300269574) (lf 8412724220483030745172) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15772237994) (lf 7895981166252251250712)) (node (node (lf 15503532199) (lf 9150548929844295155764) (lf 15503532199) (lf 15503532199)) (node (lf 16107839692) (lf 5534689829625983565832) (lf 16107839692) (lf 16107839692)) (lf 16644964576) (lf 9150638986443679940632))))))
set_option maxRecDepth 524288 in
private def p26845 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x93238fc71f049919a633482ce9c6f13a40d14e358616062c0a74e3381620392718c34f06fd38be05681089c5b01241ba4e2b80760192714c01700c5389e00983809bfb0d541c4463f8c5607da0cfc63f033d159e2cd85669bcf19d43874ddf86aa0dd26eec02106ed079e0d981e68c7b1b3c31e4dd58d9e379a6c5c1b303c535861aa8390903310ac28d83908e6706cc0f546139b9a184c02e471f8e3e194a351c6830bd50fce35183f28e5f0b6c396cdc90c563772395c35506ed1ca61aa83788e4f183c02c462580aa18946ee47238e4a1b3426d47218076018a38fc6491b911c666f5838083db01440f6471180a2377a386c0471b15180e0298602849301bc124470580a637f203bc06b00ed0166026805880ab013402a405b809a016a02bc04d00ad0176026805c829f01b40a741f180a207c2125c06f04950546036815082a701b40a9438180a60e021cdc07107350dfe029837e870b014c1c2438380a60e0a0fac05103e907e602881f883e701440f941f780a207da07cc04f01f103ce02780f281eb013c07a40f7809e03da078c04f01e10e660388398873b01c41ce43bb87da0eea126c06f04991bee19388188df30c946b046f78e321c32370c7190dc11ace38c86b28ce31c6433846d58e321b5237ac7270e451a76393869c8cb31c9c32c46e78e221b9a367c71f1ba9005638f80148d2f1c7c37a46858e3e1a5a0c9c68503251a0e34286828cfb1a1433e466d8d0a19b232ec6850cb918e634286388d9b1b3c36646bf8d9e1afa357c6cf0d5d1a8636786a08c6f1b3c31b46f38e0a1bca371c7050dc51a7e382869e8daf1c1436b46018e661802376c7330dd91b7639986dc8cff19fc37d46eb8cfe1baa354c67f0d511b1636286f88dd31b1437446c38dee1b0a339c6f70ce5190e39086428bd71cbc2f547258e5a17aa391c7250bd51c3e39185ea8e131cac2f5463b8e5217aa2e2c70f0b89180638485c4832718ec0c940158c0200526e4c0511b913776053804f1bb938961ac83889c4700f46c44e21806e018a70fc1a10bfd196e382865a9c3b04ac0814e1b89da100270cc4e7034d385e24b84c49b0b12cc4b346518076361230ec1af03cd1216328824c890312142408d7c811f18740474e1584720192311c6f70c45384e2d083f49c231a2c3054ddf9bbe023a6f2c68d0d331c8434c4617809a023c30b871f0c16016400281ec956b023c6f280f295672ad42c58ab28c5b0b7c316461b8c36023a6f3c6a307e9373e6e7808e8c37186c30780588c4318840474dd58c2e023a0f6c1ed03e51c2e393870b0b89193619988a88c5b013431686c50c9a07c400780051ba918b602686130c5a379a6efcddf03ed376631486308c0b00540478dd90c09195636286548d2b10e408246898e221a2230cc67f0d29185630c808e80ef0134048807700ae183c30a424986160922707c499080e12bc2444e0d8e6a19de39386769c1717ac38a87270e49382639a86b98e4e1ae2703c5830a65381631486528e2f1c6438b461f8c3e023a35ac6b50d9e1cea355c7270d55380e2e884b30be9380619c830e8e631ccc3988db880cf04ac0334651811e37643284dff89c6110a6fec1ad0a4607e2324c7110c9118fe31f860f8e22183a6fdc04f011e379407c46758e6619d26fcc4ed034935f62e285eb1afa1c226fbcdf30be937d66dc8df38bd635f43984df19ade1b426e8c5070b8a37443684de980de01440d68de90496191c6f1c7210ca1377e6f1864890fb01446f44645806e0202303c817105a06fc43e46038c8a193430186070c161a4c6ef4def8c36023a6efcddf00b11a3e388868e9bdb131421f4deb8c9a1b143494de9835a07ca6cbc0391b2d379e02a800301e1360e01d8d829bc3378404746298e2218a26f2c6291bc71c4430d4de18c3a364c0784ddf800e0e02319c6f70c65374e6e986449bbb06240784ddb8e3e1912317c7210c5d1a2e38f868a9bb31c8430c463d8c7a067a6e7cdcf0c3d375e05681028c5718ac37b864a9bab03c402a86258c4a374e38f860a9ba31ccc3844033859a00cc0e14dcf83e23736303864c9b971cd4377c7270ddd07b6326808f0c0e187a0f2c1e5003207b26e4c1ad03e1371e05981609b8b1ce4381c5a70c1318243814dc38b8e17cc6b8cd710bc5370600d802103c536fe01e80649b7b0f9c1e54dbb829605b26dcc5c70be9199e39386669b6f11846d94db58ba617d26d9c0df084536c606981789b5f118c6c6c0d3084519a62f58d8d0cd11c3638685c48d5b1c64356467b8d7e1b3c33d46b78e661ada358c7330d6136b638c86689b570d8400a86870e3e18026d4c3a30795369e2f885a51b4b1cc439986fc9b47136c6d0c7170e321b2a6cfc017003e0dd26cec359074d366e1ac83ae9b3302b40714d978262018a6cac6911b271bdc3154d918a1a363e2f586d51b1b1c643944d8b803e0b440744d89826e018a6c3c4e90801361611980649b0708dc0324d8186aa0e2a0e6c1e1039a008a6bfc5eb0d6e35f639987229af70e542bb4d798e2a1b4e39386d29aef09942f5865b0e0a1caa6bac49d072a12326b9c499091135c63898d6f8e661cc26b6cd6d170a11345d54d6d88a2115c5b74819864a20626b5c29d0b5535a61988d6786360c326b2c499095e101c24343bb89460eea6b1ca3508a228e26b0c29d04c9) (q (ReplayFast.packedGroup 6 0x109a7c6c5230c053e2e2e885f08e0f1a843834f8988460de20d7c1af0409391604b86039c8a180a7c3c1a9041607c27c2c1ad03f13e0e02280e8980f0d7c761432d86560cb448c4bff98f6303c0868c06823b31ec08b811d17fd3e062c4858716493dfe17e83050f153df64e38af1017a213a7bdcb230a96233a7bcc35f11893dde29e854516513b165918ec516393dd62868f0d0b4d023604681f10c5603da7b9c52103ea192c3278d930c3203dc04683829ee306a40f84dbb893e36ea6b8c5c71ae217c27b7c4571ca53db6295838a9ed7047c04a80549ed312442624f67874215ea799c01b06ae0acc7994f6584aa09da36ec4f31d46162436e4f63808602027b0c03d00c53d7e1918d7c9ebb148c0f94f558936101420b4ebb83523d52271cebb09c11306271847909810576248815c956b060c04d8ab4833f078c28b410f821e067c02a4d69848e35a27adc5890a493d662c4833519ed3d5e0d681ec802300441c24f55841207b2774c49b1dd13d4e21584c69ea3145c2b54f4f89e614127a6cc4903063112766c5c70be130561d1857a980701fc1e94c01866636e21ccc35307312ff60c48ecc97f72fec6018bf902ce30025fdcbfb17fa05a460a4bfb82d605945fd4f4b837e14327a4c6ab0d92128426e4e45802600147224f47893237da7a2c60b0d160dfa7a1c403082d302608b8c089e8304445ff4f3f981204346014c7b823e046c0898c7a9e7b07e431580f89abf14842918d5e8d8f3a9c3634cfb866a33ea79dc1dd0a2d3ce611c80688c07180c0f94f37816e02c40bc4f35835207ca799c42101cd1c9e39386a686c30f541d9839906c21a26344869a8ed31da417e87549e630f1c797c357074d195e0c480a701f10a8e0928104853f011c1bb429b831a03e214cc0710ae206b414c81ed03e637a4327829f0cfe163a14cc2990496195c6f1867f0c2a0a8c2c7429985360a64778cef10b1d3cb618082fb114d3cae12283930b013ca638486f30ae53c9e17e89fc9e4b17242f14f2389ea1412790c0ff1e3f124c74784468d7b12c435e85c30b82372e2b98dcb0be11af625886bd1e31103e2e1840f0a153a662508e9887830cb41e04f1d87460f42740c5130a2201247404f1b84a215f21e0c0750e121a7c1e04e8d8b0e13d474685729e33126425884869e2f161427b85729e2b01fc13c4f1388d6108a788c04301113c3e14a85a69e1b1b543804dd39ba60162785c6b1086903be25780ee9dfb128477e4f0989e635f267dcca905b633ea077c0ef194a047c6084f0787da1c8a782cebb09b93c0e6b785f29e030ce475545c58b8a3bfe35784169dfb0ce476b4e7381b239ca77dc5830be53be637a87151def171c2f1466b8dae19aa77ac0b902f93bce22f84229de31b1430f4eef89ea141a776c53b0a253bae22c8ee9880a1062773c7090c121692189c247062615d433cc6f30cf11c0e38187089dcb1c2436b85049c8f0f6c7234e599cb215d276fcdf30be53b5e18f8ed6990f1c2430485a898d331a476f8c8702d231ba634cc691969379e0a58de7061d3b8e25884889dc31bdc39b4e7f8c121c2272ece5d0c75320673f841698d332040b58c689dbf05940b38c529dbb010c0424edb81fe10846c084429db3162c37a873519ed3b5e123870f0cea0c3276ac6b90d921372769c06f0c3d3b4627384c69d9f148c1c14ecd814e2ad2765c07107ba1b3a764c1911bdd352e10681a90385336606a82d2822b045407b4cd799ae134426c8cd899af352c26a8cd699ef173c2f94c378b760ffa619cc33186e085467b406180760182619c223041e08846194ec78a8a2c9a762c5410a7e2c82398c7310e253b0e27a850a9d83169c304871a9d7f317408a8c449c1338242444ebd808a039a0a7c189014e053a75dc6cd0e493ae62be8d9a9d6f028c0538c469d6b02dc0b04ab5809e2ad2759c1ab04b6092a758c3e30a3a0e02757c0b302111af635f873b0d7a1bcc2c385731d5b16fc2f84eab848e161c6834ea980fe05fa74fc3471d3d3a9e6b785f09d4b00e40324ea389e6141a750c4030896106236ec5270dba1b4274cc4031d3137462798dd09d3f17a422584b31c063a7626e8e9b8d9a1cea74cc44b1c06106435687369d2f0cd46da4e95815e056a749c5870be53a4623084229cd30c6c7344e8f86b20e2a746c5051d171b543784e89852a3a1e03f827c86f739fc20e437386e6006c1bd4e858e1218242d54e8380860f1c740c35706e939fe35787249cfb06dc1694e7b8d561b4c28285c3082d123e25c848e9cf307741694e7786d6109a73ac0ff088d39ce0eb82d29ce31c2437985789cdf055c736c3a3092d39ae1b585168aef161c2bb4e6986660c42733c3a30925399631b87249cc70d742104e6181fe118c2204e5f82ae1252245c4b10915397635684189cb703742134e598dda1c3a72bc4570832105c05c835d02fe0f4c0ca83e709c1393624d8e4c9cab09542be4e539c16178a727c07100de393a728c7170de10ef61f683bc9c9f13d42bc4e4d880a1232725c0510d261a3c6e68def001607ca724c0430105391e1a98e458702384670880589c8700dc0414e418166056a71fc59d0a3a163a71ec2d901e1385601e8e149c7712fc2494dcf80da01440c58dce8e3f06b418582df0e3d1216037830b0909374e6e981f29c7308546e44e059c0a) (ReplayFast.packedGroup 6 0xb0401150fd837e364287dcf4b0da61bfc6b550f98e1e43de2e785891d4f12cc75350f589623faa879c5e50a2143c65958545163d43be0818446a1db128c24c8b48a1d7034c21450e98892108a873c5b904f93e8e2528fa2a1cb114458150c5865206fc8624b9d89622e725a2c4a309322d12871c46d0841438619a8e02a1bf437c24e849916ad437e5e484a31699206e194881aa1bb12c474b50db979e12645ed4bad897212c45d650d9a1b22f2424f887aa1b312642528870a1af275c24e8a008f130c143c4489b8606226a489c32512254356192890ea0ef0c9483b50d39406126450650d185e62662867d0cf1052127c50050cf893212944134a7594fa126453a50cd9af2178a865c1bf111943260a290c7865e0c625d3c4b9174d431631d90b79b5a1b5416790b70a15430e2b08518a18327142528820a17f072428950bd8aa6144285dc2fb0ed142e6174892e853f10842118357053d42de1ae80b9084d42d685a885d094621ea85ac4ab094a2d5a859d0b313ae12ac41450b38946129441150b18092011421350af96ee127459b50ad94ae126452c50ab92b612644ae4863a156126424f8862a1572dcc25288609b47368c77b50a985d22962853c2af04f942961748a769dff3bfc36c509d880a100c5d2480f864e0c944074ae58952427247fc35f15c913fe27f8d7c914723fc45150a3893612845e250a186be320284fc0b9059d427624d84a110dd426e39a90969fb30d5c7ec50998682137284bc58b0b9e17c284ac4051901424e1768926a1230bb4492508f86be39ea840c32921011aee24d8fdf0d7635fa846c63b0daa103c6be508b864a1c92844c49b09422802843c49b094e12845a15085828a0c62841c45714f942060df902ea0a3414436c507f896617c283ec4a1107941ee17e88408fab0bec3ea47d185f61f4283cc2ed14b141de0ce84e2a0eb06cc839c1d9004541c6039826aa0df03fc220506d8b16283a835c0410111417e17e89be991b0bb45224c0785da2482350d05f07510efe1af87250c76323435086d5077e0984603491f85da247a834c1bf059d417e010801b20bd419e29d8510a0cb0bcc480506389ee162c2b95061837e301a82fc35720bb145c288856103c5215e82e905f10ae128c431505f894a12ac599505d894e1284254885aa0b721a42558b3ca0b3403c82bd03513e1403e17e900ea0ab0aec81a4fdb85d22a1247dcfdb05fa23ea829c2fd13954146357841ca09f0bcc4cd504d888e10fc07f8476a097090c721827ca093051424a504786ae0ea2822c5530a2505660ac8494a08701cc13e50418ab214c27a4c4b31e923a8281fc44d160540f62018e5ca07712cc782503986b20ea281bc2fd14c540d61748a6291f70be447d4a7b85d229ea453c8a705de26b2819c3351be940c62588df6a05f13d4816cd8f0a0d3ca627a8f28a057066c0cb87eca05328ec1798b229e2f108421183570196008a66accd51b85394678b8e512011409e25c8486a04b15144e650238ba212e46fb50218aba179a80fc19b0ecd368626e8da10bc52e762598b9ca03b1514596501b86460c6c4d74e5b86da396a80cc5db0bfd405e18188988cf319e41865015883a105c166840ea027144428b81d30ad140462e983350be5403e179899c93430bcc4d04e578e2a1c7435586cd1cad40361828796903f0c8c40f4ff78d5e1b627f4c9e51fd227b235dc40508ae3f7c7fb86ba905b0c9c4164ff986463fe27e1c3231f85402e22b8b16a0131504792500788ae2c62802c5890a82370a801c335135140061ae8516934f0bcc4d34fff85e6268a7fec2f313553fee2a285a69ff30c9c4184ff78d5a0b2c20c416f833605ba7fac4f30a7a3b927f9c56303a614627f8c5550a213fbe3778fed8dfe16927f5c5cf0b1217c27f4c9ef0d7a279a7f3cb970b122e4245dc2f905d222ea7f2c5870b162c9a7f1c5870b162f7a5c9c5870b162e4a7cec4591f3933562c38cd49fc311445754fdf880a3c627eec4b917513f6e44f830314293f6602483789faf0bf45914dd5813e375247fc2f905fa23fa7eac5111fa716dc1e94fd184fe09f2451c8a314491a8e351834a91d30be44744fcf855609f27e6c5870a8a35c27e5cf8116553f262c38dc29f8f17446fb4fc585d22a5a7e1c327105d27ee70189fa9f830bcc4d24fbf86de3ef60ef85169f770bf45f74fb98dee1bc27dbc58919ed3ed61b783d29f672f941768a809f6311242f34e8b9d16141a7d7c8550a8a214a7d6c5b90a253eae38a85e29f5302dc0114fa786460c9c4124fa586460c9c4104fa3833605b27d0c44b13813e7e22b844b160d3e7622587b49f370bcc4d44f9993560bcc5134d479c1a17ca66bc79b05e61e2266ac58b143d323627a8e709917112464584d109b2335c2098c8c9917322c6a384d319a9207e193831b103d228e18188a2992f115c4e74c8b8826325c2698c8a9eb7266417989ce821f025408743c189560f02242c18b09091b7629e86dc9e5b173c7ad436186a20d82189c31f06253b260288ec89db7118c76d4e3f87c638fa6ddc3211b753bae24d8eea8d7b161c35e4ecf860a3cb26a5c02b1a953b1e1f18ece9c7b14fc763448f831a38f2245c407091d01de24c848a804f009c03b4f97826e01a27cac53d1d453a862508ea09f2700dc0324f91808207aa7c7c3a906ae))) (q (q (ReplayFast.packedGroup 6 0x15bc2bc88e90bda397c25682bb1a2e1bd425184a11671345e39a8d748bdb301c2af88e90aaa15bc2bc891f0dea0aec39a8d17066a17b2474cc070ac615bc2bc88e9075e397c25684a10aaa157c37a8735057635d674b8d1d952a3fac5474d178e6a17b42e98fcb0be517b653b8a9521ea2a3a2b7c5ed064615bc6038b170bf2345c68e86f50e4a1c3c39a86bf0dda35d42bc89489aeb35d42c382bb223e35ec8cb4d758bf2444a68ec5791292247a5aac4a716a9345e603853b0ac615547f18d170dea1c9438786ff0e6a1afc3768d1d1cbe12b484b8bdf11ea25fc14b85a69a3b3f8c68e85a7053a254c6bd89729a3b2f1c5aa8bdf072a418a68bc579180e15547f18aef0a76247c72f84ad094e254c5aa8b51053a371484b49818bf2301a2f6c323180e17b44c086f50e6a345c72f84ad0576425c5408b330aaa17c42e98a7e9a2f2a041d7c3af180e158c5b9cd8b22d6145a4c0c5f913022f8c14e8a810a76155437a8bdd16d31bfc47bc5890b4d17b6603856f162e17b454088f716662da2540ca810a212da62fc82bb0ac622ec208829d0542223a208c5f90aaa16642b182b11a3a104424b8d17073e45d2599c5f91fc615547f88a8186de460a47bc49b075e464c8c145ed8af20aec854456f82ae05146038579064623dc48f86f50e4a1c3c39a86bf0dda2c5c54082bb0646442c39286bf0dea1cd42028e4d1aea122488f85ed0add2a065b98b331aea0e546bd85c3080e418c5c2857316d22e042c19041217a41141c38e2c91ef0c8c0ab8c070bf2424484388f70dea1cd45408587057646548cbd01114e546562c383230e4a1afc2f5865d0dea1cd437f81451c9a0e4c8088927053a46525e2c35d1f624252540c32302ae1c9435f86f50e6a05145e384051c9a0aec54185d3202215be2b78f5e91ef17e40ab8323028a2f144c08be3080a0a7437a85eb0e4a1bfc32e86bf091a0e4c8ca85830b122f7417c82e90aaa14cc47b8201150146562d485a707ce14ec1e7851300e606dc1355091a10e126c84851938ac60be4478509182ae2c2268ec5630aaa179415885991a39421e2bc8aeea0f3128c25089d0a09f161c2e985f09fbf161c7e9c6f50e6a17c2603cfd30d76301c2ff4c8d8e6a17da603c1570d42125a598c0b902f1252674084968d7b1af48ab4687802a1a1c1b1491fa10e2cc235dc6bb139e1aec7e982bb138a457482746bb85763f4c2bc8c07210e446c6468329129a0ca4848891f06521aec1ca8948923f0ca448f4c8d85fa2c443878d6f0e4a1afc7718c8d1fbe2cb2646cb6314aa01dc2e984b1090215bc2f84c07a0f2301c52b82ed16f9301e6468329180e2592646cc8d1732451459e4c8d991a0bb48a28a5ea0f341e45c34fdf872a3f7a8c8c08502f9463e2028d74a31b0064010837496634634251849916614636599849d16e5462e2e08c80a3132b642518aeea30f12b484b4ee3880a3b8a8c2c56103b214628c1d16b0a2146061b38516a2ff0c8c1928918a2f345e43e1489185e60c0c448517d8b9a172452e517b8392145a7dac07b1f690ebe00d807b06de0eba8bcc459163545de250849b179145d61b790fe992f271464b89bea2db3dfc4e782fb0f8544c61749130a0bb0be43ba4fd38bfe45b47e94cd7a26a335a7e9c5111fa601ec82e516f898e397a7f0c2f911ad1cc63988ef69f3f45bc7cf8fe115f145be577916f163545ce24c8b7ca2e305e4757813ca2df113457e516d86de45ae1b390fea2d310041e5516781a645962368422a2c70fb44de512d8962281a2bcd12d0af14586069915f9dba05f28aec9051396270c1929144a2b7273c8acc4511381455e1928906a2ab13dc2c28574a2a71e6c17889aca2a30c944825071a0e20f4a077c9fd14121e6407789aaa29f07fc29a514b8f16114c4e045798af2452a8a6c4b3096227ca8a5c5ff084e037c06e905d858241728a4c3251229451e4ef8a09144645048a2c39500ed221e1928886a2870c143ca5141864a245a2a5c9cd0a96225289fd13d08ea108289ec0d3084d44ee251849913a944e622e84510f6933363dc845515f9134e2698d3309b23342269c4d309a2333289bcccf1a62135469c513585fa0ba417d87a6a26706940bc513185f222f21d7c3af07a13c1e2518f06a25f0dac823512d86e20da487f46bd872a1af2895c3ed161d43fe16190fea2530d046fb51278fd636bc5d150e588ba43946d787bea2071c243049102a24b170419785751ae642161229084a24715542f347c5967e36bc3e251218402155c299510b85d229ca7c5c4b91f1535ee2c383951af6442c2b98245065e170c18c81451ae9447e8088a4a8e0f1c1c2d2511d88c2108288dc2fd1fb544661c48534a18f0ba452b4f1984b6169a2bcc5110bca108203bc4990e1e1adc38486f3096201dc78c81450b8617042bc8df7048a431a88bc4b308a235c23f9c2eb0fe515de541857714e54456539849d149515de2c38577221615cc122832f0b860c640a2848c891715dc8858245065e42142455027880e409a889c2bb05d22a0a888c46d0bcd443e17482fb0f45122e19a8a730916299a875c46d21d5443617d87eea217161c2b985bf0be53bd629d8fb084d318ec3848dad0cb60b3c13480731de944262339020a20f14ec2f351058ac6179a7a4c44b1e91440e14e85a8a203128424c8b78a1ff) (ReplayFast.packedGroup 6 0x2c3426b85d10ba627cc5b384df12b527ee2598afa92df0c9437a873512de3a5c4adc95b0ba217c42c389a5857629da4b7c3250e12196c36b829d096645345d081bf0b0e09ac7618f29190e1cbe039835d07260f3226fd0eb0e6a06fc1ae86d31d850c5607781450bf2464c18a879709be25bc4bc87851c1e12640ce84531da9137e3cb872f0bd2128424c878112ce25dc0ce84530ba213d42c384d70be21cd439d86d30dde1b342b984df0b463c8c283803506c11cbe3cb872f125624fa4cfce970576248a495c5d11c1e1afc39d8e970be2161c3f4c2bb12551cbe3cb878112ce25dc0ce84530ba2161c363c6c709b90c560778145232617e418a84990e5e1fac15a82fb14111cbe24c8325053a1cbc3f48ba109ae174c4adc2bb14c91fa6397829d09320c942e882b521ba135e24c85870be21ce439e86090d0616a426b834b066a0aec51b4315864a1bd438787350d6e0c543ec8e970fd2383c15d8a6e8fd31fac5d1819d08a63c123ecc4b109662e8a18ac3250e1e1adc37a87350e5e3a5c18a8e0f1ae617042f88587057629b218ac3250dea1cd418a819d1e0a0ad42298d16862b1f6418a87e88e5f32bc15a82fb22990c562e885870be103be0cf91930bf203bc15a8b9d062a0c8c15d872f134a1f746fb833515111f765ce872f134a1bd46fb8735066a17c42c38a8a8e5f17442e98a68862b24444fb8a1b1432434c192814f8ba23f7a077c2bb2326130c077814f0bf20c541978319048a459c19183350e5e1c243798269125624b42c3919684d306fc134472f894242b218ad193098603bc0a7819f06461f7418a872f05d2429453684991f8d1f768c9879722ce1f7424c8df70ba2174c49147dd8f2e259c4ad85d1094237da3d0c4a121551e5e2588d84862b053c191916b056a06fc16081eb0e5e33ac18a8ce505d21e5c24c80770dea15c4646479789ea29942e88e031bee1cdc25090b7218d1cbe25884b305d229920a7c2bb056a45342fc8797065e0c6413f828b20061cbc19a814e8f2f0ad43cb914d13f61cbc1928df722ce447a3cbc5d10ba6267a397c4f5121a240448585d31d2e101c77040ef833e03bc8c982bb056a1e5c16087dd065e0c64143827f034a05ec7c8919a81df03bc8c982bb0e5e0bec17485e70f4a1e843bb853b09324202397c0ef056a0aec160819f08e2396c0f5872e995f12c425987d88e5f018c3978319050e09fc8a4472f851a0a0c8a440ef856a0aec8c984c30bf24534077832f063209fc1459003066a24040a7d19d135503be8c982b5229a0b0c15d8107098617e40b1830913f603bc8a58caf1a723304027814f03120a4403686331aba0694200858d19b6355c04e808e81df464c15a89fb229a0b0c15d8107098617e42388e5b034a018c07785870bee1cd43779197048a0c641468291050634146618cb118863374690820f023e1cba8cec587053a34828cdce21229308ec8cc47dd8f2e0c8c8a48b9d09321f728ccc2fb05d20be43b5519789ea15d23eecfc70fb9452617d87e693f7281c4fd9149093237ca8c9c157232645bc24b903907520ad4161801b06ae464488e80e7010a119c0bd9195824a110a8c9c157092e0e7c87f807b22d606940bd51839b1e3c8a8bac65d0db545ae067807b02f94576250849916f52dd6250849916e9455e3698329037e1bd47779100a2a3128424c8aeca23f128424c89e494eb0d9487f49a585d229d23fbc2fb0fed1e5e4d282f10f2d0f361f383cc8fbb1f741788a68a2270ba451b474580a20b843a25103938206fc49f50f5947e0ba44e550dd940e0bec3f450918646454268bc2fb13e5301e2ec8d7c96670c8c8ab46bb898a11022bcc17902f600fc07343af8a2201240f1419f833e0ebc2bc82b5137d104657584530f65067e35d8157075e345c15a8c071422243c2fc8a13033e2a0459982bb0aaa268c86a8a0f053a0cd42088ed8a10f2bf422787b89a2f0ebc15a8c070bf2421c540853b0aaa345a843c2b50d76067e60381570af2397c16082c3092e0ea4263801b06ae464407384670bce158c0cf507788b241da6dec3931b79321e14e8325190d14560eb8514a0db0d9c0e6498187260d741e546bb93020ad435d50418b8e0c947f4d1291e09362e56e8941161e44ac1928d8a9c9b27444f289ed072a3fa24c0c9810abe155429d83af0af20ad47268a1113ce243c86a8a1320da42247dac29d0e0539364df8d17894224144e683251cfe345a4c0ca811301362e2c3910294bf1adc24449819302297a5e2c19d1e09297e1d782b5137926062bc83af056a0ec448f915d1422280486a870f1ade1adc3768d7b0bf2284a1d7c2c7075d25262598fea91770fb457b456f808605f21d7c579075e15bc0ab8a81129115be19183af0ade301c2bc8a5f13020aec540891f11762f142c386f50e6a1bfc808892514920a7489585a8978b0ba453c48bb8dea1cd403b84b1072a22ec59d904f14892dce2c3901094bf0ebc2b78c070af20aec88086f50e6a17b485288bb978a14422f6cb7921ba297a1d7c323180e158c1d785ed02ae125c1d4801b06ae362c28b45ed980e157c1d785ed0aaa158c29d856f0af2247c15d86f50dfe22ec2c385a507da345c49d43af980e157c2b183af02ae397c5b9807b1f6a361c0bd4d758b9e2c0268bc29d1f02169a474c29d0b4d17b6603855f0aaa)) (q (ReplayFast.packedGroup 6 0x2bbc3ca83bf15bd1e565009061168519960188943006219942fc8b188ccb0ad4245919300621f743ca872f0576199424d87d48ccb1c3c6b7890d0cc91e5615d892a879b0f347944665879a161c794457789ea100c30086d10cca3b0c20a82ce89170aec0189193056a1cbc245857712561fac38782e90d6e292c5338395204d15de50089a313ea435c19a9022891700c415a91930aee0aec245472f86464352245c5f909ea122c2f4872f12e625a44c189270b0e101c2ecd0110bb21cda397c7e9053a24ac2c38795037e1cbc8088f8b14cd1cbe27a87350e721b4c32c86ef0c123b0c13585730e5e16a23cac9a320221ce430482f10b4e1e5429d9110891713d4245890f12e61f144b4448b864a1fa4845870f0d7e35bc376891109151f162e884071ebd15de2fc82b5232613d401887c5064a0aec3ea87e90fce422c38787cb0d7e35bc37681bf079a0ba42bb47c58062257415d87c49257442c5004911879a24360df8b731345242e25c8e968fd70ba488a47e995060ba450947c5921e25cc49389690646126c3e247e7a112126c88547d5a152279a3e8c07b02fd1f2e50089a313ea43544f387c5880a301a3d2c157073e45ac87f4785834a15e235ec1bd219517662ec86f68ab33a742fa40ef9be23bba018c19f232603bc0188b450d7a2c2c2588559228a261c37a86c90dfe1e142fc8bea8f0b0fb426d8ef51ad5156625886f50e6a3a5c2ac46bd864a25122acc2bb1499137e1928910806303bc8c98031056a137c2ac87850d7a45142fc84990dea1cd42588e970fd51af635e85f916c11af635e85f912ad1af624c85f913be420417d853b0f9617b623385e68ab3126435e84b10f0a451437a87351d2e17b424c870f0d6e1bd439a84b10ba21f146b285f1050e12042c182bb09e62a5454785590a651e1619185f9228d1af624c84b116661bd439a8e970bf21af2240c4990e1e1adc2e884811c1d1af615d8a5289bf00c48c985f909bd0efe1ca83be8bdb17e45dd403181de0ad401884990bda12c435e899f096212642cd83250dea1cd474b87850576347417d82f90f4a442445c47858962126419286f50d920a743e889dc8bdb126425885ed0d7a24544b683230ba237dc19a87e88d7b25ac19186bc8bdb12c424c829d064a17b437a86c90e6a3a5c3c287d187da136c77a8e848f8b383c8648e028f0b0aec5284031a32603bc15a803108561e14251913b123e0bec3e24785961a166c6c54031a32603bc15a87850bd2128c25090ed22762cfc4a884f50b0e06fc2e884b3053a17c439a87390da6196437786091d8609ac2b980310b511e163c2879712ce24344bb85d106463f7a3c2c3250dea1cd43c28587140e2e8425982e912b51e1619286f50e6a321c80883ed12b612cc59f45ed92d60ca435e431587da138a077d193033e17e418a80ef179a26242588499064a1bd439a892a81df0c540cf80ef23260ad42f684671b5e2dd43e887851222261c4af83230b0e098a3c2c4b108ce0c943c286f50e6a3a5c48547d192ea2f2c3c2c587053a0c9437a86ff220e169a2f6c2b5062a067c8c983610bda286419187d48bdb067c8c98315056a03bc4a2819f06c212642c3832504c61f7426bc7d113d10d8626b87e684c712c437a82630e6a3ab218ac5f901de464c1b085ed056a1e1418a8a2305d21fae15d8a94862b36bc23384b109320c544b7891706461bd439a8e97057624b218ac9ef062a258a3c2c5f906c22cac8c985f901de0d842f682b5096212643f5896f0f0a245c0ce845906463c124b7c4f509621264192908b0dea01dc13186bf0e6a15c47718e97028a0aec13489aa8fd717e43ee89ef05f61f5a2f6c42b12f22f4415a8a0905f61fac893846722ba0c521b0c2b506c2126425885ed12de267e48a83230dea1cd474b87e892df0d8415a909112d7126437a870f0e6a1adc376896e8bdb0d842588499056a03bc8c98325053a1bd42f5870f0e6a197433686b70dda3a5c4b787d51b5e17b47718145057626a40df826b00e625aa2f6c2bb0bd91f5625884990dea1cd474b863b0d5a1c3c35b80ef0fba1f547718145226602e415d8eeb0f491f563ea89ec92df12c427a85870bee44942f84361a326250415a80ef23260a741b084671b5e267c250896f140e0ba44d2499f93ca2de42c385e70a76169c8ab86fe86c30ad4077919306c2128486e896f864a161c79483cd037e270a1b0c3610fbb118488e87dd08450d863e782fb13c900c6018836084c712c424c86f50e1e1cd435b86ed0bee3b8c2ba832f2109097627a85a704ba098c7459196879b0e4c14e83250bd6197413580730df21c2436b8ec30ae20d741e68c8692d7427c0be47dd81ba29d218ad107210103be07781450bf2464c0cf8315173a1f745e68bb31c1e1afc39d892b9d2e0aec54547dd862a067c8c985f901de05145ce82b512de1f74495896a8fbb25bc0cf8325133e2ec43ee89f6933f12646bf8e0e92df067c4ba8bcb14060c943eec2bb0fb9242e15d8a8889af0bec501431581de05142fc9193062a0ad426b84df0932242c35f872506464502485c4991c1e3b8c8b38b6e89bf0ad450482e9057629e226bc2b509ae1e5c4a084991256242c1918df3133d135e19284d7093212c437a870f0e6a1adc7078ee31ae617048b385f10b0e2db226bc29d064a0ad44b784a113f6) (ReplayFast.packedGroup 6 0xc42fe819f0f0a0b0c15a8031089225dc4b642c38f0a0ad448682b50f0a067c2ec82c3201e1dfc3f5849b2226270a3bfc9cd161e126c496477d8efa113422d877e8efb256422a877c934b0bf44f149a1a07e2bd24cfcaed089a2bea3c2c2b50f0a25e64e7897585d2290a161c0311cbe13ac161446992ca25c42278786833f067c23482bb12f2108c0698974930f040c2214979833e11a415a8031057625e24bbcdaf01a606844bb8eaf02f125e6235896d8bb625b24bac5db056a25b61828cd688d30aec0cf82b508d21e144b68daf0d7d25b64ba896d1d5e1afc4bbc0d3027925b64b6817892eb00c40d086be92df173c5dc479b9d9e1e6a234c2b5033e00c423482bb08d61afa4b6c0d30d7d25ae27a8572922f0904390823c8a9315242a288d491d710142018ba288f7100c475419f833e0ad415d85d9006217f423d44838936129c524447b92d60aec15a819f08f60bf44b68483122d25b617e896f09361fa223dc19f08f60aec72f84ad056a176c4b68fcd1ff925be3f58ffc92d7067c15a82bb201d1e9624d84a71691176617982fd135115e617e8998890715147e4847f867e097a23ec2fd13dd0efe5bd849d1675097e2c38ec11ded067e01885fd033d09761af8ae8833f1e1415d82b5033e45fc23d82eb04be0efc53d8405212a0d7c5b18a5516ca13d412e43bf93c2289448c83bf141511ee01881571cbe125c27583a902f6006c042425f92ca2e644f88a6317362df419484f50ba6161c12e825f08fe11ec6e5425f8b0e1bd479487350906413a12ec5870ba6097c6be86f10e6e15cc23e904e833f00c40cf896b05760ad48bf90570af229ec24d8405129a2cbc12e90f48af345fc5128a271232282c24d840504b90b0e15a82c302ae125c3d28578833f0aec15a85d9206a25b40cf84f51f89067e8bf8a7b033e126c3c48d7c92db0aec0ab84970f4a44d22ecc9f1144a289c4ff89ad09ea161c20185d892d712fc72f49698da63fb212ec58704b9245614b8ce68fe7297c38746b58ba21ad42f843cda2ea09aa12ec3cd1902140c12e47898ba2174c53847858bf600c2240c5d10972101c70485f0878f0cd46f98fb685d70bac24d849d16790bae5be84a716990b061af8adc833f10142038b7080ef14f42c2825c806301dc0cf8031162504ce37a909a806300c403b819f026509a6259904082670aec15a82fd1f8100c603b8031033e262c15a8a1d06520aec54685d3066a04cc5e790db206104ce099916e80ef00c415a82bb04d201dc7d98a1080ef01dc13482bb0062446a03bc2eb006209a415a8a1500ee261427a82bb150a0b0c16090c5078e437c72d802306ca109c06987f2878f25a403bc07704d20aec1e38785212612041768a590bbb126c539448189ea06fc19482ed21021c24387863b14b2177436b86011b5a103c83443c780ee0bae13482bb056a3ffa134c03109021e2413490e5165909a648a82fd122a1e2424082bb00622a5c4c983290ba60f1c5e98499096237dc862863b05b20bac2e186b30ffe10d413443c7890200c44c98329037e1e2416182c102ae125c1e380b901ba19a401184a3073e2d8a48ac481056a00c4512891512d6281c8968499208125ae3c4896992d245ba3c4c78905fa01da3c4c2bb00ee120415a8f9a890325b424082bb006225ac6d791351b5e0aec15a82f30f1125ae4b5848105760ad4832896d02660ad488f848105761fa44978457133a12c4192903282670ad44b4813292db25ac8b7848105760ad44b682b5057612048b79065229a00c48ad904092db12644d0496b85fa120603b84811b5e0aec018913500ee12046d782bb056a00c48a949699b5e0b0c1608157092e44cc06e8023034a0e7c042817a890300c424082bb217200c4240832300ee13d415d81bf216e18ec24c916f14f50f1e213817d078e3e3a240c2b5006212048b78a0a92cf0d9421346b58d6a10d2243c0b9090d1fae2c387ea92b736bc3c5492f8962410239dcdf51b721cec3668347868e1372496c5e121011f9e78587128d7f44d48a9448786ba10a2240c4990062289448c89ff09ea0c9484584af080e1afc240848684d336bc5de4263838e07540114077833e00c403b8b8f13162f6c25082b5143a0ca437a873505762a340998e9709622f3a03bc03100ee2c6a12fc5d30ded01de49684a1056a00c43c28077123225ec25883230dea1cd474b82bb125d01de3c28031125a0ad415d87e70942097c192870f0d6e3b8c0a2840509ea35f403b82630ba615c413489ac8f0b0ad4099c157058645bc24b87850f4a0ea481c801b232202140bd81332329255e2c3854704b924b601882b520aa27c2495c2fd1419249e17e89e892233f6c50a490d85fa41923f5c54504b91fa617e89a08fcf3f14512425f94f6282a12ec25d0dea1c3c81786ff0dda169c12d919684bb097437f86d30dde3bbc12f91968fbb0bcc81b899c8fab051459847cb8bc635e477747c586be2b9a245c35f15bd00c6018819f09162c4a3cacf030df9122e018848b162d19962c48f7489170ad4332848b232600c439787950f9625cc4a98395093a3ca42c387c48f9736bc3e590d70576443a3e5d11d06ba1c3c38485f91ade1adc37686d71d8606fc50089d71af6284a3cac72f123e1c3c6b786b70dda1e544b989531af61f162fc89828f2b1cbc48f87090dae)))) (q (q (q (ReplayFast.packedGroup 6 0x22dc0f18a6d0bfa00c415989a9039a0cec0d888a7092606bc74048a78f122cf425688a7129a1cd435ac3250de9032653681e30bfa22dc35a80c914f70acc5ba87748d6b0acc56e40c994da29ec5328e810b5a15f445b81e30bfa2d2428b828901922d5c58d86b5098a2a3a5bcc1e1144522de45b81e314da1dae5ba82b30ed522de53685fd16f200c415988b696f3078c53682b514ca3a042d682b30ed626a406481cc96eb26a415c906d1fa92dc684b8b28968b05145a24265848e0992481c31b12052db625f849496cf034c7894a2f81be109c1b88a2e96cb0da42134b638b2215f25abc477039b0ae40e64b4996920dd41ab8a64969307845a445c592ca25ec20285c4967b2d5c5c384a316792d5e25084a716ad2d862018afa839b03444f640c981922a240e64b49808e0b4a350c6a109252d161228e68967f0ccc1874b33895a1252598c3670a210326064815502f92c3613f82850af92b762dc8a4305de235a0d8c1b104ad0ebe0d983ae95ab0d5c0114a979546115c54e4a79863a0c32125c5710495294e06f842683c7078c15a8a7903c5229e2fa8db5114d25be2c1857c849f17444b741e383c6093c53685170082288a3cdc9f10f3522e62508ed6916f0c0c1798889115222bc45b88b311720c945294a95873e0f2a544c3a50af5078e544824f0a2e144485e8a9503c516e61798a8283c7008400d81e30b720acc19d45b98042006c12b81e3035f0acc0d785ad0b720a4a54aca89003602141d08a64951f2ab41998d389513093c79d8a6c950b05541d48496950728cc51c84571485093e1278a7b856a29e615d831894ef16542de4a7586ea0d542ca8530849f093c12c8a6d008602141b38a2294e70ccc5144a6d93e23f844e74a538942294a534c3551445193619a864c94cb164c2bd4a63a272333252fc2fd202d29561b38a1094a70ccc76c4a51895a4102127c043049e02141b38a23120a0bf44a64a4988ae24f2517c3691445284615e8a069417124c0b045c5932626444c2896509ee173c3d085c4940706d412b424f849e09c45018e83225e03ae075857c9407093c139850f0396077403f80431f2617f418c8a0314160d747cf84c7092628441fe85bc9423247c147855f2036231c84a88ca94070ff450185bc94170da4503c2bf0045280e18c916d051e0a444d6445d94061ecc22e8aee9407116c22b87b8913705cc0ba81428e0f17c42fb85cf06662b52127ca0b049e44bc741426f85fa226a127c5fd1f5a09dc383836904de010c12781a51e6e008a383c26f1406144c2dc85fd08ee010c03f837506aa367c7c98277048a0a1c14487071f3e04142638a1105ce124c3e783050ee91c1e23b870702ea039c70b82b3140d1c1e89982d3028a1e6c21f85c7095a1c1a513c4b31749281e0818444918745e457c426f84de3eb413b47078e0e281c46182f91375281e17e830311251c1e199831b0bea3834188426f84de034c211846b04de034c7c984231b5e0a1c26384930e0e289c0bc8a0702c1289e0968a2585120b9a511c2b912ef0adc011426f850e09bc021807f14063e4c1ba8355051217f44bb8497092605d426389ad0e0d286656b858b15a925de26289a9063225dc73a8f9f142223ec25884b3229a0bf45d24a119aba33c468d8d531a9e340461f83df0a4608247224a0b94063c6a503c173016604e2501c5ad0a2528067d089be93f7008c065842293e70bf464b49f186060bf444a49ed82c205f24f4c07f079d277618282f30f3d26b607f82e693530344169497788ee39d4237497586660c6c6a3831092b3325c46ec2fd12e922f60d084f0914f173c54947e5867e0d0466447db8666359a3e7ccaf0fca12e43ed44119f3a10423d3d14d13891e6e3cd8ecf20b91dd63d382ef05e21dd23d3c7a7060222f23b5c30505e60c0c3b54789866a0ccc517470785a60c622afcc33044e088c10b8c2a874f171c3c440eb8b261f3c2bf80eb0a22144c02481cb074e17fc1ab802302aa125426380b10bda44ca1d3c35712b20e9a075c0eb0abd1ad62588b1081d7077c0e587cf0afe160c2c98285051e0a4407583a5004617fc2f28155092a3db426380b5088503ae13c80731e2a143c0ee81d30afe0e4c08e8d9d074e131400f88a705ce03ac29d85ff0bca10fc210891f12ee26a44d6870705f2237446d88d90962101c22586b4935b0be446a49a985f223324bbc91f139a27144de870787da1c1c1de492d86663eda453c1cb03ba0b123e7c57f0abe072c0ef89590f9e14441ab83a70046055424a84e51e2e3a023e7c5fd0abe074c2fd85970ad1157e142827686332244453411d84aa15f408e815705220c6208ec97704aa15fc1d3892d06ae145c28881d303ba0aec08e855f114d12068958adc823b26a412a857d0afe25dc1d383570a220aec28b81dd03a6006c6ce85830bfe1794142829108420fec13c8319123e0194262814502e605d421f81431d5e1f3c240811d17fe46643c8411d823a1ed23e7c1430f9e2ffc8cc87928f9f04743f28c8b0f9d26a612a857f12ee0e9c1ab82bb0a2e07740e9892d0bf6229e89888a692ef09542be8959850a3c52496c2550afe0e9c1ab851703a6077415d889185fa2242486c32921f91fae17e89048faf0bf44e647858bf625323bfc5fb15f1067e15d819e8bb311543eb42c395f21f0c2278b06833f) (ReplayFast.packedGroup 6 0x17bc663c2e318a50e16291834f07c60e12651c43d118717bc62f445d88ba230a50bc4d909a2331a3faca1705f61fd23e6c7cd05f60c144f04c9586662afa60ec335066628b2604cc09183a044c6514c0982463022294c4f30a511f363e682fd0f191c9e3938c95076a316a393c3b7076631621fac0990e4e0fd27b8c34f1d613a96752813c9ebf03fc23748a185fa2282352c3b307ea15c4352869907353d0602380e887eb0ecc1fa4f3f8b2214ca79bc3af03c93c5e05b815a94e70cd45394f0d864e0c6c4214f0b927a12a440a4d758ba235d2781c325064e205263dcc7b1aae3cfa77ac1d7180d0c56251831489c30fb4270417d880605f2775c403089a1062738c2471ce11a8e18d86a29dc708041204ed58ba640c2302c14702921812636c16918d93b3e625850318a93b0610085349d5b073c4d44e9d9fa209ea74ac01f1d1b056c24b4e8ba19a3c8a43dc869094221ea741c3d3079e0d741c98e8c9d030954041827a9cd3073c13b4e518a821c0a725c5391c4a15ea722cf93027138e61af8f229c2706dc1214e0f878a0ffa704c45b0f1537862798ee49bbf0bf44e04ddd88b61f042a287ba9b7b2bc42a28af69b3b174c19c83211dbd03be0778e92974b0a545d24d99848e3bbc8ba86f89b1710dc7124d85884635fe74a849684cb0c7c1324d7d9cf63eaa00cc0191bb935ee0ee8512996f0dac2104c8981fe110a344c46b08510d8e1a8839b0d120d8a01bc03701093216779845f18cb011c210430d86720c325dcc0ff027d1ff629e85890b9e369a0b5c2d703ed05960b5816518c9113e5dc87fd089e2e52550c3e31f190e561238a9b072a2a82641c201047931c625486f498d731ac0b4816518e131ae635816b196d303e6078c4c98ff320c0b38c88981f31fc0b38c84844b089402e40578056015a090c111023e04846074d7984221fa26b9c0a701e5327e0c28c9e9acf17342e58a349acb0e4c2494d53802e354a6abc119032a31ec7a04c6780de01b46334d53803e0dda38fcc53188a311c626871f189d1d9643a819d0ec9353e269913680cf387400b80669a8f15542894d1d8166041268dc0391b31039e01c80e69a2f0d641c84d018a3e3cd432786eb0a9933967258381001a004c0f645298a7e14a266dce210475335e0568106999b0bcc17e899a999303fc0a04cc381b20b4a660cc8d14210fd61ea83f4996301240f54caf894a3c12646c3870a69322e2a2877d9ca616fc81644698efa11a2643c5a51e1a141261fc6e30e7130ce6de8e50980f155c2894bff9f6e37c47ca4bfd86421bd25d2c4f50dae1bcc5d2850697a73fbc2b94bd180922b5233dcdaf098d122633d848895272a4c1748a209797027c709461b809a186a5e4c2db1c712ef61ed835306fd0576059815c9777025c02c40a38146102c21a40a98152028c20c4bb1863a0c3a5d6c40308652e968cb81b7048a09da5bac6ab1e852d261938fa28dbb173c36e4ae580fe0f42431cae510c5203e191880e854702b41514a81885e3dca53bc04f1bc1268616b8f708e33148c38c8f5c8fd3192c3088055000a07ca3eec06d17f91aee26d8e9b0be91966250831b06f5171602383748b7b06dc28643c9864a0a741a542ad8336129426e4155934212fc0aa417d99020d742884155a0162bd2064c4b11b6902be0648561015e03f60eb8512815f032405780fd00fe074c85340fd8bfa03f2080c1010716110a07ed16d015e03242b08b7b0192158428880c9015e2dd42b090bf06ce008c0618155019202bc5ba8561217e0d9c01180c30a2606dc5a48a81174a05f40bc8073079203f42378f9f1422130c19d87dd0aa61e2469c40fd832a008c1ae80fd0d7628442248e230b7a0ab453b45bd8fba45fc2e287890cb20a542de828f048119661a586810cb209aa3eec7dd171e128417e82f30fd224bc4804ba5819202bc5ba8561217e0d9c7d4415582aa125c741817c96f70dac2884b7586de46125a4c0c9015e15842888a6507860ab42c985bc950302bc0648561150102be0648561015e2a160e985128d7f080488c40af8192158405786bf14f72a14453c8a7142122de89d90d6914f0da428846bf8192158428880af0192158435f80d316ca2a1485f8a7a8fcb158428946a19b1205fa0e6c7e51a1e0d2466740af8bfa03242b08b490a2642fc45b88a7010a02bc5bd8b750d42131c07f81cd08862e8e1aa851096eb2dec0648561114e2dd45a480850a2602bc28880311b3e27b40fe8161048204c40bd4ba181fe1aea5c7d11b1ffd2dee0648561114e00c485f85111b3e0b1235fc96d0d7d22de06485610a2203242b08b7508ee11bc45b80c90ac2367c4538031217e0b125bac2ad019115e61798578914f03242b088a696af126c84a4b4981922a3e2b081d90a252a161b8918494f73ea48b0424f8b8e093a53ac4050835289e09a82408f3b0ccc3ce48b787fa16f414881fd135902be0d280ae914f3a0453241e38ac24114100853503b2377a0d7d1890942129c56f40c983c6032453681dd035d1dd60e58512815f05fc0bd80af1d791dae15f81608aa72eb45138bc8839b2a1401141afa1ce144a064c0c9145e29b2064c1e3019206bc2a98a7b0399154e0f180c9035e1dac06481cda08a42f4024855314e906be8228553075d03260f18a6d116e29ec45b8a6d01920acc3ba40c98192)) (q (ReplayFast.packedGroup 6 0x1b946ed820c80d3318c033801118c2313403082071a0204dc390406780223184626851f00c2081c2cd859d0b3e316c628823318963b3c79a864f0dd6019c70d8c5c80cf17842a74061989a0a9c631806900c231440088c610a3e04dc0958c5d188a085c2f082db03ee193c3758dbf0a3e153c3288ece80c30044630851f0426167c7cb8c5d00d204ac62285e105b607dc32786eb0aa100460338c57002214846318c5300c20a14628406780ce3134118854d00360192033c25b18a6189c12d8c5303de01a4032812b0c26311417382df115501860088c630c4e01841f083d718be316c2d78d8680c336fc62a8209189a139c718808d0d2631146e6806702560b540308f87189503de31f80f68cc73a3c62c466187160d5462a4627847217be19f8c5084b7096c62b8521802212461488c6284b70a246278d831896096c11c8c510352081c0f7849103e2191c6f18eb30ada192c361829118c615c462c8e8f1c4a0d642ae855702aa1484711803d1f1114867128d9b08f210ac747851b18c63dcc2138c45043a311c28e8c5f0882063c09b8477099612f212dc289189e360c62582830416314413a825b1115124616a8c4d05b6311470e812b1c51083643e81f7189e054616b828918a5003e63185a107b2027c28d842b041a3114027818d001231341438c4f1da61b142c785710bde316462f8eb9086e0542004c18d009e0b7c0048def1bf6192400781f8801300240058f3c841b0e1c7c64151870e09140aa8c630856146c037843d097e12446228c47009e062414c8c5102a20ff41d48c5b0ada168404f8ef082a3146c2488c47053231440c48eb7084611e462e806f0762083462d84010bf211740858ab501e63124313862f02a2058c71b429985020a0c6268c53035a0b7c10e420d8312013c106421d83f218ac32b420d8b4237520aacc6307b20f8c1f283df18b6315c62f8c59086e31742be84371b36108c25f84010bf216340aa8b2c83670f7c14c4115988a063c62f8189188e146c21581ad18ba0454629828318a20a446318443070e083428e8c590ae2148462581b31f5104560c682df03f2192c6c980f7022a042c0318bf8841b09142cb857c80af146c01e804917f2312c75f809900ae182c6ed821d189e0a1c626820d1e690876625851b048a1984626828103fe314413a825b043a222a330c1ab041a07ca32fc1031889187621e8c5e8c2700ec7c8454d8a5a0e2a19bc06f1bdd07b608582d50c3a2fe419b8c5707c615340f6433781fe0e3c30e8bf90116042c16a861318c60f7c62c833704063132309c51b051614bc6278c4d1f0a0854309462d98c60a9e14282a718a10cde07f833702160b542a6461d82560e14663454d81160f8c631828b050a313c62881ad0422184c0f84385868231221c1c10b02461a5462e41ed8706318a08bc3e303d902361048c4d1f2e36fc62e8c55041e02346c18c4a811b0b6c08b81a91f0e023432786191c61082600881ed851e318a008c58309ce1534622838518a208240858011189a08c427385830a9a31141c28c510412042c0088c4d07c636fc62a8e310d22364c30e82d903d9187607b818d03db0a34629401187c607b429182db03ee192c3278d930c32004407a438589ce0f8c70a8c551c621a443498d931b9a3ce40858281189a148c16d81f9001e03d2104c0631ec23154273803b18960824626823100d1082610483850a461a4c6e68f348a9b318c273812b1ec231546c18063189601a400b82311c3a313416a83851bd63e1a273c42b09ce153462244e7885610bc2188c5d18be04dc71184e7084e11c22a6c12b1c52041225bc09900b112d61408c4c87070a3c62643379c4a315a149c3491ee9014e0378f568027360c630859f007607b429183e300a6026c6248d8918ba17842a886e50d16376c009405387c6148c0f6829519ca0cdc62984b70e320d4c144805318b107b61098209042231841498c4a80270e040098f5c801b003463081ed0527360c5fc41ed813e0844550405398a2014c5fc8097154105761e1904680a7314462781ad0a4607cc327858303de00ec6c18c610526186429183e300a6317c0ae8c491b123174216838282bb026c0c384b480a707b4029815d1891014e30c80528a43082412d8de883db06b4290821303e6193c30c806f001a0f8c0f68c5b01363124029c4e900a514762488d9a896b147c10981ed00de12d20f6c1ed096f06b425ac289189d0fde1538c62800300040058dd2854f0a4419f8c528447311475f862c82bb06540c18181188a311c0bf815c80a73d4c763400d8446197c28e85a1013e0f5c02982a7064a00341c086930d1e1ba436286a70a9a154471f8bcb07ee128c37a870f0e6a1bb47278def066e12dc6dc400d8b42027c32f82a7064a14741eb8053001a12d41c186930d1e1ba43538def0aa22f2c1fb8337096e128c6fa44b5801a168404f865f054e0c941eb80530c3a1a9c6f78bcb07ee128c25a85d1066e37da30ec34f18aa004c00385a1013e197c15382590a3a183c32486e700b207cc2a68bf9189a13f401e861d1f36312a30ec22b0c39197e1eb86610cbe198c34786970d523ac471f8bcb069a0d4c2b683b1075231627cdc25b050e313a7c8c20b18953e3665183889f1717bc6294d0198963b3c6804f75850631427b9c12b00c6005c70e843d18be) (ReplayFast.packedGroup 6 0x318c00182b105060964629808f0c8e378c125824918b2311c631857d0a3a230a047c08d012a2fe202ec4b518ae0004630808f0b76028462c80b318aa0d3c1538c6300ba0262059c3c307fd028662b8001011e0a9c63183e318c216ec001835307021a3404c8de3040e0ac413f8259189e06b4125409987c61c640d68336812b085443e408f98b60a046268c5700060f5c0468bf90132096a02ec08d0705000e1408c4d00060a4c62b40038002318428d800318b630dc6c08e8f07a101661f3872707ea0d4425b85850c161a141cd4003811a2fe40008c61000608d4625802b0502313410384b70c16376c4d0821c80070a04626851b000231841428c630a46315c747800318b630dc6c083d0800709fc04c800118c20a146318281189a148c62b851b1d1e31640468bf9189e19842b883e707be00b4393835106c61a9427e8566800312d4000851f070900060468bf9044e0a14631853b011a2fe402c8281189a14dc13f8c4f00060a0c43e8c531bb6182c02e810b011e311475f818d05be08240004059896a0a14631808d17f209fc627800310fa376c305805918ae0f8c3014059811a2fe4290805881171874622406998aa00b410880f707ea198a00ecc45031a088a003c12300b9000e5fc80951892026c628809918b6022c0068285050209fc6318c4d189e147c10c887d0c9e18640018c571d623b1c0038353069e10ac0858c5918aa04141e18ebf09da0ff2001cbf9013631441408c4d04320a14631851f04fe313c43e8ddb0c16193c375864b0ce60a0c62980951892000c047810b025a317416b80690bc20c1c2a7805b058e13f40e08025189600740f4408f801a328c0824003988a026c6288281189a08641428c630a3e09fc627887d1bb6182c3258d930506314c089848f0006016a034cbf9012a312429d8069047e313416b809b18a2026462d808b040e0a14631851f02d6192c3278ddb0ce61bac30582a909ce317409185e100b60c1c2a78007004a0b1c27e8c57003a07aa009c161188d00460c38eca801b0834008800d07090046628809b001a318c07a8c4d016a31140c4801118ae0284148828b18a6313c16f830b0026023c0a983e107ae11e462f8c5b099237fc262400d81ea313405a8c45031201b40088c570a460f8c0598c510136003408b8bf905be03e462940b38022315c07a8c4d0a4602d46228189014209fc1418c4f18a606b414c830b05be02cc215842f0e0a045c62f8c5d0c8e02643178c5b0982054a08bc01118ae0f8c05a8c45031201b402786210c32187c6e680f5189a148c71381f881eb01a407a80b5188a0a1c1468281189e314c62882d9011d03d6008811718ad01a604d8068811f004462b80b5188a01b40c480a11bf610bc62e843118be29dc085804f0c2a18bc71a8163068638646244011802202d4622808f01e903e6141828918a2313c04d821100a5023e0088281050e3144627828d0136314c198808e81ef168424840f585b63132008c0b5188a007c00b8389071610ac28d80f517f20044624806500c6060c10381ff021603dc62640f58366314400f838908560e2c05a8c45014203d421b8c5f031e03e46c981130136146c05a8c451af2313429780b718c6311c1f287dc81eb06cc628809b003e0e2c28d8389016a110475f80f51b2618446bc8c4d0a5a089463040f5816a3114050842b086e3afc07a40018432000438841b3816a3114050801f05020a0c13f8c4d18a6313c1c4838b0856146c14d862b1f09023e0478c51096a02d462282df035a023c628818d00de013c050801f0366194c6f7824d0b1a0e12047c08f041b02dc62341b38c52192407c88191f09023e05a8c45031a0cbc122804f0142007c0a2808f02a611e42ce8c4d035a06cc62c8d9b0ada1c7c2428213041a0a5a0d9c0a1016a31140c6808f02a601bc23c859d189a0b7c0d6804f003e06cc1c8842b1bf6195c1cb8e048367146c0d983f68b3b01bc05a8c45031a013c122859d1da61b141478c630b5e146c2968eb918c231642cf85710b1d16be05a8c45031a028400f839108560b646fd459d851e0a5e63183df1d723162047c0b5188a0634122806f009e18cc0478013189a0a3c00f81550711004e31a86550c6219240d682df04920a5c0f8400d8136148c75d8c4b001a004c62d45518c2e186c28d8521805a19821c1c21517f1007615e801d021210f42908c5e866f09fc627421d8506314a059c4310a460872028c051035a01bc04c821505ae373c6e48c470c923b2419b8c5f031a3114059838300b915361088bba8a430a0c7c540078c9e376c30c860b0702001c02d44e7825a37e21c2c28518c50a4e142852318c508367b68c608133026404e820c84b708543014233852a08f210bc5b50801026e04d8097041b31240088bf884130f8c1f283df18ae317c6c58c58825737f462a408d811a314c008829318910236008838480d30a0462840118022019e1468c53050217ba030c4e9098d00461538010807b0a0c4d64011802231840338e2318ba3d842f08c4d0256311416d8061021600f4631851f040e01a462581a91e6a193c3758a810aa2153c62b859b0b3a13f41aa8c5b06f20e24779840080d3019c7118c5d002231846268c630a3e0184103823318a2167c0464067802231846268c630a3e0184103806700d23174046c5e10aa2))) (q (q (ReplayFast.packedGroup 6 0x2a1212dc3a31afd09362798feb187e3cb2125c58712d23c8a124c57f051615ea119c7950b4901be2c4806e844f089c22a845b15d5089e3d9844d0f69088e208908715dd086622180ad130d05360f78232824b053448e812505d224120ccc5891f6e30fc293416d863a0b3a0a6c125120a08640929091029a241405c85fb1286088c2fc894b02da034c40a84a5033217ec4a1855d128e3b6c38785cf0b123a9c49f416d8bf2252c2fd816d1285088e2fd8943017211b4233893d127e0aec74c83331261053609280b9212205342fd85e7128611242368467127a24fc250903c84330bec3bd419985f2222a0b6c93d0422128472e85c1080624fc1128fe8829b1dec09282fb120904962fc814d129605b40cc877b1352119c15a85fb102a3c2c78185e7128608440cd82b314e60cec66781250882084e2568f0482db24fc0a6893d01720ad449883331d3205b20ccc2b3042505362fc894b01b21dec06f88150172086444582b5029a24c20b6c5fb1285053619085fb12860664252872517fa053431b8735128205b40a28495095a3c147f584492042251a10cc0d905660642109c2f11239084629d8223127a128422c82270aba158c3bd8947128a084c10882191239089e445822705f22412113c2b305de2472112c4ad20dd088e524894c843b03fc6e08045142108462c484a10dea3b9c39a821084330acc8484213866a0f1c5ff8f03212206dc4d4421189a23faa106c1bf0cce0b3a104c5bf1df615f20fcc44b00a907de1998e0283e71f1457b41f19b8a17da0f6cdb903831cd433b830e83670c9418d881283230c04177879e821f060c087418f876e140c570416b919e3de4463415d896e0f5c7a241559c222ef20a9c24722a9054633c8574829b0c847328dba825700fc0414123840226b407f8443070e2844141805f008a08ea090cb8f1221046e25886c6822f15fc798827a822b234429e88ce821b008412b828b1ecd04261e6850681f3095413d40f787da169207ac1d1214d03b61af850481870db421340b38b8212a472e4045808a00ec09f40a18952212a04dc01f0036038a04cc09918fa046c6064099821a044c60240958b3e3462047cb9f09662f0a046c7d9178d022e15d876a80e301c46528113183d01c608f8111182101be29e84f3190d01a60908c0880cf118c2114061889a015202ec35d0b7901662be82770b063c3a02bc0c31d510156201835f094e105a029c2550afd01461d1857e803b21ec25484a5170d004e4b38022801f45dc8b98b86801b02041e8400b83a6301a004c3350f39001e1e2808500360ea2002cec51c7a3ddc597400380862b52000c08d17f2019c626800b000231140c68c530512313c004860b1bb62f22000c0070006316c00e805d18ae00040338c4d011a2fe4108800d02120b54004860b1bb637240f881f7189e001428d8d171ac2316462a828b00b2318a004c0070006316c02e8c57011a2fe40008067189a0844004812a800f017462b808d17f200040338c4d0422026c0078c530512313c009851b10fa376c30580510876001c62e4051811a2fe40008067189a08440018c5b00ba315c0078c530512313c009851b10fa376c305800918aa002c622818f18be10dc02b81148027003c629800318b6017462b808d17f200040338c4d1b0201a2007c00b00ba315c0c681910115002e0018c5b003a00040338c4d011a2fe4108809b0026313c0078c55005a002430d860b0016376c0a881f0801f017462b83550026313c0018c5b00ba315c000838b05120e24629828b001d004e0018c5b003a017462b800100ce31340468bf90422026c026806f00a637bc28d860f0cc2002601684b680070a9c02e8c57011a2fe40008067189a084404d805100120a2462780130a36360462a802d00061a6c307864900aa02546e4400380ba315c009851b07160d341c7800318b2318c02880090512313c2b8801d07360ec41fe806118be061c0474061887a13a47a6401380063164631805d18ae01440048289189e15c40338c4d035a0074000808d17f20844006887d0c8e193c6f186990cfe09342c783090b360ffc1d8839d08f2053400940518002019c626809b00063164038808d17f2007402e8c5704221542004cc53031a06440c28c4518be312421e80608007017462b8e8f0a36318c0018c5300ba315c712801d0002026c0338c4d085600246518c448007017462b808d17f200040338c4d04220a246278e8f0a36000c43e8c551bb600b4305854c803b017462b805118c60f7c62c800100ce313404d808d17f2084404c80a1003a314c14481551c4901460008067189a026c0468bf904220264050801d00a10286104862c8133017462b808d17f200040338c4d0422003404c8103020a0b5421e8c5f07ca0f746318c5906b20a2c6278dc91bb6182c2a680251421026602e8c57001a07b4084843d18be0f94316409585aa003408580ed0cbd01760008067189a02345fc821101362a8431640518522314a001c0b316c60572000cc51096a02345fc82150002316c6288003011a2fe402e8c4f10fa376c30582850506318c62983d900a1017613f8c5080033144001800118c202345fc85bb04fe10046278281189a06b402e8207046a07cc6258ddb0056182c7b5808f89de312202ec00118c201741408c4d04fe313c0d685bb054e) (ReplayFast.packedGroup 6 0x32e431180a5018112be1138a7309131224316862b07e61194257800f14862c4476a8b1a895f0bcc51b8a390e2224bc48e44898d363ab4315447386362a72113ca73095e15ac11582271e1a11cc34b84890dcb0c0c17988aa88e712bc2b5822b0dca089e539833b08e634ec7cf822701a204ea239c47301a21c7a257ca73095e3c343b586610ed21a5c3ce8de7133e2c423b5c7a10ed612bc7868a7306761e6469d47a1895e3c34539853b0f321b92244caf9155a2c442448b068f331a5c3ce879905e62c448118b068f3328dc8118a348d2f1a5c42346e59e1a29cc372476b895e11247868a730dca1da681487690ca11b963cc876b0dca1e76254849f15d91b9638786f51ade1c543728b1112162c1a3b5ca43146e1dac51a479990aa212c424876b89721cc2257c62b14e60cec756876b09863e7c2378d39095e0bcc2a947738636198209dc1a102fe05e47c98dc702751c7e23781a102fe05e47c9871e8ed30bcc3b444af948628e438884af208224723b5c0d103423ad40bc476995f22c8c84e8b110ba613fe24d84fe821f00ac087474586020be43c546638cc62254180878a8e4f0be44e3471f9b8e04e238cc4a315d11c4651c8499146d12be51a84af146d1c1e41a84a514711c1606180228dfb20d424f8a368d271a4c4bc46e98dd222521c4c38918051bae37582e905f61e7a375c99905e21e2a374c1bf11151b9e4a381bf13911b966b385e28d8f0c6c55646c586362a92361c3cd0a691aee4e284a313791aa603f89ec8d4f0bcc52046a580c608fa34cc2b90d311a6e18d832512611a664d481d50d3119863308aac8d33037c0098ad514164582160c2c116151a5e42a844d10911a560db8ea28d270bf47ad469185f62712347c35f0f611a3619189ce8d0f12a425388448d0b0acc318467f89521284426467985f626fa335c5450bd20d7c335866687230d241c8439d894e0d7c1ce866b8b7e170477f85048ccf0c247d5466385f60be43b640a189360282330caa50a8a2aaa32fc65b0aa21be232bc07f04f519563048ba50b4d194e19789ac8ca329042a28a428c9f0bf44e4463f91762bba31bc2fd137918d61798a3285b30b646d4425d95f20974591463386ae0dda318c2fd138d163e17d89ca88a7114c2c7462f86ca1082155c2ab1d0d18b646e8f5b01a218ae4ee87c305e2290a313cc13023e329a310c1130222308230fc1dd04f9187610f821519c50b5e05c82d68c3716144744619894241da27fc4ff1901185e18d8e008b4b083c61244f98b0a16921bcc4f906f11856279853d0a0915be023856e8c270a6c6a1461189621202307ca9b07da2aaa305c4672209180e09b8dbf085115268788bed203a2fda115c22b0a923dec590422b965e3dec2a388d680cb2f9c8038b84807700ec11580648bdf11942ff45af856616ba008c4d5002102566ac80951ab517862f082f305de23ba2f0c8b1060629c2093c127151a0c0c45a412785e60bbc47e4105820a0bbc1818840820b200c179880c815b049c05681048bb33e0c7a085168b7b3fec28e86fc8b77074c60390128b6b0ccc53c45af8fae2cba0c6cd6d17ce2efc2258b9a83172f642598bb283131fdc50d418384a615f20c0c1810312060c0c68cb4830316bc0c0818b194116be64f8c9c87e7073c16943d59fc62f8a04ec44d0bb100461ea809d00220fca18bc3171e2d122625c84888ae70ecc2b945a18956129c423459f837e2ffa2ced05b0952129c42e44538856298c58d84530f850e661cc8de51779166e5a484a51cc903b6253835f20a203b22c7ca63160d0f3e1e78f63079516362e784b10be915de3c589c508b226fa2bac3ed0b5515c6033846307ea10bc2b6c3550841159e2ed8c9683db12c40f64551848a15f22a7c01f003603a2244c4a902961014244830e83db052c0f6454da0f6207229bc1c503a2008a297cd9f1e8114a670682c28a471c3c33a82c28a4340944e7451f894220a228ecd6f19ed141e0cd8cae89f70bf44ec44ef8ed242ec182883089db13b43b982fb114913b617c83010f3113a65f0909717c90e061c08e9689cf158c54244e1897e1302268ce01095a412213ac22f050e09d2264ce4904e90ede1db8877032e1fc2260c4951c82110225bc1d3218512d67dd8a1a892310e47208494886f10dc247c2fd201912167eb89c6887b0ccc5d844378ff20bec50e4431850e0a2c29940b7816e057a217c0c701ae008a126c53d049910462e8907e87ff0e7c74a43fd8b9214a21edc46717710e661ed839887ef049c68d43f588c632221f1c177025501ae0358c6681fb158c07e43e19d9a1c1a1efc5e90aed013e027874485870c6c59f4227844e0b0a1dec4a307790f7626587a0879b0d5421343c595f612cc58443c3831235ca1dbc19d203d0e76251835f08ae35f21cdc0d900cd0e5e250918b1edd0e4625184e087130a541f385aa83f313cc0fc853d1fee03b21c2c4b30d750e0e25990e107033a6c156437989e613ec343436389660ce46fb43538a7e394a1a8c58904650d0e0698142866f1f9c2f14331893e052c3f9430b9c4a0f2a184c4a7211d0b7e2f98da50b51078e0f190bc85b30dcc1bc8043079d0b5e283866b02d90a9e7cc82e905fa2a6214dc29b17ea162c5fb429b8b0e16245f94299873e0d9c1e84297891e376471a4187830e061439842938ac2)) (q (ReplayFast.packedGroup 6 0x128c59b432b865602f472e45a1855e3d922cdc357085d122624486848a7f0bf44fc4489891214fc17e8595856627222b5cbaf17aa3a845c44559974e2f022a8c4a716fd10d625084a711bd10ce35e889c830b010c0bf40f196ea1cd2051c4a109661c3c3928df71e0a35bc35886af030a104477584031e86028c219843501e236547b84549863626c2244c2b309110fe607083f88a8b108c2108365085d06ce19381b28a43126c2508ac4891312244f8451f86060c143b644ff990a13fa283cc65084513fe1bb842089a30acc7bf448989a21222278c3270a0d1346100853b097b165429944af8952147a246c5db0b5d0d0e0d0834289130bf434285db0566148223cc4bf087d0fe6066802287cb0a1429943c5a1621cca1b1c4a309422cd21a9c2fd13ed0ce617e882a86230fe4186ce8713d23f6460142f5864e31c2170cae306be2bca134c9bf0936270a079c67f01e6211a115c6870b422b620f6c63f15b10706179806505fa0ad44cc414986420ce4064814b038101960098a4300ca2c6c0f68aad10aa12940a441ed8d26004c0328b1b155a290c31582ef0c5a26a446b81d51446052425184a115d2259c57c414986360ce42e981470e1e37dc0a48b1080270bcc032862b20521a4c0098f0d14e60cec51488350e0e28e418188ab03da03641f98067123a358c1348a3483db28e40f68a370336171c5198a830ab212b41708373146208ac1af8d2485c3399c24a8493028a0e4c170859b01720fca170ca3f09ea39c448e422b94660dcc518839d06be428429d87090d46196466586d7052a103c09b8e1280cb17f4032422788be10820f6c32103d903ce33f84a515dd030625f8440802701945398693205218ac31689a905720adc2fe80c114a636bc6c680490892004c1798a39146a28c425984a30e750306179862b0d2626a415c85fd14e628a45198a831472171c18d8303094222ac7568263123a3b5c1a98147147e28f451b8591151102861e284b109722bf2032c0650142290c55680f310aa0c840608b11044e1c3c2528b1b0d26029431540f381e608ac03280a1155a0c6c52185d30d2618ac3168a53135236bc7898049038e0ae45838b1b00261c641b14227867235bc33a8db5095a412418740f381e61a4a0a3c4b11e8d03ce03280df01422ab418d8b23148618ac1778a5305a6235c1ae81b70092071c15c8d9100262d9c57484a31635028605086928183052c24f80c081430bcc05040a581b23c4a050c14701e6019451d865114e60284224842301b218aa050ca410b8e20d40528e53095602820a3c2f300ca40a4328814701be43a20a3ca730e6212b431583031986294c45581cf038e1a62079cf0d20360c6c03286c501be19846d984491dee1c54369842706ba39f4286406580ca1a4a050cfc91b86160c246406580ca089c0508b23165e290c5568af90ba60ce40a3867d01e5051e39e85eb0be63a4c2538583165a305457440f38672174c700830d028a091407984a1094e2c6c5748b6d00a22c1c59684031d2613d477040f3966637da050c0f31b7a028403282270cc2171c0a38faf095212bc19c870f1bee052633a84d0828f12bc19c8b21109e13c425487350be63a4c2c185490e1e19d42a8830c81e718d403280a1044e0c442448449089a13fc079900709c22c12079c3390b8e03cc33e873d0bd617cc74986870952160c60a885081e70ce4226845b08ae171c23c8e01061a05142a284a918e236740a381491bee19bc1f2858905ea12f436086290c9203cc43e82e08a8b1a5c5b6884c89ff112454184e1146912262248a9d152e11342708a9e86230c442e38ef70e2a1c4c33b8d6f091228cc57b884706720c347498bfd048a2bd42d0805115b1122677b8715091213fc638885289ff0ce46e185831dee1c4c6b787150b8e3a4c77c8c7110a2305434344f195e231c4427448998e220d2188ca9d108612a477c40a1891218d403284f1089a0bcc2248a8301420c4451a44f180ca29cc81486a70b8e3f246e1858309e2199c31a44f185e6123651f8c151461089e1138f0c88e7161c32a42278d8e1dcc032831b154a2a74113844908b6113454b87a9153e0c460d080d1097e38ec0bf8e0f09e1089e51485cd155617a477b86670e2a2a6c73d835d14e61a6c7e4807f1e3a2aa2060c70f0cea3802050ca3308b61e7a032ca7300ca3c34113848900ca29cc78682270182177c17980a11e1a29cc5198a41145228dc41a8473080a052c39a870f0be63a4c35b86750b0628fc2468f2b06210286050879d108d11ce51488350dfa2ff2060ca7300ca3c34060822795f22ab458888550142379a060cf0d05e6029637e8ef880cb019405284490c5a18ac09d8adc814b29cc19d8065045615ac1138d3b0bde18aa032ca73014a1dcc0608449095e174c0328af91622126c6fb84b10c5a18ac2398b1a80cb11246de84ff08ae034423980650a8a2c4a27fcddd1b7912be3288a3a818302943b980c1091340a4179865081832be45918a431622174c20284fe814b29cc0528449018218b43158473150616e42e9800f162240c458d4473834205e46e3813c81831a6c75684730182116c36340c186361ea2052c22714e60cec05284891a750296103816314e60cec16385650a3612bc316862b191e0b4c085822d046e08d467c8c391a1e3ad401480970fd2) (ReplayFast.packedGroup 6 0x4c4ee857904ca22d431d87170bb6036448d8127107a2a1c8748f24923740bc0db8cc2916b0ad441442658af20bcc4ee801301a2246c384865b060626a415a81b7205e28b445a83f312523b5c19f826492372774179857906361d947568303056a1f4a3b2c0310ec9245e8418a5a9227036473b485190a2129c2508b52922314142e1841a8c53100c314490b8b6e2a52481c1dd23023efc511487986ba21e2480c463084123f62ed80ae917b0a4c18c400788ca38ec25f8007117923be0ee846503421b1c06885fd0a260ad40bf813b00f23d445348478863f12fc15a831e91d70c9c08248dfa07210fa461c0af0bfd20fe06c883e9177270422689be9163129c4a948a79212128448748a59f26385413e48239046127441347ef8fde278c22889e6913b26c425089b2910f075c3f2487d86ae124a43dd075180d21e60db838890ef0684069846b22e121d60688e788a333d4428c487388ee261a433cc0315aa27a21c4c3891d0d21964908ee91249163652c8a5d0b1a295a42ccb971eb22e42428cb3909462e0a2c2c58501ed20ce15787f28c3728f448e861b14811c665378a6b0c36248a292c7190de90e661cc852490530c9c18d883290230c9c19288108fe709dc13e828719b518163f9885888af20a440743e585020f921a1c46b06850e7622b839c8b773fcc2dd420d86520832036c06d0c0918a62508e56872f115c1cb4297803e3cca08dc4990235029e0538296889f18a4227484b8e0e2a4a06dcb7901b51eb652384a314cd1d8e8158763033a21ca3d5c49f13a9116e0238e32883317042e684191071115622a844d08b61eb222ac7ab08aa2ae2424c1ff055208ea423c2a904f9210e1548e8687530ea46bf4841855208f241ecef5107920fe4b380c280f701ec0254815902a298241ec2b3038120ee0098ef8906f20dc254849b107520de52b849f107120c652d84a114f9098e1fc826305a5148652684a314f9030e15b83f90186288a1eec3dd1062428c1238520906320c41238abb09322af22eed0ad09421772418d101170520b61918886905300c439d44df8646137a40ec31b064626e240cc37d175910d621a88e70946236240bca0f094227aa337c49b0cdd20565cb89631ad22b02409c27301090cc620384b9066120360ea8cd8813b02745b7845b0fc51fe64d1845713391fde3fb84a1095221d23fbcb81094a21923f9c49910b51fc63f88825094e208a3f8c4a9095627423f7c457089a27d23f4c7e910ce12945c247e9894212a443c468591d61a123f3c32310591f7e5ce85588fbb01e407a4165981e05946368cb28fa70bcc45447c58f8a2afa388c5c10b9a17248be8711149d1f1652d8b8b1ad2257a388d0a1150d15462e48710811f023c2588fdc86c70d8c2a88b4e8f870bcc38c4445864e0c9440b42f594ba0bd441f431f892a124c720903908890c763e1831f063a24023e1c91b0652265a3d0d07913ce129c4eb47998f32292c2538a588f3b036c3cdc1d514451e6625184a114891dce82c84a102411dae4d487698572261a06dc2d301b6288a3b2c3250636246a39dc323064a240a398c731094a12ac52546bd8d7a2964252883887830d7c1e04731906e128c41e471f808a07aa38cc719148a12ac41c47198952129c41b47118b961734535470d85e6293a383c2fd134d1bf64de84ab10411b1e0eb89a88d8b0da415b83f88cc33c5c24b40138cc2004c05186c503ae1b92195c4a906551b1677680128d83295c24e8a448d7b12a483e41c18bb6070235bc31b064a24da358c27d1c42090a009c0130cc11a9e0ff89168027028c2ed82b50025198605185788cb300dc0bf43dd87ba42ac24d89728a830a1c33044af895e209425289e6891b128c6f98410875f2d9c89f40a385fa0ebc2a080a30919122610086a70a690ebe1d784890a76080429a86590d4f2e8c35f4687a12e1a1c8314595974641d22a0c5410b2916be2d78b51094e2e02351c6a3170a128c59d46a389422d5234bc53b0d27144c28882bf217e2f441244659875e122432c81d701461a4c34b469986aa110a34bc7d70a82193a349c53b0402323415f853b180e42fc8394687895a3592342cf55082e19be2538b4a8cc30a0413b454b990239321d7c53b09120ebc0518d7b05fa152a1d7c2b30cb2122429d83ae8cb33bb4244420385fa080a051c5fd01450c162178f1284070c143c741e3851e3c6a051c2b301463dfa0cbc765032e066c3f740a38a76122432c8a7b09120acc2ed81e30a7619bc1018f9f0145080e6448ba30715028e24486590406176c05782b31f4a171c08582d505fa26fc4e2866101462702330c2b30cc119be2ed84890406196405785db08de1124330c4890a76215c2ed82fd138a14445428661120a0d54528904c8cc3144471685128cb30acc4f8465185c60732324ce2b027d0ab625982ac8c7f118c65b42038912080c316c36706de2842101d0670911078e244853b217a411402488a70406176c24480af217a4114316863f03c60acc3cd463f809214ec45380490a760dd423783550a6a00ec38682e5027d18b63168488840714ec24490bd208a012445384890c5a14ec85e904500920dd41018c8c8c5b42f4822804914a918a63148b6b08aa1f4a314c45b089a1f7a311c333204517be17e89ea8bbf0c6c19189b48b730c8c48945af8942))))) (q (q (q (ReplayFast.packedGroup 6 0x259c044809102ce057c0318c7a82cf0e94330415f80120cec0d3815f18d21d6a048ca23003e040a017c2b5005e0ebc28b8071005e0b4c7198039056a0cec0d3809119ae11c411180690012043c12d83fb0c4e34c2087c4c30f9e34e2048c02f075e0b4c719803900360ad405885170366069c048825b10ae040c08780650f561772087c06908ee1eac1c58447095a29cc092870f1ade36d451c861f0c3228ca048c103098a111c586852d071500be169802f0d8a145a017c02f056a01c62fc8064805f0b4c05882b5056e0fe43b9815f01c206cc19d81a7040e1304040807100120cc466b84c30f9e32ec6398c3b19d632a4668802f02ce024431282dd021e051c3af433185a6038405885ff08c2261c534911c80e30b4c15b83f90f02130416982b5056e0fe43b981a719ae130c034807108ea02343d585590bca0cc23d5c5970aba07fe0ff85328f031e043c1c35904911e063b4877988c217fa3bbc50d1d460d7c5af4773874a35fa3b2c71914451d4e1ff80228e6316245ee47218ab202321a8c5cf06a11c661d0857e8e2f131c24a458d971a3ba45e640c98b1a2e040648b768ab31564047853d17391566047853d0ab105263bb87530ef21e0c0a4878080c71c84031803905a51c4658f8b2517fe2caa077cb17163228e42e980ee8e1b2ac45268b591dfa2552380ca3315ea3c0454e409983da02643d9448b89162bba22fc98908be2f6227fca7d15922f5c780897c88bf117c545441988322caa22fcb8d17d63bf4568422788be089c1aa84fe8a5b090c296823a879f10041e746c18d82087c10a8ce08c3f290430f8a3082cb2fec10a81648d83309c1058c2c8d7b00b40ae466f9e5e092231fcdb306e518d65978ae907da2c6a313c7c10f620fb43dc4621808e0d5c511461f87da28e203bc7b90f7e1f043ad87bb0f7a1dec25280768c373f947e545e18742288a2eec7c10f7a16242a8458587f6085c7b345518f521e7c6ce875a8a9b082c61845258a4a083c10a8c348a4b30bc1108cf48a430e3c1ad43318c42189a190c3210661020e16980d51206020c30f444d8442087c10a8cde80932c642268852808f011c02482d289831c8403180e105a512fe2c3823281870d94061408d8fb20232241ca3d0a7a28ea22dc4a9093621c2046cbab09720232226caab14820524587441995ee29045558efd12950efe5818af508962c5a1d7c45b05a5030623280ff01810c7e33783be85eb128c24e84ab10dd0ab656f8adb055a21120f0c82309561eaa0e0c1c1104e126c41241c18952127c4f241798da61bbc791898112d5056624f849d10b504ee15d83ff1421049e743827f0cad02ce5d781f7159d001e00382f3147d001e17989dd0026176c05981c1024e05e42328419027607840038837097e38ec1cf84c10726056417a887b056a0c6217ac5c7063e0bd437f87350be629041cbc33f0b4d0bd6377906305e90c7e2c3858b1521078609d82f3016627740bc8465024e0e5a09dc2f3038215e4003813b1206204437a81e08277001c2bc82f3024e04ec408852503c31bfc20c82f30026186c41e86e482770bcc0038579016627740bc8465024e07040ee8f3b063e0ad4169835d105202e431d870f0d5a19d40a5841b080a28da003c579016627740bc84650382176c0d088ef01a21b1c0bf8007056a04ea0bcc2f303c205e41d784a910690ebe093863484cb1bbc0a941e18af2049c17980130bb605e413283af1022106437a8e530dfe07845194419838215e444386e4875f15e41328179024e070417989dd002607744818f3b05a60ad41ae918d1b3e02e406a882915aa3a343928e530d5e267c53a8a3282f315e40e080b313ba068406886c702f205fc7578e44873736bc43b4397872e12fc46f8e3a872f120c360414b907228ac52b814b0585078622685e1107a1c62093c0b313ba02942bc40b385e627742ed80b3024e0e5c1cd86bd0ee617744d480af03c2288c1b3840115290e6e489863f06d6048425283af0a990e5e17989dd0bb615e41cd839715050e6e2bc812705e62774009839b0d7a20c44d481b70f96172420c84a114fe0c0c41e88b288330c0c2a8439b8af202cc41f89dc872f0e6c6b1412781660bcc4ee85db0af207044898a8313ba15e40e082f30a4220ea059c2f30166049c3cc8731145e176c09084a31999049e17985db08322a0c09342678bb62a0a093c01305e602cc0938579072e394c2e4830304ce22b441e870c84cf0bcc0098e5306060ad42e487090cb6161438087d31112200c1238ed700ea0cfc133470185e620f451e455185e615422c2c2f313ba1b1c455439785e602cc20c81270af2077479d82d306ba02e41cb837b14b10e5e79d835d06060bcc0098e53072e1546457883d22f9049e05982f313ba049c290c8b510ea1d92093c41901660bcc00985db08ae14842a88319199a002c09387070e021c5c792455186461fe2290c3231345106605989dd0af239cc37242658b96176c2f0883d0aa1049e2ed8319117a002c15385850e0d02ce17989dd002602cc3cc87311b5e034c3d685cb0846109c224835d1d161482059c57905e6099445a863b0e2e246c05982f30026176c0938917107a3c9454340b38af2004c179891b0606099445a85db205e06dc16980b915061c9435782f30026394c20c8711016620f4457491b85e6) (q (ReplayFast.packedGroup 6 0x288c128871881cb01240e783f3019304ac74e408987e6073c064406799a60d24689405b8aca0014309402b8056016c30686430386352c0d58cfd050e341a024c0490bfa0024406808900ce075c8c08a22816740bc38840a588b62df424f88688113002402480a503660cec406808900ce03f40eb82d3018a0adc072800704ae16743c48c070b320a6c63a8d0719da1c3c1308d6f19ee2642040d02f1b2223fc57a4067807e012608185f90012203403381030166044c04080fd036603b481081490102040c004880d00ce02cc08980ed2042166407e81b3067618ec38486d50c1229cc30d8049036e1c447618f2906ba0e4c006404985a6049467680c5056e1d4c50185e70092341c29d8f188227044c4314149983a2c7476c8b1e81db02040048103016603b42cc8467067605240ea8113098629cc0a5c0a10c3635020a4c103010206cc3878d6f0bd619f431d86ad0012019c05980ed08ce112416980b9018a035415b8753029239747748b60829320540a58b7310b103b62ae80ed03aa044c1e781119b36453a076c2d3026a02da059c10301fa0204033885703660cec07681b720d606c405985f920420fec2cc8a730222117c27f85eb0cfa1f1438683ed0c3634da088c59906e6215c38486f30c361c4463a8d2912d640bc1da81f30a7a2b8a059c1030bf2040c00484670892020407681b1036e03f4033885703660cec53981110b32052422f84ff0e1e35bc7db80b2829316640d9885714e60fec1b9833b0e4a1c2430d87110d9a1bcc69b8d2909ea15cc1564111820615740d980670102215c0768a730012119c0ea833b0e1e35bc511801f02223a3481c914e82230fec26180a11a6636d430f40ed8206020419d800905a603540448a030bf203b48108a73020f166430d812519da341c1308c7481db040c1698009019304d42f280b7848602d6140823e81030024040809982220b4c06a80b68103002404c833b14e6006c00f80090206020405a80fd0bf20fec0338373020e130c0d18d4f1626130c050848b1a4d02d604c801f0036041c12483591bd90206004808101331e6c0a44081820600242338a7301fa019c1b988570bf20fec05a80c9071e02041d2835a810306dc224808101422c4c51d8381109d02060d980810b7e0262064c33b0aba059c26180490142096c69f8d330a6a168c1148d10816b29cc00d810301fa019c2fc801f0012119c22481b305a602e409a8107016a032442b863b0e1e1ab46b7856b1f6e1632064c0fd06e6215c0d98e7f02bd02d6261833b01fa0dcc42b81b30e1218240af80b50e4203b467540b5816a1c3c6b7863b0daa0322076c4c30a061c8469340c98a0a07cc7db80c901da2b8a0afc4c301fa006c044833b0aba090c14a827f0afa160c02480a10b52169c6758c73031e349a0a4c2d3018a03544bb410385ba040a089c3ff144504460ea80b682070adc00482d301aa0314033810300ca03945218af9155a253458d8efd1659041e74683a51445040e003806501cb145c070cad5049102de2f0824880cf06cc19d800901b2330c0e382b901c245943c4826312ce039483590b5016e019c2a984c319763244639816910da408c43840e592ce059c7c78e8c81c3002406c8007203229943108426819b0e9c76f4099813237dc04084f3011d02d62e184f30dea397439a80c881331bec5ff8444810340b437a87210e6a37dc6da85d10b9e29aa03bc4a10eb901c6279902c80130024034c5fb0c5500fe2fd8064801300240e782a90fe500e614f8d7e805f12945a14009856a00fc017807100120b4c03181d514460ae40eb833b034e01942f3823500720734111876914d20d64746815b001a022405a4039834e01a2004c039000e02642fc845d0102002403b40818676069c3c48c39023e333a03bc01d00ed01c601f802f019a0b4c03181d514460ae40e380711e2e1d4c04081a7016a040c63d40b58676069c004814918d21d743b087670eb23bf43ab407188ee03f4048847106e602d403840cd807e033401cc0391c65033601f8091005e02666eb80718676069c53980f301ca15443e085870f7d00fe15a8071084600fc038802f00c603840668007034e288c2fc862f216a0264034c10300d10266003800900ef1e1c3d78ed70ffd01c603b803f03ae01c203bc03f05a6107c8618070807f0ad4031803f00ee0b442114077807e075c0ea80991446007c3bc8106807f00bc0d382d3007e044403b80631bae01a2088c6c5084101de032902100ed00fe03182d3083e145c01f40b5892210ec1d5835a807f0b4c01f809988920cec0d3806514e6118407287b50f3e1ee41c1875a807f335c2308064805f00bc0e783f3016a0264719803f04a209ea087c3fb067629cc07287b10f66189c3dd835f1a450396072811f0222302a072cca10226306a05ac1cf1065026601782b507e603845118167039e018c19d82b9034e026405a81070986057c03485e700121f3c3f9810f0b0a08bc2698cfb0f4502d63c18218813300bc0e785ff0bca0aa435840918bf211da017c02f03aa024415a8a23021a1d92048c62b0bf200bc0ea8091016a288c0ea81d7034e007c072806307f631ec04c86270ef61eec3d883c10eb502d605a810285bb075c032425b9c4a09220afc33b08a611d40348009021d024601781d5056a288c00f81a705a2) (ReplayFast.packedGroup 6 0x26656684a11581025e14f8d8480d31084283872a80cf129c76f406587460922031cda511d1016e1928fb480930c6c56b403f8f661a3c3dd40119e463d3c3fd4009802217f415a80110bf600fc02485990012001c19d878900b61b1c3154049802200243ce801b00923ab406881a1013202140bf404980d2004201fc2b51dea00fc008c2b50021011e0ab83a5092d004600480110f3900b62d7858b10a100460048103002100ae01b86a08053460c5f94011808e00240158f67005a018c08680111662019c0618a730c360cec6a1804906760194014853d164a2c5455388b9128d019e023802b001200440168a7306762cc47b3806314a60434033804881230d242d440679ece186c19d8b311ece001c02d8a5300c6350c03385e708ce0e3c6948503021a341c7b3835b07260e7c34d871107ba3ca2033c0290a7a120c17887bc8053106458c4011805600240238f6700c60434016833b14e6004406183670092011c0158f670012018c0088367005a030c1ae8a730a76043419d861b0052019c4d481b70e2203bc34d80650942460a033c471044634f2026c0b709420f547f1873080530cec1ab8f67022210ac1aa82071a5e34b40268235046e0b446898c3d192600a404b8154809b0d542f2876a802300245298a730056011c7b38063021a00b419d811101fa0044024c6b708be13fc02684a10091013655f8b8b1d56257a008c04700563d9c0168a730676004430d8d2880230cec5398067008e00ac7b3800900c600b408880fd14a614ec086861b0d36019400881b705a202cc20a8c9280230cec0048091008e186c697806307620b4c4d481071c4205dc0ba8401187a334c70b8d37009a00446a0406580ca2bda05bcb931fcd019e033835a810712845784067808e00b40158f6714e60d3419d8207073e1004033842b0362186c61e8d2d1a521af469b4067808e0cec261814a80cb1c0449e4063839e210a016c04700563bd40048065034e02440b4402b80ce00b41aa80630a2a002452980910042011c0418a73016e0fec19d8257035e186c34d802b0bd634a469b8049092e19f42458145061e183a041c02d00120244023857a80cf018c02381fe80c7002401680470122019c2bd80831d5a0fcc539833b039e018c1fd884702ee186c69b8c3d19a6047c31340838012011c016809106aa294c033857b0a760df4010825714e6020c35185af10a213dc7968c3f1f6d020e0048047022203f4529853b14e6020c0db869b01020122041ca5305a60cec015810702ea125a033c55d02bd00b619d8009005a001c023814900ce28bc07e86c70f120a6c08740678012019c041801f06e618fc06f83f322be17fc6db812a8293069c2ff408380ce0d6a015c33b123e0fec30d80830d3634dc6948d070056012447f83b3072a24ea088c00706761e242b2829b145e1b1c087c47708ba34f2033c04700ce069c07e800906ae294c016810f022202de0e78ead00c602da088c3930105043e03380fd00120d5c5298111039e0fcc756806306ae375c154823b04ea05dc0874111808e019c0d380fd00120d5c5298393005a020e539833b035e1a6c30d802b00923ca447f8d2880cf0d5c0168047000e1e2419d83fb031e0a6c31a8d36805b011c2bd802d02923ec401680470292069c004835714a60e9448f806701063ab403140838222247c00f80370d36020c05c89ec80cf0444529801b003e02dc0e7869b0106058405c9190805b011c0a481a706ae04441d2834d001214ec0d981ab07f60024529891f0676081c539802d02ba06dc0e7869b00cd057616989a90432088a016cd31187234ac692802d02ba10ac26180a11a7106ce2f28148810700ac39286af010506c600481ab846e26a403141a78aba14c20a4c3570291063e0af851500c9057e2ab8064808f0024023809102be1e741aa81690b620f2a0b4c35522d1057e004879d0012057c081c5f90205057e023828f0012057c0b48599051614ac81082850d4e090473480d1022505a6048824882bf011c1aa814980ca04460eb851681230d643ce40478012011c04885f90b5a1e74598806481cb1c241bd8c810dae103a048c0910bfe09242cc855d229e166205ac10d0e31024602380910bf20392048c0090f3a0e841cf85990bfe15740884047816a03f404880090292011c1b9863f1aa6037c6db83f3232204ae0958edd02fd05261ad879c825705847688492816b002405a862a822700dc09b817e820702bc03240918012024407285f901a23ab43ce801b003e040c8c8914f0b320e940b0410381ca02440048ead0bf203443ce801b003e15742cc83a501db02144f640e58012024405ac6c700c90246004879d01221da41ab8a530676088c14281a50399024605a84c700121e741ab8a53003e21cc04880ed01ca1662076c55d229d03961d284c4816b00243ce835714a611c4004879d003e43ba044c2f3106d019e01580491b1e019a041c37b1dd20d6c1d282c080130ad400440678a1a1ddc7ca835f15c5012658e8b21078e28ea015caf315ee0f1c51940098012012401581cf0552020a015c0090092073c1f982590676042c163820700ca17e407280b50b3202242f38a730c3633b40158c3d026208e40334089809201940448008816b002402483f3039e01942ae9021086204d405a827681cb0024406804901ca))) (q (q (ReplayFast.packedGroup 6 0x27c2071c5c72122394a070c0e3050a4482009c0ed1efe176c12b801316ce230a068c2fd2285004e009851680c70bf4160401381da3dfc0098257009e03b406681d504c5004e0768f7f0bb60c3c068918d1b3e095c031804f01da004c2ed80af0342075414585130bc615a438a871b0d561ae430482bb108e03840c0810320363be2081c11d0b12040a070c1a1030a2b54198849709ca05d41548651027903462ed8257015e17fc12b918d1b3e06840c280e080c703b4031835d04ae013c009823501a2115c131831d0b9216bc15c85ee81a303440668f7f03ab068417b40d185761cec8c68d9f06ba0c640d082f70516178c72987150e361c4c35586ef0c1235bc0ea84ad01a2061419840d1863e0bfc068433195aa124a0eac1d5094e02dc6b841d58bc61c4c6b7871b0c122b9c60081d485ef119407f813d0d32171211ac8fd04ad018e2ed806301da095c05782350e76144c1ae804f0026098c17b83198bb60c6218ece5305fa1e82031c5db009e095c05780ed046a1cec289835d00260bdc031831984061f3425382b8861f095c0579018823b04741cb831e85ff126c25389510d0a040c3d28153155d0616067818483030bf40c040638892018c6c084790cdd0bde2b4918d1b3e07f458682490476017c56a425784ae0b4402742ed85fa1bf216ec2fd216501ae17e806a83c30bf40f042d18466145a163c14508790b162108427085e11d2160c90713be037c4ed42ad903e394a12bc0ed04ae0a2c12d804f00260334153c29f1ca5095e12b80ed04b6004c11a881f054e3be41568262854f0a9c7e742ad84ae013c07685db055a3dfa15cc6f50e2a462c2f142b7819a3be2156c5170a2614bc2b482531c86211a153ce490a2d0a7e15d881e84af095c0768f7e8517172c2e4853e84cf3be4131c5db13e5095e12b851684c3203c77c425b85fa1fc212bc0ed101e013c009825710ae08ac09084491df1095e076804f002608ac232812084a703fc232813e846b0aec027422b819a171c115880f1ca508ce1b8822f86d2284210ccd85084610841ab83a883ff0da421041e78ad2144a0dac1431ebe04e2071c5571905026e2118507013604040714113826a044a090cd811911047618f90050205045e2e38ede81f327bc4f1894913cd013e07680130bb6013c07c82f3023a02bc003889112da3334153851700160e6c1ae8219022e212a08ec0f9009e03b40da811c822f045c090411d8bb62244005884b0b9233341539059094e001c08e858914e6406c76f40f9800e08bc02780ed0026176c28b835d01f2079c10c8891199a04843f281fe822f045c80442199332358c17f8daf0f3d079e07c822f04ce079a0ffc2a7180e045c792884a83cf004c076822f01f21e642e381e7063a3be20f3c01301da176c027822f015e03e43cc851706ba07fc2f187150d563be40f382cb065221920ffc9ab04323bda07cc51706ba08bc02780ed0026176c2e682f705da03e40ff8fff112233343f285e3022e0a9a0ffc95b00d503e617685cd0a2e0d74117804f01da004c2ed80af01f2178c38a871b0d3a18240ff422f836a013c07680130bb622444b68ccd180e0e6c82c84a70bb6212c11a82a68433266c08b89a283cf145c0ab80470ade43fa0c0ca0913be27bc0c089ca836b23f40274181a31e1f5477441178e36182438a869d03cd03e6076856681633f24802888081133c5c38b406ba2b22712027c06b009e001c03280070a2e094408b406b8162013c07c80890892001c28b806b01da176c0c084e112b10606337800681f302c404480ed019b0bf445d40b1800e145c0278089089203b421180b100d60b141298183050a1322044c5db01da0c6407680130fca301c10c406b9d02010c07c404f8a2603b42ed804f0aae0c62027c513009e1584372404f81da203c00385170bb6013c2e3806b06ce0dbc03290ff14e61c1c15380890b123b7a035c5db0b8e08bc027c0ed101e001c28b80130bb639ac1b483711e2243fc2e3833b0cde17fc26582190892108c27080b11c5e29cc0718023021606d42be85831e2e125403584eb03021c1c1538ccd19ee08cc066873707d20fc41dc84ab0ce2013c31e8c6e846b162402d87ea845f03b440780130f861c1c153858904533b7c19f870284470a7444642198bb63bdc3898d6f0e36182438382a7040b16241cb8cf683ff001c2ed8121054e33340f3c3bb01ee0e4c2c1857a83af387c0bf41d592662acc47440ed85660024372404193da010407641cf8b960cda0e6c00903cd03562318424818b031406a8022838f0bbc52140db9662036a0d9c4a30942253a0d8c041102506ae32a8708834f0bcc456418f831e21c424e885c831f12ac24f8b4c82bf057c42f840710c105e6202847a82ef002415b820482d3102c6d5415f880a100c435415d86be37820aac70f1ade0f820a5c39f098e124a0a4c7351f6d04ae6ba8fd2823f1c9438486af0dae142c2e184f308362e52000cc6b18fe0002088c50b1d8613cc5f9410f9326460c4c5410d8bc61c5436987cb1d462c92083c5e30e2a1aac36987cb1d462edc5ae805517210276544802280c7176c22a8469013a113c496858900c500261598008820742bc24d84a7168d03f661984f881df13cc293400d873e003206fc58911d1034605b88e9126a24b44b040c387ce05e2059c8570de9) (ReplayFast.packedGroup 6 0x8f40fd83948703130c051806b1dee1c4c6b787150da60dbc80c82af051603440db81c5070210bc213835d0a1213cc0478d1f067e17d2025c05f00950d6616e8358820f0bf44ed40d1856627c406885fd09fa176c2b280d1020e00248b6831188ca048a068c0090bb645b480c80d1055e08b40dac28704ed03462ed810701a240641578311036a0ed618e8276836b0af415f81d1036a16dc433431d851226b20dac009046e0afc0da431181a2041c00485db22da0c36480836505930db450840d18012028c2ed830d01a2002418680a3076a156c1dc8637021b002413185c70cce0c7408682c9137d043600483110b4204321dcc00904c6028c0db82bb06210ed615484fd0bb615941008107135a0ed411d805f14220e1c1488538876b0aec004830d04c6028c0db8311835e406c3be430d861a041c00485db1b5e45b2186c1070012176c00381c5046e3dfc15f8571036b3e0c0d181b4820f00242ed810722d90ab60a58022820f041c15685db09fa075c18683b5055e0c421dac4fd0bb6041c15681d70012033415580a30aca080477b8715074e1b4c4248009036e0ece7779052861b075c2ff82af0b6e0c32155c239046e3a1a0ebc07f01a6259c0eb82af05563c54116853701f62892083c2ad0012028c0838b67019a0e7e77b871501460024184c0cd0c6e0c2482f437185fa26f425389be820f176c08383378ab617fa10cc05f01a6108c09b8db11422131c89e887d0115041e2ed84fd0aca17f4004837101460e7c066828b066e18dc10c866715ea041c164833d1b86162c4e4439f8bb60dc400480cd09fa159414580a3066e18dc333839f043216841d9439f86e2002414580a3036e0aec1cf43378bd20cda1cfc0cd0c6e0e7c33383b3864615221b8c2ad09fa176c2b287dd0bfa034c1b883af801201ac14580a320a63a2c1d5c35d22790dc62d6857b0c66109a156c0090bb645b400480a306e20ab42ad825b07530ea40e083ab05760ffa1d5c2a904020afc29b823b00be04ea1d4c0cd1dee1c547d286f4874f165c725425b80120334051800704b606dc31b839f1f4e19ac7e142ad8bb613f42b285fd05590e8e066832707450ab615d82ac87470a2c05182a6855b002414580a306e2033419382ac873f03343be437186e2156c0f09019072f11ac3178396873b050402f8a10872f0af4182438587fe0af4217870483c30024051838508d6001c0db8009014613f421082bb06ba207c04b81e11b210e167d28383800e06dc16e806b0ef90dc62ed84fd0aca17f41b884fd0bb61594004828b014601ac17e8383045a08c40fd8397053e272c7458e5306ba433c48582c487070abc1c1823b00be0e121cdc421026a109a1c1c009014606dc11b87cb13960e041c14397872a012e03e80d706da012a1cac2bf00460e461b283a10a410e1615e8545026a259c5034383838a14dc21780fb034604e21c0c71906ca0e8413883d086e313f42ed8565001217f4051836f80d60b7400381b70516178c38a86d306b31df475187e6869b0bf450989fd0c5227ba19dc28b063e178c38a871b0da6182417e881702063a8c7a784a1036e0d741c48a1285831b7c39a82c0866f0c7c18e42b98b12045c1a2833d0b79045e2c48116820727bc4f58ea310f23d3a030c28b01460c7c2f1871d0d9a1c6c30487150d560184081866713a6276c20184f30e161c52081c10313a20e4415c41179ca20cfc08b41c185fa0702193c2fd095d080e75187e70fee1df2027c00904b6001c0db80a3009e001c0db8fc30fce0cf45ff404fa05a364427982fd009d034610187cd073a034218fc2fd0fdd0b661d182d8808f011c05a4319826a04dc754430fa112447c4f342ff8c5e27ea061c5871d2612fc0618734819f033c3e842b9820615d44e8406193ea279c03089d6856f20bc25489ee813b164c04e42679d4614743684227803232c20d3c4b31b45041619383231055001e08280068073160c7e9400785fa004c4e3800705663e9408286370072069c16e84a309560024181880a834f001c15981a68433176c7cf8ef8834f00e400380a3034e01ac77c41a7834e00e4003830305fa028c13383f51cc20df425688951bea1bd419783330dbe26b415d81ef04020ff44db41a789a2001a01cc039020b0acc003403985da001c15d800701463be422481050072004c10c8f7f044e0bf415b4105800e00e412d80a30c761b5408285db14be38e44514105800e028c01c825b0c761b540d3825b0209069e1018e3920a500e600382bb0026176c0d382b903c212ac01c84ee857327c400382fd034e004c7bf82b90402089c4d7833305ee045a15cc1a71efe001c17e801301463be422480971db60ade4d789c310420c844e04227844e0fd20d3c00704b627c417e810501460ae2082c0a31df2112415b906f095a37d40fe8652800f176c0038105001223aa082cfa5000f0c0c17f81a705fe224415a85db0c9a041400384ab022e1c3c2c1867505e622a42be82450fb50bfe17e800921a100e623580391e250bde2c18e4a85833fac2168f2c85733be470489be81d3017c074427585ea1812080c01f0201056624c815884af12dc2dd42358636148a0e6c1cd0e6507566cb8602830308b413a41758ba20e12081c10313bd04761ae84268207284c1ce89ee809f276c1af89ea802703b4027801301c2)) (q (ReplayFast.packedGroup 6 0xd1c2744159a2ce056210cd16700f617fc157827701a6108c143823b051209d20accdaf066e0862042c4c7066101ee03d800905d901ee069807b0006002427e824d044e000c0ac80d31b5e00246c6842722ce45fc86f855316361124782819502fe061404241599b5e000c18481590e2d0c26069842308da2c6a0acc00301a6108c2368daf0576002427e8145063a056486284f306122ca20acc4a302b214a455b431d93c226ec2518234861b26144b8897b12721264311407b92ce2844069805f06da01ea16cc4c309fa154c2b28cf3059306fc4e742b992ce0b242134275825e0b9a130c90d1bc22882126c0d3084611b44a6422781a6089c21341ad8682380a0acc4a3168207dc55b4047837e011c48640e3921a272a023c4870cd100be13a8159005d000e001824d1efe000e15989f109fa000c02380e3035a09840608311038217f415c4261835a13f4001804701c6028c131832704c106b602384fd0006176c0d68269857a119418881a10bfa33242b2805f03d607f44d68283047906b602384fd0006038c131800301460c7477b40e3861a118c6d780ff000e01140e640618b06197a023c2b3008e27c2028c2fd0bde242406f847c808f014405181ad008e033414585e30e2a1c6c30486e30da60bf44e48ea3036e17f40714047835a014403080030146033477b87150e36182410084fd05fa17f418f87eb21221f5c14e8d6b0d6a31c412f83e704d220844e5804705b10c7e17e847d121223a42c185871c96272a0d6c05100c206b40518003019a0a2c2f1831d8e2a0bf43f589bf138a128435a419f9cde067a0d6c5db08de033410380030146080480c855b1a063cfc77b84570e2a1bd405180cd1dee1c5436985db08de000c16a8327033e280c68681ad1b92191c32182fd139622741238eef1e4600d40e1405180c20e5c028426f847a08fc1fb833a829b0af42a240e389fa176c2b2814c80a3014403082bf01c601ac001880f01460bf48678e530b96377a08ec2bd085d038e15d838480a3018400180a301c60c742fe806b04de172c2f187150da6034c1818051063e0474286431f8b9617f42ed88fb075620b42ed8e8b1ca6228c24c8591182a10ca18ec06101c6000c051831d00a30bf42fe806b05160eac2f187150cee1b4c7458f4f139616e45078e53093228147378e6d00a22d144db431d81a6259c2ad86be81c72d9c80c40618566018418e80a300060334071431d86e201861598061000613f4083800704b711ac1138420820f0684069865906850186159800300c2028c035825b05160c740db9091020e0b743be410781a6041a18ec25b051601ac00180a3000e034c84881078bc60474083425b800613f41e28003000e27c4069855b040208fc0898422820f1c543698f4f1c16143408384a312fe06fc50740618006028c27e806104b60c744f8830984020c2411d913d1b1a0c7c0c2812d06770a0c173431f81a60ddc1e682850a710c7600182ed89fa0f1212dc80f070501862ed800309fa028c145856500d6178c38a86d300c2096c0db89f105da0c260898d8c85db07f411f425b8bc61c5436982ec849b002428f40038566000a0fdc0ff1d4a332209fc201198103460fd81c50479000e0018f7e819f36fc09f400393e2000c0688201019e0abc11e81d1198203440018201019e0abc11e81b71e7e028c2fe806b1dee1c5436983b2819f000c10080d1019e26b40f0c2910a65033e001820101a213f480c81e103422d9c12680cf0a6a38943948ae4849b40640f08b67019a028c1cf41e1a032000c05181e107520784068846b0c5e1afa0f0c1e104b5086610082bf01a6013c10c823e809f1b0c29b4003800617f4001804f01fe119483784ad08860df43eb824d0c9d0ae63eb82b90c9d013e00185fd13e2000c027828b01a2028c5b38308836b07f41548240809f27c4027828b01a2028c0da8309819a3bdc38a871b0da61b8c30482ed036e05363eb864f0b1203bc0a68ffa85db1f5c7ca864e836b06d4025c1d1009506d6001810388d602763178a10809f013c00381b70006028c235842106ba143436a8fa505da18ea001c9f1013a000c80c82af0206043678a81fd0639040e001809d1b5e406405185c704c6178c38a86d30c6e193c34a810c813b27c415d80d120320abc04e81b50479027640f80a300063b6c04e9019064e06dc0e8902f20a6164c081420383fa2102081cf67142102760018edb0146001c0db82630b8e178c38a86d30405000e00189f080c3001c0db835880070a2c0518003063e0dbc03082af02063a1c0db809d0f96414a04ec2af0139040e001831f01463bdc184871480c30dbc001831f0516028c2f187150e361824030807f069a0cec0818e7b06ba300c1c483e7036e16ac1a28c8a82071c6c30487150da60bf4081406185fa01821b7c0030745094619382a680070dbc1d7836f20320abc001809d84a23c52001c36f20321f7406984fd0006109c00c8d530139000e27e800305760e52001c0a3051601ac2f187131ade1c6c37182af01a213f411e827d03de07ec2138d53000615ec2c180ef011e17c21cac1c5084e354c5e889ed04e215fa1b7c0d1014601ac80c82af1dee1c54369836f20a63bbc79181b706ba0e6c12143818dea0bf4867436f81460dbc1c084c71ccd0e06051836f20320abc06883810096) (ReplayFast.packedGroup 6 0x244d682bb08820cbc141873b051232241c5829106fa3a3c00d8581039a08f429d8e17028a00b4040870900a6140437181f31e5a0b82029d1831bc208d4569402d8b5e010c01682668043002401081f305c214f40d7909109161c2430488f7053a24fc49e81f91275008627e80092122014c2f38b3d0041014e004853b0051013e5008a0e808f0fec1b98123204200f612e8f9f0c6a3512000c019007a0002021c7a1037e06cc458895c807b08040018009007a119c59e917f00e900f61008009008e00f40f982e109e614f40d790910e1240b430481b711ee0a541218113067e010a01ec449212200f40d7804b0e1218ec36b86ad0dce14f4024caf7202a2732023c2010892002429d803d05c213cc0d79091205a18ec38786ad1ade011c0df80f902ba26f2023c93f127a015449d403da12200a60d78de1128e24344e440259e962582000c4fd00060064014803d0002011c012805f025e0b9c1418048804b00244078207048208fc15d802480971c2436b80e50a1613cc5794025836e0a1404382bf10ae13f413f815b05060b9c09681cd0e2e15f400d802509860e341d680810e42186c6a88c791aaa341466e8c431abe024c7234047808e017c29982850093073411e404787ca090201ec3fb06e6042c10382d501fe26b42338289062e097431a8cab19fe32f43968d08800314ec00c802910ae002440784fd06e611bc2ae803d026a191409b812f05ce0cbc18b8043000100f600c846f0aba14ec01488570012203c01e823b036e364403882e0807b0064237855d0a7600a415d803c80870b840f980b3029100f60438295057e215c004828302b60b9c094812d007a07cc17080470c1223da01ec8570012203c27e83730003000401e8de10c0d00a60898029048208fc0d8802f85060b9c094812d02fd00a60018019001214ec014823b036e00bc2ae804305c23a8c36b81af0576011e39d87088087424401ec1af1b2100be27e825d167a45fc6c84029803200f42f2846e803300642fe8019005200bc0258102805f000c00c8029008617ec235800909fa2d9c0028ff908420d74017818f1bc22ca2021c5fb08d6002427e820116ce3fe4154824d031e1084034835d1c9214d429d8d91036e09f2014c019072e000c00c80290bf62d9c004917f09fa0014017818f044d00be235824c80533c4c06b82010bf62d9c004917f09fa11ac126818f005210840e6835d04de14ec071402989fa11ac1008f1316ce00a4004802f02620fdc1ce842106ae0922017c009040213f412d823a80530a140348538804300140e24019808617e400c804f004200bc76d80d700920024001813b0aa643647fc80288087006401080d705b217fa017cedb07220472010c04f0032011c0248003004200bc76d80030bf20aec85a80091ff21c3c6b7863b1b5a031c05c807b00863a341c98b2d1e5228640b681b7019100be2fc811d1db60aec0b380428043013c76d82bb09fa000c02480470032013c01080c70012207c029846d2222025c29d802f0e121b5c064805d0841014e40f90b500860a6c74683931e522cb2010c0c701ae047476d82bb0042002440f8167005e010c23691110a7610841ae8ad50af6160c3848de10dae023c28285bf1fa5013e0238019021e080413582af0ab61afc29a8a270ad900a659481331659006615c80470432013c2fc80490012000c7fc8019084e42d438486d7055e0d7408881b7209614ec6f080288033011c10c804f01aa17e402480030032109a021cb0710aa2c441908aac803342d40048ff909fa354c00c804300462b54029857b02ce160c2a981548087010c07a404f855e08042ad82bf009e08f2023c0470092002400181591db6075c2fc8275059202e415d90d9101e1c3c6b7863b1b5a0bb4167807a85db4364407870f061a35bc0df807a84eb011c024827505930ae402341d7808e000c02481591db6002440782c905da02e406b81d705b311b404e41d789fa436400281d70e1e06dc6b782d9130a26544b8894913210bb60018049008e0b240ac8edb00120bb48b284c3101e13f42a980050aca07143848c9906ba1b5c214844905ea3a8c44184f117c10bd627e8005036e0b3416c891885db459486c42c9843209d606b813a8433108c23685fe82b30564135855b0432259c35f426b8bfe09862369020821f0af41fa8387085d038e8c184fd01c6043a03ac4fd000a089a023c4fd00920024407807508da4444810853b049a00bc210835d230619bc4e58de1008e2632017c2f5005d093615d809683af1c2436b8ea30cd2288203ac049000600242ff81d704323b6c03a4227844e2ca210cc0d7001213f40ac855b0d7e00840f5821883af17fc00180490012075c03a80d588c6048406a4075a16a203c3878d6f0e12196c58d8b07139e2ba442a894d1c0601d40df833f04d5089e38486d71d460b244a6421984020f9411e41d78402156c00484fd078a08f42d98532838b09846f08990836b285c677415988c6048a03dca1513fe07dc4dd404980f601248b380d181a6259c0eb85ff055e1f7406889fb063206d2024c07b043207146c6844901a6109c27e8d5317a2459c1ae81b71b5e000c0ac867b0926437c2a9804900a6044436886d90dae35bc36682270e1101262a990df09fa109c1ae81b7072a044436886d71ade1c245b88048844f)))) (q (q (q (ReplayFast.packedGroup 6 0x72023c0010bf200640018f9f008e0092014c4a11635009600c80010bf2021a000c029004a0d740008019001213f403d8093012e119c0218099016a02dc03a8f81018e015433f8c0307ce02ca063cb15164a12840d540b786ba02dc2508415162a27144a1820d053a2da205bc7090e1e18246b782050c12196c4a386e71ad60a741f39070816b119c27e804306ba002405a807508ce02dc57980c70e12195457a40c781660f9c60180f2816b0d7457984f301660f9c1e989bf127a01cc0df829d021102ce11287fc8133024c04b846709fa01ec021842b00020ec40638b27163213cc25085cf00ea2cac30d87091e123ca437184050731025e03d802506ba000400c8009016a026404b80df01662c5457e84f3080617542c48f09093619fc584807f15ca300c78e839307ce2f4c58b40df89420354029c7090e1e14f4029409795de0d741d880df15e62bac3a489bf0e8e025a071c5891dcd037e5798aeb01e612cc60183e70ff9026604c80c780322bda05ac01900f602d400480c701be02cc58a8afd138a250c20185d5037e374206fc4a10e121b5c06a8f952206128487c40d589422c04225805c818f006403d8aef016a00245798aeb137e24f40df8f9521ee1b4205acaf701332c1458c844b0065024e03d80190125025e29e84f30baa40b401a81b91e1210240b44093800613f45978005010e2c6c59484a100a9021e0018af880f700941ae8001040217fc884855d00d314d4712916880972dbc5c2896315822e5c0fb82470e6a19dc3ed40499ade0132023cb1b160e00ce250805c804b000400485ff004a00cc23391090bce424402380490c2a1b446b7829f00fe06043298fb6808f002415d881c806700942f480190bfe000400480330096011c02484f30a7a185436c86d30d5e01a403d82c11e8501ee19189f480d3185436c86af001201a41918a0080d317a47a1841d05962702024c0090091012e00482010aba012c29a8e251bfa0aec572881e80970024016c2bb0e75009600c85ff000213f40128087009600b4233804300ea01a403d91831fea2c9203dc4a100f61fdc5ee807f04960f9c741406988ce13f40218069230637845f8406988ce179c27e804300121fa4250807f05760aac5ef8a13108e02641ed84f3036e0b5a016c0010bfe0094043802d00d202cc03d8b1480d312847fa87250d5e01a42018b0080d3128420b844b160100b600c85ff004a0004043802c809b12cc84c8e028097002427e809708ce010c05a804b0942024c36886d31ade1bfc102897f11d201a402640b5816a378450f890d131d02d6250849b13062f7c5098bc71e963c842e786d1095a01a46b7804d0be1025e004802d012e012e00484fd1fea02d402184490dce012a05acff50dce364204bc4a1012e02ce29e8b14812f128404986d10db61b4c32e86ff1ade08146b7849b0942205c3fb8ba912fe2f0c0df819f11d2100c2e886f915960134122833304121802049c6150a1a205c0df897e805b00b42508b18810f0804884855d0a6a38946fe9168810338946fe83d080e308f429991190a6a085c1aa830a805f02d488c40258bfe000400c802f15ee01c40128b8100f71854037c6d10da635bc37f8204804b00940378ff515e501be03d82bd08ce040403783e701e6454460189e910ce3c847b4856e80df01c4037824b00d22e4203dcaeb15e625246f8861480eb119c034cc891d1e0922012c00915ee01c401289e7170225740df829d0cc900964df8071004a1b5c384806900e314f45794069804a1b446b78069099e3fac579406980de43ec4b040258c2a0092017c01915de006400085ff20421124884806900e203cc2ae9021040201fc18c802f1dc501a6810844922120aec034807180ba2baa034c009137e2bac24c80690da235bc0fb8a9c80d32bb449e81bf1d86019457a405d8ba212cc894903a809f0dec16680e48037162424640018032002400d800103e6013c010805c809f0024010804e80bb0b8429e81af00ab1c2438780538c1235bc102404fa212408422481af09161c3c6b7804f06be2b6c0d6903a809f2b6457584b31e0d0006014800080930c8c4e44047808e18543688d6f064603e2023c32313d500ce0048323139900a600480208003006c27e80190002002401481af0066119c02180471b221c2431d8ff50dae1ab428285c315e6106c16689c8808f3784593403389fa00b40198d91008611240254033801213f4384863b1fea1b5c3568033008611245799015139100ce31d86ad0e121b5c7fa85050b8600cc579841b059a013a019c5050b86105c579402d801213f4384863b0dae1ab45938f4f008611240244029a21240842ae8449035e080c0db82bb0e1e03946b78a9d15de07dc575401b8012006c010c2bb2035006e27e8019000609741b983fb0c6a2cf40108047003611240728af8804315940028d488037000c27e801904ba0dcc1fd8635167a1c3c33a800104b2042c10382d50a3608040238cff089211bc0d4842b01fe26b415d81f519560cbc323864b0c86364c339803307860c1c1bd8bb1158500060018019000213f400480470042006c0f7802d008600a412e81f305c2179c118822d21220f6c38481250c12037a014c4fd008600248488028808714ec2f3800480530024014402d8d4616bc02186dc803713f4023802101fe) (ReplayFast.packedGroup 6 0x24404c809109fa00042fc8097056201ec0f284c300ce023417c87a71426243c14e8ce8811b130c158888f11da23c447c829d097233a2033c09109fa11b400085f9012e130c158807b03ca027424c808d099a33a4033822311e5023626182b119ce33c4046829d0f2d027604884fd08da179c00085f9012e130c158853b00f6079404e80b505f21e9c03340b5905a398c6c8406780ce10040ea81b4813b130c27e800103ca0284678407b800201ea04cc2bd0ae1025e23684210846363415e82bb0b3635fa03bc4a500ed02461598090812709144b740918e8a00043b682fb1129021e18082f90ea901ee37481bb037a2412033cce9044230a201fc61d1851006600c803e80a7331410a8c16807f11342d28c228033086c105821f1855000615d800920360002008c20100120afc75e80e7047d000600c807b00ce004401f85f90012000405b811100aa0262000c01900ce17e403d8011007e00043de80530f81013e37f8735040900fe2fd85f900020024810844908c200fc02780dd0b1e161c79483930d221c9436680871fa613742e081191cb9021e25684b1092603d2027c009016d00fe27e87c10f661ee43df878b0dea161c02786ff1e520d7401f839307960f9c04884e28023006403d8067012e17ec00080090022021c06e84a10d21021e2fd85f90002002427e8461223a010c283835d0102021c1bb8f4f06aa1b4421f8d6f095a3fac06384a301250206283809c8023025c2fd801100020202008c5fb0bf2000427e8461223a010c1ae80110da235bc37680f10f7e1a1c3de4097a0421574084843b1d8102063d984a10f71019e00c85fb00f6006404080970bf20004004806701f2028430d812a80cf17e400082bd001213f410090210aba112405a806705f6272c3d38bc5018e053c4fa406785f6002445b90cf1cb61a9403381ea816b000407880010f9e408422485f90f721bd439a8f05021a0d0402e85f70b0e1f8a040c0190102025a059c2fb095d025e2fc800108e2408405a80e481030064000810f0226040c2fc807b00120204348809705f6452a04bc09702221bd439a86ff040a037a04bc05d01650206004809701021a42089c55d0211025e00082bd0012141c04b82ff0275020600480010bf20af4040810f0bca0424088809705f6272c06589c0822314f404c410f9a3a1c5a065c58708221cd436990c11e460d740654081818e128c25280930102396c06583651421042610081e105cd040e00c85f900f60424081410d80ba1f82084c00100121efc3dc87b50f1613d42c385d1096610446e5873505760e4c33b87a9058e125a065c4271cb6032c156410380021f02059c2fb13f9024e17d89de81030bec417407b803217e405985fb0002002408480810206037405b80990a7a01ec04985890b9e0bec0378577138a1854250819d06ba3b9c08d83e71b5203d2040c0810031042600c85f9016617ec00080090102040c3de80dd0f8214f42e785890f721284114410388c23a442838a11052e092206fc2fb00ba27e205ac001001202d405b80df0d21031e17d8a12816f0bec4e640b58f82037c3dc40b3803217ec0008019010217e400480c7016603e405b8009000217e405980b501f303c407a84990d2103d617d89c281e31edc24c87b881cb000400480dd8cf21eca063c001003202042fc800900ca025c05980b5016f0bec4e089cd21f2271205ac7b50f7243e43e04093812626f2059c7bd01330bec4e440978d76024c25182fb0f71024e17d87b0810f024c251808681274434507408793b60bec3e440818aba08042cb853280f7129c0ae40758ba212e424d8fd2808f0af431789fb06da03742144019801245b4000c003001200042fd868d05760062014c4a715d1006600085fd005200042fd800300322ab45948b2f0666173c2798589125a3b7c39a86d30e16103430a4019800217ec00c8086805300042fe820100020c4401485fb0032000c3bf80470a762ab458383330ba201d47038ede80eb17ec25484a710aa2ba4033c07f010214d2023c003003200043bf85fb04020c445568b07165e0ccc2e880471dbe160c2c38e4b1659011e18885fb160e174410084a715d2030c1d38b2c805f364431d82cd0daa1ab44884029800217f400085fb0012000c4e78003000217ec27e8019001200bc0028047165e019c03a85eb0cda09a40144075818217ec00482690149019e556824f1652253419985890079011e5ca8b9b12ca2b0c199859e805f000c00085fb06222c1c00180190002011c2fd8af9155a000c00085fb06221744100894d066601ec59680750a7614cc017858300ce2ba203ac1bf00e901ee0df83df1dad01d61998d99007a0bdc59640478bf62cba01ec79511d100a64e78aad129a21540df80bd02d900761fd837308de00f2000c0030012007400085f90d1900960788410803b000402380250bf20064004800309fa00a4157801d139e2c6c03a825d00f6215405e85eb0c7219b40b7807304fa06dc1674075800600042fc804700ea2ca458d8009139e0064014801d055e0094049807b10aa02f42f5811f0c7206dc821816e812713cc0018ae902ba1c2429d86d70a1606dc101407b855e0432014c0010bf201d40128009000600a459484f3139e25342e781bf0bd619b484682ce80eb08042ad84bc803b0abc2fc8b3d021a)) (q (ReplayFast.packedGroup 6 0x2c42006c4990942128c006401b805645fc064916d160e2cbc25985d100362ca489080d50071006e58390f900361264250800d95d22c440068af8819300ac03ec001164501ee2b080c92089019e18188a0802f02bc03380df0e1e18ec6b78dad002e02bc5478561217e1f9401181b70a220d541678e7500f6461c03e40df8ac242fc3f282bf0a222f4453240d785a20afc12483a520e9003665b836b08ea45ec213913d058a035c00640bd8ac229ea05bc06b01463bdc38a85e9005602dc00982dd03b202f206ac55701c21afc0ec8b31167a02f485a40cb8aae0384064c20103b2330205ec0d316ca284205cc55716621afa05bccb706d611d48bd8e6b03b2109c89f842f001a0e0205ac557091100c62ab80e1040214d415f8594801f128c24c800f169a39dc1b580b90a2e0aec0db816d158d00ae01880e7005617e4025c0b511a900ae018802b016e012c25080bd0192031a05ec0c9118d012e0158031016e012c84880bd05f227242a18054817b424446880bd21f214ec2f688c8819311b402040bd91a2037c44a40b780620004026c727119d00be026802e8107227c06f88f48097155479b851280831084283822e806300ac2fc80410c16158c06491110bce1124025872f15fa250c57789c5162a2c642018589065601d44268b0902fa06bc0328031162e03d4551404b805601042b191110192182c2fc80830942012c07981af22a22bac49e8af300ca252457a80310e6a099454e404b89421fa4351915d00ca00c402540838082158c2f384490056444430585f901062bdc0728b0481670de43854083805601042b191112122032430580b31aea020a059c0d515e5020e2c490f91dbe0ccc15d8a9e80ef136c74d8fea808317e4015800100824424233804300ee2f644be8bd50b9e1624059803c80ef00ac02091091db6000404180010056010423391090bf2010c4e38b2101be2c72020c001008201dc58940b386660aec56440778002020c0008af1008a2bfa020c001162600ac0008041094a459c42740418056098400084df0bf22c8458e90f915fd00ae33185f900ee026c2b185e7217e112405b80b30196115c01880170a2614440ec8ebd0c5a00ac0208331095a10e40d780bd1e0a1c8c6ab8626802f005c00f8a1081eb13dc123833302a103763e382fb13b101de04d80770aaa144c79b80c98aaa3fc428982010a6a0afc1aa907480ef01dc05ec6910f7101de33182bb0136158c2f380b308c201dc40780c90dea1cd405e84911e3e12b406583b7212e065a065c5630d2502f605e83b70dea1cd40cb85cf0b160d042f940c98136158c2f380b308c201dc224880f019212441098f1e8193026c2b185e70166118403b8449101e138c78285110c5a184205ec5630a2218b433740b38136158c2f380b708e101de0598076816f158c1198510815b283417d87ec8137000404d89c6813b11643dd409b85f61eea04bc4610135024630d80a11a42083c682408d814200fa029c0530416087c60c403f807e18742a6400185660002010c0ad05cd000e1d282488003008400189cf05f20004010800311ad021e250804480fb221405e8b9880f72e5405e888280cf0cb440d40218bf60082023c8e5100e238c19088c0805f00bc473849b11e100be24c84a111c90086159802f0bf200842508047018e0084000809c808f0004010804700ce459c01082f9012e433a033c4a50932459c04b8808809b0be418740478042128425284a30002013403d808700fa011c03340878192011c043407d85f20372026c02109420004026809080cf0be4046404d800213b401084990946118402680b705f2019c03e82bd01960376180878c8197019406589ca80fb0c043c9404d80020084252807b0946013427e82bd00fa03263b782fb112d02463a2808781ba226203ec1271cb607a203dc0870ea20bec40040218566008202cce9906823d22022c44b01c900862fc802f057a0082017c00101cd008604880f508ce179c064804d005e02d40268091019203d423385e7005e14ec02282f9054200842f58e8500b21a0c26c834b06660aec4d740598e1201ec742847306ba0f9c8b189cb07a60f2c03e83a1142101160268091019203d423385e7018e00be000853b11aa03fc00084fd118e2254191802f0bd61c240b5867d0c1211cc46982bf008a091412a85b5117d011638c8059008a008a07ac0c90002039c07a80f901e20394084c2f9138103e606380f5800203d407c81038896232207cc0e5119103d600088c681930134048846d09fa00048b280d3057a035c2a281e90191039602e833d1d3d037e191805481bb0bec3b8408d86021e3a03dcc810b863b92033c3010f21018618d832311250136159809100f6019c2fc8001009a119c2f38061011a03740724061800214ec06f82f9120a0c944e6902f0e12016c03089ca81bf20b415884fd03ca037c46388951b22104c33440df99ce222c14e88d4809b0ac427e81e501be179c026808d01ca0be45008915114d023604e88cc809b0234073804d01e30be4500408d8a7620b407386f5205e023437f83bf0e122354108806111d1037e06f80e7919a039617c89c481bf1124046804d01bb1284063c2f9137d02de2a380b585f22732026c2f9120a0c9437a86c90e6a01344e0408d905a023404ec4a1118d023602e88c880cf) (ReplayFast.packedGroup 6 0x32248378e8f0552385c0fe8173135a0a2413c4017999208e411b82310769004e8848edb08ce004a008c0030002001c0c480ad01ba00e400b802309ae027400880290fe900462ae813f002201e40d2817e8053128c2c485cf00ee12b425883611cbe177c18a83411dbd008e000818908c24474283902106ee0d5402187f5087e16242e784ad1b4d005e00080ad0ec6041418a8449013a408404b84d6801f17fc0038003001e026c15e846722120404009807f108e07442008866802704040d180ff199203a409e400f88c20202001c0030bfa001c0018293001e000c2fc80070002004c24780170942128c252892709f6034419c4013801e000400185f9005a028c00b85cb08a2178c38e86cd00921c4a007c00700060a4c00185f900f9000e0118007001e000c0e980131cd600a442180b08047001c007800b00060a2c05181d3002639ac06680290bc61c4c6b7871b0c12008c01b85ef0952210c04c403781460812014c007001e074c0058003002639ac01180cd0516004c051802920a63c9c12f8e89054d00a63eb80a31dee1c543558013005217bc8008f428053028c77b871b0c121c54355905f1e860d7407e905280470034003800f03a6000c0098e6b006e0334005828b01460af412b8fbf06ba0d9c01185e301f6015c38a871b00ca1aac37181c100523c9c066828b014600a429f90050b120cbc17381ef0a4e170c20b89a480533d0c82f4003806e17ec597800d000e00dc007800b03a6010400180510bf60a6c02c802915f101662fd824f15f2126c2548b1110aa068403f865702f609140a2815712ea2ab2001c041001a00dc2fd8007001e0af412b805100b2167417581a1030a000c1ba40599f7e0d9c011805700ca029202bc1a100ad014600380370bf6014400781d30a2614ec00580551651014615d80508083003401b8041001d014618d8323137500de2ff800709ce003a00ec5cf0331003e015800f001a042c00082d5006e0d8c028801d17b22ecc3a78b5b17de06345c680a30b8e178c201818b222e1c546d18da1039e0f6435583ef030e02a453b401d80a200dc00780011f3e00740518aff06c62c4c01c81a680a30004590800115fe00045898037001e01642ae90210892014202cc4b30002003c01c803706c62c74578844b00ed01462e8800106c612cc01c817509b61b2c15d8ec10d66206464a403987da2b8201bc001090a003c0068261222211b429d9167000209345908b1d0fbe16247f587390c122c4c07b8ae080570004015400f8002003c015c5fb0909003e0008b21001e0004242400f80022bfc0008b13000e003c006916700560ec400085d1138e1d343a58b1d15e216244a484a10896100c02c80250e6a02ec05f80b2805b0d4c5da401792562f6a007c5ff001e005a015c2010aba01a403881d10e5214d200bc00116262bfc5788f7d00b1003e006846d0299003601c85ff000e139c04d40078002003400b85db00ba00b423280ff000e019c10e801300ea32dc08081e70a2e02bc0354007801a00b402e84650182003c01b800f001a017401680ff08ca005c00382bd0e3e0c44018400f801a00b402e831108ca0404015800e805b005c4f8800d0bfa003c00b802d001a017405b807b019a028c77b871b0c1202d4145805105761cec72984a700c500b600b800d00ba003c05b807b019a02e4028802d017a019406489cb0146335423f87d681930bf400b40bd893603340518ef70e2635bc38d860905fa28241028a04805b028c145802d1ca501ee03d8106816f003c02e80170146003405b8007039208ac23581ff060902de007805d002e028c00680b9016e01440668ef70e36182438a880f1df231c40e08065013202c617e82b6813302c419f809880a303340518ef70e36182402840b788d632da007c00f002d02662d3825f0b12220203dc0d306d61a2203ad0450c5a1462035cf41019d005e00b800d003717ec53640178036005c065806a80630404018406b801a006c00b805d057a11940608101005600c401bc1a1199200dc02fc08b02f500c62b880ff08ca1764129805f0046110c1aa8517046e1442015c2bd0ae211940158bb9199206842ec402b80be008c5988367046e145a00bc02b003600c4035800d0bf62cbc2fd8b290bf62c1c2fd917f0ba2005c57c8ae90b12129c03d40178f0a17ec2e8917f15f2162420180751622019415d8b2d09ee3ee400b407b9dbe0ccc06a406b801a006c02e804188d6010202ec00d007317ec8b6402b8bfa003200dc001001a17ec5914017955a054c596400d801a00ac536400d802e003417e89c4802f003400b8039003601ec051802b015e45b432780990b92098c1284039802e003400d82fd0072128401580cb22da3b6c4df40398036005c00682fd01961f5c84881171391006e00b800d014600ac035916d21223bdc38a86f5094202dc82f4017801a003e0008630801b00ac58d800d001e032403d802b139e02bc42a916d094a026400b400d8056273c007802b00022534591800d00022c8c1948b0700ba02f47cf400f8056273c015801b00fa032c0158b2f129a0ca403e8b2900722cb400780d585762ab2007c4f70b9e16241948153048e0c4c37886f31cb205146d68739001e2ccc2f840398d2e00e424c84a11622035c57c40399652173c59785891fa6038c258863500ca))) (q (q (ReplayFast.packedGroup 6 0x290c45581910036004451c80070542002c51d80131466128400b80191239006e18d82b51451006600080091156151c742870907da18242398a310b4e28fc2c181831ece288c06281db05a5005e2a382a103760c944ab805b1aee024c51f400f800211b42338016801700040018011147200244558191000e1b94521800b001e14ec2a18a3d224617b42368017800a021c519400b800228e400488ab000e3cec48181dd1af622941fd8a311a8e05dc005400f8002000c0088a39000e002445581910dca290c48e8325001e28f4891844908da119c51980330009003e00085890b9e003a008c0010006002437285fb1485003e01e82b514e5000e00080090dca0bbc46b80030bf62332001c2ef0012003c46885d7000e0cd42c48f590e721cf430486830006004429d8d7b11160a741e482df03360fb440280db11890046004803d01ee222c48188c480070bbc004800f11a2001c7ac87390c121cdc37087350cee1b4c2c483350bae1cfc178876d0002233c001811509e63d3c0db835101de169c796834f006a0ad44d483eb013e06a445f880500da0b0a007c00900021b9417788d705e21db400791230bce14ec00988c709420042009c0d922c900461778007066a174c008888b00260d1476f81470bd637dc2c18587119619f425688d3092a39540a28617117d004e00388cf0996004c46283fb02d60dcc1f68d2305063452009c0111116030c46980131bee07c418d85831caa22fa009c4ad0962399c4654011853a0c9435a8df71d0a1a0426a834a801f00242368467118e0036043800480170fb436040078002290400382e91399001e00488d500020bbc5204005800a270400082e914690016000800911920bbc51a4003919e235445588d1066a2ffa000c2b30006006c000800b1186001c00180050bce119c3314005800e000400580030aaa001423380ff001e110c7478ba1092e05c40fd4007800629b4000800d000a001c0018d471fe2155489181cb03be11b40088d9f010a039c2fc846d00960aec2248013005e406c050872280270fb48b182f9118900465988a10801b0004005800d0a22230c00b82830026001c0018001001a1dd400285f90022179c2368d9f06ba112428981df098e38ac198855f005e008a00bc013000e000c000800d000a17e400885e708da0d74224800b05ce144c097812d025205fc13981af0abe008a009c007000600040068775000a17e400885e708da367c1ae84490216002c0b18287051a0a3c2a08281035e0aec0ef82e5098e0cc40b080e707f6012c00980170032023c04a40198a86006200bccad1a1632fc0538d348027120480d8b5703d90036000800b0006004c00682830006003400380010bca005c28b8e2b00060014003800b003e0b8c0a0401f851a065414490eb1e2a0aec01440178a1e0a0c1448276801b00040058003001a004e0578568801b14ec002810b000e00040058163000609642fc800d21d6145c0ef8a11003e17940108017050a09b413980eb002500867c9803b004205fa00bc38f00060004002800b21d6001c28b81df004e284401282bb005217e41fd835b035e039c00b87171ed20d046a740178a2e130c045817b00e609c40758016804f00141728140804b01fc0a5805e802f1664025835b0726406c0488016803f145c87585f90216058c12c81951c56179401282e705760a8c00f8029050a09cc586801381ce186c01380f10025009e620802718ed00a601480130212031c22580e68053149403080e7086a40ec464401f803e01fc14c86a8804b078c143828f05023c5413c8401098e05cc1f184950142186c6ad8c9b1a9a357420981ec801b00042fc8005000e002c001835d0a1e150445282e70576459c31683fb001a1794012801300a61b0426c80e6804b17e42a091671d3a226c38b802f09860234011c8d501ce006646888c711921624012400da2ce1504096800d0026006413f827b098e05cc24a808c8027039c08188c6801b06548b38541001a149413f827b098e05cc24a803f05f21e9a006c061086a039c0258315001a1624470400d80960c5446c802511b5002e001800b0bf229b2005c2bd0002002c001801300060034002846714d9004e8918a6c8017001400080030016003415f85d914da003e07f84670242003a006c00d0bfd003e3248516801b0004002800b0026003c2f382bf0bb200346c18516802f1c2434f88c5077a020a009c00f21e60002007c00f000e000c0008005001614bc00985e70a1e229400640138576000c00080050016003c29781a3002636fc09c401381123904002812f0006068c40f84490002002c007852f06ba215c00b80130046392417281648047215c0af82f90a95004e1ae8012802f003c3374013808e05e4640400f800e000c0008005001e1794008c62d16623ef4508400f8c5a002c7de8a110a9e145c715800d8346050a005c5ff08da45942108369085d00160018662800300040268003800e000c1498001000617e424240038006001c00785fb000a00348b684650342005c5424005801e001c0018005001a002c0088f7e801b00ac00740058006003c003800500160034008c465057a00c2002c003001e17ec7fc8001096a10dc43f80c106222f3c5f4849f000a0152007d0190bfe001c273800f00fa001c001801108ce44242f38013002e) (ReplayFast.packedGroup 3 0x22ac2b1855d147628f42e784f300de013c7a7805506ba1c2c20690e31465001600087410e86266417782f3112a273c19a85d3000a271c005853b0aba27242c48f5909e62ffc1a8806f1e9e00f439b87390e7a007401a86e10c120b6c0d481c31e5a169c37b8641069e0f5c1a482a50d161b3c00a837f097602ac0c9400b8002266417989cf0dd617ec4e285e708da119c00689be800b00044cc82f3139e00142fd89c4800b00044cc82f3139e0bbc44a85630996001425086bb16f626fa002c00113320bcc4e782ef112a1bac305800500163e940229167137d002e19a860b000a12cc2e98df68007000400180090dca)) (q (ReplayFast.packedGroup 1 0x273a001c5f90005001646b8001038d000e003800300020014174800d00161bac2fd8a39001e179a006c00111b9002e002853b00021bac19182e905f2) (ReplayFast.packedGroup 0 0x18001000a15e40768005800e00240024007801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26845 : (runProg 6 (evenMask 217) (s26845,get4 s26845 0) p26845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h54 h58 h63 h64 h87 h89 h94 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26845 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4905,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z952,Z5390,Z952,Z952⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6732,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3317⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5047,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5490,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2304,Z7059,Z2304,Z2304⟩,Z3615⟩,⟨⟨Z535,Z5193,Z535,Z535⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R Z5675 u36 36) u100 100),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2570,Z7627,Z2570,Z2570⟩,Z3828⟩,⟨⟨(R u7 Z707 7),Z5294,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1788 u36 36),Z5769,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2771 u113 113) u125 125),Z4776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4940 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z987 28),Z5410,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z6791,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,Z3390⟩,⟨⟨Z387,Z5082,Z387,Z387⟩,⟨(R u32 Z1200 32),(R (R Z5524 u36 36) u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u62 Z2360 62),Z7193,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3677⟩,⟨⟨(R u28 Z565 28),Z5212,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1510 62),(R (R Z5695 u36 36) u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2623,Z7731,Z2623,Z2623⟩,Z3868⟩,⟨⟨Z797,Z5319,Z797,Z797⟩,⟨Z1903,Z5792,Z1903,Z1903⟩,Z2888,Z4805⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4964,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1021 u92 92),(R (R Z5451 u36 36) u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z2238 u105 105) u123 123),Z6880,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3488⟩,⟨⟨Z461,Z5105,Z461,Z461⟩,⟨(R u121 (R u89 Z1279 89) 121),Z5548,(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7392,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3753⟩,⟨⟨(R Z597 u92 92),(R (R Z5250 u36 36) u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5723,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2671,Z7795,Z2671,Z2671⟩,(R (R Z4265 u36 36) u100 100)⟩,⟨⟨Z884,(R (R Z5354 u36 36) u100 100),Z884,Z884⟩,⟨(R Z1950 u54 54),Z5817,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u57 Z2940 57),(R (R Z4846 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z5013,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨Z1082,Z5470,Z1082,Z1082⟩,⟨Z2271,Z6899,Z2271,Z2271⟩,Z3547⟩,⟨⟨Z486,Z5143,Z486,Z486⟩,⟨(R Z1367 u25 25),(R (R Z5657 u36 36) u100 100),(R Z1367 u25 25),(R Z1367 u25 25)⟩,⟨(R Z2480 u64 64),Z7496,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3787⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5272,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1734 u36 36),Z5747,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2705,Z4744⟩,⟨⟨Z910,Z5371,Z910,Z910⟩,⟨(R u7 Z1995 7),Z5845,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u28 Z3091 28),Z4872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4913,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,Z5394,Z971,Z971⟩,⟨(R u57 Z2097 57),Z6749,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3335⟩,⟨⟨(R Z298 u69 69),Z5058,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5495,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z2318 u61 61),Z7074,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3635⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5198,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1447,(R (R Z5680 u36 36) u100 100),Z1447,Z1447⟩,⟨(R Z2584 u58 58),Z7662,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3833⟩,⟨⟨(R u7 Z716 7),Z5300,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5774,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u63 Z2830 63),Z4784⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4945,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,(R (R Z5419 u36 36) u100 100),Z997,Z997⟩,⟨(R (R Z2188 u110 110) u122 122),Z6803,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3425⟩,⟨⟨(R u1 Z402 1),Z5088,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u87 Z1209 87),(R (R Z5528 u36 36) u100 100),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u62 Z2367 62),Z7262,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3696⟩,⟨⟨Z576,Z5216,Z576,Z576⟩,⟨(R u62 Z1518 62),(R (R Z5700 u36 36) u100 100),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2637,Z7775,Z2637,Z2637⟩,Z3876⟩,⟨⟨(R u1 Z814 1),Z5323,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5797,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4814 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4993 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1044 u23 23),Z5456,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2242,Z6886,Z2242,Z2242⟩,Z3501⟩,⟨⟨Z472,(R (R Z5129 u36 36) u100 100),Z472,Z472⟩,⟨(R u28 Z1299 28),Z5566,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z7440,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3759⟩,⟨⟨Z605,(R (R Z5254 u36 36) u100 100),Z605,Z605⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5728,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2681,Z7810,Z2681,Z2681⟩,(R (R Z4475 u36 36) u100 100)⟩,⟨⟨Z894,(R (R Z5358 u36 36) u100 100),Z894,Z894⟩,⟨Z1963,Z5821,Z1963,Z1963⟩,(R u57 Z3020 57),Z4854⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),Z5019,(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨(R Z1101 u54 54),Z5475,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2280,Z6923,Z2280,Z2280⟩,Z3566⟩,⟨⟨Z491,Z5153,Z491,Z491⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z5661 u36 36) u100 100),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2489,Z7519,Z2489,Z2489⟩,Z3799⟩,⟨⟨Z657,Z5278,Z657,Z657⟩,⟨Z1746,Z5754,Z1746,Z1746⟩,(R Z2717 u100 100),Z4749⟩,⟨⟨Z914,Z5376,Z914,Z914⟩,⟨Z2033,Z5855,Z2033,Z2033⟩,(R u62 Z3193 62),Z4879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4922,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,Z5399,Z976,Z976⟩,⟨Z2147,Z6761,Z2147,Z2147⟩,Z3355⟩,⟨⟨(R u7 Z335 7),Z5073,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5500,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2336,Z7142,Z2336,Z2336⟩,Z3647⟩,⟨⟨(R u28 Z552 28),Z5202,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1471 u61 61),(R (R Z5685 u36 36) u100 100),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R Z2607 u113 113) u118 118) u122 122),Z7702,(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z2607 u113 113) u118 118) u122 122)⟩,Z3854⟩,⟨⟨(R u7 Z725 7),Z5305,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5779,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,Z2852,Z4790⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4950,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1006,(R (R Z5443 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2207,Z6815,Z2207,Z2207⟩,Z3445⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z5093,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨(R (R Z1234 u72 72) u96 96),Z5536,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R u63 Z2404 63),Z7291,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3716⟩,⟨⟨Z583,(R (R Z5223 u36 36) u100 100),Z583,Z583⟩,⟨(R u32 Z1554 32),Z5709,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2660 u113 113) u123 123),Z7787,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,Z3880⟩,⟨⟨(R u65 Z843 65),Z5330,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,Z5803,Z1924,Z1924⟩,(R u128 Z2912 128),(R (R Z4838 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4998 u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 Z1053 87),Z5460,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2248,Z6890,Z2248,Z2248⟩,Z3519⟩,⟨⟨Z478,(R (R Z5133 u36 36) u100 100),Z478,Z478⟩,⟨(R u89 Z1322 89),Z5574,(R u89 Z1322 89),(R u89 Z1322 89)⟩,⟨Z2459,Z7458,Z2459,Z2459⟩,Z3775⟩,⟨⟨Z621,Z5260,Z621,Z621⟩,⟨(R u1 Z1666 1),Z5733,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2691 u36 36),Z7831,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z4733⟩,⟨⟨Z902,Z5363,Z902,Z902⟩,⟨(R (R Z1975 u110 110) u118 118),Z5832,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u63 (R u57 Z3030 57) 63),Z4862⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5034,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z5479,Z1108,Z1108⟩,⟨(R Z2290 u100 100),Z6938,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3575⟩,⟨⟨Z514,Z5165,Z514,Z514⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z5666 u36 36) u100 100),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R Z2502 u110 110),Z7561,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3805⟩,⟨⟨Z679,Z5283,Z679,Z679⟩,⟨Z1758,Z5759,Z1758,Z1758⟩,Z2735,Z4758⟩,⟨⟨(R Z938 u23 23),Z5380,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2046,Z5863,Z2046,Z2046⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4934,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,Z5404,Z980,Z980⟩,⟨(R Z2159 u58 58),Z6780,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3384⟩,⟨⟨(R u7 Z341 7),Z5078,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1194,Z5506,Z1194,Z1194⟩,⟨(R u62 Z2351 62),Z7170,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3663⟩,⟨⟨(R u28 Z558 28),Z5206,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5690 u36 36) u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7724,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3861⟩,⟨⟨Z771,(R (R Z5315 u36 36) u100 100),Z771,Z771⟩,⟨Z1893,Z5784,Z1893,Z1893⟩,(R (R Z2872 u103 103) u127 127),Z4796⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4956,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1015,(R (R Z5447 u36 36) u100 100),Z1015,Z1015⟩,⟨Z2222,Z6852,Z2222,Z2222⟩,Z3458⟩,⟨⟨Z440,Z5098,Z440,Z440⟩,⟨(R u121 (R u89 Z1271 89) 121),Z5542,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨(R u63 Z2413 63),Z7366,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3735⟩,⟨⟨(R Z593 u92 92),Z5233,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u63 Z1566 63),Z5713,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7791,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z3884⟩,⟨⟨Z873,Z5337,Z873,Z873⟩,⟨Z1939,Z5809,Z1939,Z1939⟩,(R u128 Z2922 128),(R (R Z4842 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5004,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1076,Z5466,Z1076,Z1076⟩,⟨Z2255,Z6895,Z2255,Z2255⟩,Z3528⟩,⟨⟨Z482,Z5138,Z482,Z482⟩,⟨(R u28 Z1347 28),(R (R Z5653 u36 36) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2472,Z7465,Z2472,Z2472⟩,Z3782⟩,⟨⟨Z644,Z5268,Z644,Z644⟩,⟨(R u65 Z1698 65),Z5739,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2697,Z7846,Z2697,Z2697⟩,Z4737⟩,⟨⟨Z906,Z5367,Z906,Z906⟩,⟨(R u7 Z1987 7),Z5840,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3034 57),Z4868⟩⟩,⟨⟨⟨Z290,Z5039,Z290,Z290⟩,⟨(R (R Z1126 u94 94) u118 118),Z5485,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2295,Z7035,Z2295,Z2295⟩,Z3594⟩,⟨⟨Z519,Z5175,Z519,Z519⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5670 u36 36) u100 100),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u57 Z2521 57),Z7601,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3824⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5289,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1762 u100 100),Z5764,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2744 u54 54) u61 61),Z4770⟩,⟨⟨(R Z943 u23 23),Z5385,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2070,Z6713,Z2070,Z2070⟩,(R u128 (R u126 Z3301 126) 128),Z4892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4906,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z961 87),Z5391,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u57 Z2086 57),Z6733,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3318⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5049,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5491,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2306,Z7060,Z2306,Z2306⟩,Z3619⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5194,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R (R Z5676 u36 36) u100 100),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2576,Z7628,Z2576,Z2576⟩,Z3829⟩,⟨⟨(R u7 Z710 7),Z5295,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1790 u36 36),Z5770,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2825,Z4777⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4941,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 Z988 28),Z5412,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z6793,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,Z3417⟩,⟨⟨(R u1 Z389 1),Z5084,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1201,(R (R Z5525 u36 36) u100 100),Z1201,Z1201⟩,⟨(R u62 Z2362 62),Z7198,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3689⟩,⟨⟨(R u28 Z566 28),Z5213,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R (R Z5696 u36 36) u100 100),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2632,Z7771,Z2632,Z2632⟩,Z3873⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z5320,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1905,Z5793,Z1905,Z1905⟩,Z2897,Z4806⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4967 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1022 u92 92),(R (R Z5452 u36 36) u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z2239 u105 105) u123 123),Z6882,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3489⟩,⟨⟨Z467,Z5113,Z467,Z467⟩,⟨(R u121 (R u89 Z1280 89) 121),Z5549,(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨(R (R Z2450 u79 79) u127 127),Z7396,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3754⟩,⟨⟨(R Z598 u92 92),(R (R Z5251 u36 36) u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u32 Z1614 32),Z5725,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2673,Z7796,Z2673,Z2673⟩,(R (R Z4267 u36 36) u100 100)⟩,⟨⟨Z885,(R (R Z5355 u36 36) u100 100),Z885,Z885⟩,⟨Z1951,Z5818,Z1951,Z1951⟩,(R u57 Z2945 57),(R (R Z4847 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z5014,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1087,Z5471,Z1087,Z1087⟩,⟨Z2272,Z6900,Z2272,Z2272⟩,Z3551⟩,⟨⟨Z487,Z5148,Z487,Z487⟩,⟨(R u89 Z1379 89),(R (R Z5658 u36 36) u100 100),(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨Z2485,Z7498,Z2485,Z2485⟩,Z3789⟩,⟨⟨Z652,Z5274,Z652,Z652⟩,⟨(R Z1735 u36 36),Z5748,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2707,Z4745⟩,⟨⟨Z911,Z5373,Z911,Z911⟩,⟨(R u7 Z1996 7),Z5847,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3092 u58 58) u64 64),Z4873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4914,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z972 28),Z5395,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u57 Z2099 57),Z6755,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3351⟩,⟨⟨(R u7 Z306 7),(R (R Z5061 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5496,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2319 u61 61),Z7077,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3642⟩,⟨⟨Z546,Z5199,Z546,Z546⟩,⟨Z1461,(R (R Z5681 u36 36) u100 100),Z1461,Z1461⟩,⟨(R (R Z2585 u54 54) u58 58),Z7680,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3835⟩,⟨⟨(R u7 Z719 7),Z5301,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5775,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u63 Z2836 63),(R (R Z4787 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4946,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,Z5421,Z999,Z999⟩,⟨Z2189,Z6807,Z2189,Z2189⟩,Z3427⟩,⟨⟨(R u1 Z405 1),(R (R Z5090 u36 36) u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u87 Z1212 87),(R (R Z5529 u36 36) u100 100),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u62 Z2368 62),Z7267,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3708⟩,⟨⟨Z577,Z5218,Z577,Z577⟩,⟨(R u62 Z1519 62),(R (R Z5702 u36 36) u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2645,Z7778,Z2645,Z2645⟩,Z3877⟩,⟨⟨(R u1 Z817 1),Z5324,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5799,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R (R Z2904 u54 54) u64 64),Z4816⟩⟩,⟨⟨⟨Z87,(R (R Z4994 u36 36) u100 100),Z87,Z87⟩,⟨(R Z1046 u23 23),Z5457,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2243,Z6887,Z2243,Z2243⟩,Z3503⟩,⟨⟨Z473,(R (R Z5130 u36 36) u100 100),Z473,Z473⟩,⟨(R u28 Z1300 28),Z5567,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2454,Z7453,Z2454,Z2454⟩,Z3760⟩,⟨⟨Z609,(R (R Z5255 u36 36) u100 100),Z609,Z609⟩,⟨(R (R u32 Z1630 32) u64 64),Z5729,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2684,Z7812,Z2684,Z2684⟩,(R (R Z4489 u36 36) u100 100)⟩,⟨⟨Z897,(R (R Z5359 u36 36) u100 100),Z897,Z897⟩,⟨(R (R Z1971 u110 110) u118 118),Z5824,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z3021 57),Z4856⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5021,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u54 54),Z5476,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2281,Z6924,Z2281,Z2281⟩,Z3568⟩,⟨⟨Z493,Z5157,Z493,Z493⟩,⟨(R u28 Z1397 28),(R (R Z5663 u36 36) u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u128 Z2490 128),Z7536,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3800⟩,⟨⟨Z663,Z5279,Z663,Z663⟩,⟨Z1755,Z5756,Z1755,Z1755⟩,(R Z2718 u100 100),Z4753⟩,⟨⟨Z915,Z5377,Z915,Z915⟩,⟨Z2038,Z5857,Z2038,Z2038⟩,(R (R u62 (R (R (R Z3194 u54 54) u58 58) u61 61) 62) u64 64),Z4880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4923,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z977,Z5400,Z977,Z977⟩,⟨Z2151,Z6762,Z2151,Z2151⟩,Z3357⟩,⟨⟨(R u7 Z336 7),Z5074,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u87 Z1177 87),Z5501,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z7144,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3649⟩,⟨⟨(R u28 Z554 28),Z5203,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1472 u25 25) u61 61),(R (R Z5687 u36 36) u100 100),(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),Z7704,(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩,Z3858⟩,⟨⟨Z728,Z5308,Z728,Z728⟩,⟨Z1871,Z5780,Z1871,Z1871⟩,(R u87 Z2855 87),Z4791⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4952,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1008,(R (R Z5444 u36 36) u100 100),Z1008,Z1008⟩,⟨Z2210,Z6816,Z2210,Z2210⟩,Z3446⟩,⟨⟨(R u65 Z424 65),Z5095,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u89 Z1265 89) 121),Z5537,(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨(R u63 Z2407 63),Z7294,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3719⟩,⟨⟨Z585,Z5224,Z585,Z585⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5710,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R (R Z2661 u113 113) u123 123),Z7788,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,Z3881⟩,⟨⟨(R u89 (R u65 Z845 65) 89),Z5333,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨Z1925,Z5804,Z1925,Z1925⟩,(R u128 Z2913 128),(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4999 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,Z5461,Z1056,Z1056⟩,⟨Z2249,Z6892,Z2249,Z2249⟩,Z3521⟩,⟨⟨Z479,(R (R Z5134 u36 36) u100 100),Z479,Z479⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5577,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2461,Z7460,Z2461,Z2461⟩,Z3776⟩,⟨⟨Z625,Z5261,Z625,Z625⟩,⟨(R u1 Z1672 1),Z5734,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2693,Z7837,Z2693,Z2693⟩,Z4734⟩,⟨⟨Z903,Z5364,Z903,Z903⟩,⟨(R (R Z1976 u110 110) u118 118),Z5833,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u63 (R u57 Z3031 57) 63),Z4863⟩⟩,⟨⟨⟨Z247,Z5036,Z247,Z247⟩,⟨Z1114,Z5481,Z1114,Z1114⟩,⟨(R Z2292 u100 100),Z7006,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3585⟩,⟨⟨Z515,Z5169,Z515,Z515⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R Z5667 u36 36) u100 100),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u57 Z2509 57),Z7564,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3806⟩,⟨⟨Z680,Z5285,Z680,Z680⟩,⟨(R Z1759 u100 100),Z5761,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2740 u54 54) u61 61),Z4765⟩,⟨⟨(R Z940 u23 23),Z5382,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z2052 u36 36),Z5864,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4935,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z981 28),Z5405,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z2161 u58 58),Z6784,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3385⟩,⟨⟨(R u7 Z342 7),Z5079,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1195,(R (R Z5521 u36 36) u100 100),Z1195,Z1195⟩,⟨(R u62 Z2354 62),Z7171,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3665⟩,⟨⟨(R u28 Z560 28),Z5208,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R (R Z5691 u36 36) u100 100),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2613,Z7727,Z2613,Z2613⟩,Z3862⟩,⟨⟨(R u32 Z774 32),Z5316,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1894,Z5786,Z1894,Z1894⟩,Z2878,Z4797⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4958,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1017 u92 92),(R (R Z5448 u36 36) u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2224,Z6853,Z2224,Z2224⟩,Z3467⟩,⟨⟨Z450,Z5099,Z450,Z450⟩,⟨(R u121 (R u89 Z1274 89) 121),Z5543,(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨(R u63 Z2420 63),Z7367,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3737⟩,⟨⟨Z594,(R (R Z5247 u36 36) u100 100),Z594,Z594⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5714,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2666,Z7792,Z2666,Z2666⟩,Z3885⟩,⟨⟨Z877,Z5338,Z877,Z877⟩,⟨(R Z1945 u54 54),Z5811,(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z2923,(R (R Z4843 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5005,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1077,Z5467,Z1077,Z1077⟩,⟨Z2258,Z6896,Z2258,Z2258⟩,Z3531⟩,⟨⟨Z483,Z5139,Z483,Z483⟩,⟨(R u28 Z1349 28),(R (R Z5654 u36 36) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2475 u64 64),Z7483,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3783⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5269,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1706 u105 105) u113 113),Z5740,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2699,Z7847,Z2699,Z2699⟩,(R (R Z4739 u36 36) u100 100)⟩,⟨⟨Z907,Z5368,Z907,Z907⟩,⟨(R u7 Z1990 7),Z5841,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3071,Z4869⟩⟩,⟨⟨⟨Z291,Z5040,Z291,Z291⟩,⟨(R (R Z1127 u94 94) u118 118),Z5486,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2296,Z7038,Z2296,Z2296⟩,Z3595⟩,⟨⟨Z522,Z5176,Z522,Z522⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5672 u36 36) u100 100),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u57 Z2522 57),Z7602,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3825⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5290,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1764 u100 100),Z5765,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R Z4772 u36 36) u100 100)⟩,⟨⟨Z945,Z5386,Z945,Z945⟩,⟨(R (R Z2077 u100 100) u103 103),Z6715,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u128 (R u126 Z3302 126) 128),Z4894⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4909 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u67 67),Z5392,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u57 Z2089 57),Z6743,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5052,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5492,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2313,Z7069,Z2313,Z2313⟩,Z3620⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z5196 u36 36) u100 100),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z5677 u36 36) u100 100),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7631,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3830⟩,⟨⟨(R u7 Z713 7),Z5296,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,Z5771,Z1791,Z1791⟩,Z2826,Z4781⟩⟩,⟨⟨⟨Z35,Z4942,Z35,Z35⟩,⟨Z989,Z5413,Z989,Z989⟩,⟨(R (R Z2186 u105 105) u122 122),Z6795,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3422⟩,⟨⟨(R u1 Z392 1),Z5085,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1202 32),(R (R Z5526 u36 36) u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u62 Z2364 62),Z7199,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3690⟩,⟨⟨Z573,Z5214,Z573,Z573⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R Z5698 u36 36) u100 100),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2634,Z7772,Z2634,Z2634⟩,Z3874⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),Z5321,(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨Z1914,Z5794,Z1914,Z1914⟩,(R (R Z2899 u54 54) u64 64),Z4809⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4991 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z5454,Z1023,Z1023⟩,⟨(R Z2240 u123 123),Z6884,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3498⟩,⟨⟨Z469,(R (R Z5127 u36 36) u100 100),Z469,Z469⟩,⟨(R u89 Z1282 89),Z5559,(R u89 Z1282 89),(R u89 Z1282 89)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z7398,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3756⟩,⟨⟨Z599,(R (R Z5252 u36 36) u100 100),Z599,Z599⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5726,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2677,Z7808,Z2677,Z2677⟩,(R (R Z4321 u36 36) u100 100)⟩,⟨⟨Z891,(R (R Z5356 u36 36) u100 100),Z891,Z891⟩,⟨Z1954,Z5819,Z1954,Z1954⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z4851⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z5016,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R Z1098 u54 54),Z5473,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2275,Z6919,Z2275,Z2275⟩,Z3563⟩,⟨⟨Z488,Z5149,Z488,Z488⟩,⟨(R u89 Z1381 89),(R (R Z5659 u36 36) u100 100),(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨(R u128 Z2486 128),Z7509,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3793⟩,⟨⟨Z653,Z5275,Z653,Z653⟩,⟨Z1743,Z5750,Z1743,Z1743⟩,(R Z2713 u100 100),Z4746⟩,⟨⟨Z912,Z5374,Z912,Z912⟩,⟨(R u7 Z1997 7),Z5848,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u128 Z3114 128),Z4876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4919,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,Z5397,Z973,Z973⟩,⟨Z2141,Z6759,Z2141,Z2141⟩,Z3352⟩,⟨⟨(R u7 Z315 7),Z5065,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5497,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2320 u61 61),Z7079,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3644⟩,⟨⟨(R u28 Z549 28),Z5200,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1469 u25 25) u61 61),(R (R Z5683 u36 36) u100 100),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7683,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3837⟩,⟨⟨(R u7 Z722 7),Z5303,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5776,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u63 Z2839 63),Z4788⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4947,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1000,Z5425,Z1000,Z1000⟩,⟨Z2194,Z6813,Z2194,Z2194⟩,Z3428⟩,⟨⟨(R u65 Z415 65),Z5091,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u87 Z1215 87),(R (R Z5530 u36 36) u100 100),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2401,Z7285,Z2401,Z2401⟩,Z3710⟩,⟨⟨Z579,Z5219,Z579,Z579⟩,⟨(R u62 Z1520 62),(R (R Z5703 u36 36) u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2649,Z7781,Z2649,Z2649⟩,Z3878⟩,⟨⟨(R u1 Z823 1),Z5325,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1922 u69 69),Z5800,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u128 Z2909 128),Z4817⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4995 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u23 23),Z5458,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2245,Z6888,Z2245,Z2245⟩,Z3505⟩,⟨⟨Z476,(R (R Z5131 u36 36) u100 100),Z476,Z476⟩,⟨(R u28 Z1302 28),Z5569,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2455,Z7456,Z2455,Z2455⟩,Z3762⟩,⟨⟨Z615,(R (R Z5256 u36 36) u100 100),Z615,Z615⟩,⟨Z1659,Z5730,Z1659,Z1659⟩,⟨(R Z2689 u36 36),Z7816,(R Z2689 u36 36),(R Z2689 u36 36)⟩,(R (R Z4491 u36 36) u100 100)⟩,⟨⟨Z899,(R (R Z5360 u36 36) u100 100),Z899,Z899⟩,⟨(R Z1972 u110 110),Z5825,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z3022 57),Z4857⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5027,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5477,Z1103,Z1103⟩,⟨Z2284,Z6933,Z2284,Z2284⟩,Z3570⟩,⟨⟨Z499,Z5158,Z499,Z499⟩,⟨(R u28 Z1398 28),(R (R Z5664 u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2498,Z7538,Z2498,Z2498⟩,Z3801⟩,⟨⟨Z675,Z5281,Z675,Z675⟩,⟨Z1756,Z5757,Z1756,Z1756⟩,Z2719,(R (R Z4756 u36 36) u100 100)⟩,⟨⟨Z916,Z5378,Z916,Z916⟩,⟨Z2044,Z5858,Z2044,Z2044⟩,(R u63 Z3228 63),Z4883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4925 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z978 28),Z5401,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2154,Z6764,Z2154,Z2154⟩,Z3375⟩,⟨⟨(R u7 Z339 7),(R (R Z5076 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z5503,Z1182,Z1182⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z7158,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3651⟩,⟨⟨Z555,Z5204,Z555,Z555⟩,⟨(R u89 Z1484 89),(R (R Z5688 u36 36) u100 100),(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨(R (R Z2610 u113 113) u122 122),Z7707,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3859⟩,⟨⟨Z758,Z5310,Z758,Z758⟩,⟨Z1879,Z5781,Z1879,Z1879⟩,(R u87 Z2858 87),Z4792⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4954 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1009,(R (R Z5445 u36 36) u100 100),Z1009,Z1009⟩,⟨Z2212,Z6835,Z2212,Z2212⟩,Z3447⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z5096,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨(R u121 (R u89 Z1268 89) 121),Z5538,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨Z2408,Z7298,Z2408,Z2408⟩,Z3722⟩,⟨⟨Z587,Z5225,Z587,Z587⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5711,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R (R Z2663 u113 113) u123 123),Z7789,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,Z3882⟩,⟨⟨(R u89 (R u65 Z854 65) 89),Z5334,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨Z1931,Z5805,Z1931,Z1931⟩,Z2914,(R (R Z4840 u36 36) u100 100)⟩⟩,⟨⟨⟨Z162,(R (R Z5000 u36 36) u100 100),Z162,Z162⟩,⟨Z1058,Z5462,Z1058,Z1058⟩,⟨Z2252,Z6893,Z2252,Z2252⟩,Z3524⟩,⟨⟨Z480,(R (R Z5135 u36 36) u100 100),Z480,Z480⟩,⟨Z1341,Z5579,Z1341,Z1341⟩,⟨Z2463,Z7463,Z2463,Z2463⟩,Z3778⟩,⟨⟨Z632,Z5262,Z632,Z632⟩,⟨(R u65 Z1689 65),Z5735,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2694,Z7841,Z2694,Z2694⟩,Z4735⟩,⟨⟨Z904,Z5365,Z904,Z904⟩,⟨(R u7 Z1981 7),Z5838,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3032 57),Z4864⟩⟩,⟨⟨⟨Z267,Z5037,Z267,Z267⟩,⟨(R Z1123 u94 94),Z5482,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2293 u100 100),Z7008,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3589⟩,⟨⟨Z517,Z5173,Z517,Z517⟩,⟨(R u28 Z1403 28),(R (R Z5668 u36 36) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u57 Z2512 57),Z7584,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3818⟩,⟨⟨Z683,Z5286,Z683,Z683⟩,⟨(R Z1760 u100 100),Z5762,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2741 u54 54) u61 61),Z4766⟩,⟨⟨Z941,Z5383,Z941,Z941⟩,⟨(R Z2053 u36 36),Z5866,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4937,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z5406,Z982,Z982⟩,⟨(R Z2162 u58 58),Z6789,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3386⟩,⟨⟨(R u7 Z343 7),Z5080,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 Z1197 32),(R (R Z5522 u36 36) u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u62 Z2356 62),Z7173,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3672⟩,⟨⟨(R u28 Z562 28),(R (R Z5210 u36 36) u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 Z1507 62),(R (R Z5693 u36 36) u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2619,Z7729,Z2619,Z2619⟩,Z3863⟩,⟨⟨(R u32 Z777 32),Z5317,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1895,Z5790,Z1895,Z1895⟩,Z2884,Z4799⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4959,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1018 u92 92),(R (R Z5449 u36 36) u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2233,Z6855,Z2233,Z2233⟩,Z3469⟩,⟨⟨Z459,Z5100,Z459,Z459⟩,⟨(R u121 (R u89 Z1276 89) 121),Z5544,(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨Z2423,Z7372,Z2423,Z2423⟩,Z3738⟩,⟨⟨(R Z595 u92 92),(R (R Z5248 u36 36) u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z5715,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2667,Z7793,Z2667,Z2667⟩,Z3886⟩,⟨⟨Z879,(R (R Z5352 u36 36) u100 100),Z879,Z879⟩,⟨(R Z1948 u54 54),Z5812,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R Z2927 u118 118),(R (R Z4844 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5010,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1078,Z5468,Z1078,Z1078⟩,⟨Z2261,Z6897,Z2261,Z2261⟩,Z3534⟩,⟨⟨Z484,Z5140,Z484,Z484⟩,⟨(R u28 Z1351 28),(R (R Z5655 u36 36) u100 100),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2477 u64 64),Z7487,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3784⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5270,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1712,Z5743,Z1712,Z1712⟩,⟨Z2701,Z7850,Z2701,Z2701⟩,Z4741⟩,⟨⟨Z908,Z5369,Z908,Z908⟩,⟨(R u7 Z1992 7),Z5843,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u28 Z3080 28),Z4870⟩⟩,⟨⟨⟨Z292,Z5042,Z292,Z292⟩,⟨(R (R Z1128 u94 94) u118 118),Z5488,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2297,Z7048,Z2297,Z2297⟩,Z3596⟩,⟨⟨Z523,Z5181,Z523,Z523⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5673 u36 36) u100 100),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2560,Z7604,Z2560,Z2560⟩,Z3826⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5292,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1765,Z5766,Z1765,Z1765⟩,(R (R (R Z2767 u113 113) u118 118) u125 125),Z4774⟩,⟨⟨(R u87 Z948 87),Z5387,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6716,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R u128 (R u126 Z3304 126) 128),Z4896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4911,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z970,Z5393,Z970,Z970⟩,⟨(R u57 Z2095 57),Z6744,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3326⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5057,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5494,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R Z2316 u61 61),Z7073,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3632⟩,⟨⟨(R Z543 u67 67),Z5197,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u28 Z1418 28),(R (R Z5678 u36 36) u100 100),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7659,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3831⟩,⟨⟨(R u7 Z714 7),Z5299,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1805,Z5772,Z1805,Z1805⟩,(R u63 Z2827 63),Z4782⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4944,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z990 28),Z5415,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z6801,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,Z3424⟩,⟨⟨(R u1 Z398 1),Z5086,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u23 23),(R (R Z5527 u36 36) u100 100),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u62 Z2365 62),Z7200,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3691⟩,⟨⟨Z574,Z5215,Z574,Z574⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z5699 u36 36) u100 100),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2635,Z7773,Z2635,Z2635⟩,Z3875⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5322,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5796,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R (R Z2900 u54 54) u64 64),Z4811⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4992 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,Z5455,Z1032,Z1032⟩,⟨(R (R Z2241 u105 105) u123 123),Z6885,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3500⟩,⟨⟨Z470,(R (R Z5128 u36 36) u100 100),Z470,Z470⟩,⟨Z1288,Z5564,Z1288,Z1288⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z7408,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3758⟩,⟨⟨Z602,(R (R Z5253 u36 36) u100 100),Z602,Z602⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5727,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2679,Z7809,Z2679,Z2679⟩,(R (R Z4473 u36 36) u100 100)⟩,⟨⟨Z892,(R (R Z5357 u36 36) u100 100),Z892,Z892⟩,⟨Z1957,Z5820,Z1957,Z1957⟩,(R u63 (R u57 Z3019 57) 63),Z4853⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z5018,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R Z1100 u54 54),Z5474,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2278,Z6920,Z2278,Z2278⟩,Z3564⟩,⟨⟨Z490,Z5150,Z490,Z490⟩,⟨(R (R Z1392 u92 92) u123 123),(R (R Z5660 u36 36) u100 100),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2487,Z7518,Z2487,Z2487⟩,Z3795⟩,⟨⟨Z654,Z5277,Z654,Z654⟩,⟨Z1744,Z5753,Z1744,Z1744⟩,(R Z2715 u100 100),Z4747⟩,⟨⟨Z913,Z5375,Z913,Z913⟩,⟨Z2030,Z5850,Z2030,Z2030⟩,(R (R (R Z3121 u92 92) u122 122) u123 123),Z4877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4921,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z975 28),Z5398,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2145,Z6760,Z2145,Z2145⟩,Z3353⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5066,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5499,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R Z2321 u61 61),Z7141,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3645⟩,⟨⟨Z551,Z5201,Z551,Z551⟩,⟨(R (R Z1470 u25 25) u61 61),(R (R Z5684 u36 36) u100 100),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨Z2602,Z7701,Z2602,Z2602⟩,Z3840⟩,⟨⟨(R u7 Z723 7),Z5304,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5777,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R Z2848 u23 23),Z4789⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4949,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,Z5429,Z1003,Z1003⟩,⟨Z2198,Z6814,Z2198,Z2198⟩,Z3443⟩,⟨⟨(R u65 Z418 65),Z5092,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1221,Z5534,Z1221,Z1221⟩,⟨Z2402,Z7287,Z2402,Z2402⟩,Z3713⟩,⟨⟨Z581,Z5220,Z581,Z581⟩,⟨Z1553,(R (R Z5705 u36 36) u100 100),Z1553,Z1553⟩,⟨Z2658,Z7786,Z2658,Z2658⟩,Z3879⟩,⟨⟨(R u65 Z840 65),(R (R Z5328 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5802,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z2910,Z4824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4996 u36 36) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 Z1050 87),Z5459,(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z2246,Z6889,Z2246,Z2246⟩,Z3506⟩,⟨⟨Z477,(R (R Z5132 u36 36) u100 100),Z477,Z477⟩,⟨(R (R Z1313 u25 25) u58 58),Z5572,(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,⟨Z2456,Z7457,Z2456,Z2456⟩,Z3763⟩,⟨⟨Z620,Z5258,Z620,Z620⟩,⟨(R u1 Z1663 1),Z5732,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2690 u36 36),Z7827,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z4683⟩,⟨⟨Z901,(R (R Z5361 u36 36) u100 100),Z901,Z901⟩,⟨(R (R Z1974 u110 110) u118 118),Z5826,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u63 (R u57 Z3029 57) 63),Z4860⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5029,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z5478,Z1105,Z1105⟩,⟨(R Z2289 u100 100),Z6937,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3574⟩,⟨⟨Z503,Z5163,Z503,Z503⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5665 u36 36) u100 100),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u128 Z2500 128),Z7558,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3803⟩,⟨⟨Z678,Z5282,Z678,Z678⟩,⟨Z1757,Z5758,Z1757,Z1757⟩,Z2731,Z4757⟩,⟨⟨Z917,Z5379,Z917,Z917⟩,⟨Z2045,Z5860,Z2045,Z2045⟩,(R u63 Z3231 63),Z4884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4932,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z979 28),Z5403,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2157 u58 58),Z6779,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3382⟩,⟨⟨(R u7 Z340 7),Z5077,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u32 Z1193 32),Z5504,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7164,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3661⟩,⟨⟨(R u28 Z556 28),Z5205,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u89 Z1485 89),(R (R Z5689 u36 36) u100 100),(R u89 Z1485 89),(R u89 Z1485 89)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),Z7711,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,Z3860⟩,⟨⟨(R u32 Z770 32),Z5313,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1885,Z5783,Z1885,Z1885⟩,(R u87 Z2864 87),Z4793⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4955,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1012,(R (R Z5446 u36 36) u100 100),Z1012,Z1012⟩,⟨Z2220,Z6837,Z2220,Z2220⟩,Z3456⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z5097,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨(R u121 (R u89 Z1270 89) 121),Z5540,(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨(R u63 Z2411 63),Z7299,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3733⟩,⟨⟨Z590,Z5229,Z590,Z590⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5712,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R Z2664 u123 123),Z7790,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3883⟩,⟨⟨Z864,Z5335,Z864,Z864⟩,⟨Z1937,Z5807,Z1937,Z1937⟩,(R u128 Z2921 128),(R (R Z4841 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5002,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1074 u69 69),Z5465,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2254,Z6894,Z2254,Z2254⟩,Z3525⟩,⟨⟨Z481,(R (R Z5136 u36 36) u100 100),Z481,Z481⟩,⟨(R u28 Z1346 28),Z5582,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2469,Z7464,Z2469,Z2469⟩,Z3780⟩,⟨⟨Z635,Z5265,Z635,Z635⟩,⟨(R u65 Z1692 65),Z5736,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2696,Z7843,Z2696,Z2696⟩,Z4736⟩,⟨⟨Z905,Z5366,Z905,Z905⟩,⟨(R u7 Z1984 7),Z5839,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3033 57),Z4865⟩⟩,⟨⟨⟨Z268,Z5038,Z268,Z268⟩,⟨(R (R Z1124 u94 94) u118 118),Z5484,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2294 u100 100),Z7033,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3591⟩,⟨⟨Z518,Z5174,Z518,Z518⟩,⟨(R u28 Z1404 28),(R (R Z5669 u36 36) u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u57 Z2518 57),Z7586,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3823⟩,⟨⟨Z689,Z5288,Z689,Z689⟩,⟨(R Z1761 u100 100),Z5763,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2743 u54 54) u61 61),Z4769⟩,⟨⟨(R Z942 u23 23),Z5384,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z2055 u36 36),Z5869,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4938,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z984 28),Z5409,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2177,Z6790,Z2177,Z2177⟩,Z3388⟩,⟨⟨(R u7 Z344 7),Z5081,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1198,(R (R Z5523 u36 36) u100 100),Z1198,Z1198⟩,⟨(R u62 Z2358 62),Z7179,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3675⟩,⟨⟨(R u28 Z563 28),Z5211,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1509 62),(R (R Z5694 u36 36) u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2620,Z7730,Z2620,Z2620⟩,Z3866⟩,⟨⟨Z780,Z5318,Z780,Z780⟩,⟨Z1902,Z5791,Z1902,Z1902⟩,Z2885,(R (R Z4801 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4961,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1020 u92 92),(R (R Z5450 u36 36) u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z2236 u105 105) u123 123),Z6878,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3471⟩,⟨⟨Z460,(R (R Z5103 u36 36) u100 100),Z460,Z460⟩,⟨(R u121 (R u89 Z1277 89) 121),Z5545,(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨Z2428,Z7390,Z2428,Z2428⟩,Z3739⟩,⟨⟨(R Z596 u92 92),(R (R Z5249 u36 36) u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5717,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2668,Z7794,Z2668,Z2668⟩,(R (R Z4141 u36 36) u100 100)⟩,⟨⟨Z882,(R (R Z5353 u36 36) u100 100),Z882,Z882⟩,⟨(R Z1949 u54 54),Z5814,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u57 Z2939 57),(R (R Z4845 u36 36) u100 100)⟩⟩,⟨⟨⟨Z181,Z5012,Z181,Z181⟩,⟨Z1081,Z5469,Z1081,Z1081⟩,⟨Z2269,Z6898,Z2269,Z2269⟩,Z3545⟩,⟨⟨Z485,Z5141,Z485,Z485⟩,⟨Z1358,(R (R Z5656 u36 36) u100 100),Z1358,Z1358⟩,⟨(R Z2479 u64 64),Z7490,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3786⟩,⟨⟨(R Z650 u69 69),Z5271,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1729,Z5744,Z1729,Z1729⟩,⟨Z2703,Z7852,Z2703,Z2703⟩,Z4743⟩,⟨⟨Z909,Z5370,Z909,Z909⟩,⟨(R u7 Z1993 7),Z5844,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u28 Z3081 28),Z4871⟩⟩,⟨⟨⟨Z293,Z5045,Z293,Z293⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5489,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2300,Z7055,Z2300,Z2300⟩,Z3613⟩,⟨⟨Z529,Z5188,Z529,Z529⟩,⟨(R u28 Z1410 28),(R (R Z5674 u36 36) u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2563,Z7607,Z2563,Z2563⟩,Z3827⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5293,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1787 u36 36),Z5768,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R Z2770 u113 113) u118 118) u125 125),Z4775⟩,⟨⟨(R u87 Z950 87),Z5388,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6731,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R u128 (R (R Z3315 u96 96) u127 127) 128),Z4899⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26845 ok26845)
