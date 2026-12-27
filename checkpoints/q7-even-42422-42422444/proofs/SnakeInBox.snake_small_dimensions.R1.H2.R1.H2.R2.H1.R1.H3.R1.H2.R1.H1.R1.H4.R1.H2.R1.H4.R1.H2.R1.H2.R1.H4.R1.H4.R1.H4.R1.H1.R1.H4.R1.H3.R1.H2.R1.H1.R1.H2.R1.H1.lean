import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s30546 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 90117) (lf 90117)) (node (lf 1859747) (lf 8265123246295321624660) (lf 1859747) (lf 1859747)) (node (lf 1630279) (lf 7305676349792728727578) (lf 1630279) (lf 1630279)) (lf 66528037642341)) (node (node (lf 1663115) (lf 1117012563684425818) (lf 1663115) (lf 1663115)) (node (lf 164929764409356) (lf 7674521149379438624776) (lf 164929764409356) (lf 164929764409356)) (node (lf 130306155323533) (lf 7231952432688632627242) (lf 130306155323533) (lf 130306155323533)) (lf 2023651)) (node (node (lf 1812111379) (lf 15435874376) (lf 1812111379) (lf 1812111379)) (node (lf 12685058227) (lf 8560226073697495678984) (lf 12685058227) (lf 12685058227)) (node (lf 46734814781461) (lf 8560226107782356140102) (lf 46734814781461) (lf 46734814781461)) (lf 3178765)) (node (node (lf 18143888236565) (lf 1008905280094470196) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107357) (lf 6272613642368306118676) (lf 12685107357) (lf 12685107357)) (lf 15101206689) (lf 3309881))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 1026919682631024772) (lf 1103492968507588616) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1035941177349128326) (lf 6494019613846566944800) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131407546245347)) (node (node (lf 139275) (lf 116558702215196) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 8560009900915381501960) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 7453340386469849055280) (lf 6375989319) (lf 6375989319)) (lf 2040055)) (node (node (lf 10182981059645083369476) (lf 125358687682646) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015777091735) (lf 8781316788803793485836) (lf 105015777091735) (lf 105015777091735)) (lf 16577650839) (lf 3211543)) (node (node (lf 121506840682637) (lf 1116994970223247418) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325087) (lf 7231952420594004721684) (lf 12819325087) (lf 12819325087)) (lf 1876069) (lf 3342661))) (node (node (node (lf 10000343173) (lf 15436177510) (lf 10000343173) (lf 10000343173)) (node (lf 12416589991) (lf 1103509465208782916) (lf 12416589991) (lf 12416589991)) (node (lf 58829979623499) (lf 8560181050895361425440) (lf 58829979623499) (lf 58829979623499)) (lf 15906676909)) (node (node (lf 1695883) (lf 136350985551916) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 7453250292487068925960) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 7453376419664914595896) (lf 53331750395977) (lf 53331750395977)) (lf 1941725)) (node (node (lf 84023517546408279781031942) (lf 136355146301546) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 7674566187574735667212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 120410684874907) (lf 3293473)) (node (node (lf 6375596059) (lf 117655261069376) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1044916484390502420) (lf 5033730115) (lf 5033730115)) (lf 61029942616103) (lf 3244369))) (node (node (node (lf 1630343) (lf 1116992772475125814) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 5682263782215928414216) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 8781478932684030279718) (lf 1679437) (lf 1679437)) (lf 16040911055)) (node (node (lf 3288604689) (lf 12483166266) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 7453340364479616499720) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 909831584642318398) (lf 5839167571) (lf 5839167571)) (lf 1729448235124916288)) (node (node (lf 85232590957989897477251082) (lf 9150539909450900865052) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814629418) (lf 7674737324360576057356) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 8265136760400524181660) (lf 3211569)) (node (node (lf 10625756967207516225552) (lf 1117019159478976576) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 46734412128323) (lf 7674728322658879438870) (lf 46734412128323) (lf 46734412128323)) (lf 135805726941383) (lf 3277151)))) (node (node (node (node (lf 155655) (lf 3244399) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 1117010363386036310) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 7453313352777456877594) (lf 56630151028807) (lf 56630151028807)) (lf 13282196226605860044900)) (node (node (lf 80999653353768227677749252) (lf 125353654616164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 6272586614173472079880) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 7453367404769078444074) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1859763)) (node (node (lf 12013707411) (lf 125358016593996) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 5903624713299868942348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 186922681532436) (lf 8781587038866296668234) (lf 186922681532436) (lf 186922681532436)) (lf 3293453)) (node (node (lf 1279039888305635348) (lf 1053942375476887606) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 851282596235411612) (lf 7305631310497920057364) (lf 851282596235411612) (lf 851282596235411612)) (lf 7181475939) (lf 3506491))) (node (node (node (lf 1335443) (lf 3342721) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109417990) (lf 1103483073708097556) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453701) (lf 7231952427191074488352) (lf 44535120453701) (lf 44535120453701)) (lf 131407411962027)) (node (node (lf 253963) (lf 125354795368476) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 7231871349203642138632) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 7453376415266868084784) (lf 14027448519) (lf 14027448519)) (lf 2023655)) (node (node (lf 117110136348821) (lf 126458467762266) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841255) (lf 6272586616372495335436) (lf 105015642841255) (lf 105015642841255)) (lf 16711868629) (lf 3326231)) (node (node (lf 8117288054694580748428) (lf 7516782656) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356228145) (lf 7305793440084505690132) (lf 35738356228145) (lf 35738356228145)) (lf 195719848542276) (lf 3260743))) (node (node (node (lf 1155205) (lf 85771236016156) (lf 1155205) (lf 1155205)) (node (lf 15637880999) (lf 5460866824533992112136) (lf 15637880999) (lf 15637880999)) (node (lf 99740291233317385855918090) (lf 8781559994178788212768) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 62129856929895)) (node (node (lf 1433759) (lf 128654940913716) (lf 1433759) (lf 1433759)) (node (lf 35737416622125) (lf 7231916385199915925512) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553310987325458780586000) (lf 8781541992974418231352) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16577847487)) (node (node (lf 819742003734659206) (lf 918820090991345692) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 66524816023605) (lf 7305676342096147333132) (lf 66524816023605) (lf 66524816023605)) (lf 990912328639266970) (lf 3227943)) (node (node (lf 10805829787) (lf 1035947767908483136) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 6789149499130388987926) (lf 13624713411) (lf 13624713411)) (lf 108203214782563847118798918) (lf 3375445))) (node (node (node (lf 9740205138888510980100) (lf 128652189450304) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 7231790284410349322248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 7453367402570055188518) (lf 44535388872717) (lf 44535388872717)) (lf 62129856913457)) (node (node (lf 10805715085) (lf 14227767360) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 7674728314962298044424) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 7674737355146901635140) (lf 6107586627) (lf 6107586627)) (lf 3227907)) (node (node (lf 120407194837147) (lf 8486529180390187106332) (lf 120407194837147) (lf 120407194837147)) (node (lf 105016045559979) (lf 8781559983183671934988) (lf 105016045559979) (lf 105016045559979)) (lf 105784551419033653416149022) (lf 3326257)) (node (node (lf 1008894837821505680) (lf 117655261069384) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55531042086981) (lf 7674755344256643710998) (lf 55531042086981) (lf 55531042086981)) (lf 9076870068535266394310) (lf 3375461)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 15369347235) (lf 1035951067114553440) (lf 15369347235) (lf 15369347235)) (node (lf 98530627489893313900199942) (lf 7453376403172240179226) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712016103)) (node (node (lf 95118293082253) (lf 1117019160754192486) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906250925) (lf 7305604282303086018568) (lf 15906250925) (lf 15906250925)) (node (lf 1695823) (lf 7674755355251759988778) (lf 1695823) (lf 1695823)) (lf 2007269)) (node (node (lf 14161207443) (lf 117661971955796) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 6789068428839538032652) (lf 31339772698647) (lf 31339772698647)) (lf 14295802005) (lf 3244303)) (node (node (lf 86322065875085) (lf 1053942375879884854) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148511) (lf 6789149498030877360148) (lf 34638576148511) (lf 34638576148511)) (lf 15772459235) (lf 3244351))) (node (node (node (lf 1089541) (lf 12214919222) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 1103492970118201376) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 828750298675085344) (lf 44535120453641) (lf 44535120453641)) (lf 1071986469458690218)) (node (node (lf 81605370723245044590002182) (lf 136349911810076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 747672311242735624) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 8560199074089963962416) (lf 16040714439) (lf 16040714439)) (lf 16577781943)) (node (node (lf 954862087519248530) (lf 125359358771296) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802505322663) (lf 7453178237092054122508) (lf 135802505322663) (lf 135802505322663)) (lf 136354475983060) (lf 3277083)) (node (node (lf 8117414157133615890572) (lf 112157702848576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362592305) (lf 8560172037099036901396) (lf 4362592305) (lf 4362592305)) (lf 15369789637) (lf 3162443))) (node (node (node (lf 1613957) (lf 1053936880133685292) (lf 1613957) (lf 1613957)) (node (lf 1908913) (lf 6124949611188743929864) (lf 1908913) (lf 1908913)) (node (lf 129206375243971) (lf 7453277330577507614758) (lf 129206375243971) (lf 129206375243971)) (lf 13503521126143666995278)) (node (node (lf 1187857) (lf 112162400469046) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126800) (lf 7231952413996934955016) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085573325) (lf 8560226100085774745656) (lf 123709085573325) (lf 123709085573325)) (lf 1949886)) (node (node (lf 7896026205551422750854) (lf 1026906483658850332) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1405189058732695606) (lf 8560081960708442816524) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 14832853197) (lf 3162411)) (node (node (lf 12819095707) (lf 1035951066443415616) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 7453277321781414592534) (lf 14161600707) (lf 14161600707)) (lf 135805726957799) (lf 3539285))) (node (node (node (lf 1138699) (lf 136348770959424) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 8559955857719852957704) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 7674737338654227218470) (lf 114912724082829) (lf 114912724082829)) (lf 7583965233)) (node (node (lf 11879456905) (lf 15301640256) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 7674737322161552801800) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 8560199085085080240196) (lf 14295916691) (lf 14295916691)) (lf 3318163)) (node (node (lf 120409073901723) (lf 94565516705836) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 6125012668180596998164) (lf 105015911211163) (lf 105015911211163)) (lf 1843297) (lf 3522869)) (node (node (lf 123156108116112) (lf 125351842578504) (lf 123156108116112) (lf 123156108116112)) (node (lf 125908377182403) (lf 6272613645666841002010) (lf 125908377182403) (lf 125908377182403)) (lf 9076870068535266164902) (lf 3506533)))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 1138821) (lf 1138821)) (node (lf 1482885) (lf 9150621013826612281444) (lf 1482885) (lf 1482885)) (node (lf 118211393151171) (lf 8781559990880253329434) (lf 118211393151171) (lf 118211393151171)) (lf 61030076604459)) (node (node (lf 7526974222789667537028) (lf 98966515908636) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15906218125) (lf 7231844327605877866504) (lf 15906218125) (lf 15906218125)) (node (lf 7449747535) (lf 7231952435987167510576) (lf 7449747535) (lf 7449747535)) (lf 8121147479)) (node (node (lf 1220629) (lf 128657088397396) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 7453151215494289850380) (lf 105015777091763) (lf 105015777091763)) (lf 14430134471) (lf 3178773)) (node (node (lf 88521223348365) (lf 102262098100282) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732417495893667069982) (lf 7305676346494193844244) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15504007331) (lf 3547567))) (node (node (node (lf 1409392645) (lf 1138752) (lf 1409392645) (lf 1409392645)) (node (lf 1450151) (lf 1103492971191943216) (lf 1450151) (lf 1450151)) (node (lf 57729259970569) (lf 7674728328156437577760) (lf 57729259970569) (lf 57729259970569)) (lf 15906726117)) (node (node (lf 1433745) (lf 116559775957036) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 6789167505832317108232) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434573) (lf 7305793459875714990136) (lf 62127843434573) (lf 62127843434573)) (lf 1693419988264484920)) (node (node (lf 1237015) (lf 15301738596) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 7010483400919983849484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 52232909840411) (lf 3178785)) (node (node (lf 4228128799) (lf 1026937269984591936) (lf 4228128799) (lf 4228128799)) (node (lf 4362543137) (lf 7674755343157132083220) (lf 4362543137) (lf 4362543137)) (lf 15906676933) (lf 3342667))) (node (node (node (lf 581639) (lf 1026919680415924276) (lf 581639) (lf 581639)) (node (lf 12416589961) (lf 7010393326728413020168) (lf 12416589961) (lf 12416589961)) (node (lf 8634004080183119200394) (lf 7453313359374526644262) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13503516619794991923246)) (node (node (lf 5435957261) (lf 12214730806) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 828737104535552008) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912791199888) (lf 7674728344649111994430) (lf 114912791199888) (lf 114912791199888)) (lf 991297)) (node (node (lf 32437673615379) (lf 8265060165114212745244) (lf 32437673615379) (lf 32437673615379)) (node (lf 136351858475188) (lf 7453340366678639755276) (lf 136351858475188) (lf 136351858475188)) (lf 15101304989) (lf 3309867)) (node (node (lf 53330676293661) (lf 1053967664244621376) (lf 53330676293661) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 7453340372176197894166) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 128108608413863) (lf 3490139))) (node (node (node (lf 614411) (lf 136348770959432) (lf 614411) (lf 614411)) (node (lf 8633913991695749628042) (lf 7010438362724686807048) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886871693) (lf 8560199068592405823526) (lf 130305886871693) (lf 130305886871693)) (lf 2023669)) (node (node (lf 14027202705) (lf 16643981376) (lf 14027202705) (lf 14027202705)) (node (lf 31339638579221) (lf 909801897828368392) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569923) (lf 7674755370644922777670) (lf 14698569923) (lf 14698569923)) (lf 3227913)) (node (node (lf 8043618172539944263818) (lf 1053941275965259828) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 846779546229620890) (lf 7305604288900155785236) (lf 846779546229620890) (lf 846779546229620890)) (lf 6510223393) (lf 3178809)) (node (node (lf 6644097059) (lf 1117019159478976584) (lf 6644097059) (lf 6644097059)) (node (lf 1026932878448541828) (lf 7453205266386399789082) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 57731273498697) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 1008922872280514644) (lf 11476983971) (lf 11476983971)) (node (lf 43435608825923) (lf 7453250302382673575962) (lf 43435608825923) (lf 43435608825923)) (lf 62129454227529)) (node (node (lf 1155085) (lf 123154631360608) (lf 1155085) (lf 1155085)) (node (lf 164929965760524) (lf 8559964864919107715080) (lf 164929965760524) (lf 164929965760524)) (node (lf 130305886822541) (lf 7305739408983605051434) (lf 130305886822541) (lf 130305886822541)) (lf 2023635)) (node (node (lf 1812127763) (lf 917576) (lf 1812127763) (lf 1812127763)) (node (lf 12148170901) (lf 1044909887320735752) (lf 12148170901) (lf 12148170901)) (node (lf 186922681647172) (lf 1044943972181196870) (lf 186922681647172) (lf 186922681647172)) (lf 3195149)) (node (node (lf 18143888236557) (lf 1026919678603984948) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 6493974571253223391252) (lf 12685058221) (lf 12685058221)) (lf 123709823778976) (lf 3326265))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 1103509461182251016) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 7453250305681208459296) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 131407546245323)) (node (node (lf 253969) (lf 117658213859356) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 6494001586253917896712) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 7305793455477668479024) (lf 7449731143) (lf 7449731143)) (lf 16712130791)) (node (node (lf 99516339626131) (lf 14362214486) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 5682272791614206427148) (lf 101717107859607) (lf 101717107859607)) (lf 135804116066455) (lf 3227927)) (node (node (lf 103914386137229) (lf 117653516124224) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 7305739396888977145876) (lf 12819292335) (lf 12819292335)) (lf 1603338648727339076) (lf 3162439))) (node (node (node (lf 1122437) (lf 1106032) (lf 1122437) (lf 1122437)) (node (lf 11879637129) (lf 1103509465343000646) (lf 11879637129) (lf 11879637129)) (node (lf 58829979639883) (lf 7674755349754201849888) (lf 58829979639883) (lf 58829979639883)) (lf 15906480301)) (node (node (lf 1302663) (lf 12080119860) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 7674611221371986198536) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418185) (lf 7674737348549831868472) (lf 62127843418185) (lf 62127843418185)) (lf 1941693)) (node (node (lf 100615985488019) (lf 16643981424) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 6789149493632830849036) (lf 1515577) (lf 1515577)) (lf 120960977617098) (lf 3326241)) (node (node (lf 4228112407) (lf 1117010363385823296) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 5903651740395191353366) (lf 5033746499) (lf 5033746499)) (lf 65427989127207) (lf 3260753))) (node (node (node (lf 1122313) (lf 1116994971498381370) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 5903624711100845686792) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921925) (lf 7453340380972290916390) (lf 44535388921925) (lf 44535388921925)) (lf 16040911023)) (node (node (lf 5436088337) (lf 136351925076026) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 7674701293364533772296) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 8560199081786545356862) (lf 6107603027) (lf 6107603027)) (lf 3162371)) (node (node (lf 85232590957988797898440714) (lf 981870488190664732) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1414164371814629402) (lf 7674755338759085572108) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 53332690034775) (lf 3244337)) (node (node (lf 123705863954589) (lf 128650377510976) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734412161093) (lf 8560172038198548529174) (lf 46734412161093) (lf 46734412161093)) (lf 135805726941351) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3260783) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 8412724223781565628506) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 7453340374375221149722) (lf 56630687899719) (lf 56630687899719)) (lf 13282196222757368004680)) (node (node (lf 81000833945388945089052676) (lf 1117018061242564708) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12684992683) (lf 6493947543058389352456) (lf 12684992683) (lf 12684992683)) (node (lf 8707854109071898132620) (lf 7674728333653995716650) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1728691)) (node (node (lf 14161191059) (lf 128656551526476) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 6124985642184786214924) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 1044949469739335760) (lf 14295916741) (lf 14295916741)) (lf 3326221)) (node (node (lf 88521223397525) (lf 100063074844726) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 7453205263087864905748) (lf 1564735) (lf 1564735)) (lf 7181492323) (lf 3522875))) (node (node (node (lf 1597587) (lf 136348770959367) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1103492969312894996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 7305739403486046912544) (lf 57729259987013) (lf 57729259987013)) (lf 131407411765419)) (node (node (lf 385055) (lf 126454307012636) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 7305658325498614562824) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 7674737344151785357360) (lf 16040730831) (lf 16040730831)) (lf 2023639)) (node (node (lf 117110136283269) (lf 128657491050586) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841239) (lf 7010456379322219577356) (lf 105015642841239) (lf 105015642841239)) (lf 16711950551) (lf 3162395)) (node (node (lf 8117414157133615939732) (lf 136347495497792) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356228129) (lf 7453367392674450538516) (lf 35738356228129) (lf 35738356228129)) (lf 195720049893444) (lf 3293511))) (node (node (node (lf 13221601413) (lf 1116978478823964700) (lf 13221601413) (lf 13221601413)) (node (lf 15637733513) (lf 5534653800828964536328) (lf 15637733513) (lf 15637733513)) (node (lf 99740291233317385788735498) (lf 6789167522324991524902) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129856897103)) (node (node (lf 1695903) (lf 12080513076) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 7305703361494888349704) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901283135817486237712) (lf 7674755362948341383224) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2015470)) (node (node (lf 963857191810515078) (lf 954848888547180572) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1405158271937331252) (lf 7453250294686092181516) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 120410617757850) (lf 3260711)) (node (node (lf 10805829783) (lf 119854284357696) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 7453232285785140805654) (lf 14161584323) (lf 14161584323)) (lf 131407277777123) (lf 3424597))) (node (node (node (lf 1188989884648439812) (lf 7516717063) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 90068884532267570048622602) (lf 7305577260705321746440) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495239061920104516) (lf 7674728331454972461094) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 62129856716849)) (node (node (lf 11879456909) (lf 14362001472) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 882780300064096264) (lf 12550856883) (lf 12550856883)) (node (lf 14430150867) (lf 891820484667686980) (lf 14430150867) (lf 14430150867)) (lf 3252619)) (node (node (lf 102814874558611) (lf 1026906484464451612) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559963) (lf 5682272796012252938260) (lf 105016045559963) (lf 105016045559963)) (lf 12913153249393756454942) (lf 3375413)) (node (node (lf 123156108132508) (lf 1008926169741606984) (lf 123156108132508) (lf 123156108132508)) (node (lf 97926090784102505085681668) (lf 909809594409762838) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9076870068535266394278) (lf 3391845)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 1482925) (lf 1053965465624068192) (lf 1482925) (lf 1482925)) (node (lf 98531217785703672605851654) (lf 7674755346455666966554) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712016101)) (node (node (lf 112710479126669) (lf 1117021359777448042) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 7453178234893030866952) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 909820589526040618) (lf 5436465227) (lf 5436465227)) (lf 2007253)) (node (node (lf 12013756563) (lf 119860995244116) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 7010429357724455305228) (lf 34638307581975) (lf 34638307581975)) (lf 9003002017000365523092) (lf 3260687)) (node (node (lf 103914386186389) (lf 1116992771199991862) (lf 103914386186389) (lf 103914386186389)) (node (lf 96111964126363120197550110) (lf 7231871355800711905300) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15369789635) (lf 3277119))) (node (node (node (lf 872488965) (lf 12214951990) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 1103483074916057126) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 7453340377673756033056) (lf 57729259986953) (lf 57729259986953)) (lf 1071986469458493610)) (node (node (lf 1187979) (lf 98967589650476) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 8560036922513145774088) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 8781560002974881234992) (lf 1712209) (lf 1712209)) (lf 16577650871)) (node (node (lf 954862087049461892) (lf 15033303136) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322647) (lf 7674539165976971395084) (lf 135802505322647) (lf 135802505322647)) (lf 16644751572) (lf 3293467)) (node (node (lf 1302559) (lf 1117004865827602496) (lf 1302559) (lf 1302559)) (node (lf 4362592289) (lf 7453376399873705295892) (lf 4362592289) (lf 4362592289)) (lf 130307766132933) (lf 3195211))) (node (node (node (lf 73735) (lf 1116987274916986924) (lf 73735) (lf 73735)) (node (lf 1515657) (lf 6272523563778688778248) (lf 1515657) (lf 1515657)) (node (lf 129207314784459) (lf 7010591501604692099110) (lf 129207314784459) (lf 129207314784459)) (lf 110620845065368920025317422)) (node (node (lf 1140957193) (lf 125356540198966) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 7305739390291907379208) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085556881) (lf 8781695115361749106744) (lf 123709085556881) (lf 123709085556881)) (lf 16510730430)) (node (node (lf 1269787) (lf 85769423683612) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 7231952416195958210572) (lf 12416639157) (lf 12416639157)) (lf 14832853149) (lf 3195179)) (node (node (lf 12819095703) (lf 1053965465221333056) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 7453313350578433622038) (lf 15235342531) (lf 15235342531)) (lf 131407277777095) (lf 3359067))) (node (node (node (lf 106507) (lf 125353654517832) (lf 106507) (lf 106507)) (node (lf 8633859947400709554314) (lf 6124994647185017716744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 8560181054193896308774) (lf 130305886871749) (lf 130305886871749)) (lf 974947)) (node (node (lf 14026940553) (lf 15435874368) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 891787499318853640) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 936856480941473860) (lf 14698602707) (lf 14698602707)) (lf 3350935)) (node (node (lf 120409073868947) (lf 1116987273641459756) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221098) (lf 6272586620770541846548) (lf 855787295844221098) (lf 855787295844221098)) (lf 6510338129) (lf 3359031)) (node (node (lf 1335331) (lf 1117018059967332424) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 7010483408616565243930) (lf 125908377247941) (lf 125908377247941)) (lf 1908841) (lf 3539301)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 1876149) (lf 1117018059967430756) (lf 1876149) (lf 1876149)) (node (lf 127008023044291) (lf 6494001599448057430048) (lf 127008023044291) (lf 127008023044291)) (lf 1630363545429098570)) (node (node (lf 7527046280383705464964) (lf 100066027552796) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 7305631303900850290696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214727) (lf 7305739412282139934768) (lf 5302214727) (lf 5302214727)) (lf 8121147447)) (node (node (lf 46732801187861) (lf 14227996756) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 7674512144379207122956) (lf 101717107957927) (lf 101717107957927)) (lf 14430134423) (lf 3195157)) (node (node (lf 103914654638229) (lf 1116994970222854202) (lf 103914654638229) (lf 103914654638229)) (node (lf 11732412989545260630046) (lf 7453250299084138692628) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15772442819) (lf 3457347))) (node (node (node (lf 4630618117) (lf 1138760) (lf 4630618117) (lf 4630618117)) (node (lf 1515687) (lf 1103492971728814136) (lf 1515687) (lf 1515687)) (node (lf 57729796874249) (lf 8560172043696106668064) (lf 57729796874249) (lf 57729796874249)) (lf 15906726093)) (node (node (lf 1695889) (lf 125355869110316) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 7010528434717234380808) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 7453367412465659838520) (lf 53331750412361) (lf 53331750412361)) (lf 16712016057)) (node (node (lf 10256632915856606773254) (lf 136354743648356) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 7231844329804901122060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1558297154224275530) (lf 3211553)) (node (node (lf 6375612447) (lf 116555749425216) (lf 6375612447) (lf 6375612447)) (node (lf 4362477601) (lf 909808494898135060) (lf 4362477601) (lf 4362477601)) (lf 9003074085041039229124) (lf 3457357))) (node (node (node (lf 1122439) (lf 98965375549492) (lf 1122439) (lf 1122439)) (node (lf 15637881009) (lf 7305541231908302716936) (lf 15637881009) (lf 15637881009)) (node (lf 8634058124478226456714) (lf 7674674288259443916838) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16040943847)) (node (node (lf 2214731785) (lf 12482773050) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 8560117987306438590472) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322190992) (lf 7453376422963449479230) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 925793)) (node (node (lf 50031738740763) (lf 8412634117704157593628) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 7453367388276404027404) (lf 1531963) (lf 1531963)) (lf 14832804045) (lf 3375405)) (node (node (lf 10625612834976808796176) (lf 125351842578496) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1613893) (lf 8560145016600784257046) (lf 1613893) (lf 1613893)) (lf 131407143526599) (lf 3162463))) (node (node (node (lf 1155211) (lf 1117004867103031372) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 7231799291609604079624) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 8781559997477323096102) (lf 130306155323589) (lf 130306155323589)) (lf 2007267)) (node (node (lf 7674638256168252833928) (lf 13690830920) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328549208114) (lf 8560199052099731406856) (lf 169328549208114) (lf 169328549208114)) (node (lf 14698569875) (lf 909835982688829510) (lf 14698569875) (lf 14698569875)) (lf 3260681)) (node (node (lf 8043618171440365453450) (lf 98963563216948) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855786745484361882) (lf 7453178241490100633620) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101305041) (lf 3211577)) (node (node (lf 1368227) (lf 136347495825480) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 7674566195271317061658) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 66528037642343) (lf 3228009))))) (node (node (node (node (node (lf 286725) (lf 3539307) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 1026937270790029396) (lf 12013854883) (lf 12013854883)) (node (lf 56629748359235) (lf 7453277323980437848090) (lf 56629748359235) (lf 56629748359235)) (lf 66527500738633)) (node (node (lf 42333143932933) (lf 1117015862219309152) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879686315) (lf 5903651732698609958920) (lf 11879686315) (lf 11879686315)) (node (lf 8707854109071898132676) (lf 7453313361573549899818) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023603)) (node (node (lf 10134659219) (lf 116561923440716) (lf 10134659219) (lf 10134659219)) (node (lf 12416622741) (lf 5534689831825006821388) (lf 12416622741) (lf 12416622741)) (node (lf 186922681647124) (lf 936859779476357194) (lf 186922681647124) (lf 186922681647124)) (lf 3244301)) (node (node (lf 15944730714125) (lf 9150611980239078457396) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 7010483405318030360596) (lf 12685058205) (lf 12685058205)) (lf 1859683) (lf 3359035))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 1103463281961631756) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035945575865442438) (lf 7453277327278972731424) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 130307900137643)) (node (node (lf 385041) (lf 119857237147676) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 6789149491433807593480) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 7453367408067613327408) (lf 7449862223) (lf 7449862223)) (lf 16712130775)) (node (node (lf 117110136283283) (lf 136353804124246) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 7453160222693544607756) (lf 135802102669479) (lf 135802102669479)) (lf 1108003719927611542) (lf 3277079)) (node (node (lf 121506572181645) (lf 119852807815232) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292319) (lf 7453313349478921994260) (lf 12819292319) (lf 12819292319)) (lf 195720049893474) (lf 3211591))) (node (node (node (lf 13221568645) (lf 16644137080) (lf 13221568645) (lf 13221568645)) (node (lf 15637815463) (lf 1103496271471706186) (lf 15637815463) (lf 15637815463)) (node (lf 99739700883462732043010058) (lf 909815091967901728) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1067481769849749676)) (node (node (lf 1433735) (lf 125356405981236) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 6789194527430081380360) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192777) (lf 891813887597920312) (lf 62128917192777) (lf 62128917192777)) (lf 1810621)) (node (node (lf 118209782145171) (lf 9150395794262824747036) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 7453232280287582666764) (lf 35737953558581) (lf 35737953558581)) (lf 120960977617050) (lf 3162407)) (node (node (lf 6375596055) (lf 1008926169741606976) (lf 6375596055) (lf 6375596055)) (node (lf 97322144410151951708749891) (lf 7453178242589612261398) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 57731273252903) (lf 3293521))) (node (node (node (lf 1188959098322862084) (lf 126450682822667) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831861283) (lf 6493920521460625080328) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921869) (lf 8560145025396877279270) (lf 44535388921869) (lf 44535388921869)) (lf 1076488969238724782)) (node (node (lf 5436219409) (lf 589888) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 7305793433487435923464) (lf 12550840499) (lf 12550840499)) (node (lf 5704933443) (lf 8781560010671462629438) (lf 5704933443) (lf 5704933443)) (lf 3187075)) (node (node (lf 85232590957989897410068490) (lf 9150566931048665137180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 909804096851623948) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 53332690034767) (lf 3260721)) (node (node (lf 123705863938193) (lf 1117021358502264896) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505183301) (lf 7453376400973216923670) (lf 55530505183301) (lf 55530505183301)) (lf 131407143297191) (lf 3342687)))) (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 1482915) (lf 1117012562409291866) (lf 1482915) (lf 1482915)) (node (lf 56630151012419) (lf 7453367395972985421850) (lf 56630151012419) (lf 56630151012419)) (lf 13282196226605860044872)) (node (node (lf 81000834017446539126980612) (lf 126451354222603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234445) (lf 7010456377123196321800) (lf 11611234445) (lf 11611234445)) (node (lf 8707854107422429315212) (lf 7453376411968333201450) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1108019663920054450)) (node (node (lf 10403111059) (lf 13691125836) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 6272559594774731063308) (lf 34638441930791) (lf 34638441930791)) (lf 14295916693) (lf 3162383)) (node (node (lf 88521223397517) (lf 1116992771199598646) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244535) (lf 7674566191972782178324) (lf 35738356244535) (lf 35738356244535)) (lf 6913024067) (lf 3162431))) (node (node (node (lf 1597603) (lf 10470121500) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 1103492969447112726) (lf 12282290339) (lf 12282290339)) (node (lf 40136939708425) (lf 7453313356075991760928) (lf 40136939708425) (lf 40136939708425)) (lf 129207851638955)) (node (node (lf 647199) (lf 128653330300956) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 7453232278088559411208) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 7674755358550294872112) (lf 13893198023) (lf 13893198023)) (lf 2023607)) (node (node (lf 810733704834072708) (lf 14630649946) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 100617327796375) (lf 7231817308207136849932) (lf 100617327796375) (lf 100617327796375)) (lf 16711950549) (lf 3195163)) (node (node (lf 8117414157133615939724) (lf 954875276826345536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362592313) (lf 7674728321559367811092) (lf 4362592313) (lf 4362592313)) (lf 128108474425541) (lf 3342663))) (node (node (node (lf 1220741) (lf 94567328645164) (lf 1220741) (lf 1220741)) (node (lf 1515697) (lf 5682227753418909384712) (lf 1515697) (lf 1515697)) (node (lf 120410416455883) (lf 7453250308979743342630) (lf 120410416455883) (lf 120410416455883)) (lf 62129856897071)) (node (node (lf 1695919) (lf 136351522422836) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 7453277314084833198088) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298487312) (lf 909828286107435064) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16510730430)) (node (node (lf 963870385950048390) (lf 981870486714056732) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11511308769138242404404) (lf 7674611223571009454092) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 15101305051) (lf 3309863)) (node (node (lf 12819112095) (lf 1117012562409111616) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 8560036930209727168534) (lf 15235326147) (lf 15235326147)) (lf 128108608643271) (lf 3473749))) (node (node (node (lf 1188989885118226438) (lf 9060614208) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 90068884532267569981440010) (lf 7453151213295266594824) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 8560172046994641551398) (lf 114912724082885) (lf 114912724082885)) (lf 7584161841)) (node (node (lf 14026940557) (lf 14630469696) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 8560172030501967134728) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 8560181070686570725444) (lf 14698586323) (lf 14698586323)) (lf 3260675)) (node (node (lf 120407060603027) (lf 1035913683719208988) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 7453160227091591118868) (lf 105015911276715) (lf 105015911276715)) (lf 12913153249393488019486) (lf 3473717)) (node (node (lf 1008894837821505680) (lf 123152819290184) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681079912863791333380) (lf 8560199059796312801302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8781695141208057757862) (lf 3424613)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 1417349) (lf 1117015860944175200) (lf 1417349) (lf 1417349)) (node (lf 98531217821735768226848774) (lf 909811793433018394) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 136355080093924)) (node (node (lf 112711552868493) (lf 136348770959472) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 6493974564656153624584) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 8560199070791429079082) (lf 5436465223) (lf 5436465223)) (lf 2007221)) (node (node (lf 14161240211) (lf 125358553464916) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 7231790286609372577804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1761367) (lf 3293455)) (node (node (lf 121506572230805) (lf 981886979388473402) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732417495893935570974) (lf 7453232284685629177876) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 15772475619) (lf 3309887))) (node (node (node (lf 1409359877) (lf 12483387450) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 1103492970520854566) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874309) (lf 7305793446681575456800) (lf 57729796874309) (lf 57729796874309)) (lf 1062978719843958954)) (node (node (lf 1187975) (lf 100067101294636) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 8781397851398063046664) (lf 11879702695) (lf 11879702695)) (node (lf 44535523156041) (lf 7453340390867895566392) (lf 44535523156041) (lf 44535523156041)) (lf 2039929)) (node (node (lf 7822230220957683957892) (lf 126459138850916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 8559982881516640485388) (lf 135801968320663) (lf 135801968320663)) (lf 16644833494) (lf 3326235)) (node (node (lf 2214846491) (lf 981901273039798336) (lf 2214846491) (lf 2214846491)) (node (lf 35737953509409) (lf 7674737328758622568468) (lf 35737953509409) (lf 35737953509409)) (lf 15906709733) (lf 3244363))) (node (node (node (lf 188423) (lf 98965375156276) (lf 188423) (lf 188423)) (node (lf 1908921) (lf 6493884492663606050824) (lf 1908921) (lf 1908921)) (node (lf 129207314768067) (lf 7231952430489609371686) (lf 129207314768067) (lf 129207314768067)) (lf 13503521126143666798638)) (node (node (lf 2214731789) (lf 126456051843126) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333661712) (lf 7453313342881852227592) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 123159329751244) (lf 7305793463174249873470) (lf 123159329751244) (lf 123159329751244)) (lf 991345)) (node (node (lf 32437673631771) (lf 1116978477548437532) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622839) (lf 7305739392490930634764) (lf 16711622839) (lf 16711622839)) (lf 15101305045) (lf 3244331)) (node (node (lf 1318945) (lf 123152819290176) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 828744801116946454) (lf 14161633475) (lf 14161633475)) (lf 131407277777063) (lf 3391835))) (node (node (node (lf 221195) (lf 126453166161992) (lf 221195) (lf 221195)) (node (lf 8633913991695816810634) (lf 6272568599774962565128) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713566560397) (lf 7674755353052736733222) (lf 112713566560397) (lf 112713566560397)) (lf 974899)) (node (node (lf 11879587985) (lf 15704342592) (lf 11879587985) (lf 11879587985)) (node (lf 6863008549520194945170) (lf 8560181037701221892104) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134467) (lf 8560226106682844512324) (lf 14430134467) (lf 14430134467)) (lf 3178761)) (node (node (lf 6862900449933387776138) (lf 1116987273641852972) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 7010456383720266088468) (lf 855787295844221082) (lf 855787295844221082)) (lf 53332689952801) (lf 3408183)) (node (node (lf 2886000675) (lf 1053968763756265544) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839618) (lf 7231844337501482516506) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 62129454243941) (lf 3359079)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 1876101) (lf 1117019159479058534) (lf 1876101) (lf 1876101)) (node (lf 127008023109831) (lf 6789149504627947126816) (lf 127008023109831) (lf 127008023109831)) (lf 1630363545429098538)) (node (node (lf 7527046286980976582794) (lf 10469507100) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 7453205256490795139080) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 7453313364872084783152) (lf 6375989323) (lf 6375989323)) (lf 7986798679)) (node (node (lf 10182836931262867980292) (lf 136353669906516) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 666609716973174796) (lf 101717107957911) (lf 101717107957911)) (lf 16577650887) (lf 3227925)) (node (node (lf 121506840682645) (lf 8265123232001670463546) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819325111) (lf 7231916391796985692180) (lf 12819325111) (lf 12819325111)) (lf 15772442787) (lf 3195205))) (node (node (node (lf 4630683653) (lf 14228217940) (lf 4630683653) (lf 4630683653)) (node (lf 1368201) (lf 1103492972131467326) (lf 1368201) (lf 1368201)) (node (lf 12101532530700077023300) (lf 7453376406470775062560) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 15906726061)) (node (node (lf 1302667) (lf 128654404042796) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 7231889363602151653384) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434569) (lf 7674728341350577111096) (lf 62127843434569) (lf 62127843434569)) (lf 1121531563521933496)) (node (node (lf 10256777031044682629126) (lf 15435956326) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 7305631306099873546252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1558297154224275482) (lf 3244321)) (node (node (lf 2080595991) (lf 1117009263874179136) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 8560199058696801173524) (lf 1597507) (lf 1597507)) (lf 1892455) (lf 3490125))) (node (node (node (lf 1237127) (lf 1116991672963498036) (lf 1237127) (lf 1237127)) (node (lf 15637815433) (lf 7453115184498247565320) (lf 15637815433) (lf 15637815433)) (node (lf 8634058123378647646346) (lf 828753597209968678) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16040943823)) (node (node (lf 3288473609) (lf 117660227125306) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 7231979435594699227144) (lf 3959857203) (lf 3959857203)) (node (lf 123159329751184) (lf 7674737351848366751806) (lf 123159329751184) (lf 123159329751184)) (lf 925761)) (node (node (lf 85231410240267290920763402) (lf 918820093407363100) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 8560172032700990390284) (lf 34638576050203) (lf 34638576050203)) (lf 14832803997) (lf 3522861)) (node (node (lf 10625756950164884652048) (lf 1117018059967332416) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 42336097181763) (lf 7305793441184017317910) (lf 42336097181763) (lf 42336097181763)) (lf 131407143526567) (lf 3211615))) (node (node (node (lf 1269899) (lf 1117009265149542484) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 7305586267904576503816) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 7231916403891613597738) (lf 114912724033677) (lf 114912724033677)) (lf 2007251)) (node (node (lf 1204243) (lf 14227767368) (lf 1204243) (lf 1204243)) (node (lf 1387139475112869908) (lf 8781559980984648679432) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8043744303020015894674) (lf 8560199086184591867974) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293449)) (node (node (lf 8043618172539877081226) (lf 1116991671687970868) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107381) (lf 7674539170375017906196) (lf 12685107381) (lf 12685107381)) (lf 15101304993) (lf 3227961)) (node (node (lf 1400995) (lf 1026932872743518284) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 6789149501329412243482) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129454243913) (lf 3359083))))) (node (node (node (node (node (lf 548869) (lf 3162479) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 1008923971792142422) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 8560081968405024210970) (lf 47834058006599) (lf 47834058006599)) (lf 66528037642313)) (node (node (lf 42334217805837) (lf 1035953267949748324) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511147) (lf 6125012661583527231496) (lf 103915728511147) (lf 103915728511147)) (node (lf 8117504253868195217548) (lf 7453340383171314171946) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1859795)) (node (node (lf 10403094675) (lf 123158993305676) (lf 10403094675) (lf 10403094675)) (node (lf 12685058197) (lf 5682263784414951669772) (lf 12685058197) (lf 12685058197)) (node (lf 1531270608053633044) (lf 8560226109981379395658) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260685)) (node (node (lf 18143888187405) (lf 1053941276368257076) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 7231844334202947633172) (lf 12684992669) (lf 12684992669)) (lf 6913040483) (lf 3440955))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1103492968776024076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466157489704943750) (lf 8560081971703559094304) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407411962059)) (node (node (lf 647185) (lf 123155772080156) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 7010510420318724866056) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 7674728336952530599984) (lf 14027448523) (lf 14027448523)) (lf 16712130743)) (node (node (lf 99516339626117) (lf 125358956118106) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 6125012663782550487052) (lf 135802102669463) (lf 135802102669463)) (lf 15101255893) (lf 3293463)) (node (node (lf 6936696433977169445004) (lf 123151745351744) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 860289795624386718) (lf 7453340371076686266388) (lf 860289795624386718) (lf 860289795624386718)) (lf 1603338648727339076) (lf 3227975))) (node (node (node (lf 10000375941) (lf 85771235622940) (lf 10000375941) (lf 10000375941)) (node (lf 12416508041) (lf 1103509465611436106) (lf 12416508041) (lf 12416508041)) (node (lf 99740291179273090748661770) (lf 8560199065293870940192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1957999)) (node (node (lf 1695879) (lf 126455917625396) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 7010555456314998652936) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 8560181064089500958776) (lf 53331750363153) (lf 53331750363153)) (lf 134156258083004)) (node (node (lf 118209782210711) (lf 9150422815860589019164) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524279136309) (lf 7231889365801174908940) (lf 66524279136309) (lf 66524279136309)) (lf 120960977551514) (lf 3211559)) (node (node (lf 6375858207) (lf 1026940568519524416) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 7453205264187376533526) (lf 13356277955) (lf 13356277955)) (lf 61029808136231) (lf 3342673))) (node (node (node (lf 9740205138888510980100) (lf 126453166161984) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 6789068426640514777096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 7305793449980110340134) (lf 42336231399437) (lf 42336231399437)) (lf 62129856913489)) (node (node (lf 9731940489) (lf 13690830912) (lf 9731940489) (lf 9731940489)) (node (lf 12148170915) (lf 7453367386077380771848) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 7453376426261984362564) (lf 6107619411) (lf 6107619411)) (lf 3195139)) (node (node (lf 102815008792731) (lf 1008892085954936860) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559987) (lf 8560199054298754662412) (lf 105016045559987) (lf 105016045559987)) (lf 52232909938767) (lf 3309873)) (node (node (lf 88521290514576) (lf 136347495825472) (lf 88521290514576) (lf 88521290514576)) (node (lf 55531042054213) (lf 7674737329858134196246) (lf 55531042054213) (lf 55531042054213)) (lf 135805189808295) (lf 3514795)))) (node (node (node (node (lf 548875) (lf 3309935) (lf 548875) (lf 548875)) (node (lf 1876131) (lf 1026943867859796064) (lf 1876131) (lf 1876131)) (node (lf 56630687948871) (lf 8560172040397571784730) (lf 56630687948871) (lf 56630687948871)) (lf 136904835916005)) (node (node (lf 81000834017453136398098442) (lf 126453166243942) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879686285) (lf 7231817306008113594376) (lf 11879686285) (lf 11879686285)) (node (lf 8707854109071898083468) (lf 7674737340853250474026) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2040053)) (node (node (lf 12013723795) (lf 136353133035596) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 6493920523659648335884) (lf 34638441930775) (lf 34638441930775)) (lf 14832804037) (lf 3211535)) (node (node (lf 103914654638235) (lf 9150548930943806783542) (lf 103914654638235) (lf 103914654638235)) (node (lf 34638576148527) (lf 8560009907512451268628) (lf 34638576148527) (lf 34638576148527)) (lf 15504023779) (lf 3211583))) (node (node (node (lf 7158066364012550996100) (lf 12080734260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 1103492969715548186) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874311) (lf 7674674284960909033504) (lf 57729796874311) (lf 57729796874311)) (lf 1071986469458690250)) (node (node (lf 647215) (lf 10469900316) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 7674593206973476683784) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 909823888060923952) (lf 16040714443) (lf 16040714443)) (lf 16577781975)) (node (node (lf 954848892909928580) (lf 136354072559706) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642742935) (lf 7305604284502109274124) (lf 105015642742935) (lf 105015642742935)) (lf 15034138836) (lf 3244315)) (node (node (lf 8117414155484147122316) (lf 1026932871938015296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356162593) (lf 882786897133862932) (lf 35738356162593) (lf 35738356162593)) (lf 15638241507) (lf 3490121))) (node (node (node (lf 13221666949) (lf 1035922481624170540) (lf 13221666949) (lf 13221666949)) (node (lf 1450121) (lf 5903588682303826657288) (lf 1450121) (lf 1450121)) (node (lf 120410282221763) (lf 6789194543922755797030) (lf 120410282221763) (lf 120410282221763)) (lf 61030076833839)) (node (node (lf 7600842271574581133446) (lf 12214337590) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 7674638242969750470664) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901350691461298454544) (lf 8560199078488010473528) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2015422)) (node (node (lf 963870386419851398) (lf 1008892084880932892) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1405189058262908980) (lf 7453277316283856453644) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 14832853205) (lf 3326247)) (node (node (lf 10671579287) (lf 1026943867054456896) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 7453250300183650320406) (lf 13624729795) (lf 13624729795)) (lf 128108608643239) (lf 3490133))) (node (node (node (lf 79174032212100) (lf 9329049664) (lf 79174032212100) (lf 79174032212100)) (node (lf 129205167038635) (lf 7674512142180183867400) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323595) (lf 7453376409769309945894) (lf 130306155323595) (lf 130306155323595)) (lf 62129454063665)) (node (node (lf 10805715081) (lf 15033172032) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 7453376393276635529224) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 7674755369545411149892) (lf 14295916739) (lf 14295916739)) (lf 3293443)) (node (node (lf 120409073885339) (lf 1116978477548830748) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 8559964871516177481748) (lf 105015911276699) (lf 105015911276699)) (lf 12913148743045081579550) (lf 3506485)) (node (node (lf 123156108132496) (lf 1035953265466703944) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907840311491) (lf 6125039693076896153626) (lf 125907840311491) (lf 125907840311491)) (lf 9076843046387410583718) (lf 3457381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1876141) (lf 1035953266137808996) (lf 1876141) (lf 1876141)) (node (lf 98531217821735768159698950) (lf 8560199061995336056858) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1925227)) (node (node (lf 6346382602072256233604) (lf 94568469331996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12684992653) (lf 6789122469836043321352) (lf 12684992653) (lf 12684992653)) (node (lf 6376005711) (lf 8781559999676346351658) (lf 6376005711) (lf 6376005711)) (lf 8121147495)) (node (node (lf 7748434236364146507923) (lf 126458065109076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 7305577262904345001996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 52232641372183) (lf 3326223)) (node (node (lf 103914386186381) (lf 1008908577555349562) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732417495893935505438) (lf 7231889370199221420052) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15504007363) (lf 3350935))) (node (node (node (lf 4630585349) (lf 1105984) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1103492970789290026) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 7453367399271520305184) (lf 44535120437257) (lf 44535120437257)) (lf 1071985919098699946)) (node (node (lf 1302673) (lf 11543248940) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 6494019600652427411464) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412365) (lf 8560145035292481929272) (lf 53331750412365) (lf 53331750412365)) (lf 8121032761)) (node (node (lf 954862087519248516) (lf 128658162139236) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7010591510958326464662) (lf 6272613637970259607564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1794139) (lf 3522845)) (node (node (lf 2214846487) (lf 1008922871206674496) (lf 2214846487) (lf 2214846487)) (node (lf 4362543153) (lf 8560181044298291658772) (lf 4362543153) (lf 4362543153)) (lf 15638241477) (lf 3260747))) (node (node (node (lf 319495) (lf 98965375221812) (lf 319495) (lf 319495)) (node (lf 1908873) (lf 6789032397843495747592) (lf 1908873) (lf 1908873)) (node (lf 8043708269824413548682) (lf 7305739406784581795878) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13503521126143398363182)) (node (node (lf 3288473613) (lf 128655075131446) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 7674674271766769500168) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229322190992) (lf 7453367415764194721854) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 991329)) (node (node (lf 50031738724379) (lf 1035913683047874588) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 7453313345080875483148) (lf 16711622837) (lf 16711622837)) (lf 15101305037) (lf 3260715)) (node (node (lf 53328528777233) (lf 1117015860944044096) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235375299) (lf 8560117995003019984918) (lf 15235375299) (lf 15235375299)) (lf 135805324288199) (lf 3473755))) (node (node (node (lf 352267) (lf 9329049672) (lf 352267) (lf 352267)) (node (lf 8633913990596238000266) (lf 6493929528659879837704) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121509793849485) (lf 909818390502785062) (lf 121509793849485) (lf 121509793849485)) (lf 1666396739890462770)) (node (node (lf 14027071633) (lf 917568) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 7674755336560062316552) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1044942872669569092) (lf 14430134419) (lf 14430134419)) (lf 3211529)) (node (node (lf 8043492070650799079562) (lf 981883680853590068) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844155546) (lf 7231817312605183361044) (lf 855787295844155546) (lf 855787295844155546)) (lf 6510338081) (lf 3424567)) (node (node (lf 3422871587) (lf 126451354222664) (lf 3422871587) (lf 3422871587)) (node (lf 954875284410613892) (lf 7305631313796454940698) (lf 954875284410613892) (lf 954875284410613892)) (lf 66527500755045) (lf 3408231)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 15369412781) (lf 1117021358502314090) (lf 15369412781) (lf 15369412781)) (node (lf 963883583311200390) (lf 7453232291282698944544) (lf 963883583311200390) (lf 963883583311200390)) (lf 1630361895557480490)) (node (node (lf 7527046286980775231620) (lf 112160655638556) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 7674566185375712411656) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 828759094768107568) (lf 7449731147) (lf 7449731147)) (lf 7986798647)) (node (node (lf 10182981046450943836164) (lf 119861129461846) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091751) (lf 8559955859918876213260) (lf 105015777091751) (lf 105015777091751)) (lf 14430036119) (lf 3162391)) (node (node (lf 103914654638221) (lf 1008908578629353530) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325103) (lf 7453277320681902964756) (lf 12819325103) (lf 12819325103)) (lf 8634112179769926238370) (lf 3227973))) (node (node (node (lf 9463472261) (lf 15436144742) (lf 9463472261) (lf 9463472261)) (node (lf 1908903) (lf 1103492972534120516) (lf 1908903) (lf 1908903)) (node (lf 1663051) (lf 7674737335355692335136) (lf 1663051) (lf 1663051)) (lf 15906676941)) (node (node (lf 1433739) (lf 11543642156) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 7305676339897124077576) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192783) (lf 882806688343162936) (lf 62128917192783) (lf 62128917192783)) (lf 2007229)) (node (node (lf 10256777044239291965446) (lf 15704391786) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651826838) (lf 7453205258689818394636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1558295504352788506) (lf 3277089)) (node (node (lf 4228112411) (lf 1008923970718318656) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 8560226080294565445652) (lf 4765294659) (lf 4765294659)) (lf 61029942616135) (lf 3178833))) (node (node (node (lf 1368199) (lf 100064886784054) (lf 1368199) (lf 1368199)) (node (lf 1044936280432230536) (lf 7674476113383164837896) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8634058124478159274122) (lf 8560118003799113007142) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040943791)) (node (node (lf 5435957257) (lf 126456320278586) (lf 5435957257) (lf 5435957257)) (node (lf 3557187619) (lf 7305766411889671651336) (lf 3557187619) (lf 3557187619)) (node (lf 123159329734800) (lf 7674755366246876266558) (lf 123159329734800) (lf 123159329734800)) (lf 794689)) (node (node (lf 85232590831888008332066826) (lf 954848890426392604) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 32439015923739) (lf 7453376395475658784780) (lf 32439015923739) (lf 32439015923739)) (lf 14832738461) (lf 3178801)) (node (node (lf 87046201075363972919820304) (lf 126451354222656) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734143692867) (lf 7453367393773962166294) (lf 46734143692867) (lf 46734143692867)) (lf 127008828350631) (lf 3244383))) (node (node (node (lf 1400971) (lf 1117010364661170262) (lf 1400971) (lf 1400971)) (node (lf 164929965760554) (lf 7453160220494521352200) (lf 164929965760554) (lf 164929965760554)) (node (lf 121510062301325) (lf 7453277332776530870314) (lf 121510062301325) (lf 121510062301325)) (lf 2007219)) (node (node (lf 1543675923) (lf 15301640264) (lf 1543675923) (lf 1543675923)) (node (lf 169328549208084) (lf 936823495592640520) (lf 169328549208084) (lf 169328549208084)) (node (lf 1744981) (lf 936857580453101638) (lf 1744981) (lf 1744981)) (lf 3326217)) (node (node (lf 1286173) (lf 8265123228703135580212) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 8559982885914686996500) (lf 12685107373) (lf 12685107373)) (lf 123709890896033) (lf 3277113)) (node (node (lf 1466531) (lf 1117004865827897420) (lf 1466531) (lf 1466531)) (node (lf 1026937276964839556) (lf 7453232287984164061210) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 66527500755017) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p30546 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b740f04ea58396033a6fccdf904d9345e03f8d169d4701146904d77816219ac6bb4ea180ae089a74fc0e5092e02c274ec71301613a6e0bf815c9c6b015c71a4e9981f212a40674e9780a6369a73fc0611cfd3a563d186f49d2736743d24e9182fe079a747c6db05a53a3613d82ce9d17118426c4e898a2204ba743ce1b03c1396e1e18e5a9b6736cc0584e85854e35f2741c0f91d011ece41187b29d0301fc15980ce88b7020422d4e7f8a3e052a73bc05301621c3441086f500d200146c045738ae615aa6dac18310591e9e0588db502791c46058870d0e22208440d86f50f4e39dc208445f8102117a73ec05f056a033a73dc437099139ce0df80751ce539e60298e77800e01a273ac3131b1539ce08183131bd939c6136801102b939be019808c9cdb037424d8e569cd3124c02983c31cd139ae0298e698862104a733c0dd0942171472b4e658f7e132a731c3b105a5398606580b71ca51c5e38b80b09cbf02c438688210dea01a272ec0530279396e30c844a9c9302dc05e8e489cb337bc3e04e5788661bae02986ea9cab1c340584d779aee0b4a6c0cd81044d38de71b80b09c1f0224707874c9ca7160426e4e5188fa393e1e3851107ed39360268d409c9735d40364e4988fa0262723c3c7083d3916029806c9c87036c720c2a11b1538fe36f81dc9c7b014c01b843900cd38ee1d782d29c7315d42674d8b80a637043f1874d044a00440028d8a9b83014c37e87271b8136ce6d982289c6f1c4c3c9c80d0f25363e2ba80b11b1e078271ac103037a01dc1ae831302ba38ce7118db70e5d365e00b80b11b2e1b9a718c7e30eb138b60df80751c591e7e40d879e9c5f04146fd47ad8f2e1eb2716c39302ba1e54715c7e30e6538a638780b09b330d740588d9902b937c66f881da9c4f014c069808900ce38966f787049c47040c09d426786ba099a710c4e70ac614f270fc07704cd387602980db036e076c09d8e1b9b6e1cf270cc80d0ead385e3e387970e1538561348e13811238463ac8e0f8fc61c22456c07b01d60a3c6ee46f18de21f1a412c8c91232046c45647d5904a1f52706cdb70ea91c5638a80b09c170b7417e4e0985ba0d8a6a9c7511aa60b3a703c1f51bb337646be4e0590361d246be4e0385ba0bea700c0e91b5937fe25580ce9bfb039c3794d73816e02f46b94dfb80ba074c19081489bd70b746f54df98162365c3a94df790421d426fac0b11b6635f26f9c81b0e9137c639e8def90361be26f2c0571bc937b602a80b11b6a05026f5c2fb040e0d8a3c2c8270f0937a63a98dbd05a1379e0208d349bcb00d40324de390461c0a6bccd7905a1378638687510162056c1364d858b4a19dc6c287e89bbf03b46eec049012d376e03b805703ea373c6ecc2690e8e375e41187529b6736cc3a44daf80ae373a379c07b007e025a378c0b10de61c5a372c7450e9a1b9437886f50f5636ba6eac71101611bae058870d0e221b9437586f50f4e36be6d780689ba7206c3d34dd18e8a373e0fa82269b9b06640f34dcb8786145c20b4dc981ee371e2c081ee9b8b015401980d31b4d370e02a80dd01621c3438886e50dd61bd43918dc180ca000c09d4dbf81120b3c3818dbd90461d826ddc0811b73129c0674db19b6202c26dbc81b0e4536d63918db390361c426d8c7131a8e04ea3b3c6f10ecd36be00384129b5b01ec0cc8d729b571de46d4c8210e3d369e0328d75816235d437a4da5901a1cc26d1c1bd027536861da82ce9b3f20843a24d9d90461cb23d1c8210f45366e0588d998e5a365e411870e9b2b1ce40ee4d9180ee0a7c1da80e11b21364e02b83b5044a076c3a288210e7136460ed80b11b1f35d439c417980fa05e26c6c10502911c96392880d0e95362e09d80651b131c7c41086f49b0f1cec38dc8230e35361641388149aff01fc6bf4d838de21d323ffc8250ffd36063a680b10de21c526bfc2bd04e905f603e817c9afb07d4112417d821a05f26bdc2cf1af302c46bbc75f1aeb20843864d73808e025a6b6c07d02f9081e6b68784840b0814103868c8313055c0c44d718d2a0b8c1844d6f83fe00ba3b9c8270ee535b6413876a8a0b138c28247cb903e1f2a6b5c6a10d9935a63ec87e70f111f4e41387d29acf00a4015859e9acb082c15f82729ac70af41384d61857609ca26fc55b0c7e0fcc24244d589aa02ec26f44e189c2140a6afc01b00560fda6aec37506f201fc0fe82bd04e50a2e0fe828b04e1356e1818109025934a61e78d289ab3020425683cf08bd355e082812c9aab0b443a28d5390421d7a6a8c37f06f11e36410878c9a9f02ec06581e89a9b018421086af083d352e077806e9a931ea46a3c80d0e49351621082018b9a175c34640c78182031c01741ff83fe08043464d4380c212b420f4d41860a04b269fc0ef1a7b072c0f34d3b821613f269cc557091534de24984cc9a6b03bc699c05b00dd34c624b84cd0ada1efc3edc8210fb507c6082812e83d707c405b81ea9a5f25cc1bf899a9a5b03d416c4d2b8d421aa430a4d29810212b422b457f8afe1b1a68fc0810792347a693c4a91a4b01841e384209a470f3c1e38baa9a43016c079806e9a3f11b425384569a3b12a420f4d1b8abe0e1c3634d198abe1b1a68bc2bf04e91fae41287ea9a2b155c3634d13888214fa688c5e51a19343e27784f1005d343610182bb046d) (q (ReplayFast.packedGroup 6 0x3b66134875310461d847234e7183ea01dc151835d04da094c7384ecb81ae09f40c18ebc9ce31d5440d874900ae0a8c7388d7d04fa3b161868b569d8703f40828e131d833b040c1818116313b0659f818517153af603b835d04da1d643f187091c26000c0444e478546391a75cc30d1af93ade6168181174939c63a988230ec21d5440d874900ae0a8c6be830d185a391e07083af059d01be02e806e9c4709a43ac87e30e123a440444e1b838e3052709c077037e0d74760815c9ba30a8c6268bff00ee06fc1ae8723183e03847028b4504fa060c13587590fc61c243998dd09c0b0174073803f00dd37862ba8c769bb301dc39f873b101a208c3ab872d1ce136f66de87528e4701740e5814900361c8a6a5ce1304d51c8e02e8d4a80db01b43918c631942302c6438bd9054206f40fa8dd9186603841cb8b590306094c65a83111b2537660fa80750542015c5f58b5904fa09a43aa881b0e92094c65a83111af92fae01f8d348e471c8c6028c5118fe2f4403a81bf06ba0ab40fa83131daa09b2391c39717d61c8c6018bcf1696035c6d68c23075e060c0df83dd1c36076a6d6c0431a691c8e151807703ea36b45e2835d04da1d5440d874904a61c8a6e8c089000605726d6c31303ea01dc02b82a31b5a2cc413e8dd89b5b0c4c0fa807700ae0a8c1ae8e0497d70a8c6268bff17962d1403b81bf06ba040c13e826b0eb21f8c399815d0306061460f8de717291bce03b80e70e7a1d540ed826902fe09ec379472380ae0a8c7568d7c880700fc69943dd837e015c1898e22872f00fc113c05b01ce01ba036c3dd072e318c6508c0b190e2b845ec8eb70e46040c0de80dd03ea01d41508057044e2e9c03684031ba230ca201c0e91b5a09ec134840319c101b61138ba7008e06f406e81f500ea0a8402b817f033230cc395806500da1c7c01b80ed0126335c66f84310876336c67183c70e8b16dc1fc472b837a037437c881b0e7a0eec0ed471f81ba01b421382690ea6208c387873b0162077424885710976137466f442781ba019401b8cd700f609ec04d846108fa2faa113c103037a03740fa80750542015c01a8de50dea2084371871f0e8a378400b813d044e12441de840d0a2a336c03084268e4706f406e81f500ea0a8402b872b18661c8c0bf8dd19ba2376c13485bd0eaa1d4c40d88230df21c3c3b0806500da02c4168803708123b126e8c0dd0542015c03d827b0092025c04f80ed08c22fae66f873119c1109e02b8beb084e1bd42de88211ba104d6016802b0442137c09a4beb80ca00dc7238cd68e633a7c24b85750e1a208439c87bf03c20b342664723820606f403a805702be1cbc396881b10461be439187490e1e1cec032806d1cba089c05881dd006e101c2de84bb1d851cae08181bd01ba07d403a82a100ae1cac6ed82690b7a1d543a987591036208c3f186f90e461c3c3998de500ca01b409e80b102be2e9c0188407092205fc6a08cdb004200ac210472b81d2037403a807b04f638045d380491bca025c37a817f10421cac0af439787ba2fac6288c4d155a2ffc5e582a300ee0d740df81031c663ab4398815d02fe3ae460f83af1d7a1d4c411878f072d3af606e805300ee0a8c1368ddd000a03b463a825500ca31e437c866f10361d8c71d4eb982fe01dc15180e91bba31dc3a988230e1e3b2a6eec07700f609ac13d8ddc88071d543a9881b10461c8c387840302791cc606e805306ba01dc151872f0e62206c40686f90eae09b400280649c6f014c0324e33820606fc06e805306ba01dc1518e3302ca31dc71b81410e4e0e6e3ca839a9c6f159c71b839a9c67014c7194beb87ba015c1568eb906262f145e88a7f179e01d40df835d03ea09b43a988230e1e1e3c75e8bea9d9b0ebc1cb4ebd81ba02c42488e9f17d20e5c07683af1ca62f1a75cc2ad1d722a4c6028bc501ba070c6c54eb9855a015c03a8ecd037e0ab475c8c7e9c0f144409b43dd87ba381c75e8c51189a2ab45ff8b45054601dc1ae80dd037e00cc13e826b0ea61d6441187e30e1e1c24044817f0306307c7658c769daf0a8c1cb4ecb80a60a8c74f8c750b0207aa75ec3131d7a2f12703c3dd1c0e0f7403a81bf1d9631446268b4505460d7413e826b1dab1d4c411878f07353b2e0df807500ae0ab47658acd18fe2f445a7835d03ea040c069803304da1d543a9881b10461ba439187490e1e005c0a0822b01623b4e1de840d0a2a16f42488ed199523b3e03084269d970ab402b80751d963b361ae81f51c0b09b470287549d972f3c56081bf055a38aa764c0f709b93b1e6db87908807159c05843dd98c632846058c8715c22f645ac8057054201d40fa80dd037a040c019827d04d2376c3aa87530eb216f440d88230fc61ba437c870f0ec21c2400b806901620b4404683dd08063b1625e8ec399ae336c6938cde9c0f2ffc6028b311806015c156807304fa381a760ce1904d93afe1bf83769c3338643984ebd80ea015c156831317a229fc5e78b2501ba0d740fa803304da1d5440d86f900c93aee07b84d88f2b1f8c3ca4eb9979e2b04715c0dd1b151d36715874c9d6f318c6508ae117b232d415080dd1d6b06f4759c3111b153ac663f83a919093abe34186ce9d5b3ab45e5830f18b13ab6189830d17a51ee63cb87b89d5720843954e0f8542035c6be827d1c1d3aa601583fc9d4f) (ReplayFast.packedGroup 6 0x18420f471f879e350a387c0451a691c3602f8d0c8e07066477040b189021b1a037c2970d8d01b61628dfe80d301b40348c631942302c64382a100ea07d40378c3301c202c45ac827d030609a43ac87e30e1202240198ae104a632d41da81a8816332840378c33181606d464380751c0a2b8437c80b1174d06a66a982688163041402380e103ea0a8402b805d0292053405b8ce1035209ec6b9817f01c21c7c37a88210e1a02c20d4c1f50542015c134875310461c3c058c0b1094206a237cc1b507763a6a0d4c51f19b501be64381f5181601d465082a11b1a2e9c0378b5901ae09f401c81851c2901be6c68ba7181601bc5708ca10396321c02e814f035200d406e810103ea01d415080570a3e336c6e78ce089733b6c110406f81d201ba0d4c1c119c101a60368723035201a46028acd1472314463f8b4f00ea06fc156835d03ea034c13687550eb2206c3f187490e663ae46e88c9d1ce230940c18d311d7a2e7c13d86f880d30a8c25c806917fe2cc46018bf900e609f40fa8ed880d306fc381805700d22b045a58c2301ba00cc1d7818300c91be6182804d020a01740a4814d017a147c28d8521026607fc2888221005e164c1ec40659be20192034c057037e01d4151805d06ba07d4761826d029205343aa87530eb202dc065881b10461f8c37c870f0e12352c06e80b100d22ecc724406981ba015c03a8e49006609f40c180691cde118425a84d9188539265b284a11bcb147c5af4d4b85462a747658a5c976709f475e470380ea0a8c6268aad183e2d141ae80dd030600cc13e8d4a89732ecc6018b4b1b1a2e6c0c28c4d1582037402b81bf00ea00d41518de50dea1bdc37c88211046206c38687030ec602c40458e6308c2124425c8ebb192119b63368c949b9f12840588d810e1a1c3c41088230dea1b9c0348405002d2ece6c682a300ee2ecc5bd8bff15262cc40fa827d04d21d5440d86f91dc52ece6c681cb054601740df835d1c920524151807706ba07d4136875310461c3c3aa881b0e921ba402b81bf005603f47098e9f01ba02c46e784910b7a2ecc0c28035002e10342108b5e976716f42488b190066005c206842117653a7e536818514b9392603b8b45172a09f4080818504d638640ae4d8d83961c4e02e8d8c83531c8c03681a9180a2b346288c7f00ea06fc1ae8053055a07d413687530eb2208c3f1870f0e661c4c61280db016234c45cf810500ba053465784a10a3e32a2698c075020206040ae471380ba072c0a480fd1dbd06a6391806d0352300c6268ac100ea06fc02b8d3118460ebc74d871317351d462cd802e8e270414023805d0292053464980cb016e0ebc06e82a30e2607840ed857502fe32447248751006e3222389c0dd05461cf439f881b101a1be438980651d3e00dc6488c891d9b11f426c4e9b81ba06046f88de49bbf18ec3634d31839606fc03a8c4d054601740a78d311d62147c6468c931cce350612a8c949a63072c02e8149020a2e6c01a801b029e03a402b81bf00ea0a8c3a8c0dd00f6147c6468c93094202c46bd870d04f6208404d86f500d210c42168c9108fa3222396c51f191906a6391806d1a62017439680571d362a4c5fc83af0ea22dec0828149029a35040d48c089a83305406580b7020a0ebc0dc80dd00ee0a8c6a0817f1bbe02c438688210e72077c2b8857509ba304a6efc4a10a3e30426a0c0471a811d461d781b901ba07d402b8077054601ec6f286f50df2208440d870d0ea21cf43b180b104d207840ed8e3b04f612fc0bf8ddf18253a6e0fa805700ee0a8c02e81bf06ba09b43a988230e1e1e3c7668e9b020a053477680dd01623b5c1d78c450942147c61e4ed7837e3b5a776c1bf05462a7457c80e101621284775c51f15dd3b36151807703ea0d74136875310461c3c3aa881b0e921be437481bf00ae04047098181153a037401a80b11b9e005c03484910b7a0ef4202842118793a6e151807703ea0d74136875310461e3c0df8ecd17151cb603b82a300ba2ab45ff8c1f01ba06fc1ae83af1dd22e540828149029a02dc63b8eeb10461cb43a9826d1bba004474d4eeb80a61c3c05884a10a3e31ba774c1811dbb37640ed4d318e4601b46988edc9d73015c75c4ee381ba3792698c1f5039603a403b82a300f601740a4814f0052006c01580fd021e041476f8a2f15262dec06e80351dc2067c70d8ee31a6209a4604830904f60c3404d88d7044218ec772c5910c6934c60e58a2f1dc2067c549803501ba14540fa80e900ee0a8c03d805d1dc609a413d809b08c207bc2b88ee718263b941668d3118293b9612a8ee515253b9e240857e9dcb305c609843b0cde26a2771c1f500ae01dc3aa87531036208c37486f90e921c3c00b80691b9e02c420285bd092210846084ee181d2079a76fc0e91d22384a76ec72300da2ab45ff835d037e072c074805d0292053c07e8105172a00d406e8053039601dc0f381ef02fe0574397881b0df201a428f858118de10c463a4edb8c7e1b1a6bec0e900f6026404b81e90c860a5c68a47238e4630146288c7f00ea0d7402b82ad03ea09b43aa881b0e92094c6be830d193939c602e81cb0291374603a80fd020a05740c28b9e8e4701b46e88e710e46308c1d78253190a06a618688ce834f06a436281a680df00fc0374e71854601dc0fa87231c0a39c45988bf904fa))) (q (q (ReplayFast.packedGroup 6 0xcc1d88eb107361d1c6c18d9f1bc61bf438a875f00ce124416984b5097a022c64884611bb90e6e6438b4b1c2a2b041d88eb10066072c06b8a3705420c2c112822903e612d46d1827b07362e6c082804d02961acc19c83030ea608840cd819d04be16d4363439b81ae06fc03a82a100ae0e6c6b9cd751dc512d60e5817f030a2e6c08287531b9e052a1d8c03301ae06fc03a82a100ae0ec43a38d831bc61bf438a8067092235cc0458461096a32446eec0f71be2135a1d8c2a1061608a41d8830b1bb921a62c9859110d200ba6eec03301ae06fc03a82a100ae0e6c6ea87151bde1d9c0338e0f05a50e6e01980d7054206fc6ee839b0de937766ee80669ae705fc0c28d731735389e0218d329c3705fc69f4e15990e0cdc5e7830b037e094c56080d71c81384e28a84249ae704147264427826a07d4150828100d20c2c2138b3104fa09a43c7c755097737cc698442783ea0a843c7826d04d20d7413e8b58850304d4034830b19420e5c09a8069084e300c6438ac1037e0a0461183af1a6a2e6c1858811179e321c1d780dd054212ec112800500ca38dc0bf86fd1ae61d9c13d8e4689770c2c4088bcf190e0ebc06e874b1b3e1cfc3af81db1c8e05fc13d8d7285030a8406e84bb039628dc3818b9b009235f40bf819f0501383e2fe8d409c0b07bc6f8c5811926125c6484ddd892216f42048c8d1bb7147c2124281806a040406e8c87037e01d4150808300ae3b8c37a86f70dfa3aac3f3871b0ece05740af811f023a138c6ed875b0ed6380c1d48281059d376e24880e9146e1f4c29d84971922374626e8ee709b137167718703173512ee64381bf0616362c5e74427826a0a841cb805700d20c2c03b81f51b8a37445708c0b1866037440881b50df234c45ec8ba70e8e1d2c6c18dd70e7e1bf438a826904f6011c6b9817f01ba109c72281dd01da12ec66f4dd183ea0a841858d310e8e1d2c6eb879304da0d745fc83af03720e626b9c105009235cc3a9812d02960c146e7c6b3067137160fa82a1061637145708d310e8e360c6eb86fd04d209ec7008ee3174d372e28f841e9b8b0c2c6e281cb01d207d403b82a100ae34c43a38df31bae09b4134835d04f62a4c06e80490136025c0cf8dcb1c3637526e5ca2f01d207bc7738c13092e30526e2c1f5054234c43a38d831bae09b41ae8a93178a03740e18dc09b7f04044144ca19942301463f82a906ba07d46d9c26d0f1f1d5419fcdf304490cde19b8685067d1cce3af839b8f1a0e6209ac06906162ffc6318c4d18a20d7415481bf026a2d1413e8ed504d504d65ff8c63037e3134154835d18a201a4185807b072e2ab406e8e33179601741cd8c1f075e0e4c6d987910f1e2e543be8dd7008e0414136826b03e6004413d802f1c5a05fc6ee809f01da04d417b8305069631621cdcbff1c662f2c0e58ee1073606645ca439b97fe38cc5e581cb1dc22ffc08081bf05520d740bf815d07361cca213c053084d1cc607287309b6706d47744d9381c2364a0d4c29f035104d600f81349b4701cc6df4d8180e6383a6b2c0571b01358e02b8db29a8b01846a24d61808234ca6adc0791cd9354e1508e668dcb01643724d4b80e63712414c2a91c25099e03b8266904f037c73d4823892e38e2410c2a31c75207e03c8e5a90370ab47394819893a372a40bc0731c4d20560308e98902706dc72e4811836e390a407c4951cd5201e0398e6e90070a9c6ed406b80a601aa033c05300cd057603a815c844b015c112408d80e60232134c07704d1057e03a815e82cb01d40b2441380b2104a044c0730111111e03c844688230164208441780b2105a20ac0590829058603a81608457015c115422980ae08a20a0c055028104f602a813c827f015409f413b80aa04ea222c0790889112603c8448811701cc045408f80e6023a136c07704d9112e03c844a84d701dc135416380ea058a3bbc81f0eed1fb640f87ec8dd3206c37447fb90361fea3bec81b0ef91c7640d871c8fcf208472a46e390421b8a3d8c821100d1e6641087b08f171e643c547718f321dc23aec7990eb91cde3cc87368fb31f9c3ec47cf8fce1f3a3dec7e70f791ebe3f387ae878b204c1e247fd9026200a3fcc8130ff11eee40987ba8fdf204c3f746ef904e1bba3fac8270ff91e5e41387f48dc31e5c370480d8f2e20423f2c7970fc91f1e3cb87c68f431e5c3d047e38fc6203a3c0c7e30f011f8640687e08eff20343bf473f901a1cfa373c8230dcd1e76411879c8dc320a43704677903219da3cdc8170ced1bbe40a8676878b1e6c1e240178dde005a376c6ed002d1ba637480168dcf1b9c00b46e38dc6005a032c0db00a601926a1c35d037e0aa41c94d3580a606d406e803503020192698c0571d09347608180551b4534460da8d309a1b01fc6b24bb380fe35823acc07f1ac51d4e0268d5a851701fc145474980c2347222bc08108ad027e03d809e813701ec04d472380be344222cc08108b11176040845c846f017c11b427980fe09e2138c07f04e109ce03f827284eb01fc13a427780fe09da210c0610841052602e8148829f01740a7415180ba054204cc07b0131025e03d8096813b01ec04e414d80ba05320a5c05d029516ee34885ba8a271a4c28943098d2a0c2235ec68f0d7905de03e817682eb01f40ba417b80fa05ea211c061084510960308424883f) (ReplayFast.packedGroup 6 0xec43634e1982ba386413643b18762120462182550cde311a516c30500921d8404c813705320a5c2ad86c68b6b148400b804901ba07c40fa8057053e01dc0348b8b02023b8c01a86f50dee1bf46f78d9f1bee1b8c38d8767044a36bc134826d0b1a1a7c13d835f1c86047451683451c760b4c2da80ed0ce2310a2dacbc703a6017403d8e4d1baa070462245af829200a4110825f0c2616d42d786351281390e0bf8155012e1f9c0768c43092e3112290c01703e214840344e0383fe08826becdef00cd341e24b8bba945b0474701811e945711f45dc452181d2073476580491c8e35f475c827b1c02025c0d085211b061bf47718d0714563282290c04901d2073475c827b012e06840bf809b1c0238ec7238ecb00f607d414f8225061614842408ebd0d2228b472181489d7b391c3634d0781ba3b8c71b8037175514860fa829f044a36bc1858e3b01ba018c68385210dee1bf438d8767090a2db40808035023a0d1433882d2890b0524721863f090a16dc12f45219dc628ac2908b6c9a0f39bc02e81491a0e390c31f85b709093ae60fa829f04d21d546f78ebc9afb01240fa8057053e01dc51d87031afa2e940bf8eb89d9703a40e681f5053e07bc0f38559033e109c75e86f51b3e089418586c71d871a5434783589d7b03a421381e7033e06640f785591dc628ac3634eb982023b8c01a8eb18dea1bdc6cf8df70dc61c6c1128daf04da163408e811f0d3e0d7c701ce0309ca1bbc3b54d09858a1b2a683cd070b8a170467c8e5d1a113a6e0e08af88a4305240a78111021e390c290863f0d1a16c4242439b86420e6a736c5c5092a359200bc01701a2035c7368e2714b93a661df84129cdb005c0688e6d08062a72736c0691cda039457b80d11442073472384270afe07ba742c35b019a0e9a73dc481013539ce51d86c69cdf332c71d8be89cdb00fc113c0d11a65005e0f881f500ee089c00b84b5967e09f425a471383a61c4a00bc1f500ae0a7c03b8dad14ba09f440182690b7a1d547188db71be61c24112830b1cb6363453f81bd020604f438a8515081e12445778ecf077a0f1c00b803b15cd396e52e8e9f1cb629b2735c74b0efe0d2a733c3491195398e5ab8e3b164939761628e2d8962033a45ec1cd03de22f42ac81af0d860e0471686329cb700e404444b583521b746f4422780d212d40238e49044e2a7272acc2d1c762f1a724c1cd0e0512d60f881f500d212d454e80e7007e39246f4827b1bfa026c2af81ab0d860e141298257185a23dc49f88cb0c6a0d2434086bd128537a614f8de904d13926073807b1c92016c12b8c470cde19a4621806d189139260e98e49178d3936248864b019e0b146244e499c76094c61644b580d22fac25a4e47809203a414b819f012d12d651080e9039a12d40f34e438052043c18482209c8328b40588be89c770c44719cd310e4a3472716c2c5074d383e0d181a50d8d368e23f86c698df36a468e42d186b60e9a0f8c1f1183e03840348da3155a0b445a2827d030600cc6f842d180a603840da829f00ee0b4462c83b50092379c5ca8e2d04f638cc01b8c691c1e05fc04b80ed18ea31bc72286f50df61bf43f3873f0ece078425f82d29c1f0ed402980e11b22076c248873d1c1e38e66f78e449c1f01246378e0e9c67014c070829f00ee38dc03286f50df61bf40bf87e70e7e1d9c04b81e105a603b425f8c749c5b0a7c03b82cf03521d8c0028dda9bcf06d40c0803500c90b466f38b951c5e2f2c02380e105a209ec182876102fe1cac71b8e45006e31a46378c751c2b03b423e809a98df10ec2188c7918de384628885b71bf70f1c1fd4761808e04dc0968097013e00a407684df04410b46023805301c206d414f80771bf6373c002803704d231a43aa8dd71bde1d847148e4505a2124425e8e0f98ea03b47664dcf836a373a6fdc0e1060a05fc09b8dfb1c6e00dc2888c689bf70a7c07086fd0ece0eec1674de7836a060401a8dcf877601926d1c1f1183e03841cb8b450306368c1da825318b1368e13e829f00ee368c00281a89a9718f414d44b98112384413441f180d212e45a280d704fa07c45ca8185007202243828def1b5a38dc55641f1968a379c556803301ae09f40e6829f1bf603dc63a8d4b179604140a581f102fe02243828def1b9e019a0f8c04d03d6149c0f84d4b837a352c24b8c769bf700cc0f3817f1be302246eec7051bb737bc71b4dcf8a3e10c46374d75833e068436344b9897201a2650c4830d8d21a61e683cb0d19120e02482990906026a037c29900dd12e60e6804901d228d46be84b5833e0684363842780920a641d8809b0c7622f416688f48763012414c809b0c7624fa1cdcdfb029e043c1bc8337874e0b14193c6ab0d950c7635d8358826b04d40efc2990d8d04d607484b9013501a6034830b026a077c6504281830a36fa0efc281026a01a4185839b084e300c6438b4b184606fc1d78183063a0cdc0ef8ac1006601920efcb4b1846300c1938183075e035c15081bf04521d2c6cf873f0ebe077c36d8820864f16f412b8c950b82171464b8c8d0962376a18ecb4b18460ebc601818301ae28dc150830b04a62b0401988111a6a368c5e78b9b04f60174193831d020a013418281330a1a07fc346886904410e6e0348135084e300c1408b4b1c2a035c64381bf00ea0a8402b8dad1582)) (q (ReplayFast.packedGroup 6 0x1bdc37d8eab0fce1c6c39f8d1102be047408f81dd05ba0d8427185650f121f6429d4427884e32440768c0301ba01d4150805700f607341cd8bcf037a3b8c37a87e70eee325c2528c928eef124416280cf00c21d8664684a11925109e06e8c0300ea0a8402b8427184606d477186f51cca1f9a213c0dd180601d415080571cca0e6c5e781bd1ae50e6e07481cd03ce067c1cd41df81da069423f80988163109c0768ed9072e0d0c034838b1db6077c5178a930eee2dec0238e2f178a06dc0588a3e83bf109c0768edb1db201a40ef87611c5e011c0da80ed096628fc13d8097013605fc0d181a508fa120472080e1148a232251fc0e101da07d402b829f00ee09a440187551bae16f46f78db71c5238dc7228491000600dc20484d908fa2f7c6738e13102524fe01b8e36919328fc363476184aa01240ea80ed1dbe232413d8097013611fc240893f0355109e2138ed9072e01a43b08a9318263bc47764761884e03a47778ed900d21d840ef4a45806e1cac71b4a2d860a14440998029044216e43634761945a38bc02380d11dd22914778876102fe024c12a8bed0e5638dc7228037086233c47278cfc9de70f1c1fb476184f60c143b04a459c5e3ba413d804701a229145f483050ec205fc04981a3034a1cac71b80370d8e33bc2dc8221005a0fe2516ca2d1de2095476f4ef181a202dc05c829f0876388c7224eef802e2fe2774c1b501c207d402b829f00ee09a44018e890eaa375c2de8be91bde36dc71481031c8a204c24884090a2a109467c4a2d8df22ee2213ced9072e0d0c034838b1db6109c5178a930eee2dec51681a3034a3ba4776c255182d1dde0fa829f006a3b8c37a86f71b3e37dc38d8049044a36bc134826d0d3e09ec6f582e1012e0d8c0bf8787023a1ddc07f8316884f3b6c76c81df009209542134e89853e01dc1348de90eaa375c6f78e29097a3912213c0e11d123bb45238305145a068c0d284271c6e00dc363848319e13bb6464827b012e026c2af81a31dd3038418284271c8a38f421d8a45194233ba213c1f5053e1bd46cf822506160d642138ee78d1e1b1a744ce891dbf1be45de4e8983aa232413d8e889db73b640fa829f072e0d0c034838b002e2a4c5fc81cd03ce1c0c0bf819f16f60e6c01a8bc501fe3b8c37a86f71bee1c6c1368deb0239355615085c10cd235547504ed983e22ffa76bc497195d3b5628b81409d9b033c1628cb29cbb17042e28cb31cba32a26cac7e71b29399624b8c929c9b1f9c73241df802e07c403481df017202dc07380ed15ee03840da81f500ae0a7c03b84b5186f1c546c18e31186d077e03481f1002e39347658a21008e03840da81f500ae0a7c03b8ed515ee077c38a8e3104d202c613d80970136068c0d280b083bf3b5457b8a21008e28b40d181a51d9a124451081f5100637a42de864b15fa0b1433281df0d8e18ec04d4ed59442011c0fa8057053e01dc25a87150fce38c43df826904f6025c04d81a3034a1184363848315ce095457d866f086a132a766c27b0162026a765c0471a65390e0da87571bae369439f8e431c51341e6838bb89c9b06d40fa829f1c9a039c5368181020238641ad80b701720e9c18583211c6629fa75cc0b701720a7c62387389a1334241d34e4d83ea0a7c726826904f607540248e89812e026c2af81ab0d8624fe1c28e8911eb23d4166893e9d1318d42c8859d0441393607081b500ae0a7c03b87571bae369439f8e29080629b40c081011c8707740af85678aca2be225ac49715f10c761e38ece852f09ec04d401783e207d403b801701ba0a5c25a8297002e07c40348567017203dc0e680dd03ea0a7c18e8e431bca1bd46cf8df7044a09a4185827d1b1a398a6f2ce371c8a00cc7318b63020a10c46f2814a9c87073414f85b51c47311c37a431d839a037414f8c470dea38dc72285b5006638bc5928b631c6610ec182830b063a2d9a623c1f51b3e37dc61bc22504da0c2c16845b581ba3b8c71b80331631159e14b801703e201a42da81f5039a1d4c51380dd053e01342b38e631b1a0414199832b0616052c6988d830dfa38dc01b8b5b10d2146c288868d0b620fea2b3c1cd00ae01dc71781ef03ce2c940bf81bd020609545b388d71c8a1bd46d48eab0fce04f40af856716c9235e21d858116c5232606e81f5053e200c1348de90eaa17f471c48bd8b7a3b3c5af45b580d2073414b801703e207d43a98b190b6a0c2c6988d830dfa3b8a2dac2970b691d4e06e829f00ee09f40198e228b6b01a40e685b503de079c2ac81af0d860e1c1c08385117a0e9c13e82c516ae18cc47a88d7068a23222dac1cd03de079c2ac81af07020e141d38359058a148635086ca87630b4413642978a42005c06e81f100d216d414b8c2d1c762f1c0e983b101da310c082804902920c2c6988d830dfa38dc3a9803701263a2461b43b1985a38ec5e3810501ba0a7c0e9805d009228c403d81f50292052c1858333065634c43a38d831bae1bf41348e371c8a09ec01b809b186e11f44348c43005e10c40ff851918790a5e02b8e2f178e38cc1858e2f178e040c0de83050092037414f8077076202e405b80ed18860a5c0bf80930ea61bd46d48eab0fce04f40af856718891d4e71b8e45006e10ec61b8c470b6e14441ff42978ec21d4c14b8379074d0ec60248a31145a068c0d281df0136) (ReplayFast.packedGroup 6 0x76c6d7849106221d045e2876703a60b4c067864b058a3062182c139166201a45fc81cd0e0604e45988bf903e202c4604806917d62a4c723804901d207340fa82a116f63b8c37a8d9f1bee34c4134830b062209ec5e280970136068424281a1145e120475e413983e202c4034801702722d5c1da81b51cc6074c2d88a5d0df22c64026830502fe1592398c6fb0dfa1cfc3b38e8f03c116c65ab8e6303a60ed40da81d500860c140bf85651d810c165ab80e1076a0a8402b8d9103b61cf43a087391be61d9c6d782d30c962da41628c468273005c0f880b100d20e5c18281b501c207d403b85b1008e04e439883b5035209ec25e80b9016e03b43ec8ef10e56201c71b8e45006e10c445e81050296147c67d48bd97be2f947088bec8fb30ed40fa82a117d204140a48565061605fc6c944bd876a011c07082a100ae025c04d817f034606946c881db00ca124439e8741006e37bc6f987671c8a36bc16984090b7a12f43ec847d090223223ecccef1a4a33e2398c0e117a6074c0828731017203b4665872b1c8a10c40a5851f19811cc602381f50542015c3988ccb03be1f6404b809b0346120473947d9947601ba398c04701c201dc3988e88827316c402380e11c7604e405c80b701da332c7788ccf0e5638dc7228037086232ec7088cc08e570a8471141399c7604e42d88047036a03843ec8a3f04f6025c04d817f08fa1cac49f8cba8fb338ec09c81b500ee0a8402b8ccb1dd21cc613d809b08c21cc466645b1836a03840fa807700ae16c41da8d35035209ec02487d901da2ee45dd880781c215d475c81e08fb30ed404b809b02fe36440328d07006e11f45d545b18df22e92182cad5076a01240da8e3b14fe01740e9830502fe06045368565820a0524096830b05ee0c5e7358d30860b0ed403d80e10542015c6c881db09221cf43a08df30ece36bc169864b15fa0b1406780ed15f2125c57b40b180d202c41828c51180a31fc5a780750b6230940da80d504a62b340198317173e38bc2b28bd08ea7201c37d45b198fe07d46028075054e2d3c51c81cd04a62b340698033062e2e7c7178bd1037a040c2d8817f0336067425c827b009a28b465287d9054e10e403386f51b3e311c6d780bf018a02e472e45b1839a07d4153805703d6079c2c080b9017632b46578c47092e1bd46ea8d6500ce1ba42de8405077a1084654431786860c5a25cc03301a612e218bc185020200cc06981f500ea0a9c02b8eb11c6d0c16058806903e20a8418b80e1060a300c59881f504fa09a43aa8def04a62a4c1cdc0331c6d0c163a98305169600cc0c18dce860b0a840fa830500660e6a182c6f9163238bc18282550542038403a81b5164a040c45e803716b61be458c804d144e2d9c673817f0e56391421d843316c62d7c28884a9078e353420f813307f6146408485b10d19339e0268e06917b07d402b8e370dea36a46cf87e70dc6204c6d78491077a145420788bc8ea71d4c1298ac0991b11a404548f586160e9a403c73f0ee91f5636f81da8ea71f543a9825314ba29fc01c8e2f14d91f560fa82a100ae094c081807501c2297413e81831c8609a23a9c1f505420e6c1298a5c873703840c1831d84fa12e218bc1f1054202c4034831718062cc45fc81f504fa035c0e682690eaa38c46f7870904a62a4c0198067100e37a4261875301ee304a18bc1f1016201a400b8b4b1846094c5608033039a035c51b82a11c6e1bdc6f1871b062e2f3c1908e2f1ce2053c5cd8029003603f4088810f030a047404482f704f60d6435282210d1a164447a4317806638dc37a81cd00ea015c0de87e71cca324407b8e0483e32ffc0f88c4c816301a41cb80b118a2301463f8acd0736309418e831719591dd671f81da862f03b406d81b500ea0a9c0fa805700f60d0c1c58a451c6e1bd437b8eab1b3e37dc3f3871b1a6236bc136849105c21a7c6468bd1062e01740e98e2f0eea033c5cf87d5058a04040c0811f19661b8c0af84e5094a14ea646c0750acb040c2b24a4581da0a9c0fa8057006200dc652847d013609ec13488030eaa375c2de8def1c52349c72284091951159615381f500ae38dc37a8da91b3e1f9c371813d1da636ba18ec0db036a0c745e88e2f173e109e01a81b500ea109a18ec10300ea159401b8ca5063a1bd4722843b0fb30954658431d854e015c6d48d9f0fce04f46d78491092a14542de831d1951159615381f500ae38dc37a8da91b3e1f9c371813d1b5e124424a83bd0a2a29121cdcc0518fe0e6c7248bd1173e00d42b246ed827a351c376456580ea06f42b28103054e07d4719830b0fb129162de8ed08fb3073451c8ee102fe067c70c8e850eed1e7625484d68eef03a46e84565995a109e06f82a700ae38dc37a8ed70fcd02c61cb8069016231346018ac100ae0a8403a80dd084e2e6c7178bcf037a040c2b28c910eee35023c4c1a30d8d1dde182804703be38bc5e780dd0542015c51b87770dea1bdc6d487e70f3a04f43c481f3002a001403780ed01360884230847d0b42322421c83ec8f1314542488d9f00ae3a842de840f191a3b3c69383bd191200dc3714777808e391471e84331912394464645659c5e2f3c60181bd008e01d473287e70dea38dc7228037087610c46448c951c223232213c0dd180601d415080570716040401a8427184606d40c08ee30dea)))) (q (q (q (ReplayFast.packedGroup 6 0xd746ec826d03ba1d5c6eb8da51c52159c0b04565802e100c5ac8b3f0aca09645ab476185ae09ac0fa806915c229744148e35020229fc53681cb1b990cce6f9833285af005c13582a703ea01dc02b817f05ae1ddc4038a2115c2297454e835d0ec206041368293052a29b46eb80471c52026457c84971b462bda403c2a703ea100c5ac835d04da1d546f982591d8a34c216bc2d702fe09ac15381f500ee015c4038ae114ba0d740df807b04da1d546eb8db71c520f742488a7f117b0174752480784d60a9c0fa8017100e2d641ae826d0eaa36dc1ee8d3f1649201e15381f51bfa09ec13487551b6e37cc69f82590ea61f667568d308ea72f640d48cb48c9706fc0de8bd885af05fc00b87530c96297416b87608c97192c6b08ec08c9705fc3254777837e06d4619476182fe37f404b8a9d008e060453647538192079a325c2d71bf909ae00b8bff00d22ab43258b4504d61d840698777183e06d43a9839a8eef005c034864b168a09ac5ff8aad01ea1d8415b80d300660e6c37b8de3016202221cdc0d307351d860bf8183183e1cb607a85ae8e570aac6ea426b80d22ab43258b4501a631345ff8c630df22ffc6268069155a192c5a280d30066005c1358e368e1314dc0b2426b8306307c07a8c63037e0d7415480d300a601d437a8df70fce09ac13d82d9057231ec2528c768c97005c075807b00d22ab45ff8c4d146a192c60f80db0b6a1be463182b70e1200dc01a8c69172a22b4241c4831c1d1c2606d81b500a601d471b86f50df637bc6d48eab0e7e07743848bcb0206204c0af856318ed1c2602e81d3019e12446ea82ab18f601b46f08c748df319b437a8e3700060014414466d86ba0aa47558df70cda0044136464b802e01a46268bff0c961be46318703856e03ac14782d88df303ac55688ad03322e5408080350cda1cbc6f78049051e38dc035809b01be31d423e825118d210e463c46f3849a005a336c35d037e0572325c0170b6b05fc45645af839a079a2b2c2a906ba0eac25e44bf8b2a18d225ec1b51db9109e1df8410833f14540a540b184f60b62034c24f002f005c602807518fe314415380570162327403484bd159a38ec5e881d3033e30940da80db084e2d3c01981831c6e1bd437b86fb0fce378c39f8c470922022c0ee80b908c215c425b84d71959109e06d81b503a601d41538057097e03b46568427173e04140a4830b1dae37d225fc07b01b606d40e9805d00ea0a9c02b8565195212fc3f386f51c6e391452284311959159603d80db036a01d415380570b5e32b4522806d1c6e32cc37a85650fcd16be06d81b503a601d41538057084e3b5c5cf8715020a360c698830b0a3e05420cfcc7f1c762f4415385af01a2029c06f80d3195a2d3c03d806d1966067c65485c71b5e1d3c4068658833f074c51c84a90eee067c0f345af83ea01d402b85af169e00cc71b86f50dee367c6f1871b1a620c2c6c68b9f02020614371811f01160ef427f846107c232942d8c05107ed16be0e9805d03ea0a9c02b8caf01d201ec03a81c10b5e12442528ecc8b5f38a43f38dd70dea09a471b827b006a38045cf4565894a32ba036c1d300ba01b225ec0171b5a309463f80b100d212f406880d508062d3a25fc49109463b3225ecc9d18a2301471d8bd103a630940da81f500ea0a9c0218d33017603cc6568257196212e47368ca88973147c242c14b0056107a199c30b1a610a5e0ee808b03e3378c39d413590d20fea00bc1f10162005c6428c03026a308c0da83b506662b0414b8b4b068f00cc0c18064852f015c150807501c206d41da83471922012414b43479926125c6c7429781c203b41a3817f03b601943a080370ece3224167847d052d0d1e0768097013209ec23e82cf19121d8c01b8dda866732141998c031846038415083b5036a060c0ed87410ece0b4c12b866c86670e5c5a541a98622347209ac017026a034406b80dd1696100c560413580d207c40588017180636b409a8b4b03520704649431d9d42005420941a9990a2b040198e370dea0a8475a8bcf039a01d402b87e70352006c18e814a8353015c1508075190a2b040198e370dea1f9c2488d9f1d6a2f3c0e681a9045216f418e814b00563b3c3b0431d9926128439641a9958200cc71b86fd0ece1bdc38d8c85061605246c680fd173606140d4811c826b005c0f88c03016236b409a8068860b0ccc195868c83430f143cd4135839a0a846428ac11d6a2f3c0248a371b8a1c0c77086f50dee1bf45cd817f033e06846cf871b0ece040401a811d05ee06a411281f3026906a617b830b068a0d1c74685ae82731c74382401783e207d4150813904fa09a43aa8df31bde035c04180770162005c60481a91a620ed4185831117f22f146c68b7b0b6a00e45498e1b0639005e0f881f5054204e413e82691c621c243ab873f01ae01dc02b80b1002e06d40c181dd0e2a12e40ed808f0ae212441da8461096e2b5466580f309ad04e60f880b1027230245988069060a12140dd8c14890b03841da804903ea01dc0d4827b090a2a4c25f8b7b097a02e405b80ed18263bc43958c171c6e391401b8431181a384460844bf81c20a8402b80351dc6019437a86fb0dfa05fc3f3873f0ece025c0f082d301da12fc609448583ea038403b83b5035209ec03d82a100ae016c0738dfd0de605fc6f98d911b26) (ReplayFast.packedGroup 6 0x69461182f91c6e00dc6508c8885f306d403a80570dea1bec6f78da90e7e06a40ee8bcf07c212446ea82af192e01b413fcc910aea324a0fccc0302fe22b40fc8b4a82c70934642838b18060b1c08080351c6e1bd437b8eab1bc61c6c19f811d023e0be43818b4b011209fc3ad87850fa60d840ae81630382138c29d433f82fe06144568b4a83f3060c3968c2283ef066c0588c0304d6005c37981f704a232520fbcc87190a0c340df81f7173607e45a580331c6e1bec3bf83ad0d6e0d420fcc2ad061a0a3c4568e0102fe308c1d5806503b6001419f873c83ef0ab41868eb5179e06fc03a8057058e040401a8e370dea1bdc7558d9f0fce378c38d8225045212440fc81f70b82170c64b82b9068e2d2c0c2815f0112047c271827f0eba19da1a3c05d00f603ac45680cf02fe072c61183ab00c9066e0588017049e2b020aac4b1084102c61358017016205540cd8347166200cc15b82a71c6e1bd46cf8d31049a30241888bc503a6311a1a3c0eb033628bc1268c09068e103437a8e37006e00d44568c0d09062dea206c1b3056e0e461538c46868f03ac03d82b7068e1bd471b8e45006200dc147809b181a11f4609843b04a2305a1a3c2a700ee015c6cf87e71a62124418883e11789066e1a381c1036a3114381819a868f0e4415b82a700ee015c126840d068e02dc07c858d006600d45b18b191bca2d9437a864b892e1f9a2c6c2a71c4638da1a3c24d054e0adc03b80570b1a1bd46cf87e71a621244185834703a60f842dac0230291102636d8894868f0a9c2c686fb0e7e398c2048347030638fa2c6ce371c8a00dc0198b5b1cc61396272825116cd1396219843b16be2d8c25bc3c70a3e1d22206c3910337093415b82a701ea073462386f51c6e00cc01a8e63144e066c58c4409978e3ad461643e180ba074c067439187221bd415381f51bee09a413d80eb078b0adc16c43919c6e39140188037006a093407582b7115a0a3c128809b0abe0f140d1839119e2291c650439180f610ec1c882a71c8239bc75a847d19750f165de8bab087628aa1c8c05d03a619b20aac0b102aa005c135839118162cc40198e370dea367c698830d049a30221c8cc0b078a06e45fc83910dea38dc01a88ad03322dea1c8c2a703ea367c6fb8d31072209b21e2cc0b078a2fe407582a703ea093460483ab061a34c43a3874b1b06375c39f86fd04d2076c71b827b02fe00c404b43c581d6302c1538e75178a072c69e819916f600d471b86f51b3e34c4185835f829e058635586ce82ab02c413582a700ee015c00b815501d603d407c877702c22d6466f80331c6e1bd43f3849719c10a06019843708d2019c0d0ce25011505863bb82a703ea0d74204826c82b32c941408b6c82ab02c413582a703ea01dc02b801702c206840df8777081a2d640198e370dea1bdc6cf8df71bc61c6c6988daf04da0c2c34f835f02aa05646c6808b0dc62e9c23083bd0b1a047c27f84e507c21e6c66b83c500a20ff42e285b719c510360df8777054e07d403b8057058e020c1478e01174e040401a8e370dea1bdc6cf8df70dc61c6c6988daf04da09a42c6869f06be055408f84e50dde1d6c14141a1802e09ac0588161054e07d403b8057081a1024136835d06be2d640198e370dea1bdc37d8d9f0fce378c38d873f1a6236bc248830b0d3e06845d38d8d1866060c04581dd08c215c425b84db19bd068675581a088130a9c03b80570eaa375c6f78df31c5238dc7228daf092200dc01984090b7a2d6c6928b5e896b0ae416c440d802e09ac058840d02c20a3c25a8c33049a32d42da8ba7008e025c0bf83b9054e01dc02b81db00ca1cf439c80371bde37cc3f38cd71c8a36bc24884090b7a349466d45b58202379c01a81811c6e1bd437b8d9f0e3634c41a2811c89d318ec31a44b580f60174153807700ae072c7008ba7006a38dc37a87e70922033c15c8ce5094a3382206c5b50df1068608081850dc6057c045811f0b1a103427483e10341058615381f5096a2f641ae86f904da05fc3aa8def1c6e00cc0b044b5854e3ad43258d8b0626093465a4161915a2c92058c26b002e058405883b28523197436540b1856e02c405b80f101ea03e454e8af7036a12d42b240b1849e02c454e81b5127e29fc0e9805d0fb102c615382b7049e24fc53f81d3188e01745168a210162066e0e982b703de079c2ac819b0d8e0a4416c40b18e020adc0588e5a945b0adc03d80cf09223a6c2b2493f849a38ec56a48c9839a12f674884bc900f16442dd47d9856e19b401181d3056e0a9c0fa8149061634c43a38dd70ec302c4134466d819e12442b24567803234ca2b2c2a703ea01dc02b8c36897b073415b82a703ea06f40818e1906b60e9c1858e3282c309ac15381f500ee015c00b816101e203ac07a80f915262b8454e8a5d0eee2bdc1ae81831bb23864136866d03ba000c6eb87011c5212dc0454161802e05841d9c24f15250cce07f813b0e4e360c698416184d60a9c00b8161066615941278ae1153a0d741d984bc8acb060c1278a9c86670a9c0fa82d7049e2b841ae82811c6a09b45368a7f0eaa0ccc6c642d7854e07d40bf82d715c20d7413687551b6e0f7469e8a7e85af0b5c12c8cb51c7634fc5ec42d7854e07d41ae826d0eaa37cc69f82590fb1058613582a703ea01dc02b82d70ec21ddc2b28ae1153a)) (q (ReplayFast.packedGroup 6 0x1c525d3c93f070e02625d2c5c708292e7e08187a69737116422f855114412e5603c849d0fcd2e2e15681c71ba92dee06b80e1149d2db6075828901352da60e88b6786e205d25b2c0f516c7073406744738aae11cc3634b5f896210925adc4a909b12d66159828516af07f41384a9d839a2a724fbc6050c0227da4f8c5fb0bfe17dc4f8480389e6200a2d4c5890b512d3e0288134968b11942318b1493131b744c44b3f8a761042598c4b10d952c9607b80e916350f4e1e986cb0bb6108257ec03308ca022a57dc53908892be62f2823695ef07346844ad5837a040c0ae4a9d856e0e9a549c6190ca929fe03f82bd019d29b631d8630948f154c0d74a4581fe040c5834a3f822635b23d3c0550f4d28f6028802e94771ac434642cf853e0b3c6de8e1e9473128c2df8412946f19ac1694a35839e04340a847ed895a1fb2518c2e3070a0c22517c1d106e20af41d34a2d86e21d62515c52707ed1e5e3cb87e8944f161c6c24a2189e6151209bc10702e904c609b801b0261200615f828a8fdb0f3c21043ff8b461fb440043f587ea007c1ff493f81da026a46bc3c907ed23261728378915b13b428947cb8d661492103c2071c151e1e3e58786911b164431748658aa2114c2a148298aa6200e0b785448fb313b42a1479b8d06150a3c9c37f0d8d1e3e0f281e3019d1e2616286648eef223436e88648ec309bc318475b895e19923aac6ab0da51d4e02b87ab1ba6360c6ea800d1d411d4603d80e9019d1cb62a885488e070f1c20f46f980960262379cde30f491ba602a8517103235240a046b79b521c0233bc2a3075e0e4a336c03701ba10e403345c38b2a18ba2c6c559036115fe01b842d0adb104c29dce9500cd139601f8098897b0ae4241c4ab0cc910362798542880b073c086817487bf190c24643dd861e04ea0f8c08903e207721d9c1cf02910d1e279854d0a850cfe08381c9031605d2199c6391dc90b5e0ba8179022a150a14ac59d0ea109ae1358497094233e2135cd05092a33ea134c5db0bc21a32113c5bd0849077e02681328337157436341598d5a1b2a058c3d307a21a32050c7ad082101ae03b82a91b3101a603b82a906ba37e200bc0170162034403580691582036c06f80d3184632445a58a3705ad01ae05880a3014a034413580170336036c06f80d3014228bc5fc8c13166201ac5bd80471c02066413f82930afe07aa035c07b006a056415b81cd102a311c60886f500d610b4606847d02c7160426a4159981605641138bc482b30c4c19940a18162066c06980db0142029c05180a501a209ac00b8163167e05640ef8b5904d2073473181051b1a052c18581ef0a2a34c42b8874b16ca1f842b64269839a38bc25e8b2483bf07d41ae826d0eaa36dc6f983dd068e2c920accb19020205645ac81cd056e00d40fa8057188e1bd438c806b03be398c2d7817f1c32047c1ad83a7061634c43a386e707be13945ad41df839a096c5b388d703dd05660fa835d105209b40bf87551b6e0f7469e815882c702c40cd80df01b60344135801700f6058c0238269056e0cfc5188c4303be09fc1268e5503a601b440a8c49081a30f2134c163008e02c40cd80df01b609ac05280d1002e09a45188c4303be09fc3c488ac84d307d4700819904f60a5414982690eaa36dc6f98d31061636341d984051d5a1d4a202c1eb1d8615fa1d9ccdf07ba2fa20b1c0170e06058a0fbc86907ed058e058819b01be036c13581f50142029402b816318662e2c621835d020200d413687551bde37cc37483bd00d636bc20285bd03f230f20b1c0b1033609ac00b80d1014a037c0fb8163044f072c6e3416381a2029406f81f70142058c0808035044e28f416bc8ad009209fc6ba422783ea015c1ae826d0eaa37bc6db8df30dd201ac1ee8daf077a10142de8be503f312a42104163974e058c5b641f783ea337c5dc835d020209b4414875502fe36dc1ee8d3d17d1066e00b83b3016209ac00b819b03f20b5c11380d114ba035454e848315aa0adc0fa8e3b14fe07dc6c644839c5e232453f43ad826615740d642d783f20b5c1268ad51442011c03d82b701a238ec53f81d3075a2a740718af703be09fc036881515fa2bbc206c5c7100609ec3c48096875b074c6e6433f839a373213fc2951cf507e615b81f501460294381824f14da3a7c52e810101aa386454e835b039a0e9c0fbc30b0976029406887550ec1066e058819b03f207dc1138a5d01aa2a72113c041044d07de0fc819b04d607d405880a5002e0b5c5708a9d06ba09b43ab879303ee09fc56a41f783ea2b841ae826d0eaa37cc0fb81051a6236bc185814d067e096c57d433f8b8a3baa0fcc19b002e09ac05880a5067e093c0fc43479a620c2c6c6433f83ea029412c8ae103ee0d746c6826d06161e3a16bc0d11d9509fe1d5830d1a85066e13581f5002e02c406880a50336093c5708dbf14d907de0fa8ae114fe0d741ee8e0d04d9066e0cd82d703ea07dc1ae826d0eaa37cc698830d1d6d07e60fa8ae115aa0d741868db28337066c12c8a6d03022a720fbcba7030230ca0cdc17f1a7a09645708a7f02c70c4c71940b18162005c135819b03ee300c0b18b4b006638dc0fc86f71bc6022413d86fb0e7e0be461181b503ba0f1407c827e85f30adc696416383f2058c5cd824d190a0adc6018a3700f603ac45681990346) (ReplayFast.packedGroup 6 0x1dc2688c02f05e6343627b868c9a0f13dc0a287ca9a0b046c44e4cfd81ca3932509c6790d8d278e20585c893a70f9c27049818dba1b7c4c04987930e1b7c36e8a12930f274c36d89e292f325e436e898699f7072406742ff85fe142267cc203057609e2678c0b9016e09e4014817499df1a8436743d38a3a0f4a3a2c0510e8907c606a81f080d706fc0354069837e01a2674c0571b010a5e06a82969807037c6014915854624523dec3e50f7928de0728a369717015c5c54cdf81c23682374c1c50dd1332e1508e2a97b31a2466549f3896627ca574c43315d120063618800900b07044024ba58d262f624fbc4a3174917de2fb89f6991b03646464b65856e2d921eec1c307b90a0606c828084cf0aa4133482381c6208a410c0e11041207e24d881e9033016440c48178066205a650c55319bd03ae0758ca098a300e46284b2b8aae2caa667c1cb02952fbe0868bee96f703745bd4af985862be25d3c0ed174d200e2a98802876704341d9427f81da09fa647c2e5199d223631c888c85170af41454c8b8c523432561cc8f191610b45614ce788b6116427683c90a2533962e3856c99c71bec39f8ce18aee077266fc16f0a8d336e175833899af184460c4ccf86fa0dca666c7110002003c59f4ccb86ea0dec1bf8d0c99831a242f74cbd85ca0df41ba46e5895e0afc31586648adb15b4372469983ea1a6265dc939197324341f4891a93f3180c2fe8607143127ce2188c6893e30de41428d5c8c0317d4301860113f127be4f989f113dd32be0198cae89cb039c2724cb589da15122ccc599005d32ce1e387489963174c0aa4bb384062eca657c0d31be132b60ac83a6995318ec2cd84510c5d32960fd823699430a240258096993b01146994beb8b8e2faa64bc42915fd32560c680989927138c281429780720a5a648c17f16d132262bd86c685170da41454c87836e03843d34c859c3e38c45dc4c7f861628ba63dc57b09b931e62c084d698ef071463ac517027931a6634843708723402634cce9087633b2631c0db1c6d31460c380d501152a7e38e872e852f061c14b41398072035409c428795322a7c2148a9a818b031405a8286950310a45404ae9885e2ba2626c3131021312637a8e368ee3163c2dd46f18ad21f9439446b98de2133217fc7d10ee20bfa1b0c3610d71311e34586850a49311606e82a10fce1e9c37a80031c6d30f60fa8d64986f0a9c6d74c33874e2b7a143c28705b130be617843118552fde61a843118712ba62158ae88be30ab473a45ed8be21a042f64b3d885a32f209cc18702712cbe5978bf7030a2cf2597c18703022cba5cfc3c308892a160de8b9e949f293c5318a4903062982527cc33149e06145424c33830e06045264139811604e408f4c2d984a2b4a608c355182115b600a80050ad930361c08c0c984b10c421b8cb8984710c421b8ba8983f29ac2148a688de71bcc0454c198d421af260bc6410d8d15fe1df857e982b08ac392814098270d5c0994c118d4e1af2606c55302de06aa605c37d0d8d30262a986c6964f2c9c7054c058b1e17ba601c6fb0f5210c473c841097ff18ac31685e88cef06e433b4bf985423592372c6e51d412fce13c827305d62fc61bf837497df073c73f4bed8aa606c25f5c2af1d41277e6be87c09133031c2104349916222741a488989363032c05d81ee93170f2422b4971820206140af491587520b4a436c3811a31201629c81648ffb06f408181408faf01540e287148f1713d434dc3d70d191a66153822a8d2f070c0a04675895e189c1eb84588ce71e3c5e7461d8ffa1f5a1b0c6970d321a6c33a86730dae1b5436c861d100a1e2c4ea89c106c205841c589cb13161534510839d02a60d8c4cc436182c20c9c162838b10da277c437898b0cc2196c1d2839d019e278c4cc836106c609840a9815712e2254c1c380910ab21e3c0d6461d93aa270448a8161064e0b14323886d13be21bc4c586610cb60e941ce80cf13c6266430d861d088210fc13089b112e2155c26980950c86122a48ac3270c8e277c4e5865b068e278c21f861a918b2314454811b12292fa602e814b0046033a5f2c8b5010e226a5efc6a90d952f662758bd38d661a325e8c3e70b12168a5e7c5590b052f2e27985430fda1492400c5910666200431747bd8bf2161c2d1846b0f7a1fc246bc5bb00a2235a1ffc58907fe186a3fac5890fd21fd430d4bc780363aa25e2c04b013d12fe040807f097d2f0e5528c55085a315a5c0cc4b18b218646304b738d461af2595c08100fe0ccc03d8027003218ec5954b718f9e140a59bc54d166d2cae1fd848c910b2c8c595835d11091db63f7876c85fb0b6c17e488580f601f44428b2a96d716242d24b37810201f42a34b2380fe2dcc5918183030a2e02591cb7300f601fc5868181166d20f6040807d0a9e2c8a417c82d105e046c41e461f8b120984220861e964f1dc43e843ad80f6008c00c807d075a069a591c4ed0a912216442831316d62f0c0c38b228b6b02f42da45cb8b961a32442c07b00fa2fbc5b88187164d10262048884970b1fbc2d14b7380f601fc03e8b2917e2061c5b94b3989e6152a595c07b00fa2cac5e28b85030a2ce2595cb2b17e52dd626e848a9667061c0c08b3296572dd40c38b2a978b06040c18b129777362409d420b8096026a104c20904161a325dcc077053e))) (q (q (ReplayFast.packedGroup 6 0x1fc04083329e8f15d40dd81e092f71b544bd4f4581fe071409e46f382fe1bca789c47101da3c4a6bbc47d0df11bce06c8edd08ca1bca601c0df180532de0728d7697af317c5eb8313196d066e349838703352e963498339067a074c7248ba502953d0e10482729e83196c2f4409f808e027a79fc0ef03d13cf632d85208c9317f43244f3b80a6015402c8a7c9e73014c06e829f1d393cde36086c303593cd6349854f0d8d361e07f81b71b0d3cce2a6855902ed36466c883789e63041c08585449e5f15742894f2d8d2a1a32795c5c51e0933962518ce49e53034c0334bf5857e09e259dc4a908492cb6596818503022cea596cb2d030e2fd25bccb79162d3c9e5bb8183170d2de65c4818316f13c9601383f8811300cc0444f23820604f2790c20904e13c7e0e8837105ad3c76579853915dd3c6e5df8431176d3c665e08517176d3c5e10487589e2b11b47874f13894e1362788c6c708f603e426c4f0f816e032c26c4de1894e3782786c1751e13006c7844b2980ee01d45944f0b9b3a1cea6bbc2a51aed3c2601583f89d0f06dc743813a8f430a7c169470b8f421c2a4b6c6410b75255e4ab860312d939b60868e6c9e0f12b41e78ece9e0b1d4c2098f03801e3c0600a8d649db318e476c4eff894a1962396c4530e593bf62a685449df704140a64ef983a6053a77bc2c319493bd602882209de304a45184eef88aa150a776c6c50b053bae0288e2c9dd3171c2e08cc69b73072403e80f71b713b960e48174811f0f0c24d805900f206f438b8e290f72375c6f184451c3e055c0474ee3832205da72fc0531cbd3b8601a81010302036c0af8e8500cd3b7e03f82bb019d3b7624d83c308213b6e08081b502bd3b560e28ed49db316443184cb58a9e32d276bc38b0d9d3b4e06e80668ec316543b04ed18d0620a2766c62b08b138860ab8e2099eb10b467a4ecb86ae3062762c517167d1d8631e87609d830afc1048bf2946f0a9451b4ccb8622332a0b6c55302d939ae1be8e6a9b630414667448980aa36c2243c4890d82121a75ec2a30e2a1d9c48a4eb9836e3972601c437006e019a3a5c74b0df638dc0028ea0967f300c2188d471026004c0018b3e950b01d45424eb7808635ba75ac54d0b053ac60278d5f025d3ab635086cb058a33ba754c6a90cc61b32752c04f07ed3a7e1748308932303dc6ff498993122642226c44d0a853a6e03d808109193a4603e80810a913a3e19d823b06813a3624e8539173d38be03d80b3017a38ba744c6830d0a045a742cd9d0ded39ee2f1868c9ceb07246b64e73836206b408381de9cdf013c0994e63839a069a1f8c3f109de144a686c6af1a1938b60408e628a071a0c281416d82da38b226bc0b709ad39b60e7814a991b00ec6464e6b85ca0c22732c1d11ad9398e1e4802e9cbb03fc09e426b893a09aa72dc1fb1cab0cf419c81d3029532066408ab9085a320a728c51715092f4e1718bd299572b3c653842d195530be6178a969c9f05a42a24e4d806a019a724c33d1c8f04443464e43885e10ec5694e418d66343270ac123005d327e17382e9005d31160258e1495072a0c28b8af49863015c6224bd598ba2b6464f8bd5102230c271fc6b309ee0bbc3464ccd80b233320a3c1470f9538ee2ac8ee69c6b0424085868c9c6718f43634e318aa6150a717c1ef034d01a60fa80689c5b13ec2a24e2b8ab21b1a5f0c4f908b12f7647c86dd128529ee5f08a7b08622f72712c66b0d71388e1e384228b13162430d4e1b8bf2287270cc6d51a5b1b6447b4d13871605824f1c01902663802324c64913c51d762958df686eb34b464942838eba0a0a0b3c3810742059c1ba461d89a6134406745a98c3a344a2ccc5a905f5165e2cb85988e871f1c3a147f3873a1ab43f94e13841a08640174dc781621492642c7990e011db614f8c848b531db42d44d2d9a5a16a26d7c3571b5d336e74e87e10ad11fce1758dc719b51d763ae87f29c23018471644fd805a13f2647c39f1ad60afc6474e0f81623b3a706c3e9192634b42d54e07808e04ca26bc0cb09ad13d627a8d3e8f770acc1b9450389e63742235c4e307c61304220850308d61eec3e6453d89c614f2702c1ab035e03a404d4a3b8d22163c51d4b7580f6020405980c116e9116e22d82f3895e1482178c2f105e600ba700c07d00f606ba6fcc5290dad37de6f486df0db623da50aca15091937c615982729bd324cc36e88ee9bcf1ad436b4d87823e361c0ee4de587e637861e484589bb3183c5b94dd18bde17ac6e7c4b1083d21b6348863f10d9373630886bc99ff0bac1ce837488bb0f2422e4cf3808e025a57fccf319fe10b457f4a198b1628626e3cbb306e537161bc8375057a09ca6dfc54f09da014402685129b7b1a142f74db385d60dea5b8c3e717a22dc43f84daf8be630626d1c0e9012d368628b8b1c9b33168c6c0cd810fe11bbe16d869f0ddd364e3fd8dd49b2315043464d8f85b60d1417d469b8092027a1eac3d50d35361625780ce9b031f3c284459f87ae167a6bec4fb02e615126bac4a708b135ce1ce8d698d5a1b3a6a0c3cf095a116269fc6ab0d1924c60ec8930942b117c253848e93ab041c09643659ad20d9236bc6d70dba1b6436f8a148daf34fc36b86d513a934fe4f386db13ad34f6015801f026534d627a802e9a5b1f3c3f84d19839e04340bb47718c1e) (ReplayFast.packedGroup 6 0x1e42498e768c1b1d7c51b866b054a16fc24a860d1012195a306c66b0b7e10bc3fd86d90c191d7e2df82a50cd612543af87b10cad217658782a50cd61254072843110ba2c7c43086fd8f561bf473c8a3890c316fc42fc7e30cad217615280e50862339411f8b0a90a321445848e7110b7043442ccb0710ab070458e4851836a0ecc583484f97d62c5a103c2071c1121361b483870eb117461478c448b9717442e54091870e02440d848499ae20134097483b8a3a1464346482f81b6076a304c37f0c1120ae291868c8ee722e444b811b11651db62a98e4e8ed7074408b47579c2e132a377c2ab15251a7e00984108c1335440e883728b6b1a341b686348acf044c0ba444381e63582204c43108522bb21c6c8d707e90dee09483850aba380218ac07b00fa291a164c63f0ab60fcc74d407180e21b6436a886e83db1994365407180e20b24204407180e2009c0118019004a22642f986a30d7a0b2403880b303da006405e80c1004e107c0f7807b00fa069c0118529182507b6060802700e2107c29482c906f602f405981ed0d4603042f984dd062a0064011812f016634cc03d807d105e0e342218b1b16fa36d45c64443887620ea1c6c07b00fa29845318a4914ca29bc0c1866f10910dee2f9824d18310dde21d843917590c561ab86bc811f01ec03e81a7011d0bee36e86df11050b2603880c1004e223c295841e84cb190c68d407180e209946d7807104363d4a132c07104ca17cc765889084cb01c42f9888f06ae2dca131c6850d1217a2038c07104c621c4038888904c717cc05f80bd04c609941d6838118220b2216dc0bf017a0b261d38cee84cb17cc60880bd016607bc1328cee84cf17cc2198c6884cb156405f80bd00460e9c1c0852d13c5098e05e80b303ce0064011812d00f601f44168085086620ea047cb23105901c604780710be6304444888950bfa21e2038c0b3017e098c16c807084c7085c1334071897e01c2042cb2f16f101c61338217010a023c42b826306b602fc01282371e9202f40408071004601fc03e814910f60b6c42782fb04ca2b2c5668ab715162a8c53b849b054e07d40de8d6484cb3cec1338f490b420204038807f00fa0b2413e82cd04ca2a245608a750c1206f424d8d9285f7020403d807100fe01f45298a5d14b6293452a8a51149607d424d81bd17f10b6e03d82fb05b6296c2e28a5085f72b2c2e28aa285b7030405f82650b7e17143328ab484cb3cec040807f00fa2bbc55f8a91155629f415381f504fa06f408188511c3e1db43ab84431b4a0592131c08f010a0e2c133807b00fe17cc43b887110be21544338c1905b61a7c1a18217109a0bec3b58773062a171455f8a5b04fa2b2a047c2670be6098c42c808f10e1098e13385f30b1e1aa42f78889011f08ec60c408584ce3d24040807b00e201fc03e85f3097e21cc4158861112621c41bb837b0b6a218c43a838d151a2aec52c8ae1158e29e4131826104ca035c24d83c3037a040c0478e9d1b2e11046d2808502bd0dee43888611e9201ec03f887710b6159c42e8853068a08ec55c8a5704fa2b121bbc2671e92224c4388861017e01fc012807d112208dc2c5888710c621dc1bd837710ba1a2c3628e911102363c3b586ef09ce058443f488790ea0e342e28aa690e7099c2f988731ad63d2406080bf0cc921d603f807d157e221c54848738b1e1a8c2f7823b0d7921662c786a90bdd099e25f826690af02fc05e83a68dcf1a1466045678bda01fc03e837b17b236f225fc0b30acd099e13384bf0dce3d4c2f98c108dcf17cc608889084cf12fc13386e70b8a21d2373c0bf004a08dc05e80230dce052453946e7817e009411b8ab100fa2a1c0de8081155a0f0c24d80270032145c29c856f0fbe1f746e987b308221114215846107f22aa22ccc18303b912fe2de82670be61aa425f887310ae33bc4458893112a180c37388c910c2222c17b887110b2216c1a28598919308d42f7868906711b9e25f889311160bdc35485bd018202fc05e80b3068621c442c885b0b3208d42f78689068205845f4459990c60164040807b00e201fc03e886105b616d41c68a5915c22a3453c8abb09360f0c081826508261e94373803b0b31216e03f807d1d7d216600c80250441215e2f988c918320d5c42c885b0c06215a464c89310ba21c452f83531191297e03e8cbd10c601fc430838d157609841098852919302fc05985f3046a084c16c825e911f21c4444c6dd112921f63c28e0890ef01fc03e837d119121ce2f98877183221ca43bc87710e5206640c8e93100921ee05e807b10f629545bd80e51b92297a43dc0d701b203545678dc9152921de2f986a9047617bc34480bf017a006403f802500fa0d5c1aa83a71aa20882439c88b112a180c43c44bf8d5216547a04267810201f45778a9110e6099c445887b0d8212fc4498f1d110220f42a8887710f9221e1ae8ade90f701f45488081110d21de43d8f51111d099e2f986a30d7a1a8c2f9835706aa08ec2de807d152201fc55f80bf017a00640128aab0bde07d461b86890e8e375c110827b1aa2099c619487390ea222443985f510ed22262fc85fd11113d4e44585f511293d46013801910f60ff4220883d1101223e1f48ae4910f151c78e888090eb221c43a8603111d3d3e3f681f909153d36016802b05e93d2e31f85ba9e93)) (q (ReplayFast.packedGroup 6 0x4458f81b30be20374061c251161d004600880db1cc22c22008c01108362c2c0d980c3162e17142198f05055a2c4c63a81719b123912061c171163201e420d8b0b163a00440d980cb018602f45128c6916421f6c71e8e37162a00c40028703078e349c35785190b7a176c3468d6517f20bc41538a51961e2d6458647db80f2106c58581b3019602dc37a8def0fb62e2c58981d1160e137429c85710ad505c61e7841b161617cc06580c9144a1fb438f8d4d0b7a3c5458a80370872019c37a8d9f186e2c345288d59173613cc0b88a77841209e2528c5950c5617aa008c0cb016e2c7424e8b19002210e458a84d788da1362008cab11642029c58e84a1162e004437a849d16320f3c0338031006e2c5438f846d1456135a008cd9f1d5636a4057841b161629dc2de8c371d4208a458681f300222dcc5828313162607345848b1d1026127428a8a5096e706cc06580c9039e2c1c58e849d16320f3c315870984f2117c1ad870894ef2c74399c49d0fda2c6220dc1b31b2e36a43998b0f04860904524841b1622363c5898b1d0df61cfc53b8b0901b60eac0f08b730ae22c6c566c0cb016e137253bc1cb159a346a399c73314b7038406e8765961236b452447338eca29da20dcd971b52106c0d981d303a231d45828a45162e1ccc09e8b21182a2be23b2c765076a0ea458481cd16251d960d98a5b0ec61d946f7873f1b1e29246d68b0903c215c46d68b09019602dc58e85751b25296e20d8a5b162e07ec11f8af9163e35545904a5b847a29246c78def00a6365c6d4841b0366032463a8b13054608fc6528b1f0b7a2c742508dd5001e296a63ac1b303a607445828a4518ea2c726cbc6f51b1e08f45244d9389ba2c6a6aac2a51aa9363e48a8bd90836032c06480dd0cda391458a8433162e32942f287031642147c3998b04883708d411e8a49047208fc5878b1f01ba106c37a866d1c8a2c5421d84331b1e2c6a20dc239161e08ec588830b03661e346d48d6b08362c4a6c7cd27162d346e0e581c91a3535ae0e981d11a37363c5824cbd9b5a2c241da80e10206347474387270ae21e041a886b50a69217e2aa8512844f089c58b47d78a2e1052399c733039a1f5c584473383662c4c158885f1b5a092c121824716122c7c5878b11075e19a4070830f0e660b4a42fca4916260ac442f8b0903922c1c58e84a50472346c06e8b0e90bf217c48ac23f163d1f5e0e88b07163a01d448a84a50496090c1238b1f161e2c44152866901c20ed43eb876705a5245658e84a503a22c1c03a81b30196292406d8cc11979217e42f8b2114922c4c48a8b171ad62c726c7cd1d160d217e5248b13036633046c78b0f10be35461858d509b1f29246608b131b260c3c6c74d939626036c0d98dc10f2a0e641d58d8f84822c4242fc0db075e217a48acd510616292406d8b130366179411c823b161e2c446e083af11e61d9c3c083510bf624526b5c0db036610cc28b84a1199a0a8c5ec4d558cd20b4a6a8cb13047208ec5878b11075e0c3c4674d1b820601d40d9848919fb0c3c53b4cbd9ca232f458b4cc1854a2f6265ec075150a3a5c28a80370e062c52634c053055e1704624cd65187b1f9c0028c4898670abc2488656982b30cc2f28c14986714540168c13182b368458b4c1389623b3a5bdc29d16f616f46524be983a605425ecc239161d2dee21983c3015e104c3d686ff014a39125bcc0f511792dce06f8f46965f124c1e08446964709145874ae18486092c587860d163d2b3e2178896959b0c3c5824ac7848e2c42560c25316212afe1278b0e90bf37043ca839888370a8c1d4839881cb2c84335849901ca16f414e80cd0a2a106c5828055038608ac58582bb161a217c5dc422b838601541898abb1baa37b46f9801104552aee005800d1829106e20d8dca957301dc0fa8bf88ffb08ac39287fc956f19ac67e4ab596422ac62528b1c837306dc0dc8aad960a0cbc5894aa7821e391a551c0f91527291c58d4a8d82922c12464c5150a2e2322545c2c1144a00a40898a8b0d1a39043578236951700ac01482c10bba08dc0aa8d06950f1e8c6d48a8706160cbc09f8b04950f1c8c3868b170b7a175420a8a7988662c7a53bc23b162129ce30b827894cb00447504a6380b603c40674a6186160cbc68e8b04872b0c2c1ad839d16260eac1ca4a5f9d4e208a52ec17f02e9296e219841314b33a547224a5580ee0aa46ea4a518e3e2c62526c2a1054e2c3c7418b0c94972c94523c497163928f61e7874890d321a451e4a3780be289471b803103f600dc01788691629278e21788d784ae2c7a464c151160922e62508b1c9167037c033489781ca19bc2674893886210a4524870f162922461e1881f0f6a374c51c842b08662c547518a48911702ec15e828505b1222612e85ec910f01dc61e4883961a22065178b0690ff06ec58e48798e961cfc75981db160a05fc43c830d162621ec03b8075161a2c1c0868b6890f71f9c6b286f5000a318a43cc2291ac6367c0008c488087010c6904875802a2faa439c60d163e219c437c2571491219e07282af08623392431cb150ca711b46f042758cd21704150886100ee01d40068b0d160e35547508371057a09ec3a78275101a185c32948618542015c6b287151af207cc0fa87e304f62c34329828b145a1d6430b836d1b8920260e38b1c8ebf) (ReplayFast.packedGroup 6 0x1c543ca839307522f621c9c1bf050a00a46a18393161a0d6c3148bf4828b0434583817106160cbc589832316220da458b85df164201640df814500ea0a140108023002226442558b09019e0eac0798a4911e623ac207840b1c95177e02c81bf00ea0a1401080230052004425187151d3a1e543b387e108262c6c2ef80cf164a03e45848b0f19be0eac33b827b1a860d6c1388b0c8bbf2c6c25181bf050a129c58c8b1d0a720e6436f856a8827128c5708a4910ba10c412286eb0b7e2c7a1b4c171065e043c0888a25066a1a340a2802b0bbe304c36941718222043c0148a25046e05c458b82a98bbe179c3464171944a04440878029046e177459085bd021a2c1c142836902e2292415484a301fa00a43b280dd16362c3c253824516322c7458f83c30a7210cc20988910f4a2c346ce87b3100a173e225856986b629ca154ca250bba05c41548a4882e32c842518059080201d46d68171048e092c5848b0f16222c7c0da83b501c21c543b38d5486d32894088810f005208dc2ee8b210042008c00880cf06d2292457080f316350da601180210022033c0688111021e00a411b810d160e0a14154ca250bba2c8425185bd00ea00440a786af0d1a173c58f843310aa1baa142c29d050a15a4590802906d20aa432d823694f32c6c0798a4908663912154c2ef061615a459082a9162e0a141b480ab014a03f45128239161e0a7c1518b0d162618a41978331063e39043468b05162204545838a79197a292253cc13b1a8e1bec7228a51847e29e22b4c2a5161e08e41b442a986d215a417782a916260cbc5cd8a8b16420aac1528a50951700ac2f28c1309ee2a2c08b42a985de0a141b4802b144a0ac41548b21161a17943148e4118252e6e1ce856986d200a457c8cc116410a161b4856916420aac1528b0d161e0a145d947bf97e605022b4c369053a03f40148569095612c42578b1b162e2c7458c8b9b046e0c2c4f187bf160a145c76a8bf39a923b723dfc02906d20a745cd8237144a04340888335065e2c4c76087be93c710c44f18a48973719842b4c369053a00a42b48279161a0a7c5ec456980460a7401083690056006c51282f10ad219942eec5dd1cf515a6015835b06d20a7407e8029022213ec08a8b0508be2c1c58c85690b7a179458b8819163915a611b839d17e636ca1b4c02b003600840118b0b055a0a841538b13161e2c345cd82f106e20da44f88b1d16160a9c58682af164218ac58c8617055a2c4c5cd8371160e0d6c1508b0f004630cc0108b651612305458d80af015603f42ba8539100a1cd43dc87e5089611242b483c3168a346e28a8703162d2e6e58582a1161e0044011829d1866298c52482ad162600845b28b09182a2c6c1538b0d055e2c8405780a5005600a451282790c520e9c1778e411736196c58e811118262c147628b1698672c2c1578b21054e2c341508b0f053a00a432e828504e530561578b21002212ac5264b9b8d9218a43464a5f8fc215ba52ec4af0c4e2e6a522c5c1055e3a843a7880d1865206e0e28b1c8ffb0abc28b85c70ff901960db80fd0006291452e80648f7f0aa458645ed848a2c7a20dcb8b1639090e15c8dfe82e3097412185ec8023206c0b8801116361d943df8b1708362c2c065843708762c5458f8d250e0616f42e985150a3e2c745908b0501860abc1158a8516260744583417180222c6c52381711037206c524417182e22c240088b1b0eca06cc58e85751c8a1bec37f873f0f8e297a59fc6dd10451f6e3e384c882e3004458d876502e2106c58581b31b5a07240e68a49160e2c4c03a82ad1ced1d9606f80e30ec905c62de817114921efc58b80cb016e1ccc21041718b7a1efc58b81b3019605c421087ed078e2c6458a80790fb505c620d8b0b055a088c58981711ad51f6e01b8e5e8f7f004458d87db160a072c58480e3092a073c58380750366106c585805703a62c4c15687e70f7e2c742ba881b149210c426484611d3a1f84065856b0a6e14e458c8e5f131600dc58a48d78852109a3edcda10fb5206e05b8e268fb7004458d881b1612038c24a88d7162607445838a8508362c2c1508b0f00222c6c40d8b09092a038c59f87da91af004458d881b161212540718b3f1492106c58582ad0456171446b481b80222c6c24a841b161636b40e481cd14922c1c58e8b1301be145c40d47db849e2922399c01f1a65004605b80111c4e2922061c4a1182a2c5a008c41b1616015c0d98011163e1ccc58981cd03a607445848b05160e291458e80db00ea1f6c58b8c150186351c0d488131622145412d8cb3161e2c541508c75806e369a061c011163e1ccc5898b1d03a2073458480db0fb62c5c60a8b0700ea106c58580570366030c74e4c15894a12745908d1b1631030e20d8b0b0542030a3edc733162607445838075163a074c5828011163e106c58581b30942145c61880c28e67004458f841b161606cc06580b7055a1f6c58281cf03962c1c58e8b0900ea036c3998b0f18ea356439c8c149ab3106c585805703662e543f38b19094a12845908b171a370f3c6584c75875631a612d8b108e671f6c58281cb1612036c0d980cb016e0ebc3998c1583c22fe62b884dc8e671f6c58281cb1612036c0e78b0700ea2c7420d8b0b055a015c0d987390e7e1f9c3a584a10b7a1ccc58b4b739ca62c223edc41b1616))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae416282bf05862c3c5898b0d1616296c1ae805702e2051458b8b1d0bbe2c64402849d1b350516034806b16420b0c5858145057e2c341628d31061600441af41d783de2c220a2c06900d62c841618b0b00ae043458382c516260afc586835d03ea0ae45878a5b10b6033403a828501fa00ac3a38df31bae36746ea826d02ca126c30b814482e301a40358b2105862c2c15f8b0d03ea0ae45878a5b058a2c4c066810d160e04440878285144a16f41348b170a461d34750406b80d201ac58782b3056a2c3458581710e8e075c2de8c3683af05c43a3806900d62c3c15a8b0b05662c340fa884f00d201ac58782b70c8e033401587551d9d05c60868b0700d201ac58782b716260acc586835d056a2c2c0fa885b019a0a1407e802b1bae367413681650c2e18640a2c53708be2c62035c06b162e05145858069019a00ac119851f1d9d01ae0a28b0b02e22924029810d160e01a41608b1305762c3452d885b017201d414280fd0022128c38a806b0ece05fc0eb83af03ce2c220ebca5b1aaa24520b8c145047a2c2a0a2ca5b163a12940a2414f90e6010e0218b1a828b216c02b810d160e01d41428dd51ba61c546c18011028a2c5c2e38beb1ac6005418584170a2a053a0a2c069019a004425c4069821a2c1c42a8023004200440b880cf07262c2459281d716422de4587866b093203440348b13028a2c2c0868b0700ea103c430439383ae2c84558810d160e06d420783931632075c5908023004200440b880cf01a20514585805700ea0a1407e802b00523a7438a8da50fc6221c32c8b0d0c2e1c22207c40f162e0e4c58c85bd0a3e3c1a207c3931632075c5908023004200440b880cf01a205145858057021a2c1c03a8111050a00ac2e384a3081e2c240da87150fc61bac30b86588727075c5908023004200440b880cf01a205145858057021a2c1c03a828501fa00a424f8393162e171c2078b09036a3a7438a88871b4a1f8c58e8b0d100a15a432c440f81a236b4592889319ca29221c9c1710056107c0eb8b21093e008c010801102e2033c06881451616015c0868b0700ea0a1428a8b1d038214e452f8e9c83af008c010801102e2033c0688069162605145858057021a2c1c03a8111021e0a1407e802b00522894364868d163a07040df8b19093a14e474e87171b4a1f843dc88050ade0d6c28a81d704f22c3444385bd0cc9075e30b85950896304c1e18b16837f189c3754171828a2c2c0df8171161a12440348b13021a2c1c00881d7162e12b42588b1d16322c840e086190ac9075e1c98b1b028a2c2c0df8171161a124402b810d160e01d414281d7164212bc58e8b19038214e474e87e10ae5075e248810d160e0a140eb4393837e05c45868491017601a45898145161604345838285004612a40368b171642075e58e85c70382221a0dfc145021a0444008876506d22c6c253854b037e292406d8dc9161106fe58387651636129c58c8b1d0a7212a45908dad16120384587888916161d9458d84a9162e171c4944171821a2c1c42a8491028a2c2c02b810d160e01d4142801b1d3a1c546ea87171b4a360c6e987b902e22c840df84ad094e2c5c58d85c710ea02ec40781d6837f04345838075050a12440a28b0b00ae3a746d287170f7205c407e8029163206fc13c835b100a2c720ebcd33149106fe58c849100ea0a1402b87170f72185c44681bf0a722c720dfc4910056006c2258449078211841fc8b1482e3124407e8029096212bc58b8b1d163214e440283c30b9d01a60a28b0b00ae04345838075021e0a1407e8029071606fc0eb8369081e36940348491096212bc38b8b17163a2c643dc8539100a0f0c1ae8393089501a62078da503ae0da40868b07071605145858111021e00a451280690b7a09a458b852302e22c32291c1bf050a03f401581f506ba221c61b816509361d1c29b8b191bae117c30b826c82e3196c0b8406983ae0da40868b0700ea0a140df81451616015c015810f02221b4c38b87b9081e36941c580fd0052289458e8069163214e4402835d161a05c431486170d1a112c1e18b170a46304a034cb0700d21bae22f84590aa21512034c0570c2e18ac0348b0c8da7289458e84a1093a2c5c58c85df98262974415440f8056043c08881d7021a2c1c0df8075050a0514585805706d23a7458e8a2509422c5c134815486d30084011801101a21d9406784ab1635075e0868b07037e0e2c0a28b0b021e0a1407e8021004600a40088b2106d203443b280cf163612a42538b17163a2c642e3853903ae202c3db8eff103e0e4e30b81711619075e3b28b1b163a129c58c8539014e36943f0815f0ad605fc2b881d71a9e2c221b4cb21021a2c1c0df81451616015c03a828507262ac46ea8dd306d2145428f8b170b8e3c0420b4369821a2c1c03a8285037e0514585805715621c543f1802b163a0da42e38423162d0da61428eff0c2e0da21c9c01107261abc358814e86d3043458381bf07160514585810f050a00a41b443938b7a2c840868b07037e0e2c0a28b0b0222043c1428029144a1a342ca836982e22c34558888682e309e45f88272828b05c411a8171065e0cd40108023002205140688765019e2c6c25586d2828b0da458b8059021a2c1c0b8832f162606fc1918b11021e044451283350d1a0c2c03a82850bbe2c840a28b1b092a) (ReplayFast.packedGroup 6 0x145c14280fd0f4d05c612c8a48829f01a458281c5014e2c5c28b828501fa296c0a78a491b5a2c241688b210f4e00a403b8079161a2c640b8862b17e90b4652d8069160a07140538b170a2e0a1413ac5c7028905c60a08b07014e2c5c0348b0501fa0d6c1b88b1306263b547638676829f296c0348b05038a029c58b8517050a05142e2814f163d0596257862b04f205cc22f414f80d22c1414281c51d66095458841458ea63c0c20b41418282053c5908069160a01d40538b17050a0084011801105720da40a280cf01f22c6c24a8e51163905160a78b2100d22c140de8075014e2c5c02a8285092212bc255871716322c7458d87ad028905060a78b2100d22c140de8075014e2c5c02a8285161e296c0b887170f5a050425784ab16322c7458d81458786145c4f1841082832c3c52d8069160a06f4142807500aa05c438b87e51c52375c0a08b0b02ca0c4c589830b028a2c7413a8b0d02822c2c0fa80a7162e01a45828517037a0a1401580110ade14dc29c8b1908be185c1d84275814e2c5c0348b05029e2c845878b1d0a2e296c0de828500ea01540b887170fca00ac2b785370a722c64315845e82cb029c58b88b9161e296c178414594b6053c5908141161601a458281bd014e2c5c14280fd0056033416282bf16262c34189835d028a0bc40b2849b0a6e2c6432f845e829f05045858069160a06f40538b17050a171c251814f04ea2c3c52d84990626112c5894275829e029c58b8141161601a458282b3056e2c3458981f506261ff458e414f814e2c5c0a08b0b0b8e01a458280fd0042008c0088275029e03443b28263019e2c6c18984a716262c7458c82d11031053e0538b17094605045858069160a06f403a8055050a1c546c18413161e053c5f58c3d1491104e0348b0502822c2c24c8311049a2c4213ac0a7162e128c0a08b0b0b8e01a458281bd00ea0a141858d6304c7029c58b8069160a03f40108023002203443b280cf1636129c58e86e9163105060538b1700d22c1407e8021004600a4008814104c603443b28a5b16362c3c15a8e7d048608dc2538b21163a0c2c1228b19163e16fc374426382e201a458281bd00ea029c58b828504ea2c8413182c116260bc41878b110492091c58f8a490b7e395a131c07500d22c140de828500aa05040b88e9d1a8e029c58b80fd0052098a13ac07500d22c140de828500aa05040b88e9d1a8e029c58b80fd00520b0c131c2370616098a0b8c0a711722c5a0a0c15300d2029c0b8823f028105c62098b1b02a605c4160827500d22c140de8075014e2c5c02a82850042008c00885d509562c7c0678a790dea22e43f3441382a605c416082750b7a01a458281bd00ea029c58b8055050a1254209871716421eb42ea8b1f085e1f5c58e4275814e01a452d8369161e09140a0417182e22c7c13a8a5b164509d65898171163e175459082750933029c58b84a305e3029c58b8069160a01d40de80fd050a36846f6427580d22c141878249162105c65898153014e2c5c0348b050042008c00885f302820b0c1b48171092212540678b2514f22c2437a8da91aa234720b8c069014e054c2f9814105860da42de8b05037a01d458b8055050a03f474e8d4702e2098e76a8b1c82e301a458281bd00ea029c58b8285061e2c441238e571491050674482630bd21a1c08b40a782e2029c58585e50bce1b2a053c069160a206c01580230042006c0348b0502820c4c589828502e216f4053844b0616004413a8b0f074e0bc440a8b1b0eca221c5868a2f022e13dc445841e84eb05c413a85db0bc212c414280a70b7a01a4582814106262c4c225830b0056006c01080230052004451283a71a22107a13ac28514b6029c0b885bd110e2c340348b0502820c4c589844b06162c8413a8b1f0932218403a8880893305c42eb85cd16420504185802b003600840118029002228943358b1b0e9234441d3444b856e0af45878b0d14b6221a053c0a7149205040348b0508962c4c189830f158e2c2a225c0a71492124401080230022112c06782c51569112e0798a92814f029c056849102e216f40348b05050a03f4015841f0a2a04f46a3874b1616179455a440f962629fc5864171805610840348b05050a03f424884ad09522c7458c8b1b038a01e43b287a700561454211414180d22c1414280fd0056050424884ad09522c7458c8b1b038a01e43b28ded0a2a108c0a08b1d00d22c1424881c509522c6c3b28285095a2c6403c80550e2a1f8c6c184b1164216f40b88b1f0bb208a458541718cce195a0a0c01b081e2c6c0a08d21149105060b88b0f0056107c27b8515084201a458280fd163a07140a08d4714b616f40348b05050a28943a58b0b055217940898b21160e12945424171881e2c6c0108023002205c407c82431569103e58e8765005610842de841f09ee14540348b05050a03f451281c5092e37b403a8abb160e2c2c08982a886bf0d7c03343939da60d7e002822482e301a458280fd005605c415a82b705662c2c5898b0d083e108428a85bd0d2e08f6392869882e301a4582828501fa00ac010802300222894067881514c6034407a8b1b14922c240db813b0912351c03a80010df62c1c0338113022a10ec6a28b1e828b1cbc6f981f500d70c4c1124069850a03f40158a25021a043c0888b0700ea01a442d806b1642)) (q (ReplayFast.packedGroup 6 0x2c7473480790f56374c6c1823916162e2c61b8b13161a19745ac828b06e20db44f8404380862afa123c14b1609023e185805b86262a3202bc08f02e9010e0218dad1612015c585824716220ed402d8b05036e0b4c1688b1685a7095c58f866f14b636b458482eb03c21cf43a08db70ece1e8441082d51aaa2c34589827b1642080c3918a2d14c22c1a168c0571616091c6d68b0900b62c140db8b11076a296c12b8b1f05a210bc24a81e10e86225a02dcdad1612015c5858257163e19bc010801105d605241978b1310420bc43b48b170f8e1254567405784ae2c7c010801100ae2c14175805b1cfe2c5a02dc2a1092a10bc2e288970f82374c6f9831c80af0a8452d8257163e36b458481b700ae2c5c24a842f1e55015e6d68b09036e0a8402b8257163e19bc52d805b148e1c543b382d3076a2b0202dc079163212b41e78257163e01c402d8021144a1c7c6a685191d6d0c96010801102950c6e58b82f18042004473f42eb9b5a2c24168c57516390ad624a84291d31092658b8b0b054201643b28491004200444398b21095e2c6458e80790786278c1248f050e2a1f9c6ea85c51b061bd46e98b1f08222324185835f10dd09260108011037607145848b051b5a09245248edd0f561eb46c186ff04aa0d7a159c1bb1611098e58781fb095a2c6403c8b1d09622c84337849114b6008411b81d5037229246d6824716122c441da886b196d06e621d81b883ab07140e38aac8373014c03c82a509222adc72f8b4500620f1c063408f86b619da032cb0d03720c2c5878a5b004200440478b13075e0acc0ea826306460c9418d8b05146e01945dd4263961e023c58983af03720c2c52d802100222c4411a88db11e60d74583817502fe076c39e87410efa1d9c131835085672c4c586807d160e36cc1ae8834811f06e452d8021065e0c7c1988329011e2c1458883b5056628dc11a884085670c2c00886f51b5204ec1ce8064850b08d4587828516220ed4479428580fe08b41188b11076a0c2c52d808f16260a8c0ea827104f6337c3b18def0efa08fc72283510bfe2c7a0eac1b90616296c010835b05d619dc3c887951bde370451b83351609023e58883b5037207541858a5b00420cbc1988329160a37043b3878106a2098c586808f146e1bd437d8da90e7e34744178c91160d098e1da8a5b0f4217ec48a425586160522122c6e500f22c62061cb1f04aa030a062c0f70956394a061cb11018a2c3c58f84b3048a02cc05a80b9164a03cc5848a49047e2c2c0618b0d04c621fc15083b514b60a1458a80370e62318a142c2a114b607f402983b500420144716802f16320f1c03c8b17093635ec38a827b0f2a0e541384263961e2c445848a491616098c582802100220522061c0c5161e2c442598b1f048a2c9458480f3149208fc5858263160a0a840298a5b0185098e1888810818701dc010801102922c7418580c3037637d2122c2451621096e1e38cb0848b12ac26e84d9161e296c0088581163a2c2406181bb047e2c2c02b82450b7a096c13182c5057e2c4c586830d09762952131c66504c6033a12dc05b00ba29246658b04848b0ed452d801100ae0a8455c8879161a292403f82bf00b6033a062cb1f0956004451280f9048a16f412e85d50ba629245858b1700a6136426e8c7b04b62c442c08b1d1612030c0dd80db0afe2c542368f111632031403c8b0510f601745264245963e31a40088b1f095603e41228b0b097a289426c84dd0c7616046448b1d161206ec12e8a49018a2c1402e814f04c73d2459582598a5a1852062c01101b63acc52682a7018a2c32124c0210022067a121ca4901b62c243b28b1b00223722120c3a91aa908f66b68b0682e310cc51c416b8022017c76f8b0d0dea1ec403880cf1cfa0b0c5878b210cd2127c377416583762e520a7c0f9048505062f88b0a814f0b0c1628b0b189a2c4a010c0a7162e22e40108b1c80d315c4264402182822c1c0108069061600a40a78b0b058208dc5128115022617745ef4069829e2c2c01082c100d22c140e280a7162e145c0a08b07022a044c14280fd0052289476a87290f5a05946f6807700f2003c5868b19082e0dc42de8cf9046e18b4198868c82cb029c58b8a5b06d2098c5878171164100860a78b0b014e2c5c010802300222c4c0b5816501a21d9452d8b1b161e090c15a8b2104c605c62df85ec82cb2c4c0b280a7162e03f40348b0502d63b5439487ad1b6e053c58581c50a2e0504583811300aa0a140148ded14aa003c5868417057616f411b86ad067505960b580a7162e03f40348b051daa1ca43d6814f1616071428b828504820594587841114b6003c6f6416b829e2c2c0348cfd160905961248247163e10cc524414f82d6053c58780a7162e059459085c7047a01a458281c50a2e0a1407e8263157637b20b5c16b1612053c58780a7162e059459085c700d22c1414283111622096406d817084b3071428b814482d7053c58780a7162e059459085c7047a01a4582801102d60964131830b06260e9c589423d814e2c5c0348b0501fa0acc15b8b0d16260c4c11e8ed482d70504583816b029e2c3c07a801103cd09660538b1702ca2c842e38069160a071428b8285028905960a78b0f057209640a08b07005600a403b8079161a059458c4259829e2c3c15c836900d22c140e280a7162e) (ReplayFast.packedGroup 6 0x1284208801504aa0892007c0070dea2c3c0308b0b05420c9428a8043149210c458d816b001e2c72003c02100220524587806116160c9428a830b163a0a840218a4900b6128404781bb16122c9444982b70726001c050874e811f016c06880431492014c0a2816b163610c40474061864a016c06880b300862924010801102921acc19680610dea28da047c71100020ada030cb0f0f1a0044010814906462c441978b1307520a8c1858b1d03aa0e62007c4a10f46016c06880431492014c20a84170862003c59282b30fcd016e02d80ad0371017628f8b1680b7054458d80a700ba2c5c0308243017e2c2c15080431492296c010801102aa2c340478b15006e10dc6018e5f0dea01e40068d9f16320894256830b14fe016c589408f80ba2c5c1e38155161a01fc0a88b1b00ba2c5c03082430022023c2108a7f019e107c58982bf01c9023e0a88b1b014e017458b8243017e2c2c52d84b1095a2c8458c866b00f2056c21185bd011e2184589415b848602fc58582a114b6010c5248053014e017458b84ad163201e438b880d02a22c6c2588b210cd635e413d80cd02aa2c3451286550c2e146428e8f4282ab054458d80a700ba2c5c12180bf16160a840218a4914b6014c03b8887177237542de87e31bde300c58a83c70fda055458c8b210c3219ac32a4151814e017458b8061048602fc58582a10086292452d8053002212a40a880c300e2033c15f8b0d00ee056c6ea88871bde16f43368d271629056e0a8805d162e01842548011018601c406782c5033d054602e8b17008629241218a5b02b616f46938b15006e05446ed87b482a3017458b84a902b616f421083bd02a22c64590801100c207e40cf8a7f161a18640538e8b088d056e0a88b191642017458b84a9002201840fc819f14fe2c3430c80bf161607d405382430542008461b87471bae1ecc136835b09b21184224853702b608f20fcc151163201e402e8b170952029c0308243017e2c2c1508a5b002207e4443808f081d07e612180bf16160a8452d8151163201e40218a4900a6029c02e8b170b7a349c63a8b14811f029c12180bf16160a8452d80210022023c6b1419f90122c4a0a8c05d162e1fb42de80bf00ba2c5c12181511626029c58582a114b61c7c28a822b055d054602e8b17079e12a40538061048602fc5858a5b002229fc58687490fda16f455c851f0371029e0568b050922017458b80610486010c524801115622c8458e8497093a2c6c58c8dbb014e2dca056c31b00bb0084008805d015a054202ec021002201741858a8d1036067a0ebc4a709ad017605f8b0b00ba2c6c0b580431492090c15082291b3e1bd43a787ad033e296c01080111c6e001c20b8515029606e640d8b04833f0084008815182a2067c0dc416b8b8e05aa0dcc8b900ba2c6c12180bf16160a8452d814504ea05ae2e280c31641054602e8b1b048602fc58582a10086292452d81510b7a05ac59080c311720b4a0b5c243017e2c2c58282a114b6128c6d0827482a3090c05f8b0b0542010c5248a5b00a6054459085c709461ddc624415180ba2c6c12180bf1616010c52480c30b8a1ddc6a98b1c80bb100412180bf16160a840218a4914b60044433824908621254590856d0b7a0544586807f057e033c02e8b05103609140b54151817e2c2c0218a490486219c59084010492054458982c50372206c58283e100fa21620dcc0bf161601dc24a8043149210c412182a114b605ae0298e4a82a302fc58581f500ee12540218a490862090c1508a5b00a6008400881511baa1c446f98515044a0c4c1234151892a010c5248431048602fc58582a1004200440e18b0502a208943a78d9f0dea3b4c003814b0a2a02820a8c1c3160a0c2c42840bf8486054411f8b1f017e010c52482c116260b0c5908a5b046608ec3f68b11162e090421987670df902fe0fd8243008629240a882bb161a0b0c59080cd017e017c0108b190c3205ac3368b1500a200bc1e383cd162e18dc21985bf046627d20b8c05107f1054602f801102a22c6c6dd8b19037205c458b41b982a22c6c02f80110952033c0138071163e17640fc41718086292452881511636017c48a83c30486296c0218a49002201c406784ab164229640b8415180be090c52d82c7008629240298011047e2c7c038866f0876033c248815104c62c5c3068b2103f612bc11b8b1d16320c2c0ea807903722c14191832f16223af458941b98a2e1efc76e80030f5a1bfc15b41518086292458f824314b6008400881d7162e1794256841d16422c7458c8235045e054417581b883af16f42488043149210ec121866f0022183459084af163a2c647348dd30f82225c411857103ad0bae0e28b048487090c58742b7886222ca121c24304a22c7a157c51f1609090e168824300e200442e085c516422c5c145c2b91c21090e121883f0486018402f805d0be61b9c14586b1049a0cf2145c24300be2c2c02e8b05049a2c44188883084870a2c59080710086004411c8b0b055e3a040678b0d04860adc03b8c37162637cc558841a85a308e458542af855e01c40218a490022033424882d105a62c5c40a84ad16362c7458c866708761d7c52281c1038e07d45838b13161a0b561b88b5885a710cc2b642d18086090a145c07100862924008814f05722c6c0678765092212c42578b171632))) (q (q (ReplayFast.packedGroup 6 0xcd6784851283b324cc47b81d9115d0cc633a8542865f13cc51086ab0d9e34fc0e88566865b2f2c192c40514410c8e342867f0d1629da087c10f17d1082634486850d16082467c8bf50bd50c760d485488637044c0bd4245836a0912115c0f704550c4e0da8ee085e310bc20442ef80ee3ce2141c68705050bae24d8b9e85ab118c59740a18cf60282169c49511ad0b4607c84b4858f153422642bb80663ca215bc1811db50ace2a787d8855f18e440342ad80e62ca20bec1cf02f90a9e0768d76850b0bbc724428389f2140a13bc69517a509d62548eba84db1bc472e42638e3e32cc245425581d21be2124c0e91929091e0268d6e848b03542cc4243837a3c8a044c27d0111090602583c908ea0fe211ec1d114fd08e66168cc281431a0434480a0846b1a8c11d8c048467089c4e9422f8c861e4a115c4ab001d089e5c287cc8447161c2fc85c8827f034c0198e370dea36a43d1807300a607142508c770a2e369c009813f0446105a112c6ad1ca9080e02785111abe04ca0fdc2c1046d07e624a84ca83ab00ec1f5870b0115070e3c38e08837306dc0ee41ab8d52198436541a98a8605ea0cfc0b1083d05ae00e8029025d056e027813482ab184460841519156245c08d88c6828b123c2a8845f090d050635486ce81cb342436740c3885a02ba05fc49d15f502d60d68047035502be29d8edc815b042c69a40ab820e05da054cc4308ce2d02053c047013102860588422800b00144fc80a10c0a17fc50b40a193f2286c2d089f91c350246016827104ee0afc654408f85061692035cf330d8d01961f485a280c300ac00f812c80bf020402f82c31b0901760e48f3e80b71a4460b40578c861362021c11b164e1422010c63d04de18d200ac45309d100460768096801f0b145b1400d820e3b8a005c1d11cc5001e071864a800b27bc2fb860113f5000e31d85c28003002c5858239000e0c2c0058b0b008629240028001015e016c0688b0f01f60a9414f800316422c3458b80c30e1a2dec2f985bd0bc62c642bf8bff10c5001e0058b0b000e2c140218a49000a000402d80d1004200440078b0f01f60a9414f82a300062c845868b13162e030c10184331c8a003437a8c6f160d003e00582d0801b0dc45b48a2d1ada154c048400b80020a8415682a7161e2c4c586800b05aa2c1a005c007160a002c588800100b602d460a8b1b05422c3c0218a4901a206a46a386fb1c8a094421d8b1e80170004150824d161d0016000805b01ea2c3c1518b13053e2c341528b2105422c2c05780ab000e2c140218a4900062c5c00286f51b422a1a002c05b164a010c52480f5161e000c58b843101a23912001c00105462c4c14f8b0d054a2c841508b0b015e02ac02d80d1017602cc0218a49004228942f2872306520cc47078515146e2a1c37a400180b6000452580010086002c58c8b0911722c5c0038b051492001458580030dea36a46cf871f0fda14542de8a651025002e24e8b1c80072c240028b0b000e2c140218a490016016c07d800111722c5c0688e37002a000c58a8d27196616f428a874b1a8e204a002c005000222e458b81fb15f22ad2005c0011546016a002c001061600145858a47000e2c1402d804314922c6c59280f916122044587400580b608e411d800514962c22002c04314920a14032400180ae00340028b0b0002003c5878007160a016c06880431492014c6d38031000600dc2448b1506160172000c007160a016c06880b900862924008807700ea02a4000800b161a2c1c71b83710dea36a447a813a800b00340038b0500c2206c0024057800e06e2002c057161e001c582805b01a202ec0218a4900a61f9c6ea8da718621bd46f980050a2a3914750840b044d01860038b0500b603440218a4900ee01d40548b0d160e31fc6c54057801a001c582805b01a2010c52480f5161206dc6c5830b001e01dc03a8882801f001c582805b01ea2c240db80f91636034405d80431492014c3f38da70dea000c01b8e450f4e2c542188d1a801b001c582805b01a2010c5248b13038605045ec805b01a2010c5248007160a2c4c0e18141001e001c5828b130386010c524805300b6034400687e70dea005458a8057006201760fd805b017202d405980431492008411b85bd005e38b41e38b19047e2c5c6ad8b1e80af001c5828b130386010c524805300b603440068da6802b010c5248037002900365898007160a0004005800d002a1bd46d48d9f00d62c2c11d83dd1621005602d80d1008638dc524400f9626016c05a8021001e2c2c00a807700f22c3458c820300ae3bac58a4057802a002c000830b000e2c140e1805b01a2010c5248057161e03e458d84371776019a02bc01500ea2c1c005830b000e2c140e1805b00862924010801100ba2c9458483af02763874393817f0f2a015a02ec30b000e2c1402e8da9027501760218a490dea300a00ac007160a070c0218a49061608e46e18b0e801f001c5828b130386016c06880430be22922003c007002a2c2a003c32500ba003c3d1805b000e03d458480f916360c9428a80d100862924218849513ee3b7420a8b21163216f43728b0d054e21fc66640158472001a007c6f500b6001c07c8b1b064a03440218a490a3e2c5c2188e44800f0c9402e800f000e1bd46cf87a3161e018458582a1064a14540108011163a) (ReplayFast.packedGroup 6 0xea629c83a88ddf329412f43838706074409b830884df0864106838504de178c18446eb97ca2342198c54d0d020cc2374c3830d9d099e1338ae915ca10d457846b59c862b5c2198cc28c0f1a4431f8d1482d314ec0b480e48c0b013c09744498c0a1ad422446058c0e34b21b2c6050c0e0d922cbc8030b2d1b961f189fc8da71b2c2a684090eb6150a358ce6d1d1d0cc634383310d951abe49f8f368d4b0fbc7a5421d9c6a04ba107c20f043a00ba34cc62d0b051a5e219842f14dd19ee13782a88cef359c71a43a58d5a0e9436746759152242404388ba8ce72124336cd671c7d19ae25c86699e1a32d2330c4ed0a9e152618e81070a91196634984ed0d1916a609585a88caf0f1c6e746558952067a0bdc10702f5187e73388f68b53049401743658db2276a142c2851ca90b86083812e84c30b8413083648a7f3c2418744e799de074465a441d82ae139c20e43658882139c0ab83650a7d10762d4861e80c301846ba42cd859a1072325cf0f0b0519262c186379e1e0392319c6d1039a32b2316c0bb0196079a314c2950c6d14ee73286ce835f14ec0d7461d9cca058230cc1291cd517ee35085211d5a17ec072460d81ca002c36741d383a61492304c0b7041518067a6819e8b1b1c3c1cb858c8bff17dc2ea80cf01da16322fdc0cb0cc9104e05c84d8861f0c3c209444b861e112a207c30f081d1026187840886770c3c19d4247861e091a113c30f044d08ae187822a847b0c3c11e40ad861e02b22fbc30f0ce517c61878dba8bdb0c3c43445e9861e3baa0a7c30f029d003e187800e8bcf0c3c6dc45e5861e38b22f1c30f193d177e187861c8bbb0c3c5b245d9861e1d422eac30f0f1d033e18780ce805f0c3c01745cf861e343a2e6c7ff0fed171e1d08cee89eb166c27a43e987d223ea2e1cefd17c2151a2a5cd410a950cb6355832c8b331e6c365459789e605843b683368b2b114c2a3458b9e322dba190c3211df10b5e16b8546857b15341d9427984f22fd415e86cc8aff240c36e88e48aef11041ff44fd805213f22b9c1d301c9154629c8c0e802b154422980151e3e151a2b7c30f08123bbc017456d8a9a1a1c34085430c4e1b2a14ac30f052915a632d87608acf0c3c7094565861e0834709859b081d158632f86cc876714cc3558a2107662f2a29ec65b17bd14ee73a81b084df0c3c0938e1480430c3c31e839504de008431986890c12053a291c0f91cf9141e082814a8a072a9c0a544f7885a31aa278c58b0c9113be31e863089af1a4c265c5550d8d12f62168c3e84670f9c2c382328977158436344b98a9e22b20cdc6410335028e0518066896b06ec0ee44a382520e14797868b06110c3e42186dd106d01962c38064861b0c3c1868bcc86d30da4632449f895e1b2a178c2f1160233d468044998c5e18d415f8f2086470af419142f193e60bc457a44899df233ba226c44d030a060c5c6444d800206045a0444b80fa33ea224c44913521b544d544498db21b744fd441d984e2d440c18c068837124c23284c91c2e023220ac07700e601e45a544139a1e144a207c68d081313ec27c802e86771a1c19d44018c2630421eec0b7017232b436843b1881602121d4c2b71d0a0d721ccca8316050e561bf826f1a950e4e2578ecc870707441b7856686d30c445ed436399a63ba462f435f915e046c465435386a6069a1aec03518c50d4e5f6817c86a301dc14f8dd485530d4c518422789de13c4709406587d2360403241c38d0a1a242f54189895e262a0a3c3a31d51010e1c182a90086051c0e18351070e0dfc0c48997138a253c4eb89d10d4a14a44db84e30236089c4e7861305bb0b7435e42278b0e269c2fc83e7044e141a0c4c351070e0aa40218147031227344a689c90a5226d410b89c7134a161c08d85f907ce36620c4c14703121b6c4f341898db6062429489ba83130aa41c3837f0db6254c36d811b0a0a1f243e887d30e6e26640ab81890aee14f2021c04303861b5a021c36905520d7c021838306ba046c1c9435d86c60d741c9c52911d10d8e35783628707070c36f8de886d3070c1bf83830dbe0da21c1c9970db626621b4c6dd133d0d8e1a18dcc85530e0c461838303862602021c35f0d5e070c1a8838306fe184410b85290d7a0d0c154836300861b7c4ce404386d20e4c02186df13d50e4e36f8a0a86d31b7c50042a987060dfc4ca8977134a0aa402189b486c71b7c4bf435f870e070c44e86df114d0aa610b89c6828f070c6f3411582f6045401586b3063605e468c80cb028e074415484208693006479242dd86860d720e1c2dd0a4e14ac1a8838306fe0d241af836302361b6435586cf071624bc471850502ae070a1b1c6d912390d7e36c88cc86930b74295838707060d2436c894486930e0c295838706920b74293835106fe0d7c36c896086bf0d7c36c896486bf0d7c36c894686bf0d7436c834086bb2c9c28242dd86a20e1c1c1837f04f6227429582dd12f625f216ec52706ba23a436a89cb023614143e4878513320b740ab8d1306c50d76293852b139a26f41a08d2f0a0a1aac36781570f920e2c43e4351870e0dfc1974341923a22c408d88cc8677045c2cb432f8d8a288435586cf065e0cea021c3e700850aa635f82a906810cbe35984f30d8a1afc1938a210d9e0cbc1d18543095e101431387cb0bb6199219dc1d101c9)) (q (ReplayFast.packedGroup 6 0x1dec3bc87b307222b0c33882d518f9008e0bc86d306121b1410d8259183208fc11280231e12144a12cc1790d5a19cc12c86d30426083410d82190d360c2436182310dae1ab470c83a50a7e02cc4258853112a0b640f38071059a21c229fc6950a7e167a12cc21b0c2905e63698179183214920bcc6d304261a6c10c821b06121a542f9825704b2149435087410f4a14bc2bf81790e161e0444f88a51152383445045259c322f7212cc6d3047e086c12c81eb0dae1a84244867309d6215c419882d110a20d2275c3090d86086410682130d2a089c08b859e866b13ac19a42c38d5613cc07286cf0a4a07442a54237965a3c9c00041fb846e07ec161453f8aaa14fa130c97312aa26344d989c31336273413089e48cd71554335475b889a2fea335c66b09711d6650f89ff132628244ba896f141a09844d046d39c320d5c5ee40878dba25cc4aa89b3139a266c0ab8087166919ae33582b28d9b345c6bf86cc8d630734367464b8de20584065833682f31b140bc81c90c950196032894282e305c436b456184e21d642b045899c021622032c6dd13ba27844d98065137919ce0bc81d10d9d18d634a86c50ce50a1635682251ace0a12048c3e307ce256a017c295012200ba317c12b024a08b2118c6ad074608c419c459f852a00bc1ea862f0c6a197c138430f844e0c3c7968d670fa115262a784ed0cb21ac42cf85488d6320f432c84b91ace17b2116c6ad052a1a345d2822d0b9d0dce41e8372873b1ab43f98cff073a13d43584699966e1b4a312cd69074a05642a683a30eb60b5a1ecc6250aaa144434c83d88ffb156459b816d04de00b400f856e82e300540b847f78aba14d43558bca82e31554276831d0a8a05c43fac137067e3c3c75a417182e212e200ac56d10ca005475747bf8a9a1efc2b747e58c76345225ecf1b14e10de66e280c901550dce14a8658850f0de41b980aa84e70a1c5fb843709790326064827306e70dcc0e883788f7703e41e287bb05b111be644846f0a8506be1c28589009606ba3ecc55b1bbd1f5e74d85128fa31a542f643e991fa0fa447f469996761a6421247a5826a1e941fa4513844e144a3d2c3fb0d020242335c45d0cd6339a063c0b1018e383a3cbc8f111d223dc473806511e5189e54b862718511d0e30185f912791abe2c086ae8b130ba40d785891c0a026c05b8d6c8c13246c2e4c6dd11d116962c385c90f2e16922cdc68b0e8511462cd8091812211421a9c7a5029218241a946b584721ad427b47cb8c22099a3e4c83d063a159a3dfc54d1af918a665d850912350d961b286288f63032430d87ab8c2a1bba3d2c1cb0f49189e2168c2a8bc7191479a458985ca178c0488588863b00ac2a784550639186e06480b705b110764a088b1124a24bc471893b121e107446044bb8c8a12ea148c6ab0521102634a832708122ce422a86270bc634fa2c4c68908a2178a274c5891432186a0e9c6850d16074a228c45109d11b9611c84f7069a1de46cf8d310b822b0a1e9c6e514090d2e1e9883a862f18ec5ba8294862313dc11c85c506220c5c1a547a59b1a3a7c0a447a192720f9c48d479b8a223ac23cacc8909a91dde3ca8777085a10dc66e479599b22b742188cd48f230c9c25586f08f030214527842d165a00043c0818316ed1e3e6118bad085a2ed23c6c4a1092e2bc23c4c4370f0f10c46514785983e29ba3c0cb87085a2e223bfc02b07f51df62ae855f07e91dde56f842915c51da60288081079216a22e0c5c11266130c48347678ece2a9235ac3110b8b29ec35a85c48c53250c301893a8b8b2a0453e45a98bc616a22e0c4c1098a243215fc3f507f60f2431d8ca90056166c31a82bf04e204bc73545bf8b7e17042e28cc88b7f315c2df8c608183136425585f1018218a23b3cc570862316a3b2caeb192e2bca3afc42d18e50d2e188875e862f0c5c1a5877f0df60e6c5a3843716991d3e64d8c99085a2b1227bc4f70e9d1d8e48c89371256383448547618056007c097475f86960c5c3bc8a7518de2a223aac69510ee0b94207475384ce15fa3a7c74f155d1d463fa8b6a8e9f2aa42148aaa89ef13dc21b843118cd13de27b8c708e9b00d401980008e972b242148aca85e3036c0f0426784ce0bc235ac437085a2f9a1f9c6b50e9508e611c83f3167a2b5a3a5cadb19a210c466347438d120f622d4c5a906111d065af85208e6f3be436745c38a9a170a398c3e71b022f42397c4870c89137e5088a07081627b21f9cc2508522b42032c5f500c90b2635183571b99084616483f30ab618fc1f88a1500920c3c1088097017603b422f84de88b30e94356854d1ae61b2c16b84af08b2170c015817485870b0c36647278d4a1a32392c3f309711c8e02186c68e2f23c436e89388dfb341447446778cee04ba220c9ad088226d21afc35f123511ae23589c68dd322a449888f087a7164c1e9467f966e1bf2104c67f041102260698088837f1a1c0df46a58d0a1ba22c9c6ab16610f5e2c986a486470db4191410f8656043a11ac60f0469030e01b80c2800f06ec00341bf87ae06fa278c69d09e11c5667b8d03085a2c0a388c66108b2032c09b8cb48dd31a2c3748efc87fb013c1fe43e587ce0f94482466b819619aa386ceb50e172bdc3674709870206c22f5c6a90bd51bf60d58bdf0cc617da2f5c6630bd51bc60b08789064d) (ReplayFast.packedGroup 6 0x23c1718225047e3064299408f802e1b4c2ac87fd0d2a0e14715863d00d6048c09381190c72009477d86d3002e1a541c28e2b0ab20fd42bf853318321a843a085f3047e095c29d870b035a1abc041823904e61ad43cb88b511aa0ed44698587011d01ae1c2830904321622012c017070a1b4c09484a306f6086c2ae820d04260c243b48f09056606ba00bc6d3002e0864012821b1cd61a5404f806b0d5619dc3558219041a0b9443b86950aca05cc204406b813e009400b8219041a01ac3508755066214ba035c025002e0b94109821b041a0df434a80a91aba03240b9864500d61b5a054c017004a086410688770f7e1b5a04fc0250da6005c10c821b041a0b941098e6b06fa21dc34a854f0b52027c05486ab0f16103204fc37d013e178a054c535002e084c10d837d0432083443b80250d2a1efc32284ca804b1b4c00b820d10ee39ac10c8025015a0b94109837d050e1a5469f8c8b064d009600b86d31cd6083410c82e504260df41bc8025013e0a1c34a86a1043a322c290409f85ca21dc34a81250b9e0a54043c6a10d1900962998695002e0b94369821910ee08342e782131cd60df41bc8125052a16a4143853507b2132a011c40b0b49005e10980170da61a5404380bd043614a4012866d10920c1c05e8087002e1b4c10d8529004a18d4196845b0d2a19b435582e30d9e39940a681eb183213542f983f50afe1a6c11f8257013e0cf428f80230f0205c2012c0bd002e14a410d8087029a1a5405484bb060e0092054c6ab058615cc677409f83d624243748939098602a461c402387ea027c36e86df1972008a05ec14d0dad021e36980bd05c6005c0a6821b0dae14a40f58c1905221a5427a842102760fd42f9857f09aa0b8c11886ab1ae21a6c11f825104ae0cbc08a8339067a03ec3c08087108e0f8205ec6d3002e05ac0a686d718320a4405e813b8ec2108408c821b02761e5a0bcc71319dd04ee08c85f30da6005c10d83f50afe053426a86ab0d2a04ec020821d0b0a027c36e8cb90b461fc43e785090dbe280a09dc1eb027609ca05ec017029a1b4c36b8025065e33bc19b83830612074c3f68b38804b005c355814d02d61b4c10d86d70ce630642f981eb07ea15fc05e80250d3605c41f2823682e325344a58e0d129102f600b86ab029a19cc2bf84d50d36170436e80bc810f08e41398781010d05ae0a68df9002d053600b86d30a4e053432586f10f22164c683862d1dda21220a6ce19002e14ac0a6869505c613d414884211a0e223c2b3414d802e058419b80b70da614ac713821b0f6104ee1dc8238810f0b34043809c8183009404fc6dd0dbe283a043c4c509862562012c9cf0db6276a011c23712cd005e01280170046116435682e30da61a54106821b0a920a1411f8c190a61008e01280170d2a021c04f86a1004614bc388866106060f5204fc6d7010e009429987f51969021e012808704361a84011852f0972139c33440238a9a008a043c6d7004a005c10d866b0a650096369802505c6084c00b8e190d2a086c142823f18321072012c0250a5e021c01281eb0da604ac36b86a10e8213542bf8511027634cc139823903b20ee4060409d876a0eac65583c50eed021e012852f0da6084c01281eb002e1a5429a821b18321a843a084890c8a15fc26a867302760274106823f04ae027c78483490a1e17b418086c6804b005c36986950436149460c802505c6011e11f8284804b149435086730da6086c2bf808707ea005c3a0869505ee12243858025029a05ac33b81fb04f2011c020823904e60ee4188414d8a4a1b4c350870b004a1224339821b0afe021c1fa87411832084c34d823f04ae027a043c213002e086c29686950c8a021c18384ca810f155410d80171c32021c17186ad041a0864422830e810f386400b82610dba1d6200bc0170606021c00b814d0d4a14ba0a6c0870a5e005c18d86d30426021c17482e3029a0b9c34281fb04361a6c2928c190e82095c1fa857f0e16009404f4087802e0ba434587c9002e0c0c043413b816e0392043c0870a5a005c2bf84d50636084c34d85c1017a031e36e80c18db623ba05ec1eb03b21d6c457409f8f021ad444d40879c32005c18d821304361a6c0028615010e250a011c70b0c91005e01180170d2a083410c85250d4214bc1988b37081d008e00b821b0046049409583730d4205c2011c21b002e12e4276831d04320fe200bc6d3002e008c356852518320e942838065847e0cf2011c01700461d8410d83fd02d61b4c08c8e1905ee3bec0328c190d421d04297857f0e1607ec10c8257025e03f401282390b8a09cc35a81b7027636ac1a740258af61922011c0170da6386434a81250256086c01186ad046208b4112802500fe02cc05e80c703ce223c60c824b0afe0d24060852d04e6076436e88388047005c09581250d2a008c350850d0d1a0b6c14a40238436005c09581250426386434a8845052a08342e7868d1c3205ec04f89431a56001404340178da6084c30b8e190d2a0bdc106821b04321a6c0bc830b0d5a08c42b0867300462f7460c87410be6094412b823f0f4a15fc1128339074a00ac2978017059a096447b42cd92c6257c4ae8e0d12d509663c08581047224e465c83b715921e1c65340178dba005c3c0894b12922544706894c802f1b74316858108ae13dc11c8017069a)))) (q (q (q (ReplayFast.packedGroup 6 0xafe2e98b5e8553035c1a842958866182a148c49308c6209a0fcc42903f10a1e1b78a3e850b36a43d1851709421a7c63b427989fa07fa138c1cd19dd088e11188be84df3b9477e40c98caa160a042c085019109b661a8433153109961ea8d7484c7006c3bf426187aa115a113c9b11d91088e36e88b6815b02b41114085949e089c218808484b3109421180bb0e65092e5aa8a57085a2d4a11bcba314ce10b45d0423389561482118c02900360882116cc5709423172024c00d009102f605e8520844f11345fd844d16662df2112caff0eca10c421b8cea82571a3c132404982560122111c8af0f02240a024c04908022f7210ec0c11d690126024871684371b7447840a18142388c2dd42198c1e1af2109c5e50915084628d830482871e3c3c240c78a06359c0a54049804a1d740244093817218ec00a809308a60272024c343004a1a9c60c857f0c22031c02481430dba05d447541438dba23ca024c3e7127a012449140c7804a050c063852d0b91050e012891b11ee14b436f8932804717e401140258286250c0a18024841b0f9c02441f58dba2872024c40b0d3a13843e687f903ea1b2a008c0490021081638f826309190136026822083eb191c11140c1874a1ab406041eb8032009c1fd8e9a83b3155c74882c7019d074e01482ed1cb506fe34984ed06621c9a0d7c3e507d1069632d8326833b07d4167419581e613620bdc4af037d05e60068e0282eb180c11941738cca1b3c25786831c6105c61528e2482d73d341ea41678d96120c5e7414d81b2106a0a1c00d025504ee359854d064a04a2095c6d50c3d04a62a68bca824b3c3c0ba4123838a09b2090ced9111a09c4066898a822f172c1348752822b13f410240c18bbe0e8c36740a98cbe1974067408f8d120cea035c7250421011e2aa83f0801b00341648524801b14943ae800c802f005c35a88ce802f049c13983b5047100362928357008e39ac10c820d05ca084c1be8877002e1a5464786a10b8e01ac6ae81070ace17b41ea8df70bbe1a64006848680d7011c1be80170d2a0492023c52506ae011c03582e30d4e0aa409180a880d7005c023855f070a149434a8ddf0bf5011e29283570436023c35386bd05c601ac34a8046811f14942fd806b825214bc094852506ae045417180170c761a542ad8b750c5e149408a80170c7604a42ad8b7506ae13fc10d857f183217cc3a082e30462084c22886a70c2e1a5417b806b044e094411f82570ace2d5c1ed868d067a0ce407e808f0b0a101439680c10b4e1fa43e985210c8e045c09086db133227044a98e21139504864df89d10d3a008a08bc0c103d6045c09086dd03b1045e2d387f10f5e1b7409584b3022e10f2095c3b7077630ba090cc1b18422a545c18391006a1c640904129802e14941ab811505c608c42968b2b074a177c2ab8571043615fc60c874104261a9c185863b0c2e386417b820d0432094411f825716ae0afc19c8127091e13dc11c8da304e60ed41a687790f060e4437086711585049e65587890e95045610980170d2a0454092c7e50fb214ba08ac01708a20c0408a4119915224d41d88920822b1b1429280170c76086c08a80191d362dd429683fa822b1b1429286a1002e1a5408a852f02320494095850d062e1a3208cc52506ae14bc24486a1002e089c27588650ce5045e36f84de822b0c1c29286a1002e005433983570e1614b4244821b0afe30643a0820d0432095c2b382bf0ac2045c3438a6d0cbe33bc1d380b7012e1e04064c8af015b1b7444e409d8bbe34e2047c1430ed63a3a035c55b1ae21b0c3eb40258dba23e200bc06b002e1b4c0128e6b0232086c30c8c190be61e5c36e8939197216ac3f887cf0c5101ae00b86d3004a39ac0918219041a0b94109887704de0e1434a8167073a052403586ab015a371a035c017004a1b4c30c8532804b084c0128017070a1b4c34a806b0436306435085f30c8a15fc7158c090d8e13542ae877d011e0b8c154852f023206940ce823f04a2095c07d833d0a3e08e413986cb0c8e027406489870e6211043a840c9939e26e44d7846b13b1023e035821b002e0e1434a80250c8a1b1c3be86d3183238ac26a86a10d9a15fc17b808f047e094412b80c9060606940ce819502f203ec1a5823904e60c4404ec5c101390326035821b002e0e1434a80250c8a1b1c3be8c0908b638ac369830905d218740648e2f04dd0326350859b08321b2c05ecead0cc9023e10d8017070a1a5401286450d8e1574715852e80d71b5c34a8017070a38ac012821b0c8900961098025011e005c3698e190d2a0bdc05e821b00d6049c0918115183213541fa857f01920c2c171823109ea2d5c106823f04ae19ec44c82fb0dc903263698017043604542bf80bd07ea023c60c84d500d6048c09380250d2a05e41068303047e095c27a826f11321ad4419406b8da6005c01286ab070a1a5451883090d161a2417382e90432032403586c1093204541488457079e1aac67781d301c9045604786d68193154c18a856e817b023c0128017070a1b4c77881290946086c2ae83350a5201ac1a987f6811f005c2ac83850d2a1b4c012852b1c321ff471586ab064e0a4431e865f0c42223c03585f71c6a049c30e86ae804b023c012852e81531af404fc23f1ca9023e00b8559070a1a5401286d30ffa38ac31e806b0246) (ReplayFast.packedGroup 6 0x10c0468df71ac22a940538b430066034c2b882c918b6160460e8c5d0376040c62c849d0782119c0858bfd02960bc4055812f0f6902ae62c803b088a14dc05581d118a60ebc30d8c4e82971cf4097cdef0735042e0c18304820737dc082803b0e3e149c0784043821631640218c5b020a02346fb803b1ac22a9438f852718ba04c424b810318aa013c10f8dfa8217010c62d827b011a37dc01d8d61154a029c5a18033020a15c4249814d020610ec62a8c5f009e1444302810b1bf5010e13d808d1bee00ec6b08aa5014e2d0c01981050ae228cc2c0857b0952307462e8057037607c464487930306010c5fe871f0e92041c1e881a8814f37dc046803b014e155c6798a3300dd04160468df71ac22a942b88c57020a316c3b3849501be040c62a8511025e1184264832f0f8104be0818c5501be00ec6fb8571011a1be47528b4307920aec62c86ff08ca1f6a082c10518aa00ec1538b430a22013c6fb8c5d0b0230742bd879b05c204bc2368bfd1e6231640c18539114904166fb8581183a31740468d61154a036c1168c57085a00dc03386f50f460a142138bc90a2a041477d83a50295040e01d8df70ae20c5c6018e59104d00ee6fb8571011a05fc01d8b430332064460e8bfd036a040c62a828d18b6038c0ee873d1bde300c154428d8206315401d8b43033230740c88bfd036a068c6fb817f0ae202345198443154a00dc06d81dd0e7a37bc0338bc3095213642408c88820700ec5a18199183a06445fe81b502fe37dc046810308fa2d6c13b857101b6077439f8c450ba20a346278c4b045a0bba13bcc9d1549040e01d8b4303322f3c6fb403b9bee040c01d8bce83c7034c15d86fb18ba1cfc25a403b83c62ff40c98103183a0ce455280d3007631546fb817f0ae2023451985111912317423d81bb16b60fd40ee8c570b4216cc39e84d918be11243fd84ab0b7e0a520f1c103183a0ce4552803301a600ec62a80831bee15640bf857102a609140d6873b070a378c04584610405040e19c8aa5006600ec62a804f02fe37dc0c581e317fa040c5e48d8d1b62160462d8277027a06842308a2a827b147c3b341038b02040c0de8aa501a6014c0398c5b067a36a419d813d092a124c28a80e718ad0cf662d8aa50066034c38086f515fa022c15d8c5908c21d9c1e48a2b0e3d0cee0de8da91d561f9c68e8ad5053a0e3c185835b074e314a19cc03b18aa0cde0468c9c807700ec06c80d3066e316a01dc03b07b637dc0bf8571011a31746b08aa50502316c2c08c1d0376077439e873b1bde378c15d808b178611845ad433788862a920d0c2bb01a6068219ac0e31c721f02121c6b704850cbe71c8aa4862f02342308469014e2d0a18ac6f50f4608b4213420188c21e72085c10b02120f1c51985ad040238d428e8422859315fc04684370553358455242278b02089a0f4c581159a07a214dc2b9095e22f213bcaa50066013c28a84b307960f341e483c704ee316462b87670de6355a134c0d90eae022a123cccf1791075623481d484132a940b2c08d1c4d03c6006813081cf1c7c62c40b38a2a0b4a046c57f011a316c05d8a330166059462f843b086a2a9462a80f101ce03bc1e38703189e2d0c60e84210a2a147c28c8c5d0cde15d40dd8bc900aa091c15182a5053e314c6308c4b04d20db41044247811a316c24b807301a21ae466d846108ca14dc6948c5884130a7c625865b04110596059808d017605942e982570629059605980bb02ca315469285d70d9505960468c5b086e095c55240b3811a316c3b38c57085e095c62f408d81da03cc5a18aa507360c5c63080f3154a03dc60e80ed168603e462780d1017602e40598a330dea1bdc6f787991bc6059418d832f17223174046824718aa10e462f85d319621fb433283bd18b2185c233849d088d091e69383c7196617842ed8519048d023655280530066315c5e1822d0866144402782a918be312c14d85b708c20b2413d808c864b0b2462541db81e6097a0b2c1db18b2059462e41db81a203e40768b4301ee3074079831718c20c6c1978b91064a0f3c658825e82cb03dc60e831b01a203e462780ed168603cc552832f17221bec39f86f500a602dc0b282a3053e314c625833503b605fc0c18bfd020e2d9a19ac0f9189e03dc1dd8c1c865f1bec39f81870ee90c9662b831718c203cc552805301da2d0c07c8c4f016e08b437a87a31bde0aa462583250a2a3174142850717910c9620884271dba0ef462a8c5908da0e4a18ec3711895091e71a8246863706ec62e431781f2313c15280f3154a03b45a1803300e603dc60e80d118ba12940dd8e96862b2a9462d8767086e349462a431187ae083a0fac1f513c10c3e23684d50a5a0fd2186c0db1b290a6e2db83f483b300cc01c8a70812b005432185570cfa1afc33c85450d961b3c0e882c503b2177c04a8cf11d6a03d414d430991960d1447b430781aa3382182c3c108ce02fc642808a8607144473743018a160fea03bc0770e550bee5eb830d06d10bb61a18c1885d3163c30786a304763742173c9a30dba27a2172c43105a9051e0d583a5028e033a171c31906b10b6e5298b4908622d3216ac74d00cd0b3e6be820e83ff37ac47141138d1a07fc08985e8859b016403c849b1ba909b6136842b08722a6a164c1fd001a0882163c601083d0b0e05c80b7074d)) (q (ReplayFast.packedGroup 6 0x4c62c83a918b901a66598c5680bb00cc5c8817f030e0a9c5a1404588ce04e2004c0331722061c0044013808a2d0c0098c1d00662e440c3800901960412022c013183a31740dd807508e2316c23c8477008a3154519805d02fe01dc03486f518062a943918dfc80ef01dc088405d802630740718c5d00ba15d40ee407780ea11c462d804518aa10a424a8013183a038c23080331722317402e81bb0aea077426481810f822ff46e980ab05a501d60098c1d020a316c071804518aa31740dd857500ba07740f0817f09ca2a9421b8335167d01760228c550e7a37bc6018208802702340098b4300ba129c2388c7880bb316c0418111008a315402e8aa518061bfc3e386f50f4637bc06f80530106004c5a182b501162f2466780b30396006c5fe807500ee070462e4077892a011462a8081011a375414e80cf095e318403b864d054a312c0fc8c4f08c22db2045c0830116011462a805d154a300c37a8da90319022e0198b9101fa03fc1234083808a315403486f51806017455240698a2a011462a87a31b520b4c62b818318b901760098043872e2d0a009c04518aa00cc5c880d70a2a020c0218c570026316c00480d908d20b4c24a842902fe06146e98bfd0f8201a402e4013894e004a021c08b01b2010c62d408b811a035c28f8bc918ba12b428a804518aa00cc5c8808b02fe06140f48bfd18b611a424b814c8107035c28a808300e6011462a80331722023455280d3021a06145fe811d095a0f3c28f844b18ba2f2414e818301fe07146a387a70df6129471e8c611962317a08ecaa50a2a011462a803318ae2f0c18a82d4821b2a9406980331722011462a803d011a0024253858101162f0c0d0846109b5022e00480d700662e440228c55007a09d42308c5d01161adc0c140d780662e4406b8bfd030a089c00440d780e6011462a8033172202cc5e480ff18ba071408685e7053a1c7c62b822d18ee145c39487a70f5a034c06b8427154a313c215825d18bd04360598bc918ba00cc5c880ff008a315462d810d02231c7c62b410d8852125463b85170e521eb4213404580662e440228b4302961c7c62b818918b6002406c8187030a30745fe870f154a1d9c16a86f501662f241428c5c8167043466740458096023423a809904160f241fb819b0481010e0468043183a036c06a8aa508062d0a021c4ad0027160476440098086002412f8009189e010c552801300a200cc5c8804502022ff407f8bc90b6e02cc40b827b04fa0c92059c13d1cd900260218aa518b6002421d825118bd002602180b304f62a94009805100662e44022810117fa01f407f8bc9001203f462d80d9007202340d082bb08ca37bc62c85e503fa317462584970322307414d82f918c2314c0e38076816732bc552404598b603640198b910072010c552804518b2377457e404580862a940098c5b01b200cc5c880390106052c38f8c570ece0b940d088170dea1bdc230827b1b523aac38d811f09fe011460e8c5d18ee2f246678e6d00522f1c0888bfd025e07040ae8efd06b6048422e404598b615e40f14043866e004e62d8033172200e40418c550502323455287051ba61c74009842918ae0114059871f023e121c27f80430b81004e62d8c55191a1c1438e8dd305022a940198b910072004c27f8501016604740cc8c57008a010c2974199991a1c143cf8dd30e0211a4039805903320efc16982b507da1b8c34e85f505be289a059c033172203fc0808bc917fa2fbc73680b318ad004e64687050e3a036401c81d50026047a0ccc4950331011606c8033172200e428f8c5d1792060c07f87211bc61c6c646808b023e315423084ff008a3bca0ccc469085209a20c1c0331722145428f8f451791052e28a8033172202340c1814b0a3e31745e481c51cba351c37d82bb04ed060e0c18c5b031311b40824121831204820c8c0331722061c2ba81e28307060c2bf418d98ee31720c1c4b3011a32743b3414b811a31740c18c9d0295060e256871f011a060c6948537031a075c62d418d8a2a00cc5c8808d092e147c5e48123098e15d4260814d183a2d0c0c686f883071c7c28a84ad08c211b423a8c5b1686036424b814d0a3e2f220a6c07300662e4404680ff038a1e9c72e829d0e42112c6f18c511839052e552871f0a2a00cc5c8803517fa052c230846d08ea316c09e8b4301b22f240c282430115052e1e48d29196a16c2097c1cb011a07ba084c1b700662e440c38eb91b6e1cf41838c5c819700cc5c8847101962d0c38287071bc601cc06a8db70e7e04bc5fe810917de28f45e485151d7104be06a80331722061c0da87d50489042662b805900662e440468c5d045a06ec0558e291cba0a745e481cf0be10416253808d09b1040e2b8831b03b9039e019835d1721032e0198b9108c211c46288b428157145428b8e6d1791013e046807f18ba00cc5c8822b0956307411e80e103762ff40c0853903ba3c2c15b4043811a010c64e8043078e15c462d803317222a9401a80df083e032c24880ab18be10ec4ef804e8157010c71186110a65029e230846507ee012c5a1404f80e2023426788970cce313c1458c60808731542b88c5b00862a942998cd704b1010e073803b980639641484033807637dc5198105014e00cc62a804f0a220f1c3028dfb1d4a04242ab863f040a3d3c2c78d0c8067) (ReplayFast.packedGroup 6 0x1a0c77e8ead0cbe153403c8ce7057901e60068b370a9a113c303818f059e0e2203bc8ab0f02240203aceb50a9a34f429983b3034a35d2034cc41187610b45504067895e0aca031c4ed0a8a12e46df89d4807700ec461405d8aae08ba02cc6cf021e1a3202bc5bf06c5015634a8c0a807f00fc4634053923e24a4489892d02ea249a027c43514d100fe024803e809703cc3774045835a02d4076804e80870bb4012403f91aa0d14479403d8612236201dc6dd119500d6016801f0441004e3518771043208d40288ef280131754003c6cb058a1b3a001cbc918ae004c62c803317222a9401a803b0006002476e4003807600cc5c88aa5006a001c5e480ff0026316462b83c3093601640018c1d00f21d9c0628c6118ba071463b86ed0e421ca40f987b30f5a111c20b86171702193c3d380dd01a6313c5a182891be100ee5e48c570a2e3172004c7a90f5a351c37f80a31cb9001e5e4800718b6118400181631839001e230801318b2000c60e846508c62d0c62a804b04aa09240bf8bfd037a00cc5c880ff0026316400387211b3a057c29c8c5c800f00cc5c880ff031a315a001c08d18ba06ec0018c5b0012038c2ba8b430076315400384610df205fc0ee873d00aa000c62d8009168600ec62a808d000e118437c804b01360e1c0098c59078e029c1fc855d00b5001e00180091686001c0298068800f31740018c5b0aea038c0098c59093a06ec03c803d000e1ae439c8ea6807b00ec62a803d179200fc02a804318c20a940228c4e80ab000c0048b4300aa0e5c3b340559bde000c62d80e300662e440b28e4d1549010e1e3851f1b9d00fe0018009168600ec62a804b18ba316c2ba80e30376004c62c808d0e7a1f040ee81e11a6e05fc1658097051e313a01ec00318ba316c2ba80e3037600f46278043008a318401f8db70e7a3a9a01fc033172203fc01d8c55007e3172022c29d000600245a1808d0556312c14482d8808700cc5c880ff0076315400180091686317462d857501c6004c62c849d037613343e087c50f8636dc3f1873f1d7231dc0ee851518ae05fc3818e2301d612c42de8c611702194201ec033172203fc01d8c5518ba000c62d857501c6004c62c849d037601e40b88c61007a13343e08db7007f3ae463b85150cae315a01ec033172203fc01d8c5518ba000c62d857501c606ec33782cb18be078412d873d18ae36dc63b403b800600245a18c5d18b615d40098c59007601a2001c05d18aa31740dd801318b200cc5c88043007e000c5a1846718a201fc3828de30ac636dc0228eb918ae2f242548183039e1212001c05d0006315c01e83971785000e02180030026316462e849d037601e40468a3300ae147c0c18bc91a8e015474e80db08062a9201ec00300662e4402e8c55007a31740dd801318b201d41668def00cd00fe021803f0006004c62c805d18aa0f040198b91007a317424e81bb00c62d0c03b8c5700ea0b340228def0f6611141f1806780ce082203bc01318b212740198b91011a28cc02b85150a3e060c5e4872102461ecc2b882010889018e1e0846718a2321422240578e920f4400f802b0952013c02b847f0d8e065c0d48793012d015e254804f0f3a02645d38e2a809f120402b893e808b000c0098c5918ba12740dd807900b201d47144043807e004c62c805d18aa0f0462e803317222ff429c82b70e6a1ee405f846707c62d0c1898068807f00cc5c8805d18aa00f462e801318b200fc5fe8101030214e4027811e807f017462a8c5d0376004c62c8033172228cc021857100fe2d0c02280db01c22a94627803f04fe32241498062808b00cc5c8801318b231740dd805d18aa010c2b8807f168601145e4839700ed01fe233829680ef15ec2b8800300662e4402e8c55007a004c62c8c5d093a06ec03c8aa500a60c346ea817f1bde346403383470a862f0c27c8748808b010c2bd8571000600cc5c8805d18aa00f40098c5918ba12740dd8079011a28cc07f8d87008a1e9c0bf8b430a2a145c62b87490056007c1e881a9013208bc04b40438006004c62c805d18aa0f040198b91007a317424e81bb00f2023426a84dd08c212a462b805900ea3754714879f1bc60fac6288043178501d606a80db168601a61cb8aa480c7065c6fe404f953e0ada001c20900c6013c28a805d18aa004c0468a330afe10e45e18c5f095210942e984d90bae3184001819f05620aac62983231895013e05280331722017462a803d002631640278bc900d22a9403a8c57178602ba03ac29d011a12a428f8749084a0b9c013843907c2317c62985d305623182034c04f179201a41278c4e80d30234151829f054a314c6258c6100fe01b2027c03317223ae40348aa5049e313c0098c59011a0a8c14f82a518a6312c630804f09562fe2034cd470df6039a02ec075179200cc5c88c5d00d23ae46db873d00ba01dc05281b90ae204245a1847d09a901de62e8075179201a40198b9101fe004c62c849d037601e451987a7190e035406d8c4f16862a9401f847d174e09fc3ca40698a2a145c03440758026316462e849d037601e40198b911d462a9401a80db00ea2ff40e780770a6e05f474b807d011a0a7406784ab18c20ac4155831d18a501de25b8c571d462a9406d8033172201740098c5906ba1bd437d87990e7e0bac081846109a901d655280331722))) (q (q (ReplayFast.packedGroup 6 0x15fc5a782668097180c1af40058006184400181ab0a7a2f7c3318007166e3ad42ef85c306621534295868f02821aa460c800502da05bc0b48319063e03242f7400580063064003868f166e1aa45ef86631d6a177c19886a5000a1a32023c6dd0df900e607a80f91d69001e001814103a23bf43088006802b2a3c2158a90800f3064002c23b0505000e0038cef00be15343508eb5002a02f402b8063000600141b5835501c90016003805f00061aec2a68eb5000a14b459b852b002a02f40238cef00ae012c75685df019e03cc031806b0afe03b4068868f0d42140c3a08ee70bfe38cc311800d007201561af86dd0dfa230a01cc3f5000201543a186748007001c296805f1d5a3ad459b854d19de005405e80570bbe0014295804b019e03cc031806b07ea15fc076868f0e82003401d80031dce17fc719862305ae35cc01c8065046e00041a286ea80cb1b741af40398dfa1e5a001c05f000e153475a852b002a02f40238cef00ae018c60c868f0d42140c1b580e500ca001402f8eb5166e00540038ead0a9a33bc05e8057019e03cc296852b008e012c0a785df00c601ac2bf874107ea1a841b580e5009208dc076824b0072189c0c380730e9e074c185868f0a06003401d81531e7603441c585710d4a0ca4426800317aa0a8467481bb1bd63654641840711b901ae3508cef0c723b9c1b5840101c9018e025800700be3ad400a80bd0a9a151c3118005166e3ab46778057019e03b407985df008e14ac3a0852d00c6184c21f81a70e8212cc187857f023201dc3c087bd113d018e1c680630afd019e033895712d1019e2fc85fd12d5018e3c081a70159015e0e885951e1d01565388bb10b162edc0618bbc808f017c75a80150d0215b4033400780be001459b80470d5a087419880070a661a4c2768cb50566044c25c400780be3ad41d28b370d5a001c10e83311ad235cc00a80050a9a0cb409485ff0d7e0842023c0471dee012a023c00500be3ad42a680550c2a0ecc02382b3097211b43a2405580be3ad4002854d00aa02dc1d982b303ae12e202ac00d06b2012c02f8eb5002a2cdc0a7805503b6033a02ac04b000a017c75a854d000e197c34185430ca6217c1d9404b8da2056436586831dfa148402a8025001a0d64193854d0a863c1c59b805f1d6a00540e8804b00ae38640fa404b8a460b0402585f080ab0154290861480ab14840ac86d10d961a0c77e8a2f0a9a150c02f8eb5002a001476c808b076500562a684a709561662002c05f1d6a1534798800500d6005402a80f1024a32d202ac00500aa13b4078405580d615b400286a500aa1a3c04340558a9a01e403585430c460154002805f002a35cc798830300c601d203cc06b0ada0014352805f1d6a110c29081590d961b4400686831dfa28bc0e88ed90c6213bc09b86c3073e1eec041406b80be3ad4035854d09a2019c34185430ca602f40068b370182001403183b280d7001402f8eb500d61b2c255806680d73ad42a686830a8600340304067800e07b2002c05f1d6a153400286830cf23b442a18efd094e064c2378a1300d6019c02f8eb50a9a1a0c2a184a70d92104c0b9406b9d6a129c311806787ba1362002c05f1d6a110c2a68b37000e1b2c03385431dfa1db40c985df02ce1fb422a86231c563b9c26b8691000a1854752857f1446290c2168a4080cf153479884ed001a077a02fcb370a9a017c033818b1dfa151c341849f0011019e2a6805f001a3cc4098830300c5017e59b805f0d5a35cc03c806700121a9409d853309da06fc32c826f002a01ac6b3406780be01e40ac84af00ce01fe1a3853280f3017c356858102b235cc1d28b370a9a1a3c296852b0e8201fc2b6865d0152024c00480ef0d4a0b5c346862309f601e41c6875280ff017c608854d02b21ab40038665095e150c345852b1ae618940b680798d76027a02fc07900fe020467786d10d9e1a0c77e81c9166e02a470c854d0a86017c0b08a35087e191c006857f000a185404b835905f5025e0fa89891326263c27885cd09d1020603f81610d9e1a0c2a685431e0e33bc006807901ee03bc01283590afe18541f9407f80f201fc2a68571039a020405c80bb01a2079407b80ef01d20b0c3528d7d0292025c34786a10a5a14ac2908741017a15fc79d80150ada0e541fa868d04ce049c2e282250d7639ac04c83710c56151a04cc1c50a6e02642a082ad0136028c3c684970f1e2d84561827d0ee5028e156856b0fba1f846ce8e9d053e300416d89711731026e0e284a10a2e15ac66d87df053e374c56182d308622af204cc41504d615ac3f08e9d05423bdc27b4097801a020e1ac87aa8103073459b8083001e0b142578081074d020e0e6807900fe1b2c3418efd01060b040f3818f0a4200341ac80970c2a097a04bc54d0a421b2c341858d1e5e0eca041c6cb0d063bf459b8083019d01fe59b80f500fe2a740e685dd012e1b2c76881e6812f073425780819942079a03fc0f50a9a1b3c36886830572150c257807e80f3153403c85470a86072434186cf01ca001c3658a2f02de0ccc316866480f301e436886cb0d063bf45178ed901060204045cde50971020e066862d02de18ca040c0790a420af203ccb37095e01e42ea866508aa188c006854d0d221b1c10b83891afa2cdc107407f966e112c0078eaf1df901e610b84af000e) (ReplayFast.packedGroup 6 0x148425586a11e1e01ac06380210bde01c4006813100de000406a857f04f61a8410a8155011e01740728f1f06b6016c045898307a60bfa02dccb9172e2e745c983bb03390086038852109561a8405e80211822039202cc57f00361b9c3c0806680af1484255864700de15fc03486a1001a1d04659871f0e92031415f85db00b63cf41ef8d3d003625b473984d901a2015c000805900ba24e465c8d2316ee14e45d7405d8c06086a02ccbc1171e2ef45bf8bb103b2042a02bc8c500820d7c412860307fe154467b40178a56005c3a081ab0e06018429580170e8206ac02d86a1015e1a24296800d083e34f401580270e0615fc00180690196184402e85691832001c11d824d038617ac32380b70d820a6402b80cf01f60794462804106be20940bb860307fe303c29c8058816f15fc296800300d2003471d88c500820d7c41286030aee0dd4482405b86fe032a00bc0030a561a8429680c30afe005c2be806f00b60dfc3858049019a01ca02dc0170afa01bc13880030a561a8429680c30afe01a404b805b016e190c064826700e61f2c2f986bb047e012405c804f0ec61ad42718b7111a5005e296800d002e15641c3806f1ce5005e29586a10a5a15fc0068131002e01bc1478557042e0fd4039814304e61f2c0938151118a0ed4027820d11d5005e001852b0d4214b4061857f002e1f2c066c2170191005e001852b0d4214b4061857f042e032413380730d76012404382510912005a064c3f500a2098c2ab86430425020e006852d026214ac244857f04f6000c35083df0f02020c79e806701921aec00480cc80cf019c2bf40cd846e00ec44e83451135013e2968608800f001c1bb804f14dd001e0038a7081971a84006874102aa02fa064c00d0a5a04c400180690d4200ec01f800905ba162c4884009807614b4462800906bd024e076823309b1020e0498082810f024c04340c781260982062c0930ca9030e0498278817f024c16340bb81262d3a05cc093018d02de0498e32816b024c3f240b3812605e2058c093045d02be049819e815b024c0ad40ab812616d2053c0931e2d029604981f68147024c71a409f8126322204dc093016101be049806e8133024c346409781261b1a02ec09300b9025665f8ad9085a3312049c68f0a4902360328df6810312f434b80808117172450240898aae07aa043c11503f501ce0398266810700340b5845e81032ed4535843b176d01fe11a8dd880f310cc2158aea80ef31b43af8ab280471a74011407583a233ba039c6bb047101ae0a7852080d324b436e88ec80cb0e0471d406381aa061c0dd8ce306b90186320877080bf00ec705803e80b333dc68584371605015e358858280a71b74467403f91b61b744704009844614ac3478557045e15fc30182f70d4204ac00486110a5a05540d581310e6e0b1c36e88eb0dfa162a004c68f0aae08bc2bf852b0256000c35085a10a5a014c00486dd00ae23aa004c2f711be00fc48b80091155015e10688e8808306bc462403984da01a2014c3cb06010096001853a8037074414340098236055c76b8206800f2efc21b8bb0800b0ba46ec400380061aa45ef81ab028214f4323838b000a001c00486a50072006c3498cb5056612e432c808b0afe054c21f83db08e616141b58365001a009401481ff12f20ffc4c2402986c21b6440e87eb0b4623c200dce1900720024002800d00062f7c3318141166e010477e81d10bbe3ad41a0805700b209bc1c480290036181c1104059800a2cdc0018bdf028206ac33180391dfa07442ef8eb5004a033c077854d0a8600243528007001a35cc1b58359145211cc08b405780120014006803906820094003854d00ae35cc11783591451015e01c854d0082150c22780030a7a2f7c3318b3702823bf40e885df03563ad42ec8643028a002435286a904de039404a801b147604d2020c00509e614ca01cc039068e000c00486a9037e00142994039800606ac29e85c302821aa4004845903a203941b58e19145e06fc19886a5000e00140068d91004a0d047618a288013001c002800317be198c29e814103561aa459b854d02da19fc0048c0d00721a2c2a18efd0eda194c0b485df09720cac6a08c470a6500e600380030d522cdc0d58009181a19fc01c8041018211c430640418072000c33f800717be198c29e814103561aa459b85c304ca074435f85fe80730014159807e800f1534798800d00062f7c003830300ae0164352812d0262010434984ed0072045a02cc057000e001400185970cfe00e4276853280af001c2a68f31001a000c35482b30a8e04c40b78168807300340018bdf0cc614f40a086a9166e3bf40e880e50bbe20a4030400780062f7c3318b37074a35cc00385df0072001400680030a7a34f42998d75068d00e6001853d17be198c1d28b371ae6001c2ef845902fe15fc198814701da03cc2c0803901a201241858005001a050435485bd0d2613b429382b30a22196402c8a770e3e0b8c1948627011a1d3c1258bd5054201cc0dd82291ac61d1c2508de315a602246414007801a000c75a867f067e32d40984005800a05540014005800606ac59b852b0d521a3c00280090d4a067c66b86bb000e0cc411d85ee800f000c2a68bdf0a5a2cdc0d58663000e033c00286a90012050411580ef0d4a14ac347819f0e1a335c35d8d7d0622)) (q (ReplayFast.packedGroup 5 0x14ac296800d1a7a34ec098852109563ab435086cf0af6160400083a1070201941d680450bbe006c04c8621017a163c32240118006002c295852d001a34f469d87490a4212ac35086cf0002029c0088689002a02b468f807f066602f200ac00d026212ac367857b0b020054083817b003a1b0c022401d8af6027c0d182c3091a136200ac00d026200947038f3702f6123431b401181460264099801d05e9002e00886a10d9e0e2c2c0800d0076002c00a80491ae600fc04981a702a637aa00ac6a1002215ec2c08093003e06c2005c00d0a5a1a8429084ab002205fc367838b1d5a16042bf852b0002000c034857109a6002c03d8c45072e3c4c24080c10bbe01b404f8065036601d401f80bf002a008c027802107ce086c3d040238ee2200405e4021983217cc0018069009e324c3e687ef0b561c5a00ac461001a00ec1a186bb004200e400a80db03ba1cfc37d87b71c6e0d7401b8bab040e2ea47468bae802b00541cc8aed12420f9c4884015804600ac29c8014805701e4579402395ce10ac57740218c7e1dc415780bc8017069c005807d0bbd007e1c0860c80230044296800d0076007c023835e803f003401d8043003e0bf402f8d73119e1b7446c401f800614b4034876f0f9e1414304401984a63062008c52109563ab435086cf0002003430880bd002212fc0ca85df004202d2008c00d000214842c0852b057e006430886130c8e15fc0088231002e1e0445588a90046228a00cc6a10d9e14b400080031a3e007c0018d1f00023114350852109563ab4367852d001a184c30883f507f602f423d8019016a0274010c3a10711007e29084ab0d4200b4013802b003e0f2c1e686130c220fd405e847b015600ba00bc0030d4201d479980250e1205da000c00104a6002612b8c188003085c296800d002e16042bd806f001204c4001852b0d421b3c02b85210956030c2bf804100021aec0108f0f09b203e4027804b072a184405e404b8ce61e0407280490122092c313823715a2018c04a4021802e1484006852d0b0215ec03780090d42000c29580c300821b3c02b84ab0162190c0448020808315ec00683f504c602ec05886430112030417a4009870e39ca000c6a1002e1b3c60c823b000614b429585810af6015c037857f04f6003400088c500960034296852b0d421b3c60c83210afe01dc38a800900822bb45f18ced027e2d72000c52d001a04c4001852b002e16042bd86a10d9e015c2bf800114e22ec42168bb6800301c429586a1002e1b3c60c83210086000c29685810af6015c29084ab00de00040588021818219cc041400180de306411d800d02620164038857f0072) (ReplayFast.packedGroup 4 0x14946fb80030c260004021852b1d5a1484005857f0a5a003400280731b9e12c40138d3d0bee015400340058006184c00c40018006184c60c852b001615fc2968001001a001436085570ab215f40098d5f04062f1400b874104a60212002c0030c261a8429580090d9e002c29685830e161c3c0028051014a16e41b38096800b15fc006886d0c7e0fbc09880050142015404040038d4200040018051005202ca001c00d0a4214ac0008003006a373a001c0031832002c1298752800714ac00484890a42002c2bf852d00061a8400686bb057e1844043800f0b06155c1fa82570029003e00186bb0a5a1a84004852b0c22021c29082bf09121b3c005857f000200343858011002a0e5c07785af097e09c400780a905e61cbc046401580e61ad4029803c8023030c77a40098a561a84000800d00120d5420081d31de900261aa8049001615fc29586a10d9e1484008800900e5004635082bf1b9e306418c809a801715fc295852d0002000c350800d0d9e1484168800b088604c469e817f0e9234ec00a80a700220c2c024801b014602647378e0702660c64194803104961d3c6408ce90065006e00a801102aa002c296800d1a7a148425580030a5634ec00a80110036000405e859d0099006e3448a3b0b2202f200ac0030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30546 : (runProg 6 (evenMask 217) (s30546,get4 s30546 0) p30546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h64 h76 h82 h84 h96 h100 h108 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30546 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 (R u65 Z847 65) 82),Z5761,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1765,Z7336,Z1765,Z1765⟩,Z2677⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4644,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z6759,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z1966,Z7644,Z1966,Z1966⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u82 Z1319 82),Z6876,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2145,Z7825,Z2145,Z2145⟩,Z3372⟩,⟨⟨Z653,(R Z5400 u120 120),Z653,Z653⟩,⟨(R u126 Z1536 126),Z7070,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u108 Z2498 108),Z3586⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z915 82),Z6006,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R Z1814 u100 100),Z7423,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2746⟩,⟨⟨(R u7 Z302 7),(R (R Z4741 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z6791,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z7699,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z464 u12 12),(R (R Z4870 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1373,Z6900,Z1373,Z1373⟩,(R u108 Z2225 108),Z3424⟩,⟨⟨Z693,(R Z5584 u120 120),Z693,Z693⟩,⟨(R u127 Z1595 127),Z7129,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2560,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4032 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1001 84),Z6622,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1879,Z7472,Z1879,Z1879⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z326 71),(R (R Z4782 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),Z6823,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,Z7748,Z2041,Z2041⟩,(R u126 Z3207 126)⟩,⟨⟨Z519,(R (R Z4899 u12 12) u76 76),Z519,Z519⟩,⟨Z1393,Z6941,Z1393,Z1393⟩,Z2339,Z3473⟩,⟨⟨(R u7 Z720 7),(R (R Z5622 u96 96) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z7170 u111 111),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2620,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4364,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z6732,Z1032,Z1032⟩,⟨Z1924,Z7596,Z1924,Z1924⟩,(R u127 Z2868 127)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4823 u12 12) u76 76) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),Z6850,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),(R Z7784 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R Z3289 u63 63) 64)⟩,⟨⟨Z623,Z5019,Z623,Z623⟩,⟨(R (R Z1469 u30 30) u61 61),Z7017,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2396,Z3546⟩,⟨⟨(R Z783 u12 12),(R Z5645 u96 96),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1717,Z7267,Z1717,Z1717⟩,Z2656,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3821,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R Z5814 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,Z7356,Z1771,Z1771⟩,(R Z2688 u20 20)⟩,⟨⟨Z268,(R Z4684 u120 120),Z268,Z268⟩,⟨Z1105,Z6767,Z1105,Z1105⟩,⟨Z1973,Z7661,Z1973,Z1973⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4853 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,Z6886,Z1337,Z1337⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7836,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3378⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5439 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1547 u96 96),Z7075,(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u57 Z2512 57),Z3595⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3892,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),Z6130,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1819,Z7445,Z1819,Z1819⟩,Z2758⟩,⟨⟨(R u7 Z308 7),(R (R Z4745 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),Z6810,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z7712,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z485,(R (R Z4878 u12 12) u76 76),Z485,Z485⟩,⟨Z1378,Z6920,Z1378,Z1378⟩,(R u108 Z2271 108),Z3430⟩,⟨⟨Z700,(R (R (R Z5595 u96 96) u100 100) u120 120),Z700,Z700⟩,⟨Z1611,Z7145,Z1611,Z1611⟩,(R (R (R Z2585 u18 18) u54 54) u58 58),Z3647⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4112 u120 120),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u84 Z1005 84),Z6713,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1895,Z7478,Z1895,Z1895⟩,Z2826⟩,⟨⟨(R u71 Z330 71),(R (R Z4795 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1184,Z6831,Z1184,Z1184⟩,⟨Z2052,Z7753,Z2052,Z2052⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z540 u76 76),(R Z4980 u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1407,Z6975,Z1407,Z1407⟩,(R Z2346 u125 125),Z3501⟩,⟨⟨(R u71 Z733 71),(R Z5627 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z7217,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2634,Z3707⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4456 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1046,Z6740,Z1046,Z1046⟩,⟨Z1937,Z7606,Z1937,Z1937⟩,Z2885⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4828 u12 12) u76 76) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),Z6858,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),Z7798,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3321⟩,⟨⟨Z629,Z5042,Z629,Z629⟩,⟨Z1475,Z7026,Z1475,Z1475⟩,Z2423,Z3551⟩,⟨⟨(R Z806 u76 76),(R (R Z5677 u100 100) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1729,Z7278,Z1729,Z1729⟩,Z2660,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z897 82),(R Z5844 u120 120),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1787,Z7377,Z1787,Z1787⟩,(R u84 Z2701 84)⟩,⟨⟨Z287,Z4704,Z287,Z287⟩,⟨(R u82 Z1115 82),Z6772,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1977,Z7673,Z1977,Z1977⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z4859 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,Z6891,Z1349,Z1349⟩,(R u108 Z2177 108),Z3385⟩,⟨⟨Z683,(R Z5503 u120 120),Z683,Z683⟩,⟨Z1565,Z7097,Z1565,Z1565⟩,(R u121 Z2538 121),Z3609⟩⟩,⟨⟨⟨Z35,(R (R Z3990 u12 12) u76 76),Z35,Z35⟩,⟨(R u84 Z948 84),Z6326,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1825,(R Z7450 u111 111),Z1825,Z1825⟩,(R Z2767 u125 125)⟩,⟨⟨(R u7 Z317 7),(R (R Z4749 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z6815 u111 111),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z7721,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z489 u76 76),(R (R Z4883 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1385,Z6926,Z1385,Z1385⟩,(R u108 (R Z2291 u76 76) 108),Z3446⟩,⟨⟨Z704,(R (R Z5605 u96 96) u120 120),Z704,Z704⟩,⟨(R u64 Z1615 64),Z7150,(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u82 Z2596 82),Z3661⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4240,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z6718,(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1903,Z7582,Z1903,Z1903⟩,(R Z2846 u63 63)⟩,⟨⟨Z334,(R (R Z4802 u12 12) u76 76),Z334,Z334⟩,⟨(R Z1205 u20 20),Z6840,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2058,Z7761,Z2058,Z2058⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨Z545,(R Z4985 u96 96),Z545,Z545⟩,⟨(R (R Z1419 u12 12) u20 20),Z6990,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,(R u126 Z2382 126),Z3517⟩,⟨⟨(R u71 Z745 71),(R Z5633 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z7242,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2644,Z3715⟩⟩,⟨⟨⟨Z194,(R Z4464 u96 96),Z194,Z194⟩,⟨Z1070,Z6746,Z1070,Z1070⟩,⟨Z1954,Z7613,Z1954,Z1954⟩,(R u64 Z2898 64)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4832 u12 12) u76 76) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),Z6864,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z7806,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326⟩,⟨⟨Z641,(R (R Z5244 u96 96) u120 120),Z641,Z641⟩,⟨Z1487,Z7055,Z1487,Z1487⟩,Z2454,Z3570⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5695 u100 100) u120 120),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1746,Z7295,Z1746,Z1746⟩,Z2664,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 (R u82 Z904 82) 84),Z5855,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1802,Z7387,Z1802,Z1802⟩,Z2735⟩,⟨⟨Z295,(R (R Z4735 u12 12) u76 76),Z295,Z295⟩,⟨(R u82 Z1121 82),Z6785,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u7 Z1987 7),Z7689,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z440,(R (R Z4864 u12 12) u76 76),Z440,Z440⟩,⟨Z1368,Z6895,Z1368,Z1368⟩,(R u108 Z2217 108),Z3412⟩,⟨⟨Z689,(R (R Z5518 u96 96) u120 120),Z689,Z689⟩,⟨(R Z1578 u63 63),Z7111,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u121 Z2548 121),Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4000 u12 12) u76 76) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 (R u82 Z997 82) 84),Z6510,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1834,Z7463,Z1834,Z1834⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z321 71),(R (R Z4774 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z6819,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2033,Z7741,Z2033,Z2033⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨Z493,(R (R (R Z4891 u12 12) u76 76) u120 120),Z493,Z493⟩,⟨Z1389,Z6937,Z1389,Z1389⟩,Z2310,Z3469⟩,⟨⟨(R u7 Z713 7),(R Z5611 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u64 Z1625 64),Z7158,(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R u82 Z2605 82),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4292,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1013 84),Z6722,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1920,Z7591,Z1920,Z1920⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4810 u12 12) u76 76) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6845 u111 111),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7771,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z611,Z5005,Z611,Z611⟩,⟨(R (R Z1443 u76 76) u96 96),Z7003,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u126 Z2390 126),Z3524⟩,⟨⟨Z774,(R Z5639 u96 96),Z774,Z774⟩,⟨Z1706,Z7259,Z1706,Z1706⟩,Z2649,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4508 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1075,Z6755,Z1075,Z1075⟩,⟨Z1960,Z7621,Z1960,Z1960⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4836 u12 12) u76 76) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1291,(R Z6871 u111 111),Z1291,Z1291⟩,⟨(R u121 Z2126 121),Z7818,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353⟩,⟨⟨Z649,(R Z5348 u96 96),Z649,Z649⟩,⟨(R Z1498 u125 125),Z7061,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u64 Z2474 64),Z3581⟩,⟨⟨(R u1 Z827 1),(R Z5700 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1761 u100 100),Z7301,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2669,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5771 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1766,Z7337,Z1766,Z1766⟩,Z2678⟩,⟨⟨Z247,(R Z4664 u120 120),Z247,Z247⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z6762,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z1969,Z7645,Z1969,Z1969⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u82 Z1322 82),(R Z6881 u111 111),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7830 u111 111),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3373⟩,⟨⟨Z654,(R Z5405 u120 120),Z654,Z654⟩,⟨(R u126 Z1544 126),Z7071,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R Z2504 u111 111) u128 128),Z3587⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z6022,Z935,Z935⟩,⟨(R Z1815 u100 100),Z7428,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2748⟩,⟨⟨(R u7 Z304 7),(R (R Z4742 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),Z6807,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z7705,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3046 121)⟩,⟨⟨Z472,(R (R (R Z4873 u12 12) u76 76) u120 120),Z472,Z472⟩,⟨Z1375,Z6901,Z1375,Z1375⟩,Z2235,Z3425⟩,⟨⟨Z695,(R (R Z5589 u96 96) u100 100),Z695,Z695⟩,⟨(R u127 Z1597 127),Z7130,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R Z2581 u54 54) u58 58),Z3642⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z4038 u12 12) u76 76) u120 120),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u84 Z1002 84),Z6646,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1885,Z7474,Z1885,Z1885⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4786 u12 12) u76 76) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),Z6824,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2042,Z7749,Z2042,Z2042⟩,(R u126 Z3208 126)⟩,⟨⟨Z531,(R (R (R Z4901 u12 12) u76 76) u120 120),Z531,Z531⟩,⟨Z1394,Z6961,Z1394,Z1394⟩,(R (R Z2342 u111 111) u125 125),Z3475⟩,⟨⟨(R u7 Z722 7),(R Z5623 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z7173,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2622,Z3692⟩⟩,⟨⟨⟨Z141,Z4416,Z141,Z141⟩,⟨Z1038,Z6733,Z1038,Z1038⟩,⟨Z1925,Z7599,Z1925,Z1925⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z343 7),(R (R Z4824 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1265 121),Z6851,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),Z7785,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3317⟩,⟨⟨Z624,(R Z5033 u120 120),Z624,Z624⟩,⟨(R (R Z1470 u30 30) u61 61),Z7022,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2402,Z3547⟩,⟨⟨Z788,(R (R Z5647 u96 96) u120 120),Z788,Z788⟩,⟨Z1723,Z7270,Z1723,Z1723⟩,Z2657,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3822,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z5817,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z7364,Z1773,Z1773⟩,(R Z2690 u20 20)⟩,⟨⟨Z269,Z4688,Z269,Z269⟩,⟨(R u82 Z1107 82),Z6768,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1974,Z7662,Z1974,Z1974⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4855 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z6888,Z1341,Z1341⟩,⟨(R u108 Z2164 108),(R Z7846 u111 111),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3380⟩,⟨⟨Z679,(R (R Z5440 u96 96) u120 120),Z679,Z679⟩,⟨Z1553,Z7076,Z1553,Z1553⟩,(R u57 Z2518 57),Z3596⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3966,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,Z6146,Z943,Z943⟩,⟨Z1821,Z7446,Z1821,Z1821⟩,Z2761⟩,⟨⟨(R u7 Z314 7),(R (R Z4746 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),Z6811,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z7713,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z486,(R (R Z4879 u12 12) u76 76),Z486,Z486⟩,⟨Z1379,Z6923,Z1379,Z1379⟩,(R u108 Z2274 108),Z3441⟩,⟨⟨Z701,(R (R Z5596 u96 96) u100 100),Z701,Z701⟩,⟨Z1612,Z7146,Z1612,Z1612⟩,(R (R (R Z2586 u18 18) u54 54) u58 58),Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1006 84),Z6714,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1897,Z7568,Z1897,Z1897⟩,Z2831⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1191,Z6832,Z1191,Z1191⟩,⟨Z2053,Z7754,Z2053,Z2053⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z541 u76 76),(R Z4981 u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1415 u12 12) u20 20),Z6976,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,(R (R Z2347 u111 111) u125 125),Z3503⟩,⟨⟨(R u71 Z736 71),(R (R Z5629 u96 96) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z7221,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2640,Z3710⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4457 u96 96) u120 120),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1047,Z6741,Z1047,Z1047⟩,⟨(R (R Z1945 u46 46) u54 54),Z7607,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2888⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4829 u12 12) u76 76) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),(R Z6860 u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2112 121),(R Z7800 u111 111),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3322⟩,⟨⟨Z631,(R Z5044 u120 120),Z631,Z631⟩,⟨Z1476,Z7037,Z1476,Z1476⟩,(R Z2425 u63 63),Z3563⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5680 u100 100),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1734,(R Z7280 u111 111),Z1734,Z1734⟩,Z2661,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 (R u82 Z901 82) 84),(R Z5847 u120 120),(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨Z1788,Z7383,Z1788,Z1788⟩,(R u84 Z2707 84)⟩,⟨⟨Z288,Z4716,Z288,Z288⟩,⟨Z1116,Z6773,Z1116,Z1116⟩,⟨(R u7 Z1981 7),(R Z7675 u111 111),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z4860 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z6892,Z1358,Z1358⟩,Z2187,Z3386⟩,⟨⟨Z684,(R Z5506 u120 120),Z684,Z684⟩,⟨Z1574,Z7099,Z1574,Z1574⟩,(R u121 Z2541 121),Z3610⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3992 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),Z6410,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1828,Z7455,Z1828,Z1828⟩,(R Z2769 u125 125)⟩,⟨⟨(R u71 Z318 71),(R (R Z4768 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),Z6816,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z7722,Z2030,Z2030⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4886 u12 12) u76 76) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1386,Z6927,Z1386,Z1386⟩,(R u108 (R (R Z2292 u76 76) u100 100) 108),Z3447⟩,⟨⟨Z705,(R Z5606 u96 96),Z705,Z705⟩,⟨(R u64 Z1616 64),Z7152,(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2598,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4248,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z6719,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1905,Z7588,Z1905,Z1905⟩,Z2848⟩,⟨⟨(R u7 Z335 7),(R (R Z4807 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),Z6841,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2071,Z7768,Z2071,Z2071⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z599,(R (R Z4988 u96 96) u120 120),Z599,Z599⟩,⟨(R u84 Z1422 84),Z6993,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u126 Z2384 126),Z3519⟩,⟨⟨(R u71 Z748 71),(R Z5634 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z7251,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2645,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4492 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,Z6751,Z1072,Z1072⟩,⟨Z1956,Z7616,Z1956,Z1956⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4833 u12 12) u76 76) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R Z6866 u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),(R Z7809 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3328⟩,⟨⟨Z644,(R Z5245 u96 96),Z644,Z644⟩,⟨(R Z1495 u125 125),Z7056,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u64 Z2462 64),Z3572⟩,⟨⟨Z811,(R Z5696 u100 100),Z811,Z811⟩,⟨Z1755,Z7298,Z1755,Z1755⟩,Z2666,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R u82 Z905 82) 84),(R Z5860 u120 120),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1805,Z7412,Z1805,Z1805⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z296,(R (R Z4736 u12 12) u76 76),Z296,Z296⟩,⟨Z1126,Z6786,Z1126,Z1126⟩,⟨(R u7 Z1990 7),Z7690,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z459,(R (R (R Z4865 u12 12) u76 76) u120 120),Z459,Z459⟩,⟨Z1369,Z6896,Z1369,Z1369⟩,(R u108 Z2219 108),Z3413⟩,⟨⟨Z690,(R Z5519 u96 96),Z690,Z690⟩,⟨(R Z1579 u63 63),Z7112,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u121 Z2550 121),Z3627⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4004 u12 12) u76 76) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R u82 Z998 82) 84),Z6546,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1837,Z7466,Z1837,Z1837⟩,(R u126 Z2806 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z4778 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z6820,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,Z7742,Z2035,Z2035⟩,(R u108 Z3117 108)⟩,⟨⟨(R Z514 u12 12),(R (R Z4892 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1390,Z6938,Z1390,Z1390⟩,(R (R Z2316 u46 46) u61 61),Z3470⟩,⟨⟨(R u7 Z714 7),(R (R Z5614 u96 96) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u64 Z1626 64),(R Z7160 u111 111),(R u64 Z1626 64),(R u64 Z1626 64)⟩,Z2607,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4304 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1014 84),Z6724,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1921,Z7592,Z1921,Z1921⟩,(R u127 Z2862 127)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4813 u12 12) u76 76) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),Z6846,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2080 u120 120),Z7776,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z615,Z5006,Z615,Z615⟩,⟨Z1447,Z7010,Z1447,Z1447⟩,(R u126 Z2391 126),Z3527⟩,⟨⟨(R Z779 u12 12),(R (R Z5640 u96 96) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1712,Z7263,Z1712,Z1712⟩,Z2651,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4548,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,Z6756,Z1076,Z1076⟩,⟨Z1962,Z7622,Z1962,Z1962⟩,(R u121 Z2951 121)⟩,⟨⟨Z386,(R (R (R Z4838 u12 12) u76 76) u100 100),Z386,Z386⟩,⟨(R (R (R Z1310 u18 18) u30 30) u58 58),Z6872,(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R (R Z1310 u18 18) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z7820 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355⟩,⟨⟨Z650,(R (R Z5349 u96 96) u120 120),Z650,Z650⟩,⟨(R Z1499 u125 125),Z7062,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u108 Z2491 108),Z3582⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5705 u100 100) u120 120),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1762 u100 100),Z7302,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2671,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3809,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z5776 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1768,Z7347,Z1768,Z1768⟩,Z2680⟩,⟨⟨Z265,Z4668,Z265,Z265⟩,⟨(R u82 Z1103 82),Z6764,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1971,Z7646,Z1971,Z1971⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4849 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u82 Z1328 82),Z6884,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7834 u111 111),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3375⟩,⟨⟨Z657,Z5406,Z657,Z657⟩,⟨(R u126 Z1545 126),Z7073,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2507,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),Z6030,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1816 u100 100),Z7438,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2755⟩,⟨⟨(R u7 Z305 7),(R (R Z4743 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z6808,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z7706,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3047 121)⟩,⟨⟨Z476,(R (R Z4874 u12 12) u76 76),Z476,Z476⟩,⟨Z1376,Z6911,Z1376,Z1376⟩,(R Z2241 u111 111),Z3427⟩,⟨⟨Z696,(R (R Z5590 u96 96) u100 100),Z696,Z696⟩,⟨(R u127 Z1598 127),Z7131,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R (R (R Z2582 u18 18) u54 54) u58 58),Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4044 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1003 84),Z6654,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1893,(R Z7476 u111 111),Z1893,Z1893⟩,(R Z2821 u120 120)⟩,⟨⟨(R u71 Z328 71),(R (R Z4793 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),Z6829,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2047,(R Z7751 u111 111),Z2047,Z2047⟩,(R u126 Z3209 126)⟩,⟨⟨Z535,Z4950,Z535,Z535⟩,⟨Z1395,Z6965,Z1395,Z1395⟩,(R (R Z2344 u111 111) u125 125),Z3498⟩,⟨⟨(R u7 Z723 7),(R Z5625 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1680,Z7182,Z1680,Z1680⟩,Z2623,Z3694⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4451 u96 96),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1041,Z6737,Z1041,Z1041⟩,⟨Z1928,Z7603,Z1928,Z1928⟩,(R Z2874 u120 120)⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1268 121),Z6856,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2091 57),Z7786,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3318⟩,⟨⟨Z625,Z5034,Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7024 u111 111),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2403,Z3548⟩,⟨⟨Z799,(R Z5648 u96 96),Z799,Z799⟩,⟨Z1724,Z7272,Z1724,Z1724⟩,Z2658,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 (R u82 Z892 82) 84),(R Z5835 u120 120),(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1777,Z7371,Z1777,Z1777⟩,(R Z2691 u20 20)⟩,⟨⟨Z270,(R Z4699 u120 120),Z270,Z270⟩,⟨(R u82 Z1108 82),Z6770,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1975,Z7667,Z1975,Z1975⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,Z6889,Z1346,Z1346⟩,(R u108 Z2166 108),Z3382⟩,⟨⟨Z680,(R Z5441 u96 96),Z680,Z680⟩,⟨Z1554,Z7077,Z1554,Z1554⟩,(R u57 Z2521 57),Z3606⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3976 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),Z6210,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1822,Z7447,Z1822,Z1822⟩,Z2764⟩,⟨⟨(R u7 Z315 7),(R (R Z4747 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),Z6812,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z7718,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4880 u12 12) u76 76) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1381,Z6924,Z1381,Z1381⟩,(R u108 Z2280 108),Z3443⟩,⟨⟨Z702,(R Z5598 u96 96),Z702,Z702⟩,⟨(R u64 Z1613 64),Z7147,(R u64 Z1613 64),(R u64 Z1613 64)⟩,Z2589,Z3651⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4204 u96 96),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z6715,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1899,Z7572,Z1899,Z1899⟩,Z2832⟩,⟨⟨(R u71 Z332 71),(R (R Z4797 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,Z6833,Z1197,Z1197⟩,⟨Z2054,(R Z7756 u111 111),Z2054,Z2054⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R Z543 u76 76),(R Z4983 u96 96),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1416 u20 20),Z6977,(R Z1416 u20 20),(R Z1416 u20 20)⟩,(R u126 Z2377 126),Z3505⟩,⟨⟨(R u71 Z739 71),(R Z5630 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z7225,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2642,Z3712⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4458 u96 96) u120 120),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1049,Z6742,Z1049,Z1049⟩,⟨Z1951,Z7610,Z1951,Z1951⟩,(R u64 Z2896 64)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4830 u12 12) u76 76) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),Z6861,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),Z7801,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3323⟩,⟨⟨Z632,(R Z5048 u120 120),Z632,Z632⟩,⟨Z1484,Z7047,Z1484,Z1484⟩,(R Z2426 u63 63),Z3568⟩,⟨⟨(R Z808 u96 96),(R (R Z5690 u100 100) u120 120),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1735,Z7281,Z1735,Z1735⟩,Z2662,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 (R u82 Z902 82) 84),(R Z5850 u120 120),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z1790,(R Z7385 u111 111),Z1790,Z1790⟩,(R (R Z2713 u100 100) u120 120)⟩,⟨⟨Z289,(R Z4724 u120 120),Z289,Z289⟩,⟨Z1118,Z6782,Z1118,Z1118⟩,⟨(R u7 Z1984 7),Z7676,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z4862 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,Z6893,Z1363,Z1363⟩,Z2189,Z3388⟩,⟨⟨Z685,(R Z5513 u96 96),Z685,Z685⟩,⟨(R Z1576 u63 63),Z7101,(R Z1576 u63 63),(R Z1576 u63 63)⟩,(R u121 Z2544 121),Z3611⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3996 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),Z6426,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1830,Z7461,Z1830,Z1830⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z319 71),(R (R Z4769 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),Z6817,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2031,Z7735,Z2031,Z2031⟩,Z3071⟩,⟨⟨Z491,(R (R Z4889 u12 12) u76 76),Z491,Z491⟩,⟨Z1387,Z6930,Z1387,Z1387⟩,(R u108 (R (R Z2293 u76 76) u100 100) 108),Z3449⟩,⟨⟨(R u7 Z707 7),(R Z5609 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1623,Z7153,Z1623,Z1623⟩,(R u82 Z2599 82),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4264 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z6720,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1914,Z7589,Z1914,Z1914⟩,(R Z2849 u63 63)⟩,⟨⟨(R u7 Z336 7),(R (R Z4808 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1208 u20 20),Z6842,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7769,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z602,(R Z4989 u96 96),Z602,Z602⟩,⟨(R u84 Z1429 84),Z6994,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u126 Z2386 126),Z3521⟩,⟨⟨Z758,(R (R Z5635 u96 96) u120 120),Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z7254 u111 111),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2646,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4496 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1073,Z6752,Z1073,Z1073⟩,⟨Z1957,Z7618,Z1957,Z1957⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4834 u12 12) u76 76) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1282,Z6867,Z1282,Z1282⟩,⟨(R u121 Z2123 121),Z7810,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3351⟩,⟨⟨Z646,(R Z5310 u120 120),Z646,Z646⟩,⟨(R Z1496 u125 125),Z7059,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2463,Z3574⟩,⟨⟨(R u1 Z823 1),(R Z5698 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u100 100),Z7299,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2667,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 (R u82 Z906 82) 84),(R Z5866 u120 120),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1808,Z7413,Z1808,Z1808⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z297,(R (R (R Z4738 u12 12) u76 76) u96 96),Z297,Z297⟩,⟨Z1129,Z6787,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z7691,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z461 u12 12),(R (R Z4866 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1370,(R Z6898 u111 111),Z1370,Z1370⟩,(R u108 Z2223 108),Z3415⟩,⟨⟨Z691,Z5559,Z691,Z691⟩,⟨(R u127 Z1592 127),Z7120,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u121 Z2551 121),Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4012 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 (R u82 Z999 82) 84),Z6578,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R Z1839 u44 44),Z7468,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z4780 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),Z6821,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2036,Z7743,Z2036,Z2036⟩,(R Z3119 u128 128)⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4895 u12 12) u76 76) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1391,Z6939,Z1391,Z1391⟩,(R (R Z2318 u46 46) u61 61),Z3471⟩,⟨⟨(R u7 Z716 7),(R Z5615 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z7161,Z1659,Z1659⟩,Z2613,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4308,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1015 84),Z6725,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1922,(R Z7594 u111 111),Z1922,Z1922⟩,(R u127 Z2865 127)⟩,⟨⟨(R u7 Z340 7),(R (R Z4817 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),Z6848,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7777,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z620,(R Z5009 u120 120),Z620,Z620⟩,⟨Z1461,Z7014,Z1461,Z1461⟩,(R u126 Z2393 126),Z3534⟩,⟨⟨(R Z780 u12 12),(R Z5641 u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1713,Z7265,Z1713,Z1713⟩,Z2652,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4584,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,Z6757,Z1079,Z1079⟩,⟨Z1963,Z7635,Z1963,Z1963⟩,(R u121 Z2952 121)⟩,⟨⟨Z387,(R (R (R Z4839 u12 12) u76 76) u100 100),Z387,Z387⟩,⟨(R (R Z1311 u30 30) u58 58),Z6873,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2131,Z7821,Z2131,Z2131⟩,Z3357⟩,⟨⟨Z651,(R Z5350 u96 96),Z651,Z651⟩,⟨(R u126 Z1533 126),Z7063,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u108 Z2493 108),Z3583⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5740 u120 120),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1763,Z7322,Z1763,Z1763⟩,Z2672,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3818,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z5799 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,Z7351,Z1770,Z1770⟩,Z2683⟩,⟨⟨Z267,Z4676,Z267,Z267⟩,⟨Z1104,Z6766,Z1104,Z1104⟩,⟨Z1972,Z7654,Z1972,Z1972⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4852 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u82 Z1331 82),Z6885,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7835,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3376⟩,⟨⟨Z663,(R Z5412 u120 120),Z663,Z663⟩,⟨(R u126 Z1546 126),Z7074,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2509 57),Z3593⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),Z6078,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1817,Z7442,Z1817,Z1817⟩,Z2757⟩,⟨⟨(R u7 Z306 7),(R (R Z4744 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z6809,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z7707,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3048 121)⟩,⟨⟨Z483,(R (R Z4877 u12 12) u76 76),Z483,Z483⟩,⟨Z1377,Z6919,Z1377,Z1377⟩,(R u108 Z2269 108),Z3428⟩,⟨⟨Z699,(R (R Z5591 u96 96) u100 100),Z699,Z699⟩,⟨(R Z1600 u96 96),Z7139,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R Z2584 u18 18) u58 58),Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4072 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),Z6666,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1894,Z7477,Z1894,Z1894⟩,Z2825⟩,⟨⟨(R u71 Z329 71),(R (R Z4794 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,Z6830,Z1182,Z1182⟩,⟨Z2048,Z7752,Z2048,Z2048⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z538,Z4977,Z538,Z538⟩,⟨Z1398,Z6974,Z1398,Z1398⟩,(R (R Z2345 u111 111) u125 125),Z3500⟩,⟨⟨(R u7 Z725 7),(R Z5626 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z7196,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2632,Z3696⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4452 u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1044,Z6738,Z1044,Z1044⟩,⟨Z1931,Z7605,Z1931,Z1931⟩,Z2884⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4827 u12 12) u76 76) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),Z6857,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z7797,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319⟩,⟨⟨Z628,(R Z5039 u120 120),Z628,Z628⟩,⟨Z1474,Z7025,Z1474,Z1474⟩,Z2412,Z3550⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5650 u96 96) u120 120),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1726,Z7273,Z1726,Z1726⟩,Z2659,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 (R u82 Z894 82) 84),(R Z5840 u120 120),(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1782,Z7375,Z1782,Z1782⟩,Z2694⟩,⟨⟨Z271,(R Z4700 u120 120),Z271,Z271⟩,⟨(R u82 Z1114 82),Z6771,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1976,Z7668,Z1976,Z1976⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z4857 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,Z6890,Z1347,Z1347⟩,(R u108 Z2173 108),Z3384⟩,⟨⟨Z681,Z5479,Z681,Z681⟩,⟨Z1564,Z7080,Z1564,Z1564⟩,(R u121 Z2535 121),Z3608⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3988 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z947 84),Z6270,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1824,Z7448,Z1824,Z1824⟩,(R Z2766 u125 125)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4748 u12 12) u76 76) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),Z6813,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R Z7720 u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z488 u76 76),(R (R Z4881 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1384,Z6925,Z1384,Z1384⟩,(R u108 (R (R Z2290 u76 76) u100 100) 108),Z3445⟩,⟨⟨Z703,(R Z5602 u96 96),Z703,Z703⟩,⟨Z1614,(R Z7149 u111 111),Z1614,Z1614⟩,(R u82 Z2590 82),Z3658⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4236,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z6716,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1902,Z7578,Z1902,Z1902⟩,Z2838⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4800 u12 12) u76 76) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1203 u20 20),Z6834,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2055,Z7757,Z2055,Z2055⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z544 u76 76),(R Z4984 u96 96),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1418 u12 12) u20 20),Z6986,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,(R u126 Z2380 126),Z3506⟩,⟨⟨(R u71 Z742 71),(R Z5632 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z7232,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2643,Z3713⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4460 u96 96) u120 120),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1058,Z6743,Z1058,Z1058⟩,⟨Z1953,Z7612,Z1953,Z1953⟩,Z2897⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4831 u12 12) u76 76) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z6863,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z7803,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3325⟩,⟨⟨Z635,(R Z5054 u120 120),Z635,Z635⟩,⟨Z1485,Z7051,Z1485,Z1485⟩,(R Z2427 u63 63),Z3569⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5693 u100 100),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1744,Z7294,Z1744,Z1744⟩,Z2663,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3839,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R u82 Z903 82) 84),(R Z5854 u120 120),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z1791,Z7386,Z1791,Z1791⟩,Z2719⟩,⟨⟨Z294,(R (R Z4734 u12 12) u76 76),Z294,Z294⟩,⟨(R u82 Z1119 82),Z6783,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u7 Z1986 7),Z7677,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z436,(R (R Z4863 u12 12) u76 76),Z436,Z436⟩,⟨Z1364,Z6894,Z1364,Z1364⟩,Z2207,Z3390⟩,⟨⟨Z686,(R Z5514 u96 96),Z686,Z686⟩,⟨(R Z1577 u63 63),Z7110,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u121 Z2547 121),Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3998 u12 12) u76 76) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,Z6470,Z969,Z969⟩,⟨Z1831,Z7462,Z1831,Z1831⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4771 u12 12) u76 76) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z6818,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2032,Z7739,Z2032,Z2032⟩,(R u64 Z3089 64)⟩,⟨⟨(R Z492 u76 76),(R (R Z4890 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1388,Z6934,Z1388,Z1388⟩,Z2295,Z3458⟩,⟨⟨(R u7 Z710 7),(R Z5610 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u64 Z1624 64),Z7156,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u82 Z2602 82),Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4268 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z6721,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1919,Z7590,Z1919,Z1919⟩,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z337 7),(R (R Z4809 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1209 84),Z6843,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2078 u100 100),Z7770,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z609,(R Z4997 u100 100),Z609,Z609⟩,⟨(R u84 Z1435 84),Z6995,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u126 Z2388 126),Z3522⟩,⟨⟨Z773,(R Z5636 u96 96),Z773,Z773⟩,⟨(R u65 Z1704 65),Z7255,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2647,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4504 u100 100) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1074,Z6753,Z1074,Z1074⟩,⟨Z1959,(R Z7620 u111 111),Z1959,Z1959⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z4835 u12 12) u76 76) u96 96) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1288,Z6869,Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R Z7815 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3352⟩,⟨⟨Z647,(R Z5344 u96 96),Z647,Z647⟩,⟨(R Z1497 u125 125),Z7060,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u64 Z2464 64),Z3575⟩,⟨⟨(R u1 Z825 1),(R (R Z5699 u100 100) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1760 u100 100),Z7300,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2668,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z908 82),(R Z5869 u120 120),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R Z1813 u100 100),Z7417,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z298,(R (R Z4740 u12 12) u76 76),Z298,Z298⟩,⟨(R u7 Z1132 7),Z6788,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z7694 u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z462 u12 12),(R (R Z4868 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1372,Z6899,Z1372,Z1372⟩,(R u108 Z2224 108),Z3422⟩,⟨⟨Z692,(R Z5569 u120 120),Z692,Z692⟩,⟨(R u127 Z1594 127),Z7122,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2556,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4030 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z6606,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1871,Z7469,Z1871,Z1871⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z6822,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2038,(R Z7745 u111 111),Z2038,Z2038⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4898 u12 12) u76 76) u120 120),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1392,Z6940,Z1392,Z1392⟩,(R (R Z2320 u46 46) u61 61),Z3472⟩,⟨⟨(R u7 Z719 7),(R Z5618 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z7165,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2619,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4320 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1021 84),Z6726,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1923,Z7595,Z1923,Z1923⟩,(R u127 Z2866 127)⟩,⟨⟨(R u7 Z341 7),(R (R Z4821 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1244 57),Z6849,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7782,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z621,(R Z5018 u120 120),Z621,Z621⟩,⟨Z1464,Z7016,Z1464,Z1464⟩,(R u126 Z2394 126),Z3545⟩,⟨⟨Z782,(R (R Z5644 u96 96) u120 120),Z782,Z782⟩,⟨Z1714,Z7266,Z1714,Z1714⟩,Z2655,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4616,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z6758,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z1965,Z7637,Z1965,Z1965⟩,(R u121 Z2953 121)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1314 u18 18) u30 30) u58 58),(R Z6875 u111 111),(R (R (R Z1314 u18 18) u30 30) u58 58),(R (R (R Z1314 u18 18) u30 30) u58 58)⟩,⟨Z2136,(R Z7824 u111 111),Z2136,Z2136⟩,Z3359⟩,⟨⟨Z652,Z5390,Z652,Z652⟩,⟨(R u126 Z1535 126),Z7066,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2495,Z3585⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5750 u120 120),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1764 u100 100),Z7326,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2674,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30546 ok30546)
