import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
private def s22824 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855256894083166552088) (lf 90117) (lf 90117)) (node (lf 62126769446929) (lf 9371909871923351961676) (lf 62126769446929) (lf 62126769446929)) (node (lf 999920078253867162) (lf 8191102054232423186464) (lf 999920078253867162) (lf 999920078253867162)) (lf 3252619)) (node (node (lf 5435957257) (lf 1116978477548437532) (lf 5435957257) (lf 5435957257)) (node (lf 5033730115) (lf 9150593986731289870426) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 8781650082664010203198) (lf 7181492323) (lf 7181492323)) (lf 3457357)) (node (node (lf 10805780631) (lf 1117010363385823276) (lf 10805780631) (lf 10805780631)) (node (lf 1053955576194228418) (lf 828753600028393480) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1071985919098699946) (lf 3506559)) (node (node (lf 123705863938193) (lf 9372026953419035902006) (lf 123705863938193) (lf 123705863938193)) (node (lf 5839151171) (lf 7231979442191768993812) (lf 5839151171) (lf 5839151171)) (lf 2023635) (lf 119855827861568))) (node (node (node (lf 1409359877) (lf 8265096191712208519192) (lf 1409359877) (lf 1409359877)) (node (lf 11437260579116744491030) (lf 8043744303011894837332) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690034775) (lf 8781587015776552484896) (lf 53332690034775) (lf 53332690034775)) (lf 3211535)) (node (node (lf 1812127763) (lf 100059853537324) (lf 1812127763) (lf 1812127763)) (node (lf 11953940561512599404548) (lf 9150621011627589025888) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 61029942616103) (lf 3440987)) (node (node (lf 14698111123) (lf 128649974808620) (lf 14698111123) (lf 14698111123)) (node (lf 8707854107422429315212) (lf 7453367386077380771848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 110621361574202983892762670) (lf 1080947482513244184)) (node (node (lf 10847144912193109417990) (lf 1053958868151468096) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1531270608053633044) (lf 7231844335302459260950) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16712130743) (lf 1008922873824018516))) (node (node (node (lf 1187977) (lf 9371954879332323426328) (lf 1187977) (lf 1187977)) (node (lf 16711622839) (lf 1080980466318475348) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862875) (lf 8560289140584953397286) (lf 140202833862875) (lf 140202833862875)) (lf 3244321)) (node (node (lf 10537312403) (lf 123151745286188) (lf 10537312403) (lf 10537312403)) (node (lf 14430101703) (lf 9372063008604333998182) (lf 14430101703) (lf 14430101703)) (lf 9076870067985174806694) (lf 3457383)) (node (node (lf 1302559) (lf 963870381587300406) (lf 1302559) (lf 1302559)) (node (lf 14966972619) (lf 7674521151578461880332) (lf 14966972619) (lf 14966972619)) (lf 8855513644349823500462) (lf 117656804573228)) (node (node (lf 15637881009) (lf 1080983764853276736) (lf 15637881009) (lf 15637881009)) (node (lf 14430134423) (lf 7674638250666331865110) (lf 14430134423) (lf 14430134423)) (lf 2105581) (lf 1080983766396960858))) (node (node (node (lf 1187975) (lf 85768618213404) (lf 1187975) (lf 1187975)) (node (lf 69823216672799) (lf 8486511197877514797142) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 936856486981271620) (lf 1843297) (lf 1843297)) (lf 3522871)) (node (node (lf 118208171532435) (lf 1144026463994478636) (lf 118208171532435) (lf 118208171532435)) (node (lf 1044949476048404616) (lf 828744803935240200) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1925227) (lf 3506547)) (node (node (lf 14966841503) (lf 8855392018564662329398) (lf 14966841503) (lf 14966841503)) (node (lf 132506252353743) (lf 8191029990041315360788) (lf 132506252353743) (lf 132506252353743)) (lf 132507191877809) (lf 100064618348598)) (node (node (lf 3154468903) (lf 1117019159478976576) (lf 3154468903) (lf 3154468903)) (node (lf 1843413) (lf 7674737329858134196246) (lf 1843413) (lf 1843413)) (lf 1153061708850118878) (lf 918817891967926296)))) (node (node (node (node (lf 155659) (lf 963853888912883736) (lf 155659) (lf 155659)) (node (lf 16174686353) (lf 8486511192379956658252) (lf 16174686353) (lf 16174686353)) (node (lf 15101305051) (lf 8781442900588476366880) (lf 15101305051) (lf 15101305051)) (lf 3547567)) (node (node (lf 9731940489) (lf 963856088875843612) (lf 9731940489) (lf 9731940489)) (node (lf 14161584323) (lf 1117012562409193562) (lf 14161584323) (lf 14161584323)) (node (lf 7181459491) (lf 8191291226307494019142) (lf 7181459491) (lf 7181459491)) (lf 3342673)) (node (node (lf 12416458905) (lf 1035947767908483116) (lf 12416458905) (lf 12416458905)) (node (lf 44535388921869) (lf 8560036922513145774088) (lf 44535388921869) (lf 44535388921869)) (lf 131957302051020) (lf 9060220939)) (node (node (lf 1008894837821472912) (lf 1008918473160097856) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14295916739) (lf 7453367392674450538516) (lf 14295916739) (lf 14295916739)) (lf 8523817079) (lf 9060515904))) (node (node (node (lf 73735) (lf 9371900836136794882072) (lf 73735) (lf 73735)) (node (lf 11437512784544503480342) (lf 9371909876321398472788) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701911) (lf 909828290939273254) (lf 69825498701911) (lf 69825498701911)) (lf 3195157)) (node (node (lf 14161191059) (lf 981884780365135916) (lf 14161191059) (lf 14161191059)) (node (lf 14295867589) (lf 9372026976508780085344) (lf 14295867589) (lf 14295867589)) (lf 61029808136231) (lf 3318163)) (node (node (lf 88521223397525) (lf 1053968763756265516) (lf 88521223397525) (lf 88521223397525)) (node (lf 5436465223) (lf 7674755336560062316552) (lf 5436465223) (lf 5436465223)) (lf 132507192090799) (lf 85770967187484)) (node (node (lf 1035927981531652230) (lf 981902372551442496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832804037) (lf 8191075027137100775446) (lf 14832804037) (lf 14832804037)) (lf 16577781975) (lf 1144030862645379156))) (node (node (node (lf 352267) (lf 8855473066865280729112) (lf 352267) (lf 352267)) (node (lf 16711622809) (lf 8855473099850629562452) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 1044936280431722544) (lf 140202833862815) (lf 140202833862815)) (lf 3227943)) (node (node (lf 14295441557) (lf 131948912050220) (lf 14295441557) (lf 14295441557)) (node (lf 8486466157489704943750) (lf 7674476113383164837896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66528037642343) (lf 3441003)) (node (node (lf 6375596059) (lf 1035927976698970166) (lf 6375596059) (lf 6375596059)) (node (lf 8781650092566125297862) (lf 8191102043237306908684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1974385) (lf 123154362794028)) (node (node (lf 58826892337187) (lf 1035951066443415616) (lf 58826892337187) (lf 58826892337187)) (node (lf 16577650839) (lf 891813891356016662) (lf 16577650839) (lf 16577650839)) (lf 2089087) (lf 1080987064931844192))) (node (node (node (lf 1302663) (lf 1116978477548273692) (lf 1302663) (lf 1302663)) (node (lf 17114325175) (lf 1035945568885309526) (lf 17114325175) (lf 17114325175)) (node (lf 193520556703776) (lf 936859785516154954) (lf 193520556703776) (lf 193520556703776)) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 116554944118828) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99739700883462732043010058) (lf 8191029983444245594120) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1630361895557480490) (lf 3424633)) (node (node (lf 53330676293663) (lf 8855401025763917086774) (lf 53330676293663) (lf 53330676293663)) (node (lf 132506252353741) (lf 6493974571253223391252) (lf 132506252353741) (lf 132506252353741)) (lf 9445818464107210014896) (lf 1008906381149601846)) (node (node (lf 11879702699) (lf 1144042956669141056) (lf 11879702699) (lf 11879702699)) (node (lf 1843353) (lf 8191291199919214952470) (lf 1843353) (lf 1843353)) (lf 1148553160883421374) (lf 1008889885857513496)))) (node (node (node (node (lf 548883) (lf 1053925882802470936) (lf 548883) (lf 548883)) (node (lf 1378131176212152338) (lf 1080976068271964236) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 15101305045) (lf 936849888300892192) (lf 15101305045) (lf 15101305045)) (lf 3227913)) (node (node (lf 10805715081) (lf 1035913683048103964) (lf 10805715081) (lf 10805715081)) (node (lf 15235342531) (lf 9371981937213971415130) (lf 15235342531) (lf 15235342531)) (node (lf 128658297348290) (lf 8781650087062056714310) (lf 128658297348290) (lf 128658297348290)) (lf 3473749)) (node (node (lf 10404368998033136959498) (lf 1144034160575987756) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1495239061920104460) (lf 882806691161735176) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 69826572574823) (lf 819738704125280280)) (node (node (lf 6644097059) (lf 1080976068271767616) (lf 6644097059) (lf 6644097059)) (node (lf 14430134419) (lf 828747003898052630) (lf 14430134419) (lf 14430134419)) (lf 8523800679) (lf 128651921014848))) (node (node (node (lf 1122439) (lf 8855401009271242670104) (lf 1122439) (lf 1122439)) (node (lf 1107989974287311014) (lf 9150566961834990714964) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232909938767) (lf 1071957877524906022) (lf 52232909938767) (lf 52232909938767)) (lf 3277079)) (node (node (lf 945840594210685075) (lf 1053942375476805676) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 56630687948871) (lf 1144040757645852772) (lf 56630687948871) (lf 56630687948871)) (lf 131407143526567) (lf 3490145)) (node (node (lf 88521223348365) (lf 1080992560946429996) (lf 88521223348365) (lf 88521223348365)) (node (lf 6375989323) (lf 7453151215494289850380) (lf 6375989323) (lf 6375989323)) (lf 140203907735759) (lf 85770967482396)) (node (node (lf 1908903) (lf 1053959967663112256) (lf 1908903) (lf 1908903)) (node (lf 1761367) (lf 7305658333195195957270) (lf 1761367) (lf 1761367)) (lf 2039929) (lf 1035945571099918422))) (node (node (node (lf 81000833945388945089052676) (lf 9372026936926361485336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1392794) (lf 9150666041026793046100) (lf 1392794) (lf 1392794)) (node (lf 140202699612319) (lf 8781650074967428808752) (lf 140202699612319) (lf 140202699612319)) (lf 3244331)) (node (node (lf 30238650343447) (lf 963882476215304236) (lf 30238650343447) (lf 30238650343447)) (node (lf 1630345) (lf 7010429355525432049672) (lf 1630345) (lf 1630345)) (lf 16175145191) (lf 3285391)) (node (node (lf 10805829783) (lf 1144014369366474806) (lf 10805829783) (lf 10805829783)) (node (lf 12396644407632502292496) (lf 936849886958714892) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 62129454063665) (lf 128651921014828)) (node (node (lf 15704899755) (lf 1144037459110920256) (lf 15704899755) (lf 15704899755)) (node (lf 1761493) (lf 1044936278686892054) (lf 1761493) (lf 1761493)) (lf 1720444884563509310) (lf 1117024658043895920))) (node (node (node (lf 1695903) (lf 954848888547180572) (lf 1695903) (lf 1695903)) (node (lf 140200551833759) (lf 8855473100950141190230) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305041) (lf 1044957171689521246) (lf 15101305041) (lf 15101305041)) (lf 3211591)) (node (node (lf 13745439023113) (lf 1117009263874179116) (lf 13745439023113) (lf 13745439023113)) (node (lf 129206509478091) (lf 6493974564656153624584) (lf 129206509478091) (lf 129206509478091)) (lf 130307900137643) (lf 3539321)) (node (node (lf 35736342700049) (lf 9150566945342316298294) (lf 35736342700049) (lf 35736342700049)) (node (lf 15101206673) (lf 7674566191972782178324) (lf 15101206673) (lf 15101206673)) (lf 9445818463007429755056) (lf 1116992772206690358)) (node (node (lf 12819226795) (lf 7896161338824648720460) (lf 12819226795) (lf 12819226795)) (node (lf 52232909905995) (lf 8781650060673777647638) (lf 52232909905995) (lf 52232909905995)) (lf 17249018097) (lf 1080947480969183256)))) (node (node (node (node (lf 1597575) (lf 8043699234030272217112) (lf 1597575) (lf 1597575)) (node (lf 34638307680295) (lf 9150621000632472748108) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803997) (lf 7674701306558673305632) (lf 14832803997) (lf 14832803997)) (lf 3195149)) (node (node (lf 1204243) (lf 8855473069064303984668) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 1035951066443448416) (lf 1613893) (lf 1613893)) (node (lf 195720049893444) (lf 8781650092559614853200) (lf 195720049893444) (lf 195720049893444)) (lf 3424599)) (node (node (lf 120407060603027) (lf 1080987063388209196) (lf 120407060603027) (lf 120407060603027)) (node (lf 8707854109071898132676) (lf 1071957875511640072) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 61030076833839) (lf 981868290710913048)) (node (node (lf 56628540203047) (lf 981901273039798336) (lf 56628540203047) (lf 56628540203047)) (node (lf 1744981) (lf 6125039690877872898070) (lf 1744981) (lf 1744981)) (lf 7986667575) (lf 136347495432203))) (node (node (node (lf 9739988966106397196292) (lf 9150566928849641881624) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515703) (lf 9150593983432754987092) (lf 1515703) (lf 1515703)) (node (lf 69825364418639) (lf 8781541983078813581350) (lf 69825364418639) (lf 69825364418639)) (lf 3195163)) (node (node (lf 46730922074117) (lf 112155286831148) (lf 46730922074117) (lf 46730922074117)) (node (lf 98531217821735768159698950) (lf 1144050653250650212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9076870068535266394278) (lf 3424613)) (node (node (lf 990879889489084564) (lf 1144046255204073516) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14027448523) (lf 828744804203675660) (lf 14027448523) (lf 14027448523)) (lf 131407411994799) (lf 9060220972)) (node (node (lf 1908913) (lf 1008926169741606976) (lf 1908913) (lf 1908913)) (node (lf 12618104422856248672278) (lf 8781397859094644441110) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 25233924200) (lf 1008926172358901850))) (node (node (node (lf 13691388045) (lf 954848888547016732) (lf 13691388045) (lf 13691388045)) (node (lf 1564735) (lf 8486484176279750525014) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161194654) (lf 999903583229689918) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3309873)) (node (node (lf 84023517546408279848181766) (lf 1035940071326973996) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1613961) (lf 8781316786604770230280) (lf 1613961) (lf 1613961)) (lf 16712081641) (lf 3457393)) (node (node (lf 12819095707) (lf 8043735279319965663286) (lf 12819095707) (lf 12819095707)) (node (lf 123709085573325) (lf 6493929535256949604372) (lf 123709085573325) (lf 123709085573325)) (lf 1657386792259289136) (lf 136348502523948)) (node (node (lf 3288719403) (lf 136347495727168) (lf 3288719403) (lf 3288719403)) (node (lf 16711950551) (lf 7453367393773962166294) (lf 16711950551) (lf 16711950551)) (lf 140204310388959) (lf 8486204919017992585240))) (node (node (node (lf 1140957193) (lf 85768618377244) (lf 1140957193) (lf 1140957193)) (node (lf 4362477601) (lf 9372062999808240975958) (lf 4362477601) (lf 4362477601)) (node (lf 9445746397716005126304) (lf 8781532989073698357310) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195211)) (node (node (lf 1261021641035644936) (lf 117654455762988) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 120410416439491) (lf 7305631303900850290696) (lf 120410416439491) (lf 120410416439491)) (lf 1071986469458690250) (lf 3359103)) (node (node (lf 87045020344130017658339344) (lf 8855473083357955145782) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1728595) (lf 7305658332095684329492) (lf 1728595) (lf 1728595)) (lf 811091) (lf 116557292929088)) (node (node (lf 16040583343) (lf 9371900864724097204300) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224209946) (lf 891813891624452122) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162371) (lf 7822239225953552613400))))) (node (node (node (node (node (lf 155653) (lf 9150404799263056248856) (lf 155653) (lf 155653)) (node (lf 11215908654132681342992) (lf 981896875664425036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 999920078253801626) (lf 8560036935707285307424) (lf 999920078253801626) (lf 999920078253801626)) (lf 3318163)) (node (node (lf 3288604689) (lf 1144000075715313692) (lf 3288604689) (lf 3288604689)) (node (lf 5033746499) (lf 9371954915616207143002) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 8781541999571487998020) (lf 6913024067) (lf 6913024067)) (lf 3490125)) (node (node (lf 10805780629) (lf 1144031961552699436) (lf 10805780629) (lf 10805780629)) (node (lf 1053962173398212802) (lf 7305658325498614562824) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16175177963) (lf 83571943604235)) (node (node (lf 725166411895472272) (lf 954875276826345536) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5839151123) (lf 7674701299961603538964) (lf 5839151123) (lf 5839151123)) (lf 1859795) (lf 119852807749643))) (node (node (node (lf 4630585349) (lf 954846690597830680) (lf 4630585349) (lf 4630585349)) (node (lf 11437512784544503578662) (lf 8265105231896812109908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034767) (lf 8781650066171335786528) (lf 53332690034767) (lf 53332690034767)) (lf 3244303)) (node (node (lf 5570224147) (lf 918834384642424876) (lf 5570224147) (lf 5570224147)) (node (lf 13758931139) (lf 9371981940512506298464) (lf 13758931139) (lf 13758931139)) (lf 57731273252903) (lf 3473755)) (node (node (lf 981871590655615122) (lf 131948912345132) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8707854109071898083468) (lf 7674728314962298044424) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507192090855) (lf 1116976279532273688)) (node (node (lf 12282355879) (lf 1080980466318344256) (lf 12282355879) (lf 12282355879)) (node (lf 1531270608053633044) (lf 7305631311597431685142) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17114783975) (lf 1035944471588290644))) (node (node (node (lf 1253513) (lf 1080947480969642008) (lf 1253513) (lf 1253513)) (node (lf 136901614297241) (lf 1117009263874310228) (lf 136901614297241) (lf 136901614297241)) (node (lf 123710025162959) (lf 8781650069469870669862) (lf 123710025162959) (lf 123710025162959)) (lf 3359011)) (node (node (lf 117108525670547) (lf 6711410732) (lf 117108525670547) (lf 117108525670547)) (node (lf 15503843527) (lf 9372063014101892137072) (lf 15503843527) (lf 15503843527)) (lf 1908841) (lf 3178857)) (node (node (lf 2214846487) (lf 981884780365217846) (lf 2214846487) (lf 2214846487)) (node (lf 16040714443) (lf 8559964867118130970636) (lf 16040714443) (lf 16040714443)) (lf 9372026984762365821102) (lf 119852807585799)) (node (node (lf 1044936280432230536) (lf 1117012562409111616) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 16577716439) (lf 8560081966206000955414) (lf 16577716439) (lf 16577716439)) (lf 2105565) (lf 1144034161180262490))) (node (node (node (lf 1302673) (lf 1035913683047645212) (lf 1302673) (lf 1302673)) (node (lf 11732417495893667069982) (lf 8855446079352376918102) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332689952801) (lf 1044942878038360132) (lf 53332689952801) (lf 53332689952801)) (lf 3309887)) (node (node (lf 118209782145171) (lf 963886874261880876) (lf 118209782145171) (lf 118209782145171)) (node (lf 1663051) (lf 7010438362724686807048) (lf 1663051) (lf 1663051)) (lf 61030076604459) (lf 3252619)) (node (node (lf 1318945) (lf 9150539923744552026166) (lf 1318945) (lf 1318945)) (node (lf 15101206733) (lf 8559964871516177481748) (lf 15101206733) (lf 15101206733)) (lf 132507057660081) (lf 954863185621057590)) (node (node (lf 4228243495) (lf 1144040757645852736) (lf 4228243495) (lf 4228243495)) (node (lf 2040021) (lf 8191246163922941165590) (lf 2040021) (lf 2040021)) (lf 1153061708850118846) (lf 954846689523761176)))) (node (node (node (node (lf 286731) (lf 981868287690801176) (lf 286731) (lf 286731)) (node (lf 131953275027600) (lf 9150593979034708475980) (lf 131953275027600) (lf 131953275027600)) (node (lf 14832853205) (lf 855785095008075808) (lf 14832853205) (lf 14832853205)) (lf 3383707)) (node (node (lf 10805715085) (lf 9150548916650155622428) (lf 10805715085) (lf 10805715085)) (node (lf 15235326147) (lf 1144034160576069722) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 8560226107782356140102) (lf 15772475619) (lf 15772475619)) (lf 3375445)) (node (node (lf 6789122479188201341064) (lf 1053962166686400556) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 42336231399437) (lf 7674638242969750470664) (lf 42336231399437) (lf 42336231399437)) (lf 1957999) (lf 116557292929035)) (node (node (lf 1008894837687255184) (lf 112156897542208) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14295916691) (lf 7674728321559367811092) (lf 14295916691) (lf 14295916691)) (lf 8121147495) (lf 6711410699))) (node (node (node (lf 188423) (lf 8043744270026546003992) (lf 188423) (lf 188423)) (node (lf 105015777091735) (lf 8265123246295321624660) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690001951) (lf 936849888703545382) (lf 53332690001951) (lf 53332690001951)) (lf 3227925)) (node (node (lf 10403111059) (lf 1008906378532012076) (lf 10403111059) (lf 10403111059)) (node (lf 116561924366530) (lf 9372063005305799114848) (lf 116561924366530) (lf 116561924366530)) (lf 108203214782563847118798918) (lf 3375457)) (node (node (lf 88521223397517) (lf 1080990361923141676) (lf 88521223397517) (lf 88521223397517)) (node (lf 6376005711) (lf 8560226073697495678984) (lf 6376005711) (lf 6376005711)) (lf 140203907735783) (lf 85766202163211)) (node (node (lf 1450151) (lf 1008923970718318656) (lf 1450151) (lf 1450151)) (node (lf 14832803989) (lf 8560009908611962896406) (lf 14832803989) (lf 14832803989)) (lf 16577781943) (lf 981902375571374166))) (node (node (node (lf 614411) (lf 9150620972045170425880) (lf 614411) (lf 614411)) (node (lf 12819194011) (lf 9150621005030519259220) (lf 12819194011) (lf 12819194011)) (node (lf 140202699612375) (lf 1071957878195994672) (lf 140202699612375) (lf 140202699612375)) (lf 3309863)) (node (node (lf 14295474325) (lf 136347495432236) (lf 14295474325) (lf 14295474325)) (node (lf 1630405) (lf 6124985639985762959368) (lf 1630405) (lf 1630405)) (lf 66528037642341) (lf 3457387)) (node (node (lf 6375596055) (lf 1053942375476887606) (lf 6375596055) (lf 6375596055)) (node (lf 1712209) (lf 855785093665898508) (lf 1712209) (lf 1712209)) (lf 62129856913489) (lf 9060515884)) (node (node (lf 10994466657705893576714) (lf 1053965465221333056) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 122609976631447) (lf 909828289865531414) (lf 122609976631447) (lf 122609976631447)) (lf 69826438225983) (lf 1117019160485757030))) (node (node (node (lf 1433735) (lf 1144000075715149852) (lf 1433735) (lf 1433735)) (node (lf 17114325167) (lf 1080981565830103126) (lf 17114325167) (lf 17114325167)) (node (lf 15101321425) (lf 1044946176573243466) (lf 15101321425) (lf 15101321425)) (lf 3178821)) (node (node (lf 7896026205551489900678) (lf 1035944469373550636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 99740291179273090748661770) (lf 8559964864919107715080) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407546245323) (lf 3449251)) (node (node (lf 35736342732825) (lf 9150548930943806783542) (lf 35736342732825) (lf 35736342732825)) (node (lf 123709085556881) (lf 828750302298767380) (lf 123709085556881) (lf 123709085556881)) (lf 8892402629997261095088) (lf 100064618643510)) (node (node (lf 12819243183) (lf 1117024657037197376) (lf 12819243183) (lf 12819243183)) (node (lf 2039961) (lf 8560226081394077073430) (lf 2039961) (lf 2039961)) (lf 17249067257) (lf 83569594957848)))) (node (node (node (node (lf 548899) (lf 1080947480969347096) (lf 548899) (lf 548899)) (node (lf 1515669) (lf 1117004865827799116) (lf 1515669) (lf 1515669)) (node (lf 15101305037) (lf 999900283084193824) (lf 15101305037) (lf 15101305037)) (lf 3260681)) (node (node (lf 14027071633) (lf 1080949679992897564) (lf 14027071633) (lf 14027071633)) (node (lf 14161633475) (lf 9150666044325327929434) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339076) (lf 8781695123058330501190) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490133)) (node (node (lf 10671595675) (lf 123152013983788) (lf 10671595675) (lf 10671595675)) (node (lf 1495237412451287052) (lf 891813890416492552) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 62129856897071) (lf 83571943931928)) (node (node (lf 10699552943005631823907) (lf 1117004865827602496) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 14698569923) (lf 7305604289999667413014) (lf 14698569923) (lf 14698569923)) (lf 8523800663) (lf 131950455947328))) (node (node (node (lf 1237127) (lf 9371909843336049639448) (lf 1237127) (lf 1237127)) (node (lf 1107989974287310998) (lf 9371927890719907987540) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 69825364451415) (lf 7453376409769309945894) (lf 69825364451415) (lf 69825364451415)) (lf 3293463)) (node (node (lf 1220629) (lf 1080963973643681836) (lf 1220629) (lf 1220629)) (node (lf 12027664488512300269574) (lf 1117021358502264932) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 135805726941383) (lf 3514795)) (node (node (lf 121506840682645) (lf 1117021358502264876) (lf 121506840682645) (lf 121506840682645)) (node (lf 6375989319) (lf 7674512144379207122956) (lf 6375989319) (lf 6375989319)) (lf 140203907735727) (lf 1035913685262712860)) (node (node (lf 12416589991) (lf 1080981565829988416) (lf 12416589991) (lf 12416589991)) (node (lf 52232641470535) (lf 7674593214670058078230) (lf 52232641470535) (lf 52232641470535)) (lf 206716307161192) (lf 1080981567373705302))) (node (node (node (lf 112710479126669) (lf 9372062965723380514840) (lf 112710479126669) (lf 112710479126669)) (node (lf 532525) (lf 9372026969911710318676) (lf 532525) (lf 532525)) (node (lf 140202699579599) (lf 891817192172601406) (lf 140202699579599) (lf 140202699579599)) (lf 3309867)) (node (node (lf 47832447000599) (lf 981896874993221676) (lf 47832447000599) (lf 47832447000599)) (node (lf 1712325) (lf 7674512142180183867400) (lf 1712325) (lf 1712325)) (lf 16175145191) (lf 3309935)) (node (node (lf 12819112095) (lf 9150503894947532996662) (lf 12819112095) (lf 12819112095)) (node (lf 12396716465226540220432) (lf 1044936278015803404) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1657386792662138960) (lf 131948911886343)) (node (node (lf 3288703019) (lf 126450683117632) (lf 3288703019) (lf 3288703019)) (node (lf 16711868629) (lf 1071957876451164182) (lf 16711868629) (lf 16711868629)) (lf 1720444884026638398) (lf 702645107706527768))) (node (node (node (lf 1695919) (lf 963856087936139292) (lf 1695919) (lf 1695919)) (node (lf 1144019320927797406) (lf 9371981935014948159574) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17248821457) (lf 1071978769453793374) (lf 17248821457) (lf 17248821457)) (lf 3227975)) (node (node (lf 18143619768329) (lf 1144030862041055276) (lf 18143619768329) (lf 18143619768329)) (node (lf 120410282221763) (lf 828750301493461000) (lf 120410282221763) (lf 120410282221763)) (lf 131407411962027) (lf 3187075)) (node (node (lf 53328528744465) (lf 9150593966940080570422) (lf 53328528744465) (lf 53328528744465)) (node (lf 16174948497) (lf 8191075026037589147668) (lf 16174948497) (lf 16174948497)) (lf 974947) (lf 1144014369970962486)) (node (node (lf 16040452267) (lf 8043735291414593568844) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 8781695096670051434518) (lf 52232909840411) (lf 52232909840411)) (lf 17249018081) (lf 1116976278525018136)))) (node (node (node (node (lf 1597587) (lf 8855355973274968883224) (lf 1597587) (lf 1597587)) (node (lf 30239992635415) (lf 9150639015030982262860) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832738461) (lf 8560145022098342395936) (lf 14832738461) (lf 14832738461)) (lf 3244301)) (node (node (lf 1543675923) (lf 9150620974244193681436) (lf 1543675923) (lf 1543675923)) (node (lf 55531042021443) (lf 1080987063388242016) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 8781695136252470034526) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 14698127515) (lf 1117015860944044076) (lf 14698127515) (lf 14698127515)) (node (lf 8117504253868195217548) (lf 8191210127429340741640) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69826438324303) (lf 1008889888475185176)) (node (node (lf 10846928735012479320070) (lf 1008922871206674496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734814781461) (lf 6493974572352735019030) (lf 46734814781461) (lf 46734814781461)) (lf 17114800375) (lf 139647037456448))) (node (node (node (lf 9739988966106397196292) (lf 9371927857734559154200) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416639129) (lf 9371954912317672259668) (lf 12416639129) (lf 12416639129)) (node (lf 69825364418591) (lf 8191264187117543702566) (lf 69825364418591) (lf 69825364418591)) (lf 3277083)) (node (node (lf 10182728842672787832836) (lf 116553870213164) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 13893165251) (lf 9150639029324633423974) (lf 13893165251) (lf 13893165251)) (lf 8781695141208057757862) (lf 3457381)) (node (node (lf 990879889489084556) (lf 1144050653250650156) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14966989007) (lf 7231799293808627335180) (lf 14966989007) (lf 14966989007)) (lf 140203773485263) (lf 112159246352428)) (node (node (lf 1515657) (lf 119853479051328) (lf 1515657) (lf 1515657)) (node (lf 12618104419007622332438) (lf 828755799991205910) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16712130793) (lf 119855827943514))) (node (node (node (lf 13691486349) (lf 963856087935975452) (lf 13691486349) (lf 13691486349)) (node (lf 35738356211759) (lf 8855419057754612645974) (lf 35738356211759) (lf 35738356211759)) (node (lf 9371954918371161129118) (lf 1044939579503476798) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195187)) (node (node (lf 84023517546408279781031942) (lf 1053954470104891436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1908945) (lf 5903633718300100444168) (lf 1908945) (lf 1908945)) (lf 16712081641) (lf 3482023)) (node (node (lf 14966579355) (lf 8265096208204882935862) (lf 14966579355) (lf 14966579355)) (node (lf 132505178595533) (lf 828744804740546580) (lf 132505178595533) (lf 132505178595533)) (lf 132507192107185) (lf 139646432804871)) (node (node (lf 3288719399) (lf 139646433263680) (lf 3288719399) (lf 3288719399)) (node (lf 2040023) (lf 7674728322658879438870) (lf 2040023) (lf 2040023)) (lf 140204310388927) (lf 9150287705672744402968))) (node (node (node (lf 5435957261) (lf 1035913683047809052) (lf 5435957261) (lf 5435957261)) (node (lf 1441187619047604256) (lf 1008926170010091610) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 8191246185913173721150) (lf 1859683) (lf 1859683)) (lf 3244363)) (node (node (lf 1261025489527685128) (lf 1035945568885194796) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 129206509461699) (lf 8191075019440519381000) (lf 129206509461699) (lf 129206509461699)) (lf 1071986469458690218) (lf 3383707)) (node (node (lf 87046200935750735069642768) (lf 9150620988537844842550) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5839167571) (lf 8191102047635353419796) (lf 5839167571) (lf 5839167571)) (lf 679987) (lf 116553870213131)) (node (node (lf 1450033) (lf 8043744298613848326220) (lf 1450033) (lf 1450033)) (node (lf 1558295504352788506) (lf 828753601639006240) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3187075) (lf 7896026202248525037592))))) (node (node (node (node (node (lf 286725) (lf 918817891968090136) (lf 286725) (lf 286725)) (node (lf 11216124826914795126800) (lf 8486484170782192386124) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 990912328639266970) (lf 7010555469509138186272) (lf 990912328639266970) (lf 990912328639266970)) (lf 3482023)) (node (node (lf 5436088337) (lf 954848889621086236) (lf 5436088337) (lf 5436088337)) (node (lf 13356277955) (lf 1035947767908565082) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 7674755370644922777670) (lf 6913024035) (lf 6913024035)) (lf 3178833)) (node (node (lf 10268876937) (lf 1008926169741606956) (lf 10268876937) (lf 10268876937)) (node (lf 1679437) (lf 7674593206973476683784) (lf 1679437) (lf 1679437)) (lf 15906726093) (lf 85770966892555)) (node (node (lf 1008894837821505688) (lf 963882476215304256) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14430150867) (lf 8560145015501272629268) (lf 14430150867) (lf 14430150867)) (lf 16510632146) (lf 123154362794048))) (node (node (node (lf 4630683653) (lf 8855392002071987912728) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578646) (lf 963886875201421396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701915) (lf 8781695102167609573408) (lf 69825498701915) (lf 69825498701915)) (lf 3293455)) (node (node (lf 10134659219) (lf 954863182198259756) (lf 10134659219) (lf 10134659219)) (node (lf 14295802051) (lf 9371999954911015813216) (lf 14295802051) (lf 14295802051)) (lf 61029808365607) (lf 3490139)) (node (node (lf 1286173) (lf 136347495727148) (lf 1286173) (lf 1286173)) (node (lf 1695823) (lf 8560181037701221892104) (lf 1695823) (lf 1695823)) (lf 140203907735787) (lf 1143997877296545816)) (node (node (lf 15503581351) (lf 1117009263874179136) (lf 15503581351) (lf 15503581351)) (node (lf 186922681532436) (lf 7453205264187376533526) (lf 186922681532436) (lf 186922681532436)) (lf 17114783959) (lf 1080980467862077524))) (node (node (node (lf 106507) (lf 1116976278525476888) (lf 106507) (lf 106507)) (node (lf 1515673) (lf 1144030862041186388) (lf 1515673) (lf 1515673)) (node (lf 140202833862871) (lf 855785096081817648) (lf 140202833862871) (lf 140202833862871)) (lf 3162407)) (node (node (lf 14295408787) (lf 126450682822700) (lf 14295408787) (lf 14295408787)) (node (lf 15503909063) (lf 7231754255613330292744) (lf 15503909063) (lf 15503909063)) (lf 62129454243941) (lf 3211625)) (node (node (lf 4228128799) (lf 1008906378532094006) (lf 4228128799) (lf 4228128799)) (node (lf 16040714439) (lf 8781325796003048243212) (lf 16040714439) (lf 16040714439)) (lf 9372026984762097385646) (lf 119855827861548)) (node (node (lf 1400875) (lf 1144034160575987776) (lf 1400875) (lf 1400875)) (node (lf 14967038103) (lf 855785094336987158) (lf 14967038103) (lf 14967038103)) (lf 1941725) (lf 1035951068658057312))) (node (node (node (lf 1433745) (lf 1053928081825562652) (lf 1433745) (lf 1433745)) (node (lf 12819292335) (lf 9150593984532266614870) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818512) (lf 1044943977549987910) (lf 193520556818512) (lf 193520556818512)) (lf 3350935)) (node (node (lf 6715326495144419672198) (lf 981901273039798316) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 58829979623499) (lf 7305586267904576503816) (lf 58829979623499) (lf 58829979623499)) (lf 1630363545429098570) (lf 3375481)) (node (node (lf 35736342749209) (lf 9371900852629469298742) (lf 35736342749209) (lf 35736342749209)) (node (lf 16174948557) (lf 8781325800401094754324) (lf 16174948557) (lf 16174948557)) (lf 141303419117745) (lf 963870384875814966)) (node (node (lf 7449468967) (lf 1080992560946430016) (lf 7449468967) (lf 7449468967)) (node (lf 1745049) (lf 7674755344256643710998) (lf 1745049) (lf 1745049)) (lf 1153061708849987774) (lf 963853888912719896)))) (node (node (node (node (lf 548875) (lf 83569595121688) (lf 548875) (lf 548875)) (node (lf 3691405347) (lf 9371954907919625748556) (lf 3691405347) (lf 3691405347)) (node (lf 14832853197) (lf 882806692772347936) (lf 14832853197) (lf 14832853197)) (lf 3178761)) (node (node (lf 11879456909) (lf 1008892085149630492) (lf 11879456909) (lf 11879456909)) (node (lf 13624729795) (lf 8855473103149164445786) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 8781587036667273412678) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 1269787) (lf 1080983764853276716) (lf 1269787) (lf 1269787)) (node (lf 44535388872717) (lf 8560081958509419560968) (lf 44535388872717) (lf 44535388872717)) (lf 62129856929895) (lf 117656804573195)) (node (node (lf 2886000675) (lf 1035940071326974016) (lf 2886000675) (lf 2886000675)) (node (lf 14698602707) (lf 7674755343157132083220) (lf 14698602707) (lf 14698602707)) (lf 8121147479) (lf 126452897726528))) (node (node (node (lf 319495) (lf 8265105198911463276568) (lf 319495) (lf 319495)) (node (lf 135801968320663) (lf 981901273710936148) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701903) (lf 999900283486847014) (lf 69825498701903) (lf 69825498701903)) (lf 3162391)) (node (node (lf 14161207443) (lf 100062269456428) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 1080990361923141732) (lf 1630279) (lf 1630279)) (lf 108203214782563847118798886) (lf 3408225)) (node (node (lf 86322065875085) (lf 1117019159478976556) (lf 86322065875085) (lf 86322065875085)) (node (lf 7449747535) (lf 8781587002582412951560) (lf 7449747535) (lf 7449747535)) (lf 132507192058063) (lf 954848891969896476)) (node (node (lf 1515687) (lf 117654455763008) (lf 1515687) (lf 1515687)) (node (lf 14295802005) (lf 8781370837496880168982) (lf 14295802005) (lf 14295802005)) (lf 16577650871) (lf 1008923973335646294))) (node (node (node (lf 42334217805837) (lf 9371981900930087698456) (lf 42334217805837) (lf 42334217805837)) (node (lf 1556650) (lf 9371981933915436531796) (lf 1556650) (lf 1556650)) (node (lf 122610245099679) (lf 8191291214212866113584) (lf 122610245099679) (lf 122610245099679)) (lf 3162411)) (node (node (lf 954848893111279762) (lf 139646432968748) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1712327) (lf 6493920521460625080328) (lf 1712327) (lf 1712327)) (lf 1621361844068098150) (lf 3506539)) (node (node (lf 6375858207) (lf 1080963973643763766) (lf 6375858207) (lf 6375858207)) (node (lf 62128917192783) (lf 882806691430170636) (lf 62128917192783) (lf 62128917192783)) (lf 62129856913457) (lf 126452897726508)) (node (node (lf 90068884478223274941366282) (lf 1080987063388209216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804653068487) (lf 936849887629803542) (lf 135804653068487) (lf 135804653068487)) (lf 1720444884563640414) (lf 1144040758250029158))) (node (node (node (lf 1695879) (lf 819740898383806492) (lf 1695879) (lf 1695879)) (node (lf 17114325151) (lf 1117010363385938006) (lf 17114325151) (lf 17114325151)) (node (lf 17248821471) (lf 999913478834339920) (lf 17248821471) (lf 17248821471)) (lf 3227973)) (node (node (lf 1253401) (lf 1053958868151468076) (lf 1253401) (lf 1253401)) (node (lf 99740291233317385788735498) (lf 8781325793804024987656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407546245291) (lf 3473785)) (node (node (lf 53328528777241) (lf 9371909859828724056118) (lf 53328528777241) (lf 53328528777241)) (node (lf 132505178579089) (lf 7231844334202947633172) (lf 132505178579089) (lf 132505178579089)) (lf 9445818464107209818288) (lf 1035927978913873974)) (node (node (lf 16040468655) (lf 1144046255204073536) (lf 16040468655) (lf 16040468655)) (node (lf 1117015867253227672) (lf 8781587010278994346006) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17249067249) (lf 1035911484024389656)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116976278525181976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1507476) (lf 1144026463994675276) (lf 1507476) (lf 1507476)) (node (lf 15101304989) (lf 1044936279357980704) (lf 15101304989) (lf 15101304989)) (lf 3293449)) (node (node (lf 14027202705) (lf 1116978477548732444) (lf 14027202705) (lf 14027202705)) (node (lf 15235375299) (lf 9372026973210245202010) (lf 15235375299) (lf 15235375299)) (node (lf 195720049893474) (lf 8191291228506517274698) (lf 195720049893474) (lf 195720049893474)) (lf 3359063)) (node (node (lf 120407194837147) (lf 1035951066443415596) (lf 120407194837147) (lf 120407194837147)) (node (lf 1495239061920055308) (lf 999900281473581064) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 69826438324327) (lf 954846692946640920)) (node (node (lf 1368103) (lf 1144026463994478656) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 7453178242589612261398) (lf 14698569875) (lf 14698569875)) (lf 8523800631) (lf 136347495432199))) (node (node (node (lf 1368199) (lf 8265123213309972791320) (lf 1368199) (lf 1368199)) (node (lf 1107986675685179542) (lf 1008922871475208276) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52232909938719) (lf 7674737338654227218470) (lf 52232909938719) (lf 52232909938719)) (lf 3490073)) (node (node (lf 46730922074131) (lf 1116992771199516716) (lf 46730922074131) (lf 46730922074131)) (node (lf 12027736546106338197510) (lf 1117024657037197412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 135805726941351) (lf 3375461)) (node (node (lf 121506840682637) (lf 1144042956669141036) (lf 121506840682637) (lf 121506840682637)) (node (lf 7449731143) (lf 6124994649384040972300) (lf 7449731143) (lf 7449731143)) (lf 140203773485287) (lf 1116978478555529244)) (node (node (lf 1515697) (lf 1117010363385823296) (lf 1515697) (lf 1515697)) (node (lf 52232641372183) (lf 8191102048734865047574) (lf 52232641372183) (lf 52232641372183)) (lf 206716307161192) (lf 1117010364392734806))) (node (node (node (lf 10470162573) (lf 819740897712635932) (lf 10470162573) (lf 10470162573)) (node (lf 532509) (lf 9372062998708729348180) (lf 532509) (lf 532509)) (node (lf 9371954918371161194702) (lf 909831590682116158) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178801)) (node (node (lf 84022336846697872777953286) (lf 1008918473160097836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15638077637) (lf 8191020976244990836744) (lf 15638077637) (lf 15638077637)) (lf 16712016103) (lf 3408241)) (node (node (lf 14966595743) (lf 9371864823832450269238) (lf 14966595743) (lf 14966595743)) (node (lf 12396716473473078771728) (lf 8560226075896518934540) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1657386792662138928) (lf 131950455947308)) (node (node (lf 3020251149) (lf 128649974808640) (lf 3020251149) (lf 3020251149)) (node (lf 14430150809) (lf 7305766419586253045782) (lf 14430150809) (lf 14430150809)) (lf 14093884494345342271550) (lf 702645109048705048))) (node (node (node (lf 927837191354318982) (lf 981870486714056732) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4362592305) (lf 9150666042126304673878) (lf 4362592305) (lf 4362592305)) (node (lf 15101206689) (lf 1071984267011932264) (lf 15101206689) (lf 15101206689)) (lf 3260743)) (node (node (lf 18143619751945) (lf 981902372551442476) (lf 18143619751945) (lf 18143619751945)) (node (lf 129206375243971) (lf 7010483398720960593928) (lf 129206375243971) (lf 129206375243971)) (lf 131407411765419) (lf 3219847)) (node (node (lf 53330676293657) (lf 1080963973644058678) (lf 53330676293657) (lf 53330676293657)) (node (lf 132506252353681) (lf 8560009907512451268628) (lf 132506252353681) (lf 132506252353681)) (lf 974931) (lf 112159246352448)) (node (node (lf 12819226791) (lf 954875277900152908) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224275530) (lf 7305658335394219212826) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 17248952545) (lf 1143997876691894296)))) (node (node (node (node (lf 13020315782) (lf 9150503878454858579992) (lf 13020315782) (lf 13020315782)) (node (lf 34638307581975) (lf 9150666036628746534988) (lf 34638307581975) (lf 34638307581975)) (node (lf 8265136760400524181660) (lf 8781505950983259668512) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3260685)) (node (node (lf 1812111379) (lf 9150666010240467468316) (lf 1812111379) (lf 1812111379)) (node (lf 55531042086981) (lf 1117015860944076896) (lf 55531042086981) (lf 55531042086981)) (lf 57731273482279) (lf 3359067)) (node (node (lf 10671579283) (lf 1144037459110920236) (lf 10671579283) (lf 10671579283)) (node (lf 8707800064226900869260) (lf 8560145008904202862600) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826438324271) (lf 83571944226840)) (node (node (lf 10847144907794593103878) (lf 116554944118848) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 186922681647172) (lf 828750302432985110) (lf 186922681647172) (lf 186922681647172)) (lf 16712130791) (lf 963886877550231636))) (node (node (node (lf 1188959098322862084) (lf 1008889886126374936) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16711622839) (lf 1035944469373681748) (lf 16711622839) (lf 16711622839)) (node (lf 105785658228184424664121374) (lf 8191291208715307974694) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326235)) (node (node (lf 10182981046450943836164) (lf 117653516058668) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 14430036163) (lf 9150666050922397696102) (lf 14430036163) (lf 14430036163)) (lf 9076843046387410583718) (lf 3506533)) (node (node (lf 990878240020267148) (lf 918834384642506806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16040730831) (lf 7305586270103599759372) (lf 16040730831) (lf 16040730831)) (lf 140203773452495) (lf 116553870049287)) (node (node (lf 1908921) (lf 1035947767908483136) (lf 1908921) (lf 1908921)) (node (lf 12618104422856248573974) (lf 8781415873493153955862) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712016057) (lf 1035947770123173978))) (node (node (node (lf 253963) (lf 981870486713892892) (lf 253963) (lf 253963)) (node (lf 69823350956087) (lf 9150566962934502342742) (lf 69823350956087) (lf 69823350956087)) (node (lf 9371954918370892693662) (lf 1071961177267748926) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3359031)) (node (node (lf 100615985504407) (lf 1080976068271767596) (lf 100615985504407) (lf 100615985504407)) (node (lf 1712265) (lf 6124994647185017716744) (lf 1712265) (lf 1712265)) (lf 1974505) (lf 3359091)) (node (node (lf 12819095703) (lf 954863183272247350) (lf 12819095703) (lf 12819095703)) (node (lf 15101206735) (lf 7305586274501646270484) (lf 15101206735) (lf 15101206735)) (lf 141303419363537) (lf 139647037456428)) (node (node (lf 4228259887) (lf 1053968763756265536) (lf 4228259887) (lf 4228259887)) (node (lf 1761433) (lf 8560172038198548529174) (lf 1761433) (lf 1761433)) (lf 140204310257855) (lf 819738698689380376))) (node (node (node (lf 2214731785) (lf 1053928081825726492) (lf 2214731785) (lf 2214731785)) (node (lf 1597507) (lf 8486511200076538052698) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 8191264200311683235902) (lf 6913040483) (lf 6913040483)) (lf 3342667)) (node (node (lf 1261025489527668744) (lf 1053959967663112236) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 129207314768067) (lf 8560009900915381501960) (lf 129207314768067) (lf 129207314768067)) (lf 1071986469458493610) (lf 3408255)) (node (node (lf 123705863954589) (lf 9371981917422762115126) (lf 123705863954589) (lf 123705863954589)) (node (lf 6107603027) (lf 8781397857995132813332) (lf 6107603027) (lf 6107603027)) (lf 1666396739890462770) (lf 117656804573248)) (node (node (lf 62126769446959) (lf 963882477154910284) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610245001371) (lf 7305658338692754096160) (lf 122610245001371) (lf 122610245001371)) (lf 3195139) (lf 819738701776470040))))) (node (node (node (node (node (lf 548869) (lf 954846689523925016) (lf 548869) (lf 548869)) (node (lf 16174686383) (lf 9371927886321861476428) (lf 16174686383) (lf 16174686383)) (node (lf 999919527894007962) (lf 7674638256163890004000) (lf 999919527894007962) (lf 999919527894007962)) (lf 3514795)) (node (node (lf 5436219409) (lf 9150539909450900865052) (lf 5436219409) (lf 5436219409)) (node (lf 13624713411) (lf 1080983764853358682) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 8191264204709729747014) (lf 7181459523) (lf 7181459523)) (lf 3244369)) (node (node (lf 12416393365) (lf 119853479051308) (lf 12416393365) (lf 12416393365)) (node (lf 44535388921925) (lf 8191102041038283653128) (lf 44535388921925) (lf 44535388921925)) (lf 16175177933) (lf 100064618266635)) (node (node (lf 1008894837821505680) (lf 981896874993221696) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14698586323) (lf 8781505944386189901844) (lf 14698586323) (lf 14698586323)) (lf 2023543) (lf 6711410695))) (node (node (node (lf 1105927) (lf 9150539907251877609496) (lf 1105927) (lf 1105927)) (node (lf 11437512780695877238806) (lf 9150548947436481200212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034719) (lf 891813892429758502) (lf 53332690034719) (lf 53332690034719)) (lf 3178773)) (node (node (lf 10403094675) (lf 963870381587218476) (lf 10403094675) (lf 10403094675)) (node (lf 117111747289283) (lf 9150666047623862812768) (lf 117111747289283) (lf 117111747289283)) (lf 56631493189671) (lf 3162463)) (node (node (lf 2214830101) (lf 139646433263660) (lf 2214830101) (lf 2214830101)) (node (lf 5436465227) (lf 8781541966586139164680) (lf 5436465227) (lf 5436465227)) (lf 132507192090831) (lf 819740903148535836)) (node (node (lf 15503646887) (lf 1144030862041055296) (lf 15503646887) (lf 15503646887)) (node (lf 14295916693) (lf 7674566193072293806102) (lf 14295916693) (lf 14295916693)) (lf 17114783927) (lf 1117009264881107028))) (node (node (node (lf 221195) (lf 1143997876692353048) (lf 221195) (lf 221195)) (node (lf 2039993) (lf 8634112170965712289876) (lf 2039993) (lf 2039993)) (node (lf 140202833862863) (lf 936849889374634032) (lf 140202833862863) (lf 140202833862863)) (lf 3211559)) (node (node (lf 10537345173) (lf 128649974513708) (lf 10537345173) (lf 10537345173)) (node (lf 127008023044291) (lf 7453115184498247565320) (lf 127008023044291) (lf 127008023044291)) (lf 66527500755045) (lf 3391851)) (node (node (lf 2080595991) (lf 100062269538358) (lf 2080595991) (lf 2080595991)) (node (lf 16040845519) (lf 7305658327697637818380) (lf 16040845519) (lf 16040845519)) (lf 9372022478413690945710) (lf 119852807585803)) (node (node (lf 58827026571307) (lf 123152013983808) (lf 58827026571307) (lf 58827026571307)) (node (lf 16577650887) (lf 882806692101259286) (lf 16577650887) (lf 16577650887)) (lf 17181802716) (lf 1053965467167572064))) (node (node (node (lf 1695889) (lf 1080949679992438812) (lf 1695889) (lf 1695889)) (node (lf 12819292319) (lf 9371954913417183887446) (lf 12819292319) (lf 12819292319)) (node (lf 193520556818464) (lf 1071965575314260038) (lf 193520556818464) (lf 193520556818464)) (lf 3522881)) (node (node (lf 7895918115861830975622) (lf 1008922871206674476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 58829979607107) (lf 7674521149379438624776) (lf 58829979607107) (lf 58829979607107)) (lf 1630363545429098538) (lf 3408249)) (node (node (lf 53328528793625) (lf 8486466144289054965814) (lf 53328528793625) (lf 53328528793625)) (node (lf 14027432081) (lf 6125039689778361270292) (lf 14027432081) (lf 14027432081)) (lf 9445818464107210014928) (lf 981884783385329718)) (node (node (lf 7449600047) (lf 1117021358502264896) (lf 7449600047) (lf 7449600047)) (node (lf 2040033) (lf 8191264178321450680342) (lf 2040033) (lf 2040033)) (lf 1153061708313116862) (lf 981868287690637336)))) (node (node (node (node (lf 286739) (lf 1035911484024553496) (lf 286739) (lf 286739)) (node (lf 3691405331) (lf 1035940071327170636) (lf 3691405331) (lf 3691405331)) (node (lf 14832853149) (lf 891813892027105312) (lf 14832853149) (lf 14832853149)) (lf 3211529)) (node (node (lf 14026940557) (lf 8486511165991677591580) (lf 14026940557) (lf 14026940557)) (node (lf 14161600707) (lf 9150621008329054142554) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 8560289158177139441734) (lf 15772442819) (lf 15772442819)) (lf 3424597)) (node (node (lf 85232590831888008332066826) (lf 1117012562409111596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1495239061920104516) (lf 855785093397463048) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 69826572574827) (lf 702645113813434392)) (node (node (lf 3422871587) (lf 1053954470104891456) (lf 3422871587) (lf 3422871587)) (node (lf 14430134467) (lf 6125012669280108625942) (lf 14430134467) (lf 14430134467)) (lf 8121147447) (lf 126450682822667))) (node (node (node (lf 581639) (lf 963853889852588056) (lf 581639) (lf 581639)) (node (lf 855785096552431766) (lf 8486484175180238897236) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 69825498701855) (lf 1044936279760633894) (lf 69825498701855) (lf 69825498701855)) (lf 3227927)) (node (node (lf 14161240211) (lf 1035927976698888236) (lf 14161240211) (lf 14161240211)) (node (lf 56630687883331) (lf 1117019159478976612) (lf 56630687883331) (lf 56630687883331)) (lf 131407143526599) (lf 3440993)) (node (node (lf 121506572230805) (lf 1144040757645852716) (lf 121506572230805) (lf 121506572230805)) (node (lf 5302214727) (lf 7231790286609372577804) (lf 5302214727) (lf 5302214727)) (lf 132507192058031) (lf 963856091224653852)) (node (node (lf 1368201) (lf 1035945568885194816) (lf 1368201) (lf 1368201)) (node (lf 990909030104334484) (lf 828753600967917590) (lf 990909030104334484) (lf 990909030104334484)) (lf 9372063017957162926262) (lf 117656804687958))) (node (node (node (lf 80999653353768227677749252) (lf 9150666008041444212760) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1556634) (lf 9150639019429028773972) (lf 1556634) (lf 1556634)) (node (lf 140202699612367) (lf 8560289146082511536176) (lf 140202699612367) (lf 140202699612367)) (lf 3195179)) (node (node (lf 47830433718291) (lf 954875276826345516) (lf 47830433718291) (lf 47830433718291)) (node (lf 15638077639) (lf 828743704423596040) (lf 15638077639) (lf 15638077639)) (lf 136905372803303) (lf 3244399)) (node (node (lf 10805829787) (lf 1116992771199598646) (lf 10805829787) (lf 10805829787)) (node (lf 62128917192781) (lf 909828289194442764) (lf 62128917192781) (lf 62128917192781)) (lf 62129856716849) (lf 126450682658827)) (node (node (lf 15772016811) (lf 1117015860944044096) (lf 15772016811) (lf 15772016811)) (node (lf 9076798001593970114710) (lf 999900282413105174) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1720444884563640382) (lf 1117021359509012586))) (node (node (node (lf 1433759) (lf 918820090991345692) (lf 1433759) (lf 1433759)) (node (lf 140200551833775) (lf 1144031961552814166) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321377) (lf 1044949475108126800) (lf 15101321377) (lf 15101321377)) (lf 3162439)) (node (node (lf 18143619768341) (lf 1080980466318344236) (lf 18143619768341) (lf 18143619768341)) (node (lf 113813212455107) (lf 6125039683181291503624) (lf 113813212455107) (lf 113813212455107)) (lf 130307900334251) (lf 3506553)) (node (node (lf 53330676293661) (lf 8265123229802647207990) (lf 53330676293661) (lf 53330676293661)) (node (lf 16175079633) (lf 7305631310497920057364) (lf 16175079633) (lf 16175079633)) (lf 9445818464106941382832) (lf 1080963975187660854)) (node (node (lf 11745452199) (lf 1144050653250650176) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 8560289131788860375062) (lf 1794139) (lf 1794139)) (lf 17249067233) (lf 1053925882802307096)))) (node (node (node (node (lf 1204359) (lf 1143997876692058136) (lf 1204359) (lf 1204359)) (node (lf 1499191) (lf 8855473095452583051340) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 1071957877122252832) (lf 14832804045) (lf 14832804045)) (lf 3326217)) (node (node (lf 7674638256168252833928) (lf 1144000075715608604) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8338874188302428700867) (lf 9372063002007264231514) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542276) (lf 8560289163674697580624) (lf 195719848542276) (lf 195719848542276)) (lf 3408215)) (node (node (lf 10537361555) (lf 1053965465221333036) (lf 10537361555) (lf 10537361555)) (node (lf 130305886871693) (lf 1044936277747367944) (lf 130305886871693) (lf 130305886871693)) (lf 61030076833871) (lf 963853892201398296)) (node (node (lf 56628540137507) (lf 963886874261880896) (lf 56628540137507) (lf 56628540137507)) (node (lf 8043744303020015894674) (lf 7674539171474529533974) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7986798679) (lf 136348502523968))) (node (node (node (lf 1630343) (lf 981868288362102808) (lf 1630343) (lf 1630343)) (node (lf 1107989974220062870) (lf 8486511196778003169364) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825364451407) (lf 8191246172719034187814) (lf 69825364451407) (lf 69825364451407)) (lf 3162395)) (node (node (lf 46731190542357) (lf 1144014369366392876) (lf 46731190542357) (lf 46731190542357)) (node (lf 12027736550504854511622) (lf 1144046255204073572) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 9076870068535266394310) (lf 3391845)) (node (node (lf 720662262378037388) (lf 1117024657037197356) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7449862223) (lf 6272568601973985820684) (lf 7449862223) (lf 7449862223)) (lf 131407411994831) (lf 1144000076319801372)) (node (node (lf 1450121) (lf 1144031961552699456) (lf 1450121) (lf 1450121)) (node (lf 12618104422856248672326) (lf 8560036930209727168534) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 25233924214) (lf 1144031962157006934))) (node (node (node (lf 112160656195725) (lf 918820090991181852) (lf 112160656195725) (lf 112160656195725)) (node (lf 368669) (lf 981902373222563926) (lf 368669) (lf 368669)) (node (lf 8265145767599913156766) (lf 936853188446388286) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211569)) (node (node (lf 84023517438318590189256710) (lf 112156897542188) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1908933) (lf 8559955857719852957704) (lf 1908933) (lf 1908933)) (lf 1908967) (lf 3441009)) (node (node (lf 10671579287) (lf 7896161326730020814902) (lf 10671579287) (lf 10671579287)) (node (lf 14027448525) (lf 6124994653782087483412) (lf 14027448525) (lf 14027448525)) (lf 1657386792661942320) (lf 131948911886347)) (node (node (lf 3288702989) (lf 131948912345152) (lf 3288702989) (lf 3288702989)) (node (lf 1843415) (lf 8560145016600784257046) (lf 1843415) (lf 1843415)) (lf 141304358887615) (lf 702645111464624152))) (node (node (node (lf 1187857) (lf 1008892084880932892) (lf 1187857) (lf 1187857)) (node (lf 35738356162593) (lf 9372026971011221946454) (lf 35738356162593) (lf 35738356162593)) (node (lf 17248821409) (lf 8191237178713918963774) (lf 17248821409) (lf 17248821409)) (lf 3293511)) (node (node (lf 1261025489527685140) (lf 1008923970718318636) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 129207314784459) (lf 7231844327605877866504) (lf 129207314784459) (lf 129207314784459)) (lf 129207851638955) (lf 3416479)) (node (node (lf 53330676293649) (lf 1144014369366769718) (lf 53330676293649) (lf 53330676293649)) (node (lf 8855446076609906966672) (lf 8781370836397368541204) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 974899) (lf 116553870213127)) (node (node (lf 16040452263) (lf 9150539935839179931724) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224275482) (lf 8191102050933888303130) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 1157564758855909600) (lf 7527091320773662916632)))) (node (node (node (node (lf 872488965) (lf 9371864807339775852568) (lf 872488965) (lf 872488965)) (node (lf 65424633159703) (lf 9372062994310682837068) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 8560181050895361425440) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 3422724115) (lf 9372062967922403770396) (lf 3422724115) (lf 3422724115)) (node (lf 55531042021381) (lf 1144037459110953056) (lf 55531042021381) (lf 55531042021381)) (lf 61029942616135) (lf 3391835)) (node (node (lf 14698143899) (lf 126450683117612) (lf 14698143899) (lf 14698143899)) (node (lf 8707854109071898132620) (lf 8781505937789120135176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 110620845065368920025317422) (lf 1035911486239457304)) (node (node (lf 10847144912192639614982) (lf 1035944469373550656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 186922681647124) (lf 7010483406417541988374) (lf 186922681647124) (lf 186922681647124)) (lf 16712130775) (lf 981901276059746388))) (node (node (node (lf 1188963496839159814) (lf 8855446045267516456984) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416639129) (lf 1053958868151599188) (lf 12416639129) (lf 12416639129)) (node (lf 123710025195735) (lf 8560226090190170095654) (lf 123710025195735) (lf 123710025195735)) (lf 3178785)) (node (node (lf 10268876947) (lf 119852807749676) (lf 10268876947) (lf 10268876947)) (node (lf 15503777987) (lf 9372026979807314968678) (lf 15503777987) (lf 15503777987)) (lf 9076870068535266164902) (lf 3359079)) (node (node (lf 990879889489035404) (lf 954863182198341686) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13893198023) (lf 7453160222693544607756) (lf 13893198023) (lf 13893198023)) (lf 140203773452463) (lf 116557292929068)) (node (node (lf 1908873) (lf 1053962166686400576) (lf 1908873) (lf 1908873)) (node (lf 14430134471) (lf 828759098526138390) (lf 14430134471) (lf 14430134471)) (lf 1153058410315186360) (lf 1053962168632688730))) (node (node (node (lf 81605370723245044590002182) (lf 1008892084880769052) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 69823216672815) (lf 1008923970986836054) (lf 69823216672815) (lf 69823216672815)) (node (lf 9371950412022486253726) (lf 909834889216999492) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3408183)) (node (node (lf 118209782161559) (lf 1117004865827602476) (lf 118209782161559) (lf 118209782161559)) (node (lf 1908873) (lf 6493929528659879837704) (lf 1908873) (lf 1908873)) (lf 2040041) (lf 3391859)) (node (node (lf 14966579351) (lf 8486457137089800208438) (lf 14966579351) (lf 14966579351)) (node (lf 16174948559) (lf 7674521155976508391444) (lf 16174948559) (lf 16174948559)) (lf 141303419363505) (lf 139646432804875)) (node (node (lf 7449485359) (lf 1080990361923141696) (lf 7449485359) (lf 7449485359)) (node (lf 16711868569) (lf 8781532967083465801750) (lf 16711868569) (lf 16711868569)) (lf 140203773386943) (lf 83567179038744))) (node (node (node (lf 3288473609) (lf 1080949679992602652) (lf 3288473609) (lf 3288473609)) (node (lf 4765294659) (lf 8855446081551400173658) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 8781587032269226901566) (lf 7181475939) (lf 7181475939)) (lf 3391821)) (node (node (lf 10268893333) (lf 1080981565829988396) (lf 10268893333) (lf 10268893333)) (node (lf 981897982156300482) (lf 8781370829800298774536) (lf 981897982156300482) (lf 981897982156300482)) (lf 1062978719843958954) (lf 3441023)) (node (node (lf 123705863938201) (lf 9150666024534118629430) (lf 123705863938201) (lf 123705863938201)) (node (lf 6107619411) (lf 8781442893991406600212) (lf 6107619411) (lf 6107619411)) (lf 2023651) (lf 119852807749639)) (node (node (lf 62126769446957) (lf 9150548943038434689100) (lf 62126769446957) (lf 62126769446957)) (node (lf 999920078253867210) (lf 7674593220167616217120) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227907) (lf 8486322012608304431128))))))
set_option maxRecDepth 524288 in
private def p22824 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32541948c86895f12bc25985849acb07ac1054d0d85220a3c2c24c559a1a0672614cc2918a9346e29885e0833f346c0cf4d638b4a17bc22285e48c37007c186803b0c3601426b0c6170cb60d522b2c5650ac6171a6afc4170b8d351e0f581611a8d331e0b08cc69abb09fc1594d5b8a4e01d26acc3471ab1331e0fc8cc69a37346c15b46d9891612f20bdc6d902f535662ef8d5783f21512688c0c10039341613f82b49943057405280e490cf11f465d46fb86de15c237bc3650ae11bd628285c68de7177c0fc82728293052433445d783f2175c13946eb8bde32d2371c5ef0b4a11142f046e18d62119236ec0e70b5a08c236dc1a10da7346c15a46cb8c2200f2325c02d0c9518060ed86008bf700bc2fd40d582860352360c1431a21003e0a1800e807b00a401e403b805200ea0cdc02d0335073602481cc821f011c0874111808e044215ac02f0569013e022804e85d7012c17542b3805e0aca15cc02f05710ade01782b6833f00b40cf41a1805a068206dc02b01b5035e01580d681b300ac06c42e980960ba2028c04500a11afe1a7830e85db012c17646b99942219a34cc6eb0d311ace37586b88cff1bdc33f40158dc60052315c6e30c5519a63798d048bf31bcc2fc46678cd2199a358c6b30d611a9635986a48d371acc34d46938d661a4a341c6b30d051aee36d86ca8d531b6c36046818db61a02344c6db0d7517fe37d85fe83271bec0c946658df61afa32dc6650d11190e35486d284231bd410845fd8dea17f22bec6e10af917fe36e857c8423196c10841938c86064a00ac5ff002917f62fe80148bf317e400a41a9806a06a2072c03301c903ae01980ea81d300cc07440e78066039a64fc035193d35562f785c69aa719040bc4657891e0072327c6570c9d0b2601b82c89aa30e342024d4f8a4a17b42f346638d52198a614cc29043a2f2a6a6c42911e919f6332867c9a970d9418c46378de618da06ac09b01de03526a4c01b05550676016819c9a8f025419d80749a8b081c03a4d4387ae06226a0c66f0c19346604780548cf3135c25e461f8dea19e202fc02900be187c379860d007a0014325467380be346406b462380be187c31186f30dc61834339803b000e0aca319c05f0c3e188c37986e30c1a19cc31982b28d0b0d9c03a460180fe0ccc251860086a7017c30f86f30d0a0d4a69fc36d00e934f6014800700751b7e01486de9a2300a407980d68c0300a43004d058c3e017a36fc05f0c3e1bcc306803c8c9734140ce4633800e00f230ac6f70dbe15f201fc029007d003e079807d03b6003a01cc029004600ea007c02900721aa4325819b001e001468840398052185431980389a27005402f8d130bf9194e35486529a7700cc0af83c501cd19b6371866c8c43188402f4d3983da159a30dc6110c3534de1bf842107ed34d62108a9e839701240e54d3386fa33fa698ccd108cd34be2c485b49a5b1bf434fc6f70d3d1ba637586e88c4b189402f4d2b8d361acc380468d8dee1a32694c59308521742693c4c719751be637d86f919f5349648784331201022604480549a47018c02a4d0b8066057411580e48c9b1bcc32646498dc6192236cc6410c231b8c30846558056017c68c80da8c331bd430c42058caa0812322cca90d69180e24a857d1a161ad22fdc6450c9617ec301860d0cee1b62690c62300bd180602f861f0c4617ec300860d0ce61b6636c803c9a3f017c15a86231a3b1b8c3394d1b8c961aa433b4475812611d40c440398072000c06a46578dea195a317c6e30c5d346631786e30c45196630186588db3001c15a462d8de618b2368c03900be1b64306463b8da218ea686cd0d0c89345e0fa82349a2b1bcc32246398dea18e2337c6f30cdd344e37a86209a23035401c8d0f8c5a3436379860c8c531bd43144d0b8df61b72684c6030c95341e37e86c78dee1b1a682c64b00be180c312465580be195436cc6f30c3d181630286d89a0732ac2d94caf8b1232ba680c3630acd19862f6852b0bc51826304866099ff0e7c303c6930b6e181c377460b8c161be267ec16d08cd33ee2c485d08c17182c37285b699f317c426d85be99ef33b42334cf58b1216da679c17508cd33c6347839e99df16542e84249818e092232ec6fb0cb90926124821499db1a3437b86ac99d70914674c0c90429339e06982248d1f1bac34746358c0e18d2672c68b0d3b1bec34e4ce3876e338634586958df61a5266fc01b092133760f981d099b7166466cc0d30771335e0f781d099ab141420682f70631334e2328cd18dd21bac3574ccf8bd616fa666c59504ba088a50cc37b0739285e127825103e2074222cc28d08b1284619f828d0605283e5078a11098a132c50c4a11943a131c50b4a0f942628442648a0e8c631b443184ccb80da0072664c59b0b3e1152663c34700e9331605483968517104c18f428985120a2c2c246a78de61a9a661c0a5019933062098322831701840348186830b062c031818488b30cfc17f445588b201c422a4cbf86720bfa65ec41b0b8d32ee2da8cb9892a32de37386b78dee1ada65ac4130b8d32ce0d3823499630b941fd435d86ba0dc403a4caf8b6a32b62e78cab8dca32a637d86f8994f16342db4ca58b1e16da651c9a304a623ba650c25504ae2322433c87f04a6219a1c5c3890716007264fc1ef03513276210837f07e9) (ReplayFast.packedGroup 6 0x2e8c5cc845d0652128c2fd81a10afb07940f18bad0bbe2e7a10fc06900c235a407681890b7a0d2c0368037006600c410f8ae915b62b9c22e8e6d199e0f8c17087a105320dec718803300622bac01b8ae5006a2b74251806900da2ba422e82170b3231b41dc84bd097e1a6c23d85df0afa0864571421f80d201846b480ed031216f41a58037006a00c457d821701a61df43d68e6d07c60b845ad8afd15de2be414c8ae70946087410f8c6d0de62bd257dc06900c235a4076818900da00c47378afb15ce11741238cce9cdf35a4733cc411cdd38c61208e6e9ad3091c64a8e7300d201ac139806d07b60fac389845d0e4a1c4412e8c58992b166c6674c8f88fa124a567c03300622b3a644c60d0cde0aca636c76d0f461ec41bd80d31ccd31062d0823d0ce9304e13f8d688de71bcc25f4ae780da01a42cf8ae696d714142a04b5b80d2018401880ed02ea062457d4ae78b361172567cae716b62b3c019803101de2b825adc03315ce00c45794ae795ce03cc07a8b5a95cf2dac0788b9c95a72b9c0778ad295ab03cc609471b806600c4574871b15f516f612385bc8e3703bc56a45bd98821c6c0348e6300da0f6c22e8c8f0b7a00dc01a80311ce632547188c6d191215840e14e3180d201b422e80331c61310638d80691cc601b41ed845d0b7a00cc62082471ce63254718c76d1c621ec2647c0ed00d2018401a803300622c1c5da80f303123002620c06d00d600dc01a849b0a8a32246208c37093e310a644cc89191e12846484c89894612a464d4c6d806e00d464b8c89094630f22dec5bd05b631b238dc3eb0e3539d66e986aa992b01b40358037006a16742df84bd097e17c464a46e18dc2174238dc2471ce61c4438d8e630e4a1c4c12e8cef0dc31b843804e73806a00cc2d082349cc7091c7314e71881e046c09c4e6f8ed205d43b04b5f81e603d45af4e6d8f5a05d43be4e6b806e00d429584be9cd300d40198269046d1e8638a87a102ea1de2733c3b919c333841ce4e6581a61db2731c59b09be333a69ec037006600c45e4cbc9162603cc6074675806a00cc11a46138c2619d469e82b28d9717ec0ce468783ca06721a8c3510d961a1a336c66d0cf5346e2f68d1a9cc3019c03285df0a8d397e31f81789cbb169c2f14e5b80aa32f402c4e59811604ac02a4969871e15be14a85848ad715ac2e0856e8a7f0f5c2c6858f12d209a429f4a719b06390a29fc58d0b0e162c53885ef0bc614fc29a8e5783a2093272ac6bb0d45394e17184e49ca31b9c35b84929c9f14ac726c5a30bc1392e2c585b29c930e14723c5ad0b09391623f84929c87105423c4e41847608520f8c15303e137562128dd50af215d42728d070b9937562128dd51c7938fe2bc839b092d1a0e34186bc85e3170c2e082f1063d38f621283f49c77143424084e498ab315401e4e398d1638de34a83b89c6b02dc6e746618b461982719c0b3073d2cee7198b41060e2cea719c30906162f6a718c0d3179d38be349839c9c5b0b9464e4e2b88360c7a714c47f0929389e1be839e99cf16646734e258b8a04ea711c37f1961388620f83f68c13163c11285b70c121bc270fc6930dde329270ec42507ed386e2b98579076d189634f86ad08cd012602481d90c49386622e806306ed385e2c885ce9c2b094c4ea4e1393a6094c48f4e11925e094c4f14e0f924e094c4ed4e0d93c2094c4964e0b93d6382612989368df31be43724e079266381612989e69c070df41fb4e018996126465b85b49bff24ec6fec25313dd37a66f489c29bf727146fcc253122137de4788df584a626926f9c38f079a0a442c24d8d871a36326f8c47f092d2cbe1848307165d37be0a98d429bdb26846f5c25311d937a6129890e9bcf15546f2c6050dd9378e3738de18d1a0e7a6b3cd67056515de69683f68453140428282fe844308842bb822883e307c403a4ddf8a0a13ea6eec5fd0c1d19ce01586729bb712342d585848c9f0764101864f039537662738dd784b207141264dd58d4a1c0435186bb0a1e13942b985cc886f10dc28d85cc9ba732a42e64dd188fa12526e7c37b073d373625686650d6937161bd8dc48c0711f43014dcb885234a46e4c4671b8f1ac43804dc59a520e7c34786fe9b87091c10a4dc1818e08526dfc0c7048a0852208c4110b8d36f62f885be9b7716246994db984b234a26dbc23d046536d60f882729b67140c2e34db18d661b226d7c5f10b8d36b604780589b5710942334da98d1a1adc24985790739369e1bd868d073936962d683ce9b4716b41194da18bea171a6cfc5ad01be08ca6cec40d05ee0ffa6cdc6ad08c9366621283f89b2f1bbc2db4d95808e012c6b88d9386fa33c667886a09b231b9c2db4d8f881e363608d84009b171ab4357868d0dd20e7c2ba85b69b130e7c1ce80b3053204fc1918163069611a26c3c38707fd0dd6299853100ea360c1ba84789b0b14cc03a4d83830205f403a478f83f215023a7c74f04a61e3a6c0c6e90d9135fe2ee824e9afb34dc6bdc6a11af31ba42db4d77867635d61ba80749ae711fc2744d7186fa0fea6b7c5a50bd1342601686771a3a3424690800b033935b620684049a830ad46a0803c8cc701fc01e4263891613e20eec1dd04ee189433182629ad7105409f4d6980460ad46b3cd41007532562458542990f15841054c85990e0cac1998c84990f)) (q (ReplayFast.packedGroup 6 0x3d9c1278f7182a604e27b7c01d1edb045c50b4f6b9e9e045c7a78f610226039a7b4c58f0b1a25027b3c139027a022c0c44dd9869e0b946ec4ee59dca0c827b2c1e903a13d8e0f985e29ec309a42d38f41046d3d7e1268e830b0937662108d9b1939145624085151bb2385a7aec42913513d6e0868cb09eb3379c6974f5784b2090a7aac5110992154a7a9c161049d090e2d0824d049e335c089811704853d4626a85be9e9f09a4127431184d20932026c34f009a0c427a6c6a10d32336a7a5c6990d413d266548db89e8f141c6d74a57884a295a121c2370462090c073497192e2270c12e8a969e8b10947454a65886610945324f43884a05d479e4f4199ae0932774cee9014e094279fc0431d09297e2198a5e9e7b34c42db4f3b875e0a646f84f398b52161279bc4250d421bfc6cc8f359d8233ea799c5a10b093c9e1bf88e28cbf197c37382230b6a065426184ba9e1f09cc1264ea19e1e131c7504e459e1e341c7934e2f9c8a38bc35e4f31882a048c1284f2f86fa0dec52e46438c8619da796c86904a62202795c10d038a0942794c1b70ad53c9e28a85910b993c9614e8da89e0b069c7824cb988fe32e46974ee984a23ba40914f238b3e1612790c36f0ad53c7e0e28d729dff3bfc35e4f1d885217322f2c11f04da10042c085e49a4f11f42c58d269a7334e42b84f1b841201d278cc5f10d053c5e26785be9e2b07cc1264d4584123512341c5a109b6090612085be86270c4c34184968adf0a4c2b74f1389763c460d5856a9e1f120428a84e49e1b0dbc2b34f0b82c63ad2784c6c90d6639a2783ce8309793c162d582309e070de41cf4f01898e392a65bc493196e34ba77fc69307493a8e6d48ea29dfb0a542484e779cee088a77dc4090b8d3be61ca812108013bde14e8d409deb09a42d385e49de7133c7614ef1853a2862777c5a9096d3bb6146833f06013bae4e28c9d136d3ba6133824c9dcf16942c2483d82de05ac41e4ee586060ce41914e9d9d3a21e2771c07104e5295e2148a569dc31b243598e449b371a7c6cd4edf871e007276ec59504ba173a76dc1130275362620d86e70dde1a343588d889c9b17bc7264ed98696154a1d1c3a31daf1a4c35e4ed58b46130273dc58b1cf638ea769c4c91c953b4628884c9195d3b3e1198ecd82ae02ac0914ce5993a33946e74ecb89961552764c6e70b713b0612c810d049d364e6c98ec09d8f164428885cc9d8b099c1194ec38b3a12da510c42508522882760c37d1c793afe00e8ebd8722161275dc43313593ae61be8d7119ca0e72530c43314c13ade05b8d329d6b17d423c4cff86f633fa759c60707493ac623f84cb19753abe2348cd199a216e237cc6f90b6d3ab63038dce8def136437b4eab8d261bbc6974ea98a1e32ba67fc58d19fd182e2c4860b1a5132ae6558ca49d4f144470b4ea58946340a751c6e71a5d3a866c08e4a9b6336c424a4e9f8dce16ca74ec16d10193a6e0f9856a9d33135c25d4e9785b60b3425d4e9582de27aa749c4dd0ded3a460f9854286a302041a84e89814a08526b4c4c51ad135062638d408c2702043094e1986763862733c58d1ccd37562878dd48df717d437d46f78a0e1bda30dc07b0c35386e2078e88864f0c9c70d4dcd82b63732747c47702113a362628dd09d1709746774d8d881e363206ac02b01a939060638e409c9f17b47274e8389e6337218bc4f1062e3a0c02c4e898236100a743c11b04a13a1626e82e09d0701940e84e81869e119273fc4d5192939f626585b88c47188c000800d1acd39ee6c085b69cf316ac11a4e778af60e72114c22909f51b2e03f86ca9cdf0d0c0f984f50a811b2e37986ca9cdb0d1c0b085df08b539ae2f785e49cd30a746f84e6786f60eea728c5970b1a164c560481b9086206c14e88249c73215c430829d10b138c6144801c9a07162468185cc9c370a0418382e89b9b0d041fe845a9b2f141424782f509f135a623e8dd10a2237326a0c58b08fa39442da468789521a1a5b5c06d00d6141c5b540578256015a67bc37d0739194e30585cc8093072c329804882f7050c03e802102f533b61cb8584999f1df4239c2550e5d11c623984710b8d035e0a583b501ad31b62c683b70d36365a606c14300fa05ea3e2c57d0f892f1e01b80350b5212f2007c21d001d05ee079817b00752e7e37685b896b700dc01985830afe0f3a594c51104ba385a57dc06b00d217bc139467380fe076c33486730c1a000c01d4ae98df234ba573c7b30efa07fc3a04ac996520c2c5644adb8236093a3d6c5a71cd112fe70d84aa832306440c785fe897712fc2bf84ba821301a403081088f432f1c0798c0c8ed303c45b745fb8b1217322dec2f709f115f62d18e6a821304240c441a180da00640d0421f8816171a0d0c5070a060c020cec4df07b60f8c0ce8d690342034c10f80f101e616f41a5803700620b8414c857d0bf631043b145fb86f633dc1d0457d98821da20d0c21f1ad2067407880f30b7a0d2c01b80310f5a0f8c170879d0532119c67683a4833b087c03480611ad203b40c485bd069600dc01881a1033a03d41f182e10f420a64736859906f638e41d0419d810201b40348037006a00cc5d48bab17462e6422e8329094617ec379857d03391bce00980051a8106862de821f010201a40308d6901da06240368037006a00cc7338ba91756) (q (ReplayFast.packedGroup 6 0x400c0e38ffb0c3e398c1248327099e094c49388d7124218943f544cf93b626b44eb880d06fe1a6c2f886831f210c9e69481c7838e187c731832711920f6c12488f5084a1dfc35582530fca1fbc3f8837f05ca17c471e8e450d4a1fb4380859d099e3a2c2df823d0fb91aae212817504a6189447e837f0d36336c23386ab116118960ba842505ca39146e48e8b0c4a23fc45388fb0be2168411e8f168c4b189464e477f84921dfc12987e08eff10940ba825311a20dfc34d8cdb08ce228c355c77f0d5523d67d288f504a61fd247ac17511ea108423382530d5a24d434f8e2c91eb094c48148c987b60c9c12481c71cc6400c6fc88c911ea25042d08243047a099c10a80c101ce08d40d885bf0be23e9a4a0c253115123d6745870104a61ac467987e6919310a47ca432787b6232412481c70c3e400c7318327084a23d44f289b1102217c41bf869b19b61a0c4a5469b8b26109434b869b0d3e1c0469b8ec10ba123d64648e632006187c19384250492071c23f88f505ca391475c894119c21684121823d04ce085406080cb01ce32cc4cf4ce187c624fa4a0c4250492400c10b8595128210640658f73021a366435186a50d761c042748dd70ba125067ba8fec91eb092440289910be223d4341893c91eb26141bf8425042e336c7f4869b021a1c046dc824e864f09244ca89b713d2205c19382e506fe10840658eeb042a1a8411e869919b62542464d0030c3e071c7318987138226fc78c894311920f4c4cc829d1be20a7435e86931fea0e92464c9c51eba092440589a91b8626641bd829d19c2336a0e3c61f1cc6400c0e383db0492187c8018e631bb223d421282531192236c47e834f1e922502464c4250a1e375417287e111a205d42c988c891eb094c47a4dd99bf2094c47089351bb2240a0e3c3db038d0c9e4ca89c513d23ae44d341c7849239d47ae81c71e7609242a489b11fba0c9c7a4c465021a1aac7a4824e9e7709246ea82e5130a3dd419341c7838e22fa73ac995136e27146ec89e89b63094c4914d4d88fe15540e98db12015187e1ed8a17021a106c7a38e632006187c7078a571a9a275c5438a6b0b2634dc35287011d1617447ab89749a9b187c694d0031cc6285c08682491c1e35341298d289a9b295c4d6832713751e0e12989268c3f092450b810d08363d1c801900d0c3e35343c18d2911fe24343f890111a6d34a66a688f5128223f42878d290dfa1a7c70e83e311c534a674585d31eae229a4a0c5931a6e1a943808e8b1a52173412c850f048622c247acd4d0fce23d448581750b26143c464ce7508cd1e0e6a688bd11920c9c45f461fa01a285c086900304a6187a3bfcf4904851886212842914b5187e20d8f470c3e3d744d989c110260dfc69b86a10d4a1a643808cdb1a523d5c4a6461f9eba106c0e383271362187c11e8ff7042a032c4cb461f9eba25047c586fd0d6e1a7c70e83f71fda0de40658f3a864f164c1bf8d370d421a9434c87011a52173412c850f0486252c66d8810838f3d743bf89a9137e202c3c1859308fe143c2e686fd0e021adc36386b1201613942338465038e059c0b9834d1be2188430f8326a01b285c0868e6320064034809c903122223343fa8d37084240460ba8624a01f2a5469b8a76a01b094c4e28817136e34dc210837f0d421a3c34c8cdb12a20f8c11e89a7042a02cc6e74d4d884a3532415c425085220aa7aec4251eb9402e23f84e69b87032c6e150098d6638a2803c25311d140162468f6e9fdb3fb44cc50038236285a800c11308360d5c80080749e973d2c1dc500180a60c6a7ffc34108ad3ff6129874a9ff726ec12989069ff326b4342c25311f10c0e1a1856f06050d5e1ab86849cab35c472a84e49fef0df41fb86a10d1e0df41cf8ff58166370a7f9c37b1c5d3fc612989209fdf046c7b94f1f8fd6034c47c4eb985ca0a7467b8eb90d22043435d8f1f04a13f8e7f184d9048e32527f6c93f100e265c7a6c37f1e993fae12987ea9fd324f44c28f4d88423d3469b4fe78ae206dc1704fe59a1a0b227f1c5eb0a12171c50b812f1b853f8614e8cf71dae12627c8c9ad1f22251a7efc06708b93f764f2834f131d3f6e20f83b8995b32b42db4fd984a61de27ebc1bd042935f62c68d7c9fab36fc3f94fd3871e3b9a7e8c38f057a0a5a7e7c74504a61e027e6c0b31f9708e410a4fc98f2e094c3ac4fc7871e16127e2c2e306313f0e12987489f83094c4754fbf884a16246bc86a10dfe3cd470e4fbd923a094c4e84fbb9236094c4e74fb984a623527dbc25313853ed646f8fb384a6264a7d8c25313413ebe4798fad84a6269a7d5c9bf1f53094c4854fa784a624327d2c25311c13e8e34e83f69f43239c129899a9f3f241412989b89f3b272c12989169eef00747bb806b1e1d3e6e4f4825312693e664cc8f9784a623927cac9a904a623d27c9c37f1f23108466d4f8f9a1a12f26dac2511b6a093a7c6c1ff0aa93e2e28785950b993e26139824e9f0f107c6c6466b8bf219ac150430f861e1a043484f858b1e181e3038cf699a7334c2db4f83827204f404580589cbb0df465843cb8b4e09a42f68ef51cba14c474184570796161270ec37d1c393e062258d8c9eff0d0422e4f779eee3dba7bec5890b1e162c4be4d9b9a6e10846cd4f7b890214342734f79857e12ea7bbc06b03a13dd60868a169ee7) (ReplayFast.packedGroup 6 0x22cc33088ae844b24342f686611bb2178c484822511a50fe67c084cb0ae6242c26582228583094c0ea819507f2093c089824d1f020b046bd89e507963d82160c3f9049a335c0e28f6d1f0216944648eb90ae6130c2638d4d0cc20b046eb48c9938217b43308dd90bc626f44c382258a16131c14e822487f3094c26585731f020fe44df4573849e043412681d103e635bc20f8e030d421acc6bc857309290fe6265824f021a09341f8850b0a1a35bc20f896f1f02335c4de82c51d3106567c0826907f225240ca890b116224c46528dd90dce236c267c68d099d0656134894904b2088c26381951d72232446e88a311b2163c7278d79142e107c350810d1c052326134826b04da37643aa88b31256163c65282c506ae35e43738a170d421a340868d711c0633dc171841f053223220cac4c709863e04454890d1212163c6528dd90a560b1437386e511a612ec346865d053a065473b494984d209ac1368f810996088c48588b10ea20df42c78ca51af21b9c50b86a10d6e36a47f08e8d021a35c41fb829911b624a4171841f06ae2522229c689173d0fe61348f8107f2114c1298d7b937e27944a58dd90b1e263c14e860688a7094c1fc82691f02114c6588eb91b86163c4a68dd9127932c64a189c10b1e37642d989871e4a1b9a229c3f904d23db47c085a50986131c2298eb91962353450b810d1bae3764727893d083e163c6bd8e029baf1e4c39e4d4d93be37644c64cb19f02114c75c8f6d19622644295898c996309a41368dd90f26277c6588dbf01c9114e135826d0f0227044de852b1c9e114c6eb43f984d209ac1368f8107f2094c265826904d609b47c089bf12961e441be858f0b6635e450b86e70d423f8408686b71b520fdc6b8898f1d1a0a6420f82e306ae27744a4c2c51193400429e834887f3132c1f8850b0a1a094c1fc837d1d7238bc14c8a171b8638a4086858f0d6a1d844a4893d0d3a0b141ab83f71ae2107c171834920010fe6265825312860c4e2c78dc283ab3e042d281c703aa093c126810d07f224cc487847f119224dc2f68dd90bc60c4c46f48c98b4a0434487893319ae232466e8d6f083e25be70190090d41232626184c5125a0b1478384ba87f307540e383f911923812476c6a51c4123267c088ec8627142c18943f99c0a093466b8f6d0b4a094c4b784c3098a278446482c1858a3c1a0eacf81038e0754499890f058224dc6ec83039d72237a160c1c703aa3f540ea81c712663e04487837d1c5a11fc3ac826b04da16940768eb91c5e237c14c841b06ae0b04181892d0a1a285c0868e5505c60c6480085c108a61782181c4d71a990b06136826b04d23db40728f810b4a177c1818a1720020b041fc4e2d898613144968fd51a9b1694162875904d209b47b680ed01ca32c480284b699630b142d285df07f33b7c1e741d5838e38141fc82531f0216940ea896f87e23db4285850d1193278426b88c887f33e041fc88ed84a6075623f89c313d637644c982e5053a3c240ea84e887f3130c7b685a5098a0fe412988c98f2e278439ec2c5096e1b56246801c87f311fc12985a51f020c0c285826b1eda270c3cb89e10a7a285c0868e5505ca264c718900087e335346cc86d4844b3b8480541d99c7a32cc2d281c71c5a0762111cdb90b7107667c085a503b2093c126810d038a088c47688e5117622946df87e302ea329437386ef0d8e08143588d7307e2119a111c65f1f623e04129858f049a07144cc8ca50dce1b1c6b982e5130637644b742058d3e1b1c1fb900b083e142c2f441d99f0209647cc83f911da1cf445d88a508fe163c6df87e302ea329446486e50dde1bc432e86b10cce11a4233827b0846021c0ec857b044a088c06883f109d2063402441d98b1e22ec23f873d02ea329446486e70dde1bc430a86b10cce0834234846704f6109c2118087009235cc80582e50a9e233c6ec8ca28093076402441df810e153c0ef820487f3197c1fc8fb08cbf094c49f43f98b1e11fc7c082591f32094c658857b142e04344b78cbb1bb2131c4c1899f05ca393c29582c5083e197c34f83f89963094c2c78a17021a25bc6ec89831af632c271ec1c71bed38b61348df984721f726ecc5ed19c1375e03a8dd584120dcc2b54dc984a6245c75889189b8716cc6dcc6e71b331adc7144d29838e3eea670c507197932ce6df81c707d9327612989009883094c45342438b32090a541c5b70dce1a346e7839f06fa3e52533c2530fe525be4d18eb11341250606383ec91eb201c12987e291931b243748ca51bed1fc62ca859914cd090e0698f4b07ed071e0e382430fdf244c12989c68487090c0e38f9c86270b9472a41d583aa0c4a3eecf410461090e1ed82428d37164c1bf84330aee1742121cdc30486400c0e3869b04a6241446a8eb911cd1aae51186ab14751a6e312899a8487370c20d8f470492398c80181c70d36090c50b87dd021a247448288e7115623dc48c850f1dba0df421985768487106c12485a10486310411e826704ca285c10a8117025a039c11a801d03620a242df85c106ae0c8a3eec1c72006398c124841b1e8e094c34d477f92de097454146ab88663a2a34dc9d1137226ac4cd89cd06fa164c219850f0b9a1bf4346869f1b9e0fdc341c0b3021a3dca312c9b91d72262230fc10d0271133e14e8cf6864f106c7a341c787b6)))) (q (q (ReplayFast.packedGroup 6 0x1b9c35b869f1be20a64129851a838f1acc0e3875b032a088c2c481671eda16dc37386e50d6e1a7c3638ca90a2a285c6e18df1021a130c26582990a36094c3a489150b5200740d6877f858a123425e451b9336273428d86248d67071c3ad8195044616240b387b90b6e1b9c37286c71952145453e84d7058a285c08986b3137217243bf84e70b9e093428586ab99ae12ea0e3c75b032a088c2c485c902ce071c10a85b70dca32a47cf87950f3208e435547998b1216dc1be870104a610cc47b46ab8d56256a3cac99b13560df43bdc4330e01071e0e389408eef36ec47342238b12046c207824f04a209640e28222832b059c7b687770f8e2a940ca84190ef51dde3bb875b08fe059c22684c3098e132c7de80cb08323db435187c50f911dee06586a28eef059c0ec8fbc8ebf164c0698e8b1a560ee23adc1671a511d2e2d48e308e8f143c11247018dce1b9434f8ca91e6a0fda37cc1c50d8e402a229c5890df111362298494844716dc37386e50d8e32a46b98cfb05c6107c2014173823605cc6c641df84d2169c3ee4173889a36d20b3c70103b2059c11181df02e51d0e11c8f768e03032c10a8a17021a1c043a184191eda08e43a383d11afa1d04351474787a21d1c6be87650d451d1e2c785b704a61b9c34f8d370efa1a8a3a1c7010196085411c80cb142e046c10a84191eda06f43a1858f0e8e1efc3514747819616dc37386b7142e046c08984191eda370c6f884c709960a641d7838907163ddc3e0857d0f791d0e3b386a28e7b32744da4701819610647b681c70e021d6435147018196071c20c8f6d0d46094c3cb46a3803a0e2c15283ae83bf400c7df8fab0b12370c0ef90031f7e130c26386a30e8a2424359c2390d4b1a0c68882148d47400c7df8239042a3f3c688868304a626f2341c5ab034e12347c741df8b12370c8018fbf098e132c34187470e8622a445f825d194a36fc37286ef0de21f9c65486b10cce05d47458edd04f611a4217842d03bd1a0e8018fbf0b121a0c12989428d073db412989bd1382329437386b70d1a1a0c10a8a17037637c473481131eee0a644c382bf06ca3a12341c0b315060e941cf85a905320a741bc8a17130e1614096812f0a0e1234772451d942e04a410a41739bda400c0b382230a3a05ca32fc253100d14762c48dc31c821624263843704a623947a187e2886f39047b68779133e16ac11c81a7042a1f7411a8d1104ce0d4c07341739f321094173817319710b9e45d88a519563a2a0b9cdbf1f32197c21284cb0b12094c652877b0eee201c37286ef0dd232a43588f3719f610dc233846505ca097c13081728447059c0ec90031f5e088c173451b8a0e0d947e28d7084473e6c6fd8e410a3a094c50b810d2026088c2d6875d0986131c28d892e8a3b285c0868d7d136e088c2d6879b0986131c4f1851b858a069c80284bc85cf3e6c50b8113021a11fc0928dfb06fa35f428d825312061d6c3af88b70b1e32946bc86e70d421abc34686151ae20e7c67b820d041e0b9c0598299053e17e410a86270176370c0ba84c7099611a4497893903760d2c1628e848a373ae47b68951132a163c20d8d790d4235c41718dc3099627b4283836506320a8c7bb44e784e607e40fa84ba87f3094c4794167838e08140e381671f750f2e14e8eff1cd1059e71e81c703b20f2c7208167127624cc46587f302ea400c48784251d72119c46f86ad08361a3434f8e270d0638720b3c1c7200637f4702825302cd0d4e1c78dda82cf39040e387990f2a270c40a84251d720d4c127824d021a071470e86a30d3e1aec356816720150d4e0e389c31c82205475c84250f2a1e6412c8a17021a3874352869f0e021ab42e9816788ce1194287851d0a36059c0b9c17306a50f2e71e81d9038e400c1e5893b121e232c45a825d1eea0fe21e5c1c703b238f41e58253129d0f2e702900309ce093c126810d038a37f4129847f1386109470e83cb0d421a8c4f586b30d7635cc17182e51326106c2838df10532352a273d00304b2285c0868dfd1f6e0fe62128e1d1a5a33ba1e5c50f1f16341c27341d9832a1fbc1e581950ae622ac1fc88ad194a1b9c346869f2006241c1be81d9073e23e405985a5042a285c0868e03083e22bc20f874b0e7922ae1e581950ae6094c1fc89470b1e400c4dd8d790d42285c0868d371c0626b420f85a5115622be1268cdd0bd122ae4a3858f06fa35e43508a17021a380c20f8d37135a1e242db86e70d1a0e7c05982150e7b09147b68d0b1ede0e3c68683ce8ae7401c4ce43f984d2169c6fc43cb832a0b060e38205924a094c4ec41d99eea34da0cac2c103b206546598f810b4a0fe448b890506fa15cc45582691e9e3d84188810d022607141e5820512321b9c73e457383b206541fc88c1122e32cc7c08905058215cc48c8dd91d7223522b9c58f0a9237221fccf6d0582076465981950ae6094c12681c5049e044c0868f811eda16944e589b907f20df47b0820507961b9c73e89cc8ae709a412983f98b4a272c3c2894508fe163c65d84c3098e132c4e489cd0a561cf2160c1951f4107666948195996606540ec422589960fc20eac5ed0a56393c2b48d470acd06567c081d5032a0b041fc8225121624c43308929098e15ca112cf8103aa0654126824f05820fe40e2810d0b4a08941be8573040a131c3738ca51bf2) (q (ReplayFast.packedGroup 6 0x1bc43638ca90cce35cc27281c50a160dbc268824d0ad609640fd8cfb0d9a09ea14fca330f3e16242db86e70dca08e43638ca9042a14546888a2f0537134434142239f2e094c47982e708660f5c47141eb82ce17d4670847f134e260c2c4822313320b9465c8ea1098610dc1b785b70dce1b1c6b984e5038a142c12682510ad6044c0f5827284870894181900302ce17d428d8ce104860a6c14f8fa904a6236c458829d1f090a7e2fa8ce106b20a7c75c825311461cec65286e71b32131c14988d8853f17d4670835904a6234c3a2829d1a820a4c484429b82ce146c8018deb0bea33847cb825305350a4e727866109a60a4c1358d768537233c45282e5194a1b9c34f86c71ae607141eb82510d463d6a149ce4f0a560a4c330424382ce17d4670851b20061054121829b137e1e444c7894b053a163c67b86930dde16cc26389dd1c9e19841eb8dbf083e111c13589b11022360c34b429b82ce146c1ac90030536059c2fa8ce10a363db475c8775127a163c2db8d330dce02cc346821519ee06ec00e81bd05320dbc17083d51a190a6e2a48cb10f02130c263829b1379090e2fa8ce106b226644d08779130624fc2c782430dce16cc26184c7133e0a6e727852b0cc20dbc149c4470ad609ac78d424385ca1a7c3638d73038a0f5c1288997021a388a112c30302ce105480182250a12171c2f7824305260a6c14f8fa71d72094c46e429b89960a6c12989350a7e236a14dc4cb04a60bbc75c8eb10b122382149c29b0526279475c89908527132c149898f13d214fe14e8ea285273ae475885891329090e3128dec844b0a4c1128242853727144df829b1381090e121853f0c4e24e448685891af21bfc3a388b30ea33f346dd474782ce3a2c21983d711fd189e12982428a7f059c265853f04a6242c49a837d1a5e1c0421983d711f914fe0b382531d6216242c683d712050bbe3ca891084873db412189ed13ca27042c48d790d921bfc28a89df06fa16243c985b70dce1c04346843319ee26cc00e82990b520b14246838f12d20a5a121c1670996090c4f489bf1a5e0df4380843307ae26c2121c243119a0a6e2c48eb084871d1c758858d07ae26da112c2250526090c14d429f84a624c2121c51b06b23db40b3825312161d4412188b08537089428d835905263db40b389bf12961e44121c37d0b1e35e43508a17021a3884177422588fe146c1ac82931eda059c09282250f7214fc48687550ea61d5c459837d194a1b9c346861519ee0e7c106820f053e0a6c2fc83d70c4e23fc50b80bb021a090c17747b98f723ac42c683d7114d1ee62c78eb0844b146c0b3822504a60a4c4e0837d0a3625344e0879306b23db40b383d71b7e285c4d982ef10260434121c41f04850896112850b0dc6094c7b48eb08f330df41bd89a8852737b414986258c4a23bc45d88f309961e562878ea904ea3d62312c25313461d1c4d3429385261892359c37f19b1189628d847f11de2294265858f1975146e0b382691ac6146a149c1670c4a0fc4112850b0dc60a4c2d18253133d189612989a28527059c2f78f6d142e0a4c312826b0b0a0d647ec86b28eef11046c7430386061be61eb816687130cbc609417f82fe06046f7430386060e246fb90031bd23ed475c8e0686070c0c1c486f88e7b044c7a9469786f6166406982430772043434b81390d1a38ca37cce0702ce1be42fa8ce08df337fc8018de91c16143c39e85930df11d6e2c9859512d51be621985770b9a043437e86f904a115de2c9843306fe15dc2e6474b89520882366c41f1e150d661368113049d0bbe2f786cd038e390c6c1801d05460bbc1ac453384d614cc2f143d582ce17bc20a8215142e06d4089856b0bb20dd2181c3d50e960e243ad88f1060624ca3adc3891c0a1d2c1ea83891bea3ae47d9474b87aa400c7f18de88e8717bc20a83750bc11b36135824d03e6179a351c37d1e4d0f561ea8dd90e86166c2d187490d461f3c3ac87d107e21f2a351ca17022604342d1859b02ce17bc6ec86a311e224cc49b892d08fe13142868e2f1caa0a64171835904d609340e281f32016179c47686cc8e930df41bf8a268d47168c2cd8dd904a61a8c4f5474387123f240b385ef1eda400c50b82930c4a09ac2c281130d673dbc144829506b11a8e4f383f113c118967af85e28a3739047b543f1898a14341f843d5a00637a41c4c3e702cd0a4e08985ef0b020e5c00c828905260d641b5c26b1ec609321acc5ef082a071c18d812b00a6390c2238074838f0dac1ac807482cf059c3f78167038e0b0670a892083b30de471941c78712032c10a82390712032c160838508320ebc1ea8f73022608548018f6d03b2071c0b3874300320a243a585870b6e1b9c3728ffb0d8e32a428d8253115a3d14493451b93b614544e9438983b2071c0b3900307123fec12988e91f7e249a160d003038e059c50b810d05810e264ce89db1f7e26ea0eccf6d2006076420c81c702ce032c50b810d07a20e246be87af0d450e2606584190f761a8a160cffb1afa3fe20e3c167058106562d486d50b09059e0b38f9d0eb606542c48d91032a071c0658215142e044c20c85c91eda1adc6f88299075e0e243a141c782ce3e743ad81950446059c35981c708363e843128eb91f71071e359875b032a088c2c48167038e085450b80b30eee04346e184cb0b6e) (ReplayFast.packedGroup 6 0x3ce24dfc20b038526e61a7846893570df405b839e935310546aa49a1981603cc5e24999871a101a4c8c4df0481263e00e8121049d21262638848930f0cac1a84039810200e24c1c4c5149525be52084c714912106262889a8c4f081c0d181c28c4b189c312884092a330bc5e8821d18b524f613880e6815b08c411a815d015a392407348ed9b523a7a470c4d71ddd236e14e88da8d9b1b3400e42418b42090246ec15b1ea519b62d1853509710bae20683fe8543132c448428185020bac33682a091b728641bd8ce28d0f122c34348d588320eba131c52304c523463228852919f205440784c71019228e0ed84a300191b6e25181e30db51b6603c803c8a87150c36c85448c270cd4309455991da1562447c1f90a851f6600f8c0c82bf057c07547d1927a1f44566464b984e08746294643911e1f640ba887a82a33d9c0a8813882af02ac0ab40918122062219fc33f051a0b22006cd09056a0034009864a8a3f127c15c86430a3d219e19b832d08c91cee17b8d6c81d30294074459f82ba03aa271c58b10cd08f6261823d1146138c46f8247192a23842cf85f311aa22e412e83eb07b61f8446881751b95167e26184e311be091c64a88e1047a228c2df859f11a20f9c1f583e311aa1f84467842906f61d7c45c44e392a208f445184c30e76235c26588dd1172138c4708e4f0cc2075420f81610a06236c14988d491b7235c65286ef0d6222a40e2885689c725bc12e84e30fc20fa446a860b07ba2342469c01d017e0852271c73b11a623541b785f50d0615ac2b381ab036a140c25d88db03a20b1415f8eed11a200740698e8917962f4c2718bba92df142c29588e112d709743a3423d9306237c11e84c30b4225ac46e873b11ae13144b788d89307260c4a8c95111b1260e11c873b0b5625be0d382350c623a2400e496b847a36f24a8c4c711ad25361bd8eab073d252e065821491a722e412a88571b7e1f840ba8cf50dde1ac4233841f084a10a44698d8d11a125262078dae928b122c25c494385fa0ffa322cea70c8a3a323abc6ad0dfa11942a585cc8897112c3ab482d905a33d24a0c4a909423192365c1db0d950cbe0e78166826b04d42e341ef83de01d2159c32f05060aca49fc4f51d2124f607a80f316b124d629a893092671eb43b04931806e00d474c471b80661c6c4988b7301e62d82498c0f101ea2ea2497c581023635fc6c749298f0a1e5c0ce859b0b3e1e6c48ec4290ef90e0e04d83830771245e0cc84ac92231df412e8764921f2f3c56a8b149217103c7f749058b620fb2051c0a301360e7a481c06d00d613ac2a048ff86f60eda47ec4a91d4923de39284290e2d23ce3b284290ee523c62d2803700660e3447848b78b5a22da478c44b079d23b66f285b491cf16ac45b48e581e203bc57e47859f861e12471c035006615fc11a48c98102021407d48b7847219d2459cddd007922c66f185b280070ed4001482d9b4e1b9a3e2c035006616ac11b46f78b5619d2369c29906960b82360c5911ad10cc620f83308d0f140c3e2468389a620b2299c5ed0a6518c626b868286eb17c437b4119881e046218ec5ed06e907760a281dc86370c742e2831a8c2712a43698686800703cc30986310d8200440018d66915717bc20488aa915f14c46c248ab888211e2454c16f08cd229e2128cee914b08cc0d68236905b081c297856a9057160405847d181ea03bc56f414f829e0622083c4b50b090416083810503851f3e2d584bc818710641c580c300391c065328701150104de0a981368f97007408b824e8f930e3c14b47c78b5a3f1a1b0ce5106c11f1629184fa8f8316a475e43d588b637347a9433b8676117208cc11907a9055e0ab80e68f7f055c05580e488c72fb42318bac86630cc464247bb846a08c43dcc15d01cd1e5621989b48dbb3dfc202454783f2151a21bc6dd045d0f264a1842512890406207843708020c0408c8cca8187030c08b80b1027204047b940ad846a02b42c243c187920f042c2475b80ca019c2a34757871a10da3aac91d1222108448147538a8e15aa3a8caeb076a2c923a3c58919591d162c486528ce700b4339415582aa3d9a380c42914b91a9651086a48d9b16b475e46b3882a3682352ca23086628aa313c82b106a10cc4164625907610844194623805e188a303c5af0b0914fe4e18425139d146e054858488ff16243ad415582aa04e221bc40f07fd0f561ca840086c3162c539430384a62052177c17d025236d2173c43313fd0a7e032806304e50a6e1b08d74838b0714121c3e102cd089621986b284473df42d941eb86fa0dec52d41c58606089412181c51bda059c2fa8ce103d624d446d8589053a400c303890a83d7094c4f4898f0b120a748018607137d07161218225060607140b385f519c20a6c801822304a607ac75c875111c107ae48888d30b1207aa111c5f519c2094c111837d1d7223844518ca50e0210cc1eb88d08447234c11188a88537059c2fa8ce11eda400c14f82e71d7226543ba85891af21b2437f8515131a0a6c00e42e788fe1e044e28987053a32dc26184c704721a944de429f8bea338414f837d1d7226542c485b70e0210cc1eb8984853f250c4c382238b1e07ae2db86e70d6e39a20e2c243044a0c0c23f81670bea105467081eb2006088c14f825311e6233c2c482e51d4216dc47586e70dca))) (q (ReplayFast.packedGroup 6 0x3340b680b716ed10ee22d8439028a1df41ed8b60828b1e14214819d0f2e051459f443988720f5c3be443988b60f9c3cb85890b6e1b94654891d07c21de422d83e70f2e16242db86e70d1a0fa43898e350e521c2420f84330f0210e43c6845b0a921724036806b006e00d426b89310a8616046c74439887210ec2a485c900da01ac01a80330062126c28884c91da2151459383b517e62ee457682d705b6078c5ef8bcb17d92c9e01b8035006230e46498b2703c60b5c16d8c83191a2f2e0118a2a96c31e5c2c485b70dca32a448ecec70b9a142c498878c88b71e4c22d83e70f2e16241eb877d07ce1e5c2db86e70d1a0f843bc8aa510cf1dd4778878888b72cfc3c2891d0f2e05143be845b083e10946c6878088b71e4c48e87970f0a162459f8be5028a1df42db86e70d1a0f443bc83dd02121724036806910ce116c7388037006202cc5b048678e26084c38d41458f0a04942e4806d00d20ec4214845d0c561de40658ca70dde1ac421487450c16079c0928709004e2f2c3688867010a058c0a286690e36397a48ec78507b624740ce4be586ca1dd41a5858917961de42db8cd30dce107c214877d16b60b6c5e3878d0f12131c7924bcb8b12334c21483d10ef92d861d282991d092cfe39482570e712cee2c6858f0ec90d6e1ad8d3e9507006c00b8d111f95000e6388c650666319460a8c6f17a2000c58b49a78d4a269a445c43311151f1e2c68a828d9b1f1c366402f805e0cd468f4b0d8b0a0e561ca839300392c2e59d8b61167e0c345f241dd809607722a5cbd9179609dc623854b189507866128c1f0952300a0e6c41f1d0106360c681e10399228e19488a28a9b1534586854f165515362a5854d16150ff61fe8478990f04841ca80b08293011c0a44c85862e04d252fca5f153d31767698d811ef53156015802d176d313e63a8941185d24b649289371276191449648db891e0bf4280481f903e20cc46d8846989b2b0456184c5157102362fa841306d215c418f808d1841311614e8eff14c9308602a831e982f164421285d083ab134c0ea4c138b5a345c6d14c0d8d1a389a604cca91c2d301e5ba88e517552f665ec8c070a9a30825ecc5510a9630225e5cc57188a153c62e4bbb86d215c2242c4851d152ebe5538e9511390cb6196835097530dfc21983b6973f24045c6c25711152a0e2c7858912d929763808a968963078c25842b786660ada49fc5931e3907560ea8660920717b454142c78b520b1a3bfc09514b919b6245866c8db3007c36c45e58b521dfa1a1c343127d06860d089028a7b13746ea41ef806a07ba1b0c5b106c111462f7853c87ab102c6c342638a06098a18ec41506390d061a083d483bb020c0ee42258b2608920b9cf8102e507562be81d487fb102479843618b120d820d4c4510bc9022e0d481c280af022c02b415b87fa056a58cc1f309ea0742524c581046923b614e88ec9343334467e466b8b1616da13cc2791d5d07f60fe85130aa9190623e8ef1098a3b5c532462f88521b82242cdc71151035623e84850cd500560a1827f004a190431f8d1d0c5e00543348a4901aa065c242851309591dee069877a8da334c4653444f889e346a0a7c14f027918ae1bd858d0b6e3cf437386e50dde1a3434a86b11b9e28641dc838308ca00940a180ef017602143158d528c5b169c7a782691d9d187e6f385b485730df471383f70166187a0fbc0b719fd07d60fb81c281b30a7441640d783ea327c126407993422c3a01dcc1717a603cc58c401180f2007c01d860d0c5a19bc022802902960ccc06b83b50da2004406c8199057117a62f485c50b8628ca2f4c40307fe16042c185e90496140249ec5a7046224f411a4b8b881e046c7c14b7386de0fb227fc4ff09f207cc2a24b0197f62ebc0798b0083eb07d40d44b2382b209ca332c50519790f161e281568abf0dec2c688b08a8f177c1a38d591622151a2adc55f0ab6171a0afc3c502bd14f62d184470a7a178225fc5970d2a199425f48c184ae09544604b2196460c245904b6196762f62599c0c10da92cc602f832919112cbe0548ede964b029c0914b158996276a588c5f51b65178e29285a50bda178a56fc50304152aae3808aaa8b7b14142de4ad5893e0eda566c34f0aa52a9628385f5196910462fa8410950714942f14a8181ba3b1253fc5291ab5299614e8492847708ec6cf4a59858a069c74c477b8b7203dc31a86ee858f123416384b68cfb19f464b854d189919f62a5854f189d18f62108a768c7729642148a7c8c3b29fc3108a9482b7056c7ff43f386fe1dea174c2d311a901ee0b0845c80a3170c2e083191a320c82003c32b00f60c241f9810f0c7a18ec33e861d05d2001c028413f8b8604fa09bc159026d29760f68c86800701f40014a5b8046017a324c0290cd2348436f86330c1a1924002803f01a6066a525cd6100bd29261948d04896308740cd41078962041a519c5e10afe13e236dc21d09460ed436d8013033d00060f28000856f0ed415b4a2b81021b7a511c3450591017e040803c8003128402f800100163152510c5a70bda09a42f185250fb90f1e0668214877f0f1c1df858493d3106c18c47a18f422c424f2cb2f1715278e4f18b8d06162cca4f1c30d060e2cc202fc1e500bd277608f824e928b148c4a249cd84a2056412649cb86fa33c41fa4385870a) (q (ReplayFast.packedGroup 6 0x107c0a28127159e02cc01980311a7a00d4580803716b605e405185a5079e0de41cf86930dde32942dc84c3094612f43b64179806e00d40198a491b49028e0188127002a00cc1eb878502ea2bcc0a28acf0166362c2348081173a052c1d88d3d066600d4580806b00d209cc03c81e3043a1b6c38385b90caa1b9c34680a282ab076c3244145809a3f22093c04d1f9201a403080ed0306085409480b3031210540b1801500d6049c2c7814502aa35542db86ef0de2093c12886350cce09640e880f704f6140c0698ae682ab049c10b806900c203b40c18215025201ac7c4414580d201840768d42824f01a403080ed03120f5c10a80b30212005409386750b0e16dc373868d04a61cfc6e78740824f2cec3b28ead0ec50426076806900c204241f081888213013400a806d00d200d40198031159e34f41e883e101961e140ba8b9d02121ed406983b50ee2243c11786750bba1172084c0330f0a05d45ce80311a7a00d40368109024e08bc33a85a700f6243c1da8472824f2cec2db86ef0d621d9439383b519f90426069847281ab12a43a3408384ba01e2026ce7309be0054035806900c200d40198031192a09cc1f383db0f0a067447983eb11ee06240ba8b0100f208745ce401581061e3400a84df0f2e349c3c44015809a00540358061006a00c44df40858b4e19d2041c04d002a01ac03080350062135c4df404d809a1e342688035006e12ec291808500d601a447381d109ce0932026c4dd009a00540938037006a313a026c04d002a00d4019810904b208bc3b084dd0106096406a41098a1604243b081270f5a0134657879a824f020c0264109809a020c10b80150e1201ac0348037006a00cc0188027021209cc2ef84dd03861584093819918e231bc6328bd1162e052c1da8333010218ca093c035185d042600a84dd01ab00d40198950809b1e5c2f8801509b20f9c49485be802b05143cd80150f2602143c6804d01a90216268857c809b1e2423e8789009a1df42c68cbb002a1e4c0a2879b098615f43c681270f0a02141f18108824f00543c981450f36130c2be878d07ce04260418796810b0354230804d0b6209141f6404d802a1e4c0a2879b07b60f5c1ee83d10f2e1e1408487130ef2013434986ef0b6e16e42c584c30afa1e32026c0150f260f6c3cb81450f3623c43c089ab0e520134261857d0f1a020e2638788809b05143cd88f10f0200543c983db0f2e16942f685b90dce013420f85e10a4a1e446cc8788809b1bbc35886e70d3e33dc1be83f505721194183841b0ee900560a2879b009a049c12387970106005447884450f021e141ee83d10b721c4c3bc86e70dde2684346869f0d621ca47138e031d0202cc08687750836055200ac1450f36091c3cb80830efa16342da86ef0d621b9434a8127009a05e42208015070e102c3c280851d021c4c3ba8cfd055210e20bcc77d0b1a01b4034878108ae0dfc1f483e107721c4c3bc8d3301a602cc7e58760827314342a94127809a05e43cb81270efa020c09c417987ce0672093c3b1009a05143cd858d194e1b9437786950d62049c3c283e907c21c4c3bc837b0772034c49941278b6201342308109048a1c4c1408cfd08461c6a042c3e5002b1e143cb877d0b1a16d437286950dda1aa4373868d0e12009c3bc83ed06f622c479e8a1901da334c1dc83b70706050c042834d002a049c0bc4139828a1e6c478878107ba0f5c08483d10e2616e438d87790dce02cc606404d809a03561238796809b01343c684d7009a1e340a2879b0b46020c20f8037006a12f43c4847b16b61df42c68cba8107132c3c4404d883e05143cd858b099216d4372865d0d2a0354285804d0f0a17bc37185e10bce1df42d382590ec20fa41f087130ef2034c3a58e66809b035428687910a260cdc285858b099216d437786b10dce1a3433f85b1083e04e407683dd0efa10842158781009a16f42c18d9c809b16d437786b10dce19fc0a2879b0e12009c3ba89b9069e156404186690c7e05e42f482e3009a1ce209cc461083e1c4c09c877d08421e04140840b070e0f546ce82e30eea1afc4dc829902da10e61d7842381961ca2140c46107d904e60348061031204e438940d58b1613242da86ed0c0a1b9c34f868d0d6e126c2a481450f3601b4035806901aa150427084390efa23c41e883dd0f020f5c3bc871319ee389c4d58785016600943948acd08461dd420d8f671d1a04341408d708873126c06a858b099216d437686050dce1a3421c878507d21c4c21d83e10ef110ee0a2879b0bde38d4394886716d632f221cc54900d601b42a0841f159a10843ba87811b3a0e1c3bc8a1905323b6466a40d58b1613242da86ed0c0a1aa4373868d0e1200cc013843907ba1df41f48785159a0f943bc8dcf1432009408480d517e60b6c23140d594320ed405184ab0906035221cc4c9083e05143cd80330e2610e42f786e30bc21df42d3876101a606f45f944398e26162c26485b50dda1814373868d083e01a4030878503122b343ba81390efa10843c08905070e0f546ce82e31cf61e4209cc1450f3616946b788f107a22d6c2f087810ef217042e18e27135602cc3948139049613ec0b3414580da01ac01b8033002e172422d854908721e1408481450efa0f741e887130ef210ec20f84250f020e341e785a90f1a15142888d8d0e52) (ReplayFast.packedGroup 6 0x129c10e821b1dba2bfc57a85ff0e6e176c1bc8584818f0004034806100fa060c01b803500660402041c0010072020c1238734810701f401c870f0e5e0214399808300d201840c18001006e00d40198ca70dca035406382390e4e034c080cb991746128c0de8baa81ab00e43978ca70dce1a340418dcf0e59031e03e870f002a05940b8872d06f6165c3828001006e00d40198031004e02e405a80f501de08e45728add0e4e0ac415781910332344a05dcd270e39020e042801501060954399408387c6005404180391a4e1cc2042c085014700541298001048e1d62042c4d7010a005403e8037006a12ec28580a30afa02ec5e38b5b083e1d1439283d107ae1ea43c2817508ce3cf46c5858f01663f2c3b940bb806a00dc25d850b0f6e1d1c12c87c51221028e01a8037097601f400a80bb0b4612f423d80a30e3a1ebc1eb88f116b61e14736841f02ea1f1479e858f0ed502ee01a80370976142c036806b0a8616ac2d4876512d61eda051c035006e12ec285801500fa168c25e80a30e421ecc1eb88f116b61e14736841f02ea1f1479e858f0edd028e26585b90dce1bb435b86050175021601a803709ae02142be89350b4612f423d80a2817700dc01884cb09261b4c2a940a3802a3ff422681c509961ae2042c035006e135c25d850b002a329c3728ca90dce1a342c6807d014609643e28085017624fc4b585cd0f0a1c4420f843307c21d9c3b18d8f1c6a1c9a05dc01504a61d72051c035006e135c25d850b002a329c37886670dca1a5432e86e70d1a163424d807d00d601a401980310e8e1c9405182730ee6034c6738ae304422f542bd83b906661b2c13d817501ea1e146e783e10f51028e11c80008137162c286861e810b160c2c08037006a19e203ec2450001013670f83a48073095400a4001800201f401c871507c2000401c807d0e2a0f4403e800100721c544a5804d000201f439187850e2e329c37786b1002a0214387407d8072005404d83e90f0a0f941ee879d194e1bbc358807d0e5a02160b78085115101f6019803100fa040c10a409d876a1b4204dc039009a0f943d34039809a00e400087231b82013400a80390107095439a4039800200e4041878507ae1c5c04d8cfe810700e41f48784807300540008033006200e404e816302de028c1ee810b010602cc67f40a3806600d4117825911c6292472386750e2e169c3058724813b00e44718033006a29242308399009a027472383ec813b00e423083dd1c8219d42c38f3d010b00dc0c58c0f00662e741da8cce807300e404283dd1b82333a042c0850072118400a800100d2018401b8035006600c438181890e222e746078bfb15e6163c652821d1e7a1bc4199814b0cce19cc13d408580720054000816302de05dc0b4808307ba1c4465286e70dca1a34654865d010a026e0598214810b0004388801500d601a401b8031073e389c2bd871911e21c941398e8b1dba10b412e8ccd161e07943118c52810700cc01887170e5e01f6063810a807311841cc804d006600c41d88ca706f61b9c346839f016600e40b1810b07d900e61bd8ca70dce1a341cf8a19004a02cc37786b1076211841cc8001009a01a403080330062020c234807d0072183c1f686290216061c092861b0176026c04e8b3902562e42041cb3b1e7901f601b803300622b841da8b128003013400a806b00d200d401980310212049c5808d3d028a028c00087a900fa1d8c139808280fb00d4019822f0dee096406a87a280030004042876280031c2c01980311a7a00d45808ca50dda1bbc37886050d62199c080833300020f5c47887850f3e05d42138b9d15e611a410e808102aa09ea000cd3d0666107c38580ed002e2b3c0668033006a00c458083ed0f3a17bc72183b506960dbc16d8ae1173a1e945e8807d02ca18040008556820300cc0188ca50dde1ac437286950b1e03b4487810107da1e7422080d30f3e0dfc1dc410187ae33cc3c240a3802a05140938acf016600cc0188109009a00d4051890f020206741178178833b040409380310066028c4878015028a042456780b3009a177433a817982f20f5c3c28d8b19e505e607683ed167611042db8d330f561b943b3837b01a638da080c127006200cc051890f028a03b400b8109159e03340598d3d006a2c04026801500d601a4080807908a609cc52488e30dee391c3e683ed095210542a3803a820300d40198259045e04046dd825d15b61d9a080c2590ee6163c6998adb0f85028e0a280ed002e04240938acf019a02cc026841f01460fb420a817902023ad40f18b3b1a6606740ec8d8f0f8507660a280330062049c05180ed002e042456780cd009a0fb420a841f02023ad40f18b3b0b6e1b9c34680b31c862bec03c8dcf1221067659d85b70dce1a340ec8ace820303b40938109009a028c1f6841f028a005c56780cd01660dbc1b1847103c62cec2db8d330dce1a340ce8f0300d60b6c0308035006200640808adf0385078e0bc841f028a03b400b8109024e2b3c06680b31a7a00cc01a8031160201b41178a490cea1bdc2c38d571b1e34cc01d84a90f7905e607680170212049c56780cd009a028c1f6841f028a02cc01a85ef1c860dbc16d893d0bde2cec2db8d330dce1a340bc8777033b373c3d54179806e00d400c80170b02160c1cb85e1097a386c7378e868147))))) (q (q (q (ReplayFast.packedGroup 6 0x129424e84a7097e06f43a84013800a0f5c00940278f6208e4732400b8b6e329c2c587b0800b001c00480150146021403e806900c21e140c48175000a0d2c01383d1001602cc23486af1b161ba433587a2801700e423486af0dd216e465284a30015009e00280150f0a05d4034807d00c2062400480a30b62005c03683ed008a0ba40098039070e009a002c0150f0a05d4034807d00c2062400480a30b62005c0028045006a00e601b80310ed22be201ac0a30f0a00540ba8005002602740044013802a094c3a04005806a00543c2817500d201f40308189000e028c00b8085006e00c41e8800515f22bdc16b8afd09461e8c45b876d0b1e3e1479e8f870f79001600480f1076200543c2817500d201f40308189000200e40238013000a2cc41098b70808f001c3c2806900fa01840c4801502ea00d400480f1007200041098b7116da0ca416b804709462dd2023c3d10762028c042819f009a1e8a01cc001006e00e201ac001006200dc14c81bd05c1009e22b83b50e35001e004807d002a01a403080350062001c3c2818902ea2bbc078802716cd011606583ec804f084c00040078012028c042807d00d200dc01a83d7000e0b6c23a846b06de009c0798bfd008e3002013c037006a00c45818b09160e0ed43d884c90f65001e01880350012001c079800101de084c565401f84721d8a00cc4c90135001e0048027002e000401a8007008e012c078808308c204940368035003211bc61e8b7b025204c45fb8b49028e028400f86d906a2183418283090c6e011461d404b806a00c4577846f160d011e00483d7014602141da87b11a4e1eba003c461024a01b401b80350062006461a8b0317fa03c42378b79186e04a4098814b17ea2d1c050801f0db2001c1a8860d18660c1431b804585fe0fbc0874027806e00d40188027008a0ca41958b03186e03cc2378bfc808b00dc01a8031160a30d4079833317fe11bc61e402780fa01a401b803508ea11ac01380f317fa0ccc6004027806e00d40188b0706662c0a004c035006600c40048add0002011c0518015008a162c2db86ef0c6a1bb43028035006600c40048add006e2ec400b812500fa01a40308027173203dc0c4847508de00842308bb3176a017c04083290c1a183c30b83510c32196c18283550992094c02781fd166a052402b8b8e808b00d4019803100122b7401b8bb1010a01f40348061004e1d3c025804517321b9c377818908ea11bc346863507ae0f845d98bb501ee1ec43d1808106520ecc01080b50de622cc13f839c809700d4019803100122b74000804781ea084c5ab4045810a028c6538ca50f62002e45b876c80130024042801504a61d32004c0150146005c042800100da01ac01b80330062162c2db86ef0c6a00240b181750f0a002c57280f90952128c0598aed15d60b6c0e084dd0fa2151413b85ef15c63564721400b802a00240ba878507c20f5c0b2817102c6028c07a800b00961e141eb80a3006601140238333056223f43db87ab088222ac16d8bee8097162c2db86e50d2a34cc3ce82b108620ef2022c001006e00cc251804480171e141f080a3002a162c2db86e70d1a002c0118253074a1cfa005c78507c2011c25483d7014600542c585b70dca1a5401e860d1a2a1a9c02586df00161c2c3868d9503360dec4b5843d0771012e000803303b6084c0da8b58808f000401b8033008b084c5ae4009814600542c585b70dde18d43768605002e049403e806900c200dc019802701ee03ec01080091746062423a846f08c22f845f180810656017c1a8860d0c1e185c18286190cb60d542648253009e07f459e814900ae2e4a004c0a30b1616dc377863501ee03ec010807d00d2018401b80330062006425484a70946031c06a818908ea11840048beb05c20ca41a8830505550026034807d00c20004051858b0b6e1bbc31a80fb01ee008425484a3094e031c06a818908de11d437286e7002e00cc01382d700122fa45ed833304fe07045e081db0cc601fc306866f029235745cb83b30256064430a8b41013e01142fc400980d201f40308001014600542c585b70dde18d407d80f7004212a425184a7018e03540c4846108de3a3c23a86e50d2a1bb43028017024a021401980810652017c1a8860d0c1e185c182864d0cde1864314865b06aa1524129804f03fa04045858e1b00ae011c515804b05660a0c004805c809700cc0138be702922e52023c04b008e2e5202ec021014616dc373868d0dca005c092802700ba17e40c780bd0bfe0e6c50c4009804200241c180b5145610d43cf410180da0064180810109c20632080c03302022d146428bbc820300cc0d08e6f026a2cda06ac0a30b62021403e806d00d600cc00c8bad17560b6c16b8ba717420204194805f04fe185c598865b07620fb4230835106aa0c141838549174a151445582fe818f008405980a30b6e1b9400b812500fa01a4030803307320f840c48bab05b60b5c5d388d500be0de430785ff0c52027c05e408384262d9a01cc21316dd005e01c808307b61cd41e8800107ae1e1404287330b16005403e870f02ea3cf42db86ef0d6211a4195841f16b61b943828017019a0ec40348061030600dc01a802704721c9c06380d101aa03c40408b6716de066431940d58e4e32a4034806100fa060c00a8037006a00c457c8aef0952) (ReplayFast.packedGroup 6 0x5be1f280db8b62036c1f68e41008e05bc10bc9c704aa22320b7c5b101b60fb40b78e41008e276c12a889682df011c06d8329047e085c512816f194e182c372825904420d720b7c42902de221210bce410652011c12a8217111108fe11f899d135a0dec214858b042a02cc0348dcf0dfe1a2c49f869515a9085e214837b061606a207ec2e91841036e023803501b62a7c51a83dd0472085407e80b3078e05346dd835514f5036e1ee83290b16011c01a80db108e29142db86e7047203f434683c7112e26ac0a683551515036e1ab83dd0652162c02380db01fb08e410a801501ef059c247814c81b70d6c1d8821706be05d42db8f3d0dce1bbc217868d0c6a1ac42348239042a02cc1e380f701fa0e9404c80db1a1e296a1afc03504723efc1e3883706aa05321aecadb14590d6e12a888486af0f742d68047006a276c4ce82391f7e05344dd8355078e007c0b343558b5a130c00d812101c6042c6098251046a099c1578e831e210ca602381c71c25011e0e384c71c22131c0e380471392094c48a40478652131c0e3804706aa0d440ba85891e7a094c21488fa86ab0d440ba825519ea1bbc3588dab0b123cf420f825310c636344844047898e071c023899f0472252c462825710f5011e0e384c70652203c02389af085208e410a80b31f7e01a46e289bd0d5e09642338cfd15b6190a023c4c7038e00d411c821501663efc0a4814d137a11ec02383a506333b5c24b404785320a744c683650a0e103418c80471df90d4612987ec869b055420343299c820cac194416f82de1b42195c4c7038e094c12a88628653390418ec4c7038e21ec26381c7062f095c462430b893e31b2184ca5f14f50c0616983ae85ef026c2c242e980c63f7a138c5030a46159a137c27104de0aba15cc3870b090abe1af837300e90aa62e183188537099413380748457055c12740e78456039a149c40d02aa0ffa141c5f50a0e3402140c5c50b8615a213dc52d058612ea13bc87903eb095c461403583ea00d411bc4cb098e277c26584c704a624aa0fac035099607d435c41db885218aa01ac1db07ae00d2110c4330b1a32a434a85fb093e2ea2108c48f09f107b6062803083b7076c4eb81ed04aa224a0edc4c9042207b40ed8890843713240ed4211806a0fa40fec1a70b5608e4118823502ba039e74480e683db07d410d84c91c2500d601a81ec83c73d3c1348157046d00d60f180351c82210c1088aad1f96162c05980150196290411085ad13ae07f46998ab7150e25a42254221806a078c10dcfcb019629040598cff14d508460fa81e283fb05d42c48f3d083e10946c68a8683eb16ac72084c31f962a0c11c81a7002a08c411a85e50f7100d60f184c91f962a0c0598015019618c451e8cff14d216b41c7803502cd07c64ed860b1359078e0f181ed953613240e38a9883c7078c44982571245071e11c81c68313169c13481890c59078e26481e3112208e4782825904d2225c305888914b2142c3a341e3899208e40e381db84ae247a0ecccf513b5071e26185ab034e08d47448031028a34343e741c181c600c20d4c4290e89068621486d0833f052479c4135871e04d20ceca17042a066e05380cc83330bd40284195813623520c7c5071775063617e84f8831714dc29c807480ff3bd4134807f078a093a00bc5250a06178c4818d4f0afe005c1274189803e1f720c1c183030f061c18483071699061e62f830d169d002e0058ac9060e0c34563418396a231a41858c6082a31efc0a8417981963f2a0bbc1ed03e9023e0a380a300ea023c6b5416982b23dc20adc05506350346727844901a100060008b0c82ab00041ca414d80021b320a5c0011a8905260008b2e828f0004538414580021b5209ac001032904ae0008b32824f000453f410f800238c2085c001131d04260008ebe8203000446940ef800222ba06ac0010f95030e00080c281a3000414940cf8002071a063c001053502f60008356817700040f840a38002360a050c0010639027e0008cc680eb000403a409d80020d7204dc001071502160dc856c8107105458881c48103000420a85ed088224bc0d4874280ff166c1348db680fb123c7e9406d88820112035c4210da101a62c68d7880c308ac2cf405d8996013a02bc0010b4617bc72684511cd6142c0fc8ed914e1013e7928ec8809713b42e3404780021cec08f82f70a0633541b6835b14fe073c27e404580020e546c740399dae0e7a00ec001072a250c00e403789da179a01ac5850067000432b403180020072013c40d0de9007e000801d091e2c3200bc15b09f100560008d10802717d4786400b96422b12004c0d1029a1822003c41d0b8d00162868f8c8003021403e80010e3e02ec05140018146005c042800100d601a4004800507ae0f8420a800b0dce1a34003816301de004c3ce8e270f5608e456d811b04e6094409d84411aaa0c5c2014013801200141f0800101a6007c0518085000a0f5c00586e70d1a002400380ef1b9d001e000800507c2002400980d3003e002400980cf01a6028c2c68001010a00141eb800b0dce1b94003837b19fe03c40138015032212c43238211006e00cc0188034802b00040428009000a0f5c01380150146001c00586e50dce1bc4333801301a633fc078837b019e163401b8033006209ec0ed81910336191c10880358c2a)) (q (ReplayFast.packedGroup 6 0x5e62f7817880ff17ac03f4029805222ca19ac3350a3d0e0e43c87d702ea22320fec1fd048a00bc0cf8ceb020208546df848d01660d5c0ec8e291b861af42ba85870b1a16242c78693000205841cf862d12ad07f60fe816700ae00bc1ab819303b20e0418982c083fb0f5c02bc057005e07f40b38357070607621c3c7d504ae1f7a160c86d04ae22820f8c8c110ed01a645e825710e5015e0fe849b005e07c455283e1070e071416080b900ae3da44ce89ad101a251c2d9837b01a61b9445886950166399c1dc8215055a0ccc50b81bd035a06ec0da87bf176e1d443658bc280af094c47487eb115a23e4652858f01a60d54034837b0dca249c36b869500ad0e1e0ec835703fa00bc1c1c3811ed2370a1c0c25304aa0c4c42a437f822e00c20f8c1fd005e0f841bf81c5058207c47b485b30dce1a3434f835d931626741ae80b3142e2e2c0868e5d1ff507c60fe83e106fe07141608253038a23a446b88ad11f2329403486e70d421a346e780b3142e2e2c08681f086ff07f4017835703b20db61af836d1ed223b41b9c8bb04ae21c21b6c25304aa216c71c8ff310b10d7e1af886f04ae22e21afc25304aa215a1abc357118e095c43e435784a609544324353852e160425e42f7939a3c3a0f4c289055507262d1814505ed06862468fd2832716ac11c81a7046a038c1a9803083230cf417040579fb6015a05acfc1133d00be1ab802f016a071405ccdb113ad02d626484cb1c2606841af84cb006a36fc1eb81e909960d7c1f084c90b1e16dc7fc86e70dca1a3434a836d0f1627543c3880d118626741ae80d314320dec05c80b51cce0ee413f8333056a19c42fe81c9091208340c8819286db163c26581a106be094c49088e91e3e0d541bd8dcf124e0ee405985a30bde11441ac836b083e023a1b4c8e904ae2212061c0cb0136235415280c286bf059c1ab435d935a373c4ce435b9346373c4d94357805e07d635c81a1899607d40d0887883eb132c12a81f486ab143c4b5434d956e131c55f42b9828a0ae2197c9d7098e277a194c84910850406122810085430ca426482a0865729dc1bf8a94865322642638892863b00d44ba84c712f107ae0f5839c862f358c3c786e2862300d44b084cb12b90b161648fe684f716141e885ae82b305642eb426194ae0c22121c24f049a044c1978074835315dc4ac411f823e0d320c7c11f0809038646e8db481030e44070811d016100be017824304c100be017826104f60fa40d483d706de063c0e28e13010200d411f80350b6e1b9c3728ffb0d8e1a541888253047a22b43f5892111f21a8c1624311901a26744d68947131627543cc82c581a6120417283bb093e13920c7c5ed0986141c69c818e84f7059c130423f8b1608fa139c63b084a29820d4c273035207147074273835200bc0e28cf50dce1b943638ca904e6094c4908515123d09ce0e28cf50dca32a437386c713a614544ea426f81b60932130c02f03b6131c0ec425f8eb614f20d4c25f02c306a40b0425f806a00bc7be85b70dce1b943638ca903b6131c28a81a113a9076e0ed886304a621ea0edc255062d06560658194805f076c068802f03b60dbc01a84c30d060f5c12f873d04e62b6c7a0827b08bd097e2fa836f0986390c0a3817d04f609cc7a041db82ce00ba0d9c015042906a612a81a882c3220c12b88cc81b30954129885510be216c12e860a805f00bc06c8e4f0cc20584295853d0986168c29982af00ea15ac0d9827a81b3393c33081610a5614f42d18533042a01d450b844f164900be18e802f154a0f841eb81db01b2094c71c826f10b1036643c886f10e20364439402f863a00d42618311048a00bc0edc8830353094c435402f805e094c42a885f04ba114c305842510b60b1442e402f8b12126c395886d10ee1f5465286e50dde1a5431a86b103b621c41e888730c1610a40d480d304be09842328cdb077a23241c0802e83b73efc43a82c503b621ca162c5a9058a0e3450b811f09ce09347af86aa863b0c7412b82551186233455283e1047a0f5c45d80d911790c7601a82571182095445088cd062209143ef8ca502da1bbc3588cfd1b56107c21488bf117a0e342d482c5079e1efc50b4311898608541858a17014e14bc0d28f7900610c2e72b8b23142d0a0e461825d124d09de157856a84df20b442d423f8b1a163c4b3418f8bea130c1418369031e14c40a3844902950886545842114dd085e7fd83f311f107c672e890683d3251c12988ac833f091410a80bf028a067a0abc1571149078e033820a838f146c0664179888a11e20b7c06500e60dda06ec0151f95036e0e881e91d35011e06e8267045d00d601a804702f2036c0e383e90b4e0c4466b81e2811b0a0c283816f0119071e1eb804682f305e41f0804682f300d402385f5038e05e40f8841507ae085c3c190071f9602cc67a86e70d1a373c342421793b6274c4d68db300d2275436486ff0a2907c60bc81d9834209da0bcc035008e17d40bc84151b6607120bcc32b063905be2858e52808f05bc02340db8a06036a0b7c0350472288206dc5a70bda130c292890304de159a023c0db02f2011c10b80db008e05bc4ed825502f2225a0b7c0db02f205bc02381a184aa094c430416f82de036c194804703420f444d681f103b209643728adb044226ea0d0c80d10f205b41e881a11359) (q (ReplayFast.packedGroup 6 0xa9c0cc8d5e8897167422a890f086616ec184444980de018c105443d824636d221dc7bf1942093a21ccc05183a153c60c44359072209c4228fe11039001e284800686d316cc37386b70d1a12641d28368869b0d3426484cb156110b60b8842d099629bc69a8a8a886708840b84431831612ea217c98102e207fa216c171099609820f5c1eb11dd10ae1bd83288853240448d88b5127616643174427952e287c55c8fe114a90f961f28aa68847123c2804407953e28d453d82611395100e35b8e8c87eb0fd451d8a0d02c62a8a1fac64514fa28dc13989ca871b0e3450d43e59472282c54e816315410f1616c82d70385041e26b8107031601040e143c18dba10021ddc3bb12750ef6210890e8273287455a8abd0272294202bce8d092a015c52643bb84ae227a1dccabf1ba22ada1dbced1005a22c47138579092a2a12016c02d146e229c51743b58b86170404482dd05b20c8a1bdc4cb099228f46998a84863b0c74626884f15260dec553425b8612096a113c58507820f0c11383b3951e212c1bd8aa086132c5c60a80f317a105f60be889c84430c241d784c514ae08821d7c2731522108453943098742131418443a184e62a8a1cdc171121e20c442888251b8a20fa18ec96f009a0c721ccc92d0732095c44d88950c8a227a1ccc25711390a4615f82910c0d0e563808aab14ba108453c438d949e2aec0b18ab2871724e448c88ef1b262432099c21502ce04cc6d94381830627d21bdc425121d08765e68c57043a30aa1b6c0ff079d004661f8b2b16aa2fac6458011192d0d760b3824f025e36ca1abcc0701ea03cc5b14355891604d2199c5030ae104d63e0813500610c5e4f189e517110c4e6d98752861b239457542c188be3ad2159c35309d612ea13cc31b04f105e64278179121d09fe692893a84f3060c4a9426f88aa096e3128c7084570bd40804227844e12842518c66844f309c24f8c30841f31bc631830d16a508365f58bdd061a2d0a101c03b12822c02030c0610455080601984fa83ff31645e7821d185907de00d80cc83a7192c572417994ea2a4c2198ac282e305c40bc41cb891a065e0f6821482fb095c49b417994c62aa4219861c82e3188431e861c82d3330c10a416597a62f342a78bbe82c7131409cc47d188903ee2ce82471ea103e64f8843313e5017e4e089b307e627b2004c989053a266a002c00507d200240b3802e8013002402f8356801b0354006803081d70d3c13c85588013017c004408d84a22734592405f800a0fa40b340578af222c2006c11702d236d2002c00d000a00be1ca82c0805b256c4af8965182e2562014ccdf1dcd00360068357001a00a40068357001a07144ea4019882a358c3718317067a05fc0bc400d800a002600681d8800b1be41c6800500ae00bc11f85b30dce1adc004801906ae00a60e28ff0803300bc2d986e70d1a20444d889d51c6a071443e4009805e28fc6e88a46800b02340028395011a001412981c511590016002800d1ff100160468005001100362c7802f1b85002665286e7005e36647f5400580ae00bc00c81f7001200140064009801200b4002802f011a015c18980d30b1e017c1aa8ab106b203ac5e881b5123e07fc5e14005805a0012004c02d00120062006c313112100260468ca50dca1a540698e6706f6015c2c7802f000a1d3c02f8009041e083400680b31fad00361bd80d3194a1bbc31a86e70d1a163c1d080f9004600a2004c58f01a63294372869507720ccc32e86ed0c0a1b9c6738615044e002412d84870912184c00682010aa9017e0178dc315590016046802f000a0c4c05c402d89ba163c0698ca50dca1a5400c837b0772107c73383330dde18d41c6802f005a0c4c0ec402d8a9216c41f68b730bea00b200cc08d00ae0e3401780190b1e017c6e18a3c80bf00141898a40803316c41c6808d09ba0fb45b98018809309541298858803317d42a480d3194a1bbc31a86e50d2a163c017801907760ee4199841f005a00bc1c08572805b11840698e4302c605f43bd80fb01d600845f588c91495006665286e50cba15ec673825904dd00160698ca50dde18d437686050d52163c240817104fe001462e850d003204e42568201005a065c02481cb02ca19443bd80fb0c22008402f408d805e02347b485b31b72251a046c1fd1ed200bc2d986ed0c0a1aa437386c7011a0d744d789b3090205c462e850d1c76006409c84ab0566021c33b865903a6080a1aec08d1ed20e3401785b30dce1a341ae899f13a6203c71a81c510f50d7601785b30dda1814354848106ba0db462e850d003204e42568087032e074c327436d805e16cc373868d1346275c71a81c510fd0d7601784e31019023626e83990bea3da401785b30dce1b1c1c6835d090202344cb89ad1e4a0e6a046c38d1ed20d7401785b30dce02341d7435d805e16cc373899f13a63c941c5408d9ed200bc2d986e70d3e1a341c68481011a267471a8879154a0d72046cf69005e16cc37386c7038a02341b6439b873626121d7c5f50d8e201c407880d1e4a1204402839b8a0e32f40464399871a24121cac25504a621521c6c3e102ce0d5c0fe802f03b208fc6e142b184aa094c3e9427f8902145c15884aa82e3120428c8916805316cc37786350dca1a54069877b077603e40b8827f00510e2e552898c87070e0c41e8e9d138d) (ReplayFast.packedGroup 6 0x154691875b004e10f2026c0cd012a001c01d8101009a03b4082c01b087a10341c983ff08ba01cc1a38d97061503b601d804d012a001c080806f0616123c076858105460a5a081c3af074103b601d810100de0c2c2478007012a365c2858ce911ba047c10a8d2301660a242c2831b06f20d2c1f5836502060e54076839f0d1a1ab42328fba820705843e38103085a194a081c5b31a061b9c6f086a481e7173c2e689710a7e109476e897281db28e40b28a31084a295204ac0070076040400d822b05e60c2c037843c800f00ec1f4803b07d600ec0808007057a0a3c1484007800e137401d804302020f7404a80d70b5e070c2b78289040e0b8418585610ac6084204ac03b042a001c26e8ce90166040424680711e2612dc1a582d30b020a5c171804903b20d7c14e830f074901c629180118a5e0c2a003c03b07d600ec080801101ae01c40b78043000e070c044c0950415001e0b7830b091e130c16a82cf0112001a038c03b02020044038804307ba16bc686828905c101c6008803b19d2085405981010036130c003804d0b5e007c002817d071a07641af83cb009101361ee803a807f350452240078bee08540598ce9000e123c1ee85af0b0a0de4024839f0d161a4c65486ef044604e421383951d8e113a008c03b07d600ec080848d033e006c0388393002205bc70c830b003a0bf42e2811f09f21dfc08340118076040424680710002161c1f784d7057e010c674819f00b60854059827d01da0b8408180ff05320a1c008802f007e041404b81a5096a0c2c0798349083e01241d2868b0d1a32a4026817d02c21d5c74581f0807f126c22481ab09ce12ec12681f31eca082c270807705d200fa0bcc31112c500fe0ff8c2906620bb433d8d1d0c220ad401f81d2802300ec08082bf0086135c1708287053208546748103091a01c4000858700b602cc1b48011020a025c0d284b5061603cc1a4841f02f2059651c8887134a29542428962802300ec67482150166040415f804309ae0b8414c848d00e200042c3836901fe067c02d80ed089206ac27384bb049a07cc10582e9002205940bcc3a50d221a2424c81d882cb28e4528834f13ed01c626b803b02020afc0218ce9033e0854059801b087a018c038837705c20a64144858702ca01241d2868b0d2632a437785b7072a17441dd4165842a02cc12c824f021a01241d2868b0d3a3acc1ca89711e5e0fda079c39311b613e40e785c5031e01d2066c3e9007502664b78a5081130bf41c98296810b02142b3403b8112026410a843b03360e1c50b824f04a201c446e8271054e11241f38215019a0b240a982591a460adc1128363082614140a0831f05ae0b641a183d7061205e45ec8165007603cc2a642c584fe05846f48257111508961f383bb07ae11fc0ec802f1bd20d7c024829d19ee1a2c65486950ba208945c6827e84e308540cd8a1703ee033426e85f506de2a9428183d704e2352416242b782a6348c15b42c988123be215bc05d02820b5c16c81f5061106765438a411d6e224a02ec6b903b20d7c02e804980920dca0b6c84f10962344422416b869a31320a0c3630a0a330204cc099054d044640d83a5104903660b587f4813302240ce816d01b2137c1ed85b1030a022410a83870876035c05980cd03ee066c038814111ba0264127825105920ccc2a485f10a0636cc18c83ef023e13d42b382dd0612243c10184cd0d8a1b0c31c866f02222e4415b8bf8863317c426f83db030a10741b283751fce06dc14c890f03b20584139c6a504e60e9423e831886670964191402d805a2932191c1d902c21ae432281da82db0364044859d033a122c0e3821481b30364153416b8fc61fa46e287e481b3022410a819b049e096406c8a1704a20e1c46e843b02da035c06680a90336348c05984dd07da05ac0db82dd05a215ac19983cf0a162c641da858713320c8c1028747148a2a2c75b8896864705840ed835f0b9e11f437e86ff0d6e1ba424b8f01053a072e02489a482d707640c2890f09ba0c241f6850302c2076c263816b04060b2c1df84f7059a159c2e1832303060d7a0b5c50b1632385c4cc86fd0a7e37a43468e270091036604481cb042a0e1c066806f00e20474224824f04b20e9c19c8545054e061416e80d907320f441c18baf02d621021e8cbd902f90e661cc81d8874f02241c3806f061605b61aa83ec82d705b40b589ce8733132c1508255065d0ce603784490115072e04484d7042a0e1c066811d049e096426180d98732088c37386b703b237440ed408987c2022426e83e307a2085404d80c501b20b740db856b03960c2c06d81f90499072e01985230c0d036610a83ab075a026c0f6843b07c60f4404484dd05220b842b281c301ae072c0d2829706160bf41a082a7030a243c1ca816101b23d740f842b384c229bc54589771e9a2a7a044c3e307a217dc10a80c5074e0eb41d5833901120b7c16e82d1035e171c0f682b30a120c2c18d806f05e610f2159c0330b0a0acc2d74339842a0eac1d683a7018a0f8c2fb83d10b8e07b422883390dea0c2c037807308ba10f417983d486731424148848f05c20a5c19c82fd06ee018c21e445189ae0b6c2d785850ade00cc284830b0636019402a444f95822a844bd889b090a27821c3c215033636d2181c7db04aa2052158c3030fe50a9e15883868333)))) (q (q (ReplayFast.packedGroup 6 0xd2c01d862500961b84419882919ca20ea025c821139620d201dc2030206243a016c007129606cc6e082150876059c24780091b2e000c28184f90182080417d803901ae15bc2c3802706820a342a484e104fa02cc1d8804b09ba14f4121805901760964125813b050206dc01d8057109a00b442984c7108d015e1018ac1152234cc526403b807600b44678feb14ce131c1a8402d82ee088c37386e50d6e1a34654802d073e389c2bc881914ca20da016c8231ba200b201dc20306120ecc3a38b0103ca0cd45e44039851a3bcc07640278236103c1c982fd0809000e0018027000e059c0d980091b2e123c10a8dc1087602cc4a583ed0072035c01d829f00e201646b2807b03860f1402282d100ae054c04840579b2e01c403d829f06ee359412c808705c6015c0458c71012619f462885511931024e53b8a531552339454a408b82e2040c219862503c2022c049840702ea276a049c3f502c605d44ca408b93f2259451480d30419021e247842309f2092c7124057810e0b8c2b785870ba21bf4045867d00ae2fc40a18c2281171a341c5825306b5021e0b881030c8a098202bc5cf0dfa1adc0498c51193632446218c99010e228a01dc0070366059c24780091b2e009c6e0894b00060fb401c80d7042a10ec56d824f025200ec02b82d10896343202bcadb08aa37044a583ed02ce06cc6cb805700820b74121808985f60d2202bc08908960a2201dc4550c4a07fc3fd87f910021ffc3fb86410ff900e615f81048007001c0d98167091e0e3c2c28587129600246cb8173004e0b1c06b804b042a02cc1df800304b20a7c038805906ee35941e2809505c600e40b5842704461b9c35b83b900ae083c50a4039807600e404580d907ca364c6f440d986f60cbc129838a8117041c04c84cb130500e63a380388007001c0d98167091e0efc4a58dc100960e3c2fb800902e6009c16380d7042a10ec059824f049a04bc09485c709e2025414b81b705320b4c001816b06121fd4129881680070efc2c283c300060efc2c283c30b0e0c741bd8226804f137c013407180e63b8a025c38f1e45009e0038dc112960fb4003894b042a06cc0b380091b2e06fc26b81b103720af404a8167091e0e3c2c2858702e6130c05982e305f60b6c01382590076109c11186e70d6e1a341dc8057007f15cc7138ffa807700ec01f804b15d2272c6f4404b807e012c129892d071636ec2888908809714fc11186e70dca34cc35b868d19520edc4e0403f807e328c129851111d500fe4d189a51da2267a01dccaf007337a46fb8d9307c9009e1278243025a04a404b4009800e06cc0b3848f042a370421d80b31296142c01f84df07b6002403885030a5217c41938cf9129236bc045835d0266396c2c08587199204bc12c82511632009c01c82d9024d00e614b82ad05a20b3401c890f103e20a201cc183140228342108a06804f009c14c82d90072243c2ea80d90dfa1a341d2865e807309cc1304027852e0ab416882cd004e243c2ea80d90dfe1a64129880711fe2022013c1030d4a060c0138e271b9e27ea013cc090d15002601f84df000e06cc0b3848f042a370421d80b31296002406b8067004e04e456d824f049a090c025810d025a0d0c15d833d05e20b641ed84550272142c6e0803b06f200e4217813103fe25f44b6896512ee19044aa4131820618943aa82b31d1a1af4349839f1f5900e622a803903fe04c41cf868b19521a742e683f70b263e52098c1a912ad00e63528039012705c40818e8d04c1002601f84df07b6142c00381b302ce123c10a8dc1087602cc4a5849b0a6e03ec2ce82bf0b82170c00082890b0a15bc25e8379035e0b84004832106ce04c4121825908aa024c093c12704a61d5448780d8824f115440b89b7138a0ef44e8409388aa024c1cf868b1952174c2e78593024e1654620412787923d743f840938d4a243c47a4009869611541bb8dad00ee0a7c049813b021a002403c862518f631dc63e838916350026093839f0d161a743488605001205940b782750aad05be8078aa882cb26dc4e28d9b13a10026093839f0d161a7434886050d0200240b2862507ee1f9a0b2c4550612243c159823d053a1e82004c253001218941fb880a8013094c22a890f056605c47ae8557001226240eb8314824f115447a890f134e1a941fc403f800e059c0b7821502ca01c4294808b024e044c1288b1911ba149c12182590a1606cc2478dc1087602cc4a583ed057a0e3c3e483cf0532161c01f8df7074a1a2c65485cf1bfd05de1848434807f1d1c2db86e70d1a0e9401f8a4c81170104104808a82df001c10a81670bee012c09c81b302ce123c6e0894b026a0fb20b2c4dd09ae17dc09c804b849e0934097804a8273355c0fc8ee2820f28f4522851114810226170816f0112022a076c94b052a03b204ac94b091e0f143e48094820b135476140ed91c202566e083ec80cf01940338544809b12341a9403b852e06ca013c1770a8a078c0454007807604040038095009a0a14028802708261bd4185806500aa03361b1831a804f00ec080804d1a1a0a3c04a80070036009c6cb830b00de10f4082840d079a0ffa013c04d007604041a2802711ba37cc22e402780760404026828f012a001c175803b012a001c080804d050a006c0288d0d0966009c18d8345087a01bc1b28544804f) (q (ReplayFast.packedGroup 6 0x2c18b8b0b01e20a9a020c005040900860d28cd705ed003e007802100730f8406140218006091c049800f007a2e2c122835500c206b40dd81250916135c1f68461082a00347c182bf021a044c25d84bd09ce10c4285858703020dc41708299007202542db86e70d1a010401085b70dce1a343a2805703d6380410b40418dce1adc24c805f105e3fec1f98846807300e402080a31bd2094c480869b127501063a385b70dce1a34010c02119460cac1ce403d88361994006802380f617da007c093001e008c24584d70006091c1228385037606d40d6805b00c2026c1f085850bee061401e850b0a7212bc17b84ed0686171c10f83a905c201341a580311056043403180250081018e03c842904a6028a020c971077615dc5cf403d8916026c2c284d709760afc16180311056321c08e82ff045213e40e785c500ea0c0404b40238006091c1f08040801f122c0018245048e04d41f680230a720bdc27684710046142c0018247048a06ec2458135001e0fb40d684d709da0d0c01e8077097a0b842c382991a92018c2048efb08da0072031c05d0776018c0e54077857e12bc057803080c73cbc1ce868b058a374a01ecdb5049e237408f825900ba0eec0e5847f0b9e07641af8de9099e1bf2011c003048e091404981bb091604d4030800f00b606b426b84bb1d2e0afc1658031190e116402e835f06060c5c00580f11615003e00182450916024c09a8061035a06ec12384d70a0a0fb423884130dea11dc236800f00c604340ac824d068601441498299059612f42c38023004a072c4b88f2f19ee1a2c1628fa2804b0a9c0fa805e8047142c03c81cb1e5e0e743458ca90b9e0582010c4cb0f062c52007c003048e09142458093026a0fb420986f508da11dc230850508e20c1403081ad036a06ec27084d7093612ec25c8ddf1b2e0b2c2c08031028202c402a824b00ee008c0078021054e1ae402f8bd90fa203d42a88b2c80431ae40f3867d0a9a172c19b80210a4200f430886ce801f009456c8b7f16fa2ddc0078b64804b1ae433e85cb02c1008e01180bb18f22c7c6408c7f004a261a05dc2a70d7210e407a854c80472b445c18b871702008c19640639b6a094403183431841028e4f789b50d36270a04ac9710e92025467b868b0d3a0fdc13f825313de15dc4da4095944e15dc52a40938426000a020c5f70081022e15281ec810f220412b88ca80f31d1c0b0407390d20954465405f86ae0c3456b4041882e1bd2004c56f0061001e19d80fc8007001c001841500122c4450b830b0a3a044c08d807306de0f5c160402d9a1a332c7f2402b82aa1002004c003000e00b410a81b307ce00242d7856f051200ac50b812d019a001c10a802b142e04b4016800307ce00140d980090b5e0a242b7850908e207140c18a128057001c0d9800307ce00b400485af051215bc68680d7042a0bbc06080b31b82252c013803300f616141bc8087049e093408981cf013a00ac02f80711efa10ac7be82530fc21f8c47687ea8057093c0968113087601e416f8041036e01d4192802b18ae316c0c38a0e8057022c5078b0b0056061c634821d188e0774608408b98aa31ac4a88c1503ba312203cc43b00f20b84261808a810f0a7c09c8059010d022e0598259049e04b40c1808b01263df40488d330702349c05a40938306109c13c89930ebe27fa045c08b1efa024469980f913f102465028d271405022e21382e712e101c60b6880310a6097440a405f901a201c409880502c6203a025c43f003900b600381b3005a0c2c26b81a51ef200ee039888f1e2900b60038003042a0bbc4a5802d1b82002407480b303661054013803b09ae012c6cb82bf0976017c0d281af0356093c126810d022604b404e82e1012e0a1c0f781770692107c6f4874907ee1a84347839f104e05e452a8a270ebe2692025c009000600b40038dc1042a0bbc0d9803b09ae1054025807b00e20afc02f407181d201c2025c5390a6e03a4177802704b225c41278113025a062c22f809d0082025c0d5804b03fe243c401404b84fe094c3ca89ee8077001c0d98003042a370400484d70096022c6cb82bf05de12ec0d780e9082a1184092805f0075022e02584d7000e37040d9821500060024045828f095d022e07485370a72028c20a807b00be01c61278071022601040c5407b8546141417a836313d101c623081250077093c096803a80bf0a7c27380591db5012e12c824d039e001c10a824f0252044c6e0894b0006002426b87c70366009c07480b3057e027403884bb1b2e06bc0d582e10532012c02f85b70dce1a3408884cb0a96203202fc5b30dce1adc24c8823108e2534417404b8f8e0c2402584cb1d6615ca025c7c70096017a038c00704b2093c089824d039e000c04e81b3057e0854094812d1b82252c00484d70f8e009c059850b0a6e062c1a184ed08be0104145809705c207ec14c80710b6e1b9c376868d0c0a044476583a5104501c63e3821501d202cc184890f00ae017c26582831159017e75988ee80af012c26582531ff63aec58a404b8f8e16dc129805e80772c3c6058bc50fb22d2a01ccb1d18362f5c0bd8b84805b17cc07d400987ae000e003894b042a06cc6e080b302ce10ec2478009004e000c28184f905c60a342b783410b0e00e406b802d0b5e136c2f8835d0ad204cc2b38259036e) (ReplayFast.packedGroup 6 0x15472080270b56069c73c823102ba064c07340278076010402a8fcb0166030472080dd00c600d40138025838a400c012805c804f00d40198027029a0d842d986e70d1a00fc35b84951ba215e4346839f0169018e2d381df1e9e09a403e815680bb34bc7258ab080ab00ec020805500ba069c0b48e7880bb00ec02dc03500f2162c0ed4055807600d40208215020202fc0c480550b56069c78281451a1a0964260850b195e058202ac0410076085405f8189020200d402d8011091e053402a405b807601040aa8215017e0624080803500aa16b411d80df1a1a09646d28057883e2ba40b0405586c201e201dc00b000a010402e81b300fa011411f894b00ca016c10a80b300c616c402b803b0b6e1b9c35b8dd100a9017603283e100c60172032c5b1001e0012025c04b0329010611c80050b62003c1f0804080c7001400585b1002e003a020c239000a16c4020401389ba004a020c00b001e005c03185030d66034402040638016003c031806d001e018c20a800b002e0194109800d1f06045c018807d047e349c2db80550dce1adc34680b51c7e01dc1ce4065801e002c03189a906b2105400b85ef1ff615cc1be8213001a3e0c0868117006200cc03e823f1af21a841fb83fb083e0b8c01b826b0496023c29d850080c7002c007801700b9016e22084090592007201bc0370499005e28286ea801f002c00b800e80b3002c00bc01704da09ac29285030bda0abc042404183b60d7c0ec8ef70091003e005800f1b7e01044a581b300fa0fb2022c48f0b4614d46868ed5036212da020c00b001a011402082531246349c4954045801e084c061800b001a06f40dd8dbf1216011412980591a4e132c3f68915121211340ba847b00d623ec2d2807d021101661298dbf1216002c7fd89130fd622b448f81750b1e132403580eb11f2235c03e841b00c9013e08b8f72808b36fc48580451a4e132c4cf89bd101e27242dc804f06fa2634282841b1b123dcc0a88e5900bd01166df890b00163fec4e38947101a32942c78d790dca1abc34a8f93135a169403e81090062045c1288f7309ee3a0c27785c3083628cc0e6898a8083275c69389de805f07b42828198801f002c35c81d9005e132c2c7800f042a02cc022825304aa32ec03c847b0b4604d428d804110b5011610a858f0166076435c84cb197601e423d85a3026a146c03480418392157c024400f8016076435c84cb005e163c03c800d837a06b4336400b8016016c00681670006091c0418040801b016c007841901960654152800c801f016c0378063091e000c123800b0a061acc0228245001e016428585291bee0bdc27a807100f60a6467b8de880e31a2c654807b0512161c0798dfe80b3002c26e8063091e140c29e805909f1018e02d809300c5016602d800b0a061acc001809300c606d400d82fb00b20a041008243049604f2037c00b00de14a417b84f500e5003e001824700b6002c28186b3008a003c1228f7d0b6e1b9c35b868d00e214a417b84f509e601cc049806300f60a640438d27092e15e41ce80b4810f15cc67b8ffa80f73f441f640738016140c1b2841b13d20a8c049800c80e3002c26e805b0a061acc001824500de14f410981b500b20a042b4814f027d01562db86e70d1a02d47598e2700a901be00585030d66000c1228d970836024c032c37f1ee5016e0018247001e016c01c4021806200cc0c64011942e00f4592400f8016003c008800b00ca003c0b385f50042134c25d836f0a7a0b0c34180750e7a051a032c00f0006091c0028038807b01bc0e889cc801f002c001868704c6148c0e7800e807301cc1298086801f134c0da81ad050215ac25d8365055e0afc65f88dd1df200c2005c00b001e000c12380051c1601040028e0d0072094c12a81c510d100e64f383f11195003e0078039001e01140018247007a37fc0078045007a000c123800b040a01ec0018247001e011401e8205001637dc70685911ba21ad46f48ca906fa180c0328253116a2ca449b4065929e27ac32282190d81008e0118664808b046c0708044807b002c01e8e0f1a4e384201ec00b007a08dc70984c91b620cba01ec00f0126000c123803d00163df42da8065082a3e0c08686e70d6e01c424c8d27016a01de14e898d04a62362038c6ed0c0a1b9c34f868d0ae63fec1f9837d07f60f5c4fe8a69017233dc1838f5480cb019469380b511da02447df8a0880cb15cc7fd8fbf0fdd018e01880d5022e0a7c6da8059026d015e1bd80991a662a342638a8680ab0a74502403b8b6a0096373868d007d003e001824500c6002c1238055001e00ec01281bb00e20f840c2806480970a940184025801e000c123800b048a018c01d83e1030a06ec02a802480770314019803a801f0154001824500c6002c1238093037601dc025805703960814007807b9c1a1314705400f840a01c479680b7001e017c20984770de9012e001824500c6091c2048c87003e012c2d740579efa01e402b82a10436067419440798b6a1b9c35c81d90806076a03bc18500b601c4032c05f040a05f426281da80c71efc6da815d049d016e0ec80579a4e076a02ac1bd000500ee04d827a801f0d7c0ed8de9053a0df41d18c8e8017000c0d681bb0426003c26b8245142e1efc185803b09760afc0188c87022e12ec508806500aa3a5c165831b06be))) (q (ReplayFast.packedGroup 6 0x4c11c801d1442000c552801f0202365c293802300aa055422e8d9c80470074001801f0202365c29380130456141c01182670075008e08085070472093c7668049045d007e0098239003a000c5528215005e0fb200ec0130472000c00280251b7e06cc03180230035005e174833b02b5005611c85a704d23d3c0c480ab0465004e00180250026002c37c8dbf0836005c03e8031002a013a009c025000a004c00dc1c50409004e0128dbf0006002c00b802c8013002402840038026007c10a894b036636fc060801b003a000c2d081e91a1a15bc01083d901ed00862d08f1900421eec0b381af0362123c12085c109fe064427c401d9cc6006e00f80130366009c001801b029a123c37c401b8026001400f82150166252c014816720060074041801a8053004c00f894b000a08540598dbf0036140c0324027803e004c10a80c11b7e06cc1ac806301ca009c2d2814900fa34340b38445079d009e0028013042a02cc00f894b004e059c80189a9003a020c2844027803e36fc00981b300c6085400280b31296006c28186b300b100862d085f30b7e06c43dd401f8026001410a8029003e285c010819b07be00e2010c029000a0f4c01c401f8026009c0018029029a16b4010800500ba007c0d8812104a213dc6a885c3048200e2014c013004e000c002802b002600a40138003000a00e42d083330fb900ae78c80388053004c01380030042055401480250b423ccc00f848f0242042c13389910b860f02014c00507ce00e2010c013042a00440108029000605342d6803301c6368c12c802519f20c8a014c013042a00840a48011011a001403e8ee7032e3a0c27786e3083a171c2f580388043004c10a8025004e000c78c85a100422a045928333049d00860138013004a0854008802100060f9c22a85a11e3205a400c8185035e06c412d8433121e0a9a013ce6300490086062809b00661614799859b0015006600181690469004e0098239003205cc0104019842608e400580130b4a00ac01e8a17004e00a409180310bde1b8c6b18445003205fc7e9836b1d0600d2015c2390016004c2d28245048e001403e81090062160c04083d70072045c7b38251016217142e18e8309ee057c5194029807a059c50b8123004f0e4401440138426004a00dc01b004e382200eca43142629b45598aaf15120b946e784810d221a2c35d869d09d23cac72e401380420914009890b0042004c11c800b088204644d4840f037a06d400e802b0a1204540508f20802700841228247002600b606183ec802700840de8239001617bc20a8359036a004c6d9836f01b615ac12680a11cc203ba009c247007e008420a8f83022e00c40da81bb048a018411c800b135217bc0de80050a1200dc6b58dad1c86107c02082e1002600b2020c239001617bc01084151f06045c01889a90a1200141238245037a00fc01b8d6b1b5a390c20f81b50376018408780138bb20ac402f801312fe29d4549869714a1004e0098bd90aa22d7c569403786b2060401b826b00ea027429d82bb088e022201bc9a90bde11bc01b403f804210547c18117009500d606383fc8037006c4f540279bee383412988df02c62492012c0050071008600282470071006e4ec89e11326058c4d240138fa22da457880f11735003e1448cec800b0104013800509a607f428181d5000616ac0d38944800b004c00285ad008208540078a17014e00c4013802500221f7401e8a2100360082012c5ad0fba099401e8215142e029c5108e410a3a059c09785f5018e390c69d8443046a052c0d883128043003c0028041002616b43ee8259042a285c05380311a1a05240138a21006a066c02b836c800f001c1ff4013808200140138a21001e00f410a8a17014e00c4009894b19d2004401f801b84ca137412f808b055e0a6c17c82bb07aa0b8404f8f288027003c0028041042a02cc0138a21006a00940208005004e28841b0800f007a085450b80a7006202cc0cd803509ba097c021862700ea0abc15d8f3f05320da2007c041001e0854009894b005d004e013800f008208540028013029a017401981ab03620d94053856b1d060942009c00f0036009c2d88aa507d9003e00780270a060014020804700ba004c4a5809b042a07b420880c500423ba40f6848f09ba022c03481c3091e0b4416e829709ea15aa034c4dd036e0eac28185650ab60b8419f84f880270104002804700ba085400d80270b62140c00982ab03ee019635983ec8027140c26e83ed16e617d435980131fce07dc511405d8b5a053411a848f0381011e00d800f004e140c0028035008206c40d780471296026c10a8411032e03140c2848f1c921614116830904de0086281840b0042007417e818f0a4e1172023c1b1035600140d1801b004e140c02085b1042a011c0a68033014e093c12882671d0609da023c6fb07d9006e00d8005004e140c02081010456365c2938049008e00ee0a5803a809306ac01dc3651d260a8c154401b800a006c0208ce90091006e01d801b0201012600780051c820d8401a85b30dce07640248f2506bd016e14d824e80ab099c4ee403b80660532007c027000a01045104005804e16c400580050a4a140c009800e804f00ec020802700aa16ac0d381fd091633a405640558082009c01d894b00b500fe01e8e57034610da013c03b0082) (q (ReplayFast.packedGroup 4 0x11400140138006168c2b7835901a217bc4d4836b008a285c284812d019e0c6a004c00b000e002400185a300260fb400185a3002607dc22082c90061004e00180c50571002600380090006002c2d181f7198a161424580108013000c0058007018a0722003c0030016168c10a800d037a06b450b8025022e00c40878d0d0ade0132002c0ff0f75000e00283db000a091c10a80070b4200540018249036603041448d0d0ade0082001c005000e00542d08247042a000c00d8009142e00f400880a7081a004c0aa82f3021e005c1ff4009800a001c00a85a11e32000c2828009020208ac2478d97051213fc0338051067a396c18d4009801200140038f19002a006c2d08247042a02cc0018019078e05a40e3819b030a068c0d881ab035e02a411982510e7609641338e8308aa02f41cd801f0cfa007200fc62504420c22004c007000a091c0048214802b01fc7208014803b115463a843318e5002600285a1048e000c06280c90f7606c412083ad0011006e1f38004802705542488584800f0014731800a800b00140098007029a009454180330035001e0098239042a000c00e8aa50a0e001c67081b302ce365c17a85270aba38ac096805300b5001e0098239003a28840018507154a085400f8011142e00f42068155014e00c41798006803f) (ReplayFast.packedGroup 2 0x3000208e42d581a71cf20854052819300090006001800b0002091c73f40018006002c0008007034200940d98003006200347b640018006168c12281011b7e0854246804500020042003c0030016168c003800902560004001800b0b46001c004812b0b0a0304065800f072e00540098166802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22824 : (runProg 6 (evenMask 217) (s22824,get4 s22824 0) p22824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h82 h84 h90 h93 h96 h100 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s22824 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1202,Z5724,Z1202,Z1202⟩,⟨(R Z2344 u125 125),Z7420,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3322⟩,⟨⟨(R u7 Z341 7),(R Z4989 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1666 1),Z5821,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z7795,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3675⟩,⟨⟨(R u108 Z579 108),(R Z5283 u86 86),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1920 u69 69),(R Z6808 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2771 u125 125),Z3885⟩,⟨⟨Z799,Z5507,Z799,Z799⟩,⟨(R u57 Z2097 57),Z7137,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2956 121),(R Z4438 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1362 u28 28),Z5753,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2402,Z7482,Z2402,Z2402⟩,Z3384⟩,⟨⟨(R u1 Z398 1),(R (R Z5209 u86 86) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1735 u36 36),Z5845,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2620,Z3737⟩,⟨⟨(R u93 Z644 93),(R (R Z5299 u86 86) u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1975,Z6857,Z1975,Z1975⟩,Z2851,Z4038⟩,⟨⟨(R Z942 u20 20),(R Z5613 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z2160 u44 44) u58 58),Z7194,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R u121 Z3048 121),Z4562⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4888,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1429 84),(R Z5776 u114 114),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2430,Z7630,Z2430,Z2430⟩,Z3471⟩,⟨⟨(R u90 Z472 90),(R (R Z5240 u86 86) u96 96),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u100 Z1796 100),Z5868,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2665,Z3789⟩,⟨⟨Z705,(R Z5434 u96 96),Z705,Z705⟩,⟨(R u71 Z2018 71),Z6912,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2874,(R Z4218 u86 86)⟩,⟨⟨(R u84 Z1014 84),(R Z5629 u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u108 Z2219 108),Z7243,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u126 Z3201 126),Z4638⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4931 u86 86) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1572,Z5797,Z1572,Z1572⟩,⟨Z2454,(R Z7743 u28 28),Z2454,Z2454⟩,Z3579⟩,⟨⟨Z532,(R Z5267 u86 86),Z532,Z532⟩,⟨(R u100 Z1867 100),(R Z6754 u28 28),(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2719,Z3840⟩,⟨⟨(R u71 Z751 71),Z5470,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2064,Z7050,Z2064,Z2064⟩,Z2914,(R Z4318 u96 96)⟩,⟨⟨(R u7 Z1141 7),(R Z5645 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z7273,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,(R Z3258 u125 125),(R Z4773 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4829 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1227 84),Z5733,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u126 Z2377 126),Z7443,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3339⟩,⟨⟨(R u71 Z361 71),(R Z5023 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1694 65),(R Z5826 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2525 57),Z7824,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3696⟩,⟨⟨(R u108 Z591 108),(R Z5287 u86 86),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1928,Z6816,Z1928,Z1928⟩,(R (R Z2821 u86 86) u114 114),(R Z3923 u96 96)⟩,⟨⟨(R Z809 u96 96),(R Z5601 u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u121 Z2117 121),Z7146,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3019 57),(R (R Z4446 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4867,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1366 u28 28),Z5760,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2407,(R Z7591 u28 28),Z2407,Z2407⟩,Z3413⟩,⟨⟨(R u65 Z422 65),(R Z5214 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u100 Z1749 100),Z5851,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2632,Z3756⟩,⟨⟨Z679,(R Z5303 u86 86),Z679,Z679⟩,⟨(R u7 Z1984 7),Z6869,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2855,(R Z4070 u96 96)⟩,⟨⟨(R Z969 u81 81),(R Z5617 u96 96),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 Z2173 108),Z7199,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u121 Z3058 121),Z4586⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4895,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 Z1436 90),Z5780,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2437,(R Z7695 u28 28),Z2437,Z2437⟩,Z3501⟩,⟨⟨(R u90 Z482 90),(R (R Z5244 u86 86) u96 96),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1817,Z6726,Z1817,Z1817⟩,Z2671,Z3805⟩,⟨⟨(R u7 Z720 7),(R Z5438 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2024,Z6968,Z2024,Z2024⟩,Z2878,(R Z4226 u86 86)⟩,⟨⟨Z1030,(R Z5633 u96 96),Z1030,Z1030⟩,⟨(R u108 Z2225 108),(R Z7250 u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3211,Z4662⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4935 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u93 Z1592 93),(R Z5802 u114 114),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7754 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3620⟩,⟨⟨Z543,(R (R Z5271 u86 86) u114 114),Z543,Z543⟩,⟨Z1893,Z6761,Z1893,Z1893⟩,(R (R Z2744 u54 54) u61 61),Z3860⟩,⟨⟨Z768,Z5478,Z768,Z768⟩,⟨Z2070,Z7071,Z2070,Z2070⟩,Z2926,Z4342⟩,⟨⟨(R u71 Z1158 71),(R Z5649 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z7284,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R Z3263 u125 125),(R Z4777 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4834 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z5740 u114 114),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R u126 Z2386 126),(R Z7448 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3353⟩,⟨⟨(R u71 Z365 71),(R Z5042 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1701 65),Z5831,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2556 u81 81) u114 114),Z7831,(R (R Z2556 u81 81) u114 114),(R (R Z2556 u81 81) u114 114)⟩,Z3712⟩,⟨⟨(R Z625 u29 29),(R Z5291 u86 86),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6840 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2830,Z3990⟩,⟨⟨(R u1 Z827 1),(R Z5605 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u121 Z2125 121),(R Z7178 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3029 57),(R Z4454 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4873,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1389 u89 89),Z5766,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2412,(R Z7596 u28 28),Z2412,Z2412⟩,Z3427⟩,⟨⟨(R Z436 u89 89),(R Z5218 u86 86),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1782,(R Z5856 u114 114),Z1782,Z1782⟩,Z2652,Z3762⟩,⟨⟨Z689,(R Z5307 u86 86),Z689,Z689⟩,⟨(R u7 Z1992 7),Z6895,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2859,(R Z4098 u114 114)⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),(R Z5621 u96 96),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2189,Z7220,Z2189,Z2189⟩,Z3071,Z4602⟩⟩,⟨⟨⟨Z269,Z4902,Z269,Z269⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5786,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2443,Z7731,Z2443,Z2443⟩,Z3521⟩,⟨⟨Z499,(R Z5259 u86 86),Z499,Z499⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6739,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u100 Z2698 100),Z3823⟩,⟨⟨(R u71 Z736 71),(R Z5442 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z2052 u36 36),(R Z6996 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2897,(R Z4238 u86 86)⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R Z5637 u96 96),(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z7255 u28 28),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R (R Z3234 u61 61) u64 64),Z4722⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4981 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1598,Z5808,Z1598,Z1598⟩,⟨(R u108 Z2491 108),(R Z7766 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3644⟩,⟨⟨Z548,(R Z5275 u86 86),Z548,Z548⟩,⟨Z1900,Z6782,Z1900,Z1900⟩,Z2755,Z3864⟩,⟨⟨Z775,Z5486,Z775,Z775⟩,⟨(R u100 Z2074 100),Z7077,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2930,Z4362⟩,⟨⟨(R u71 Z1169 71),Z5708,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2306,Z7291,Z2306,Z2306⟩,(R u126 Z3301 126),(R Z4781 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4851,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1352,Z5745,Z1352,Z1352⟩,⟨(R u126 Z2393 126),Z7456,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3373⟩,⟨⟨Z387,Z5048,Z387,Z387⟩,⟨Z1712,(R Z5838 u114 114),Z1712,Z1712⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),Z7847,(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩,Z3719⟩,⟨⟨Z632,(R Z5295 u86 86),Z632,Z632⟩,⟨Z1971,(R Z6847 u28 28),Z1971,Z1971⟩,Z2838,Z4018⟩,⟨⟨Z935,(R Z5609 u96 96),Z935,Z935⟩,⟨Z2136,Z7189,Z2136,Z2136⟩,(R u57 Z3034 57),(R Z4463 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4881,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5772,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2418,Z7617,Z2418,Z2418⟩,Z3443⟩,⟨⟨Z455,(R (R Z5236 u86 86) u96 96),Z455,Z455⟩,⟨Z1791,(R Z5862 u114 114),Z1791,Z1791⟩,Z2661,Z3778⟩,⟨⟨(R Z701 u94 94),(R Z5311 u86 86),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u71 Z2007 71),(R Z6907 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2864,(R (R Z4202 u86 86) u96 96)⟩,⟨⟨(R u84 (R u82 Z1009 82) 84),(R Z5625 u96 96),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨(R Z2212 u44 44),Z7226,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4622⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R Z4927 u86 86),(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨Z1553,Z5791,Z1553,Z1553⟩,⟨Z2450,(R Z7738 u28 28),Z2450,Z2450⟩,Z3550⟩,⟨⟨Z518,(R Z5263 u86 86),Z518,Z518⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6747,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u100 Z2709 100),Z3829⟩,⟨⟨(R u71 Z745 71),Z5465,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2058,Z7042,Z2058,Z2058⟩,(R (R Z2904 u54 54) u64 64),(R Z4246 u86 86)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5641 u96 96) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2274 108),Z7266,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3254,Z4746⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4985 u96 96) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1620 30),Z5816,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2504,Z7775,Z2504,Z2504⟩,Z3663⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5279 u86 86) u114 114),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1908,Z6786,Z1908,Z1908⟩,(R Z2766 u125 125),Z3880⟩,⟨⟨Z779,Z5500,Z779,Z779⟩,⟨Z2083,Z7100,Z2083,Z2083⟩,(R u57 Z2945 57),(R Z4430 u96 96)⟩,⟨⟨(R u71 Z1175 71),Z5716,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7355 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3317,Z4803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1203 u20 20),(R Z5726 u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2345 u125 125),Z7421,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3326⟩,⟨⟨(R u7 Z342 7),(R Z4990 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1672 1),Z5822,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z7802,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3677⟩,⟨⟨(R u108 Z585 108),(R Z5284 u86 86),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1923 u69 69),Z6811,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u126 Z2800 126),Z3895⟩,⟨⟨(R Z805 u96 96),(R Z5598 u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u57 Z2099 57),Z7140,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2961 121),(R Z4439 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4862 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1363 u28 28),Z5754,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2403,Z7487,Z2403,Z2403⟩,Z3385⟩,⟨⟨(R u1 Z402 1),(R Z5211 u86 86),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u100 Z1739 100),Z5846,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2623,Z3738⟩,⟨⟨(R Z647 u69 69),(R (R Z5300 u86 86) u114 114),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1976,Z6858,Z1976,Z1976⟩,Z2852,Z4042⟩,⟨⟨(R u84 Z948 84),(R Z5614 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7195,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z3055 121),Z4570⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4891 u114 114),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1430,(R Z5777 u114 114),Z1430,Z1430⟩,⟨Z2432,Z7631,Z2432,Z2432⟩,Z3477⟩,⟨⟨Z473,(R (R (R Z5241 u86 86) u96 96) u114 114),Z473,Z473⟩,⟨(R u100 Z1797 100),Z5872,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2666,Z3793⟩,⟨⟨(R u7 Z710 7),(R Z5435 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2019 71),Z6915,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2875,(R Z4221 u86 86)⟩,⟨⟨(R u84 Z1021 84),(R Z5630 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u108 Z2221 108),Z7246,(R u108 Z2221 108),(R u108 Z2221 108)⟩,(R u126 Z3202 126),Z4646⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4932 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1574 u29 29),Z5799,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2463,(R Z7746 u28 28),Z2463,Z2463⟩,Z3611⟩,⟨⟨Z535,(R Z5268 u86 86),Z535,Z535⟩,⟨Z1871,Z6755,Z1871,Z1871⟩,Z2735,Z3854⟩,⟨⟨Z758,Z5471,Z758,Z758⟩,⟨(R u100 Z2067 100),Z7051,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2920,Z4330⟩,⟨⟨(R u7 Z1146 7),(R Z5646 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z7275,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R Z3259 u125 125),(R Z4774 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4830 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5736,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u126 Z2380 126),(R Z7444 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3341⟩,⟨⟨(R u71 Z362 71),Z5027,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1695 65),(R Z5827 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),Z7825,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3707⟩,⟨⟨Z593,(R Z5288 u86 86),Z593,Z593⟩,⟨Z1931,Z6834,Z1931,Z1931⟩,Z2825,Z3935⟩,⟨⟨(R Z810 u96 96),(R (R Z5602 u96 96) u114 114),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u121 Z2119 121),Z7147,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3020 57),(R (R Z4447 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1373,Z5761,Z1373,Z1373⟩,⟨Z2408,(R Z7592 u28 28),Z2408,Z2408⟩,Z3415⟩,⟨⟨(R u65 Z424 65),(R Z5215 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5852,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z2634,Z3758⟩,⟨⟨Z680,(R Z5304 u86 86),Z680,Z680⟩,⟨(R u7 Z1986 7),Z6876,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2856,(R Z4071 u96 96)⟩,⟨⟨(R u84 (R u82 Z997 82) 84),(R Z5618 u96 96),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R u108 Z2175 108),Z7200,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u121 Z3059 121),Z4590⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4896,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1487 93),Z5781,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2439,(R Z7696 u28 28),Z2439,Z2439⟩,Z3505⟩,⟨⟨(R u90 Z485 90),(R (R Z5245 u86 86) u96 96),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6735,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z2677,Z3806⟩,⟨⟨(R u7 Z723 7),(R Z5439 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2030,(R Z6992 u28 28),Z2030,Z2030⟩,Z2884,(R (R Z4230 u86 86) u114 114)⟩,⟨⟨(R Z1044 u29 29),(R Z5634 u96 96),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2228,(R Z7251 u28 28),Z2228,Z2228⟩,Z3231,Z4702⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4936 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1594 93),(R Z5804 u114 114),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u108 Z2485 108),(R Z7757 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3632⟩,⟨⟨Z544,(R Z5272 u86 86),Z544,Z544⟩,⟨Z1894,Z6762,Z1894,Z1894⟩,Z2748,Z3861⟩,⟨⟨Z770,Z5479,Z770,Z770⟩,⟨Z2071,(R Z7072 u28 28),Z2071,Z2071⟩,Z2927,(R Z4346 u114 114)⟩,⟨⟨(R u71 Z1163 71),(R Z5650 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z7285,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u126 Z3291 126),(R (R Z4778 u86 86) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4835 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5741 u114 114),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u126 Z2388 126),(R Z7450 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3355⟩,⟨⟨(R u71 Z369 71),(R Z5044 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1703 65),Z5835,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7832,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3713⟩,⟨⟨(R u93 Z628 93),(R (R Z5292 u86 86) u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6841 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2832,(R Z3998 u96 96)⟩,⟨⟨(R Z833 u18 18),(R Z5606 u96 96),(R Z833 u18 18),(R Z833 u18 18)⟩,⟨(R u121 Z2126 121),Z7181,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3030 57),(R Z4458 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1390 u89 89),Z5767,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2413,Z7612,Z2413,Z2413⟩,Z3428⟩,⟨⟨Z440,(R Z5219 u86 86),Z440,Z440⟩,⟨(R Z1787 u36 36),(R Z5858 u114 114),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2656,Z3763⟩,⟨⟨Z691,(R Z5308 u86 86),Z691,Z691⟩,⟨(R u7 Z1995 7),Z6896,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2860,Z4102⟩,⟨⟨(R u84 Z1001 84),(R Z5622 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2200,Z7222,Z2200,Z2200⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4610⟩⟩,⟨⟨⟨Z288,Z4903,Z288,Z288⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5787,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2444,(R Z7734 u28 28),Z2444,Z2444⟩,Z3524⟩,⟨⟨Z503,(R Z5260 u86 86),Z503,Z503⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6743,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u84 Z2699 84),Z3824⟩,⟨⟨(R u71 Z739 71),Z5462,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z2053 u36 36),(R Z6999 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R Z2899 u54 54) u64 64),(R Z4241 u86 86)⟩,⟨⟨(R u30 Z1078 30),(R (R Z5638 u96 96) u114 114),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u108 Z2271 108),(R Z7256 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R (R Z3235 u61 61) u64 64),(R Z4734 u86 86)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4982 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1604 u96 96),Z5810,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u108 Z2497 108),(R Z7767 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3645⟩,⟨⟨Z551,(R Z5276 u86 86),Z551,Z551⟩,⟨Z1902,(R Z6783 u28 28),Z1902,Z1902⟩,Z2758,Z3866⟩,⟨⟨Z776,Z5492,Z776,Z776⟩,⟨(R u100 Z2075 100),Z7079,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u57 Z2939 57),Z4366⟩,⟨⟨(R u71 Z1171 71),Z5709,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z7292,Z2310,Z2310⟩,(R u126 Z3302 126),(R Z4782 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4856,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1355,Z5748,Z1355,Z1355⟩,⟨(R u126 Z2394 126),Z7459,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3375⟩,⟨⟨(R u1 Z389 1),Z5049,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1720,(R Z5840 u114 114),Z1720,Z1720⟩,⟨Z2613,Z7852,Z2613,Z2613⟩,Z3722⟩,⟨⟨(R u93 Z635 93),(R Z5296 u86 86),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1972,Z6853,Z1972,Z1972⟩,Z2839,Z4022⟩,⟨⟨(R Z938 u20 20),(R Z5610 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2145,Z7191,Z2145,Z2145⟩,(R u121 Z3045 121),(R Z4466 u96 96)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4882,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u90 Z1423 90),Z5773,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2420,Z7620,Z2420,Z2420⟩,Z3446⟩,⟨⟨(R Z461 u26 26),(R (R Z5237 u86 86) u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u100 Z1792 100),Z5864,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2662,Z3780⟩,⟨⟨(R Z702 u94 94),(R Z5312 u86 86),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u71 Z2012 71),Z6909,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2865,(R Z4210 u86 86)⟩,⟨⟨(R u84 (R u82 Z1010 82) 84),(R (R Z5626 u96 96) u114 114),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R Z2213 u44 44),(R Z7228 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u108 Z3105 108),(R Z4626 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R Z4928 u86 86),(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨Z1558,Z5793,Z1558,Z1558⟩,⟨Z2451,(R Z7739 u28 28),Z2451,Z2451⟩,Z3555⟩,⟨⟨Z519,(R Z5264 u86 86),Z519,Z519⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6749,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u84 Z2710 84),Z3830⟩,⟨⟨(R u71 Z746 71),Z5466,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2059,(R Z7043 u28 28),Z2059,Z2059⟩,Z2908,(R Z4249 u86 86)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5642 u96 96) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z7267,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3255,Z4749⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4986 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5817 u114 114),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2507,Z7779,Z2507,Z2507⟩,Z3665⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5280 u86 86),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1909,Z6790,Z1909,Z1909⟩,(R Z2767 u125 125),Z3881⟩,⟨⟨Z780,Z5501,Z780,Z780⟩,⟨(R u57 Z2086 57),Z7104,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2947 57),(R Z4431 u96 96)⟩,⟨⟨Z1182,Z5717,Z1182,Z1182⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7413 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3318,Z4804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4827 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1205 u20 20),Z5727,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2346 u125 125),Z7435,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3335⟩,⟨⟨(R u7 Z343 7),(R Z5015 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1689 65),(R Z5823 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),Z7818,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3689⟩,⟨⟨(R u108 Z587 108),(R Z5285 u86 86),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1924,Z6813,Z1924,Z1924⟩,(R u126 Z2806 126),Z3899⟩,⟨⟨(R Z807 u96 96),(R Z5599 u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u121 Z2112 121),Z7143,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z4442 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4865,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1364 u28 28),(R Z5755 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2404,Z7488,Z2404,Z2404⟩,Z3388⟩,⟨⟨(R u65 Z415 65),(R Z5212 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u100 Z1740 100),Z5849,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2626,Z3739⟩,⟨⟨Z652,(R (R Z5301 u86 86) u114 114),Z652,Z652⟩,⟨Z1977,Z6867,Z1977,Z1977⟩,Z2853,Z4046⟩,⟨⟨(R u84 Z950 84),(R Z5615 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7196,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u121 Z3056 121),Z4578⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4892 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5778 u114 114),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2433,(R Z7688 u28 28),Z2433,Z2433⟩,Z3498⟩,⟨⟨(R u90 Z476 90),(R (R Z5242 u86 86) u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u100 Z1799 100),Z6723,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2667,Z3794⟩,⟨⟨(R u7 Z713 7),(R Z5436 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2022 71),Z6916,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2876,(R Z4222 u86 86)⟩,⟨⟨Z1023,(R Z5631 u96 96),Z1023,Z1023⟩,⟨(R u108 Z2222 108),(R Z7248 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u126 Z3207 126),Z4654⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4933 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1590 93),Z5800,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7752 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3613⟩,⟨⟨Z540,(R Z5269 u86 86),Z540,Z540⟩,⟨Z1879,Z6757,Z1879,Z1879⟩,(R (R Z2740 u54 54) u61 61),Z3858⟩,⟨⟨Z764,Z5472,Z764,Z764⟩,⟨(R u100 Z2068 100),Z7052,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2924,Z4334⟩,⟨⟨(R u7 Z1148 7),(R Z5647 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z7278,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,(R Z3260 u125 125),(R Z4775 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4832 u96 96) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 Z1250 57),Z5737,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2382 126),(R Z7445 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3351⟩,⟨⟨(R u71 Z363 71),(R Z5036 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1698 65),Z5829,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z7826,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨Z599,(R Z5289 u86 86),Z599,Z599⟩,⟨Z1937,Z6837,Z1937,Z1937⟩,Z2826,Z3939⟩,⟨⟨(R u1 Z823 1),(R Z5603 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2121 121),Z7158,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3021 57),(R Z4450 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4869,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1387,(R Z5762 u114 114),Z1387,Z1387⟩,⟨Z2409,(R Z7594 u28 28),Z2409,Z2409⟩,Z3422⟩,⟨⟨(R u65 Z428 65),(R (R Z5216 u86 86) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1765,(R Z5854 u114 114),Z1765,Z1765⟩,Z2635,Z3759⟩,⟨⟨Z683,(R Z5305 u86 86),Z683,Z683⟩,⟨(R u7 Z1987 7),Z6877,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2857,Z4082⟩,⟨⟨(R u84 (R u82 Z998 82) 84),(R (R Z5619 u96 96) u114 114),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u108 Z2177 108),Z7201,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u121 Z3060 121),Z4594⟩⟩,⟨⟨⟨Z267,Z4897,Z267,Z267⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5782,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2440,Z7724,Z2440,Z2440⟩,Z3517⟩,⟨⟨(R Z488 u66 66),(R (R Z5246 u86 86) u96 96),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6737,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R (R Z2691 u20 20) u36 36),Z3808⟩,⟨⟨(R u7 Z725 7),(R Z5440 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2038,(R Z6993 u28 28),Z2038,Z2038⟩,Z2885,(R Z4234 u86 86)⟩,⟨⟨Z1046,(R Z5635 u96 96),Z1046,Z1046⟩,⟨Z2232,(R Z7252 u28 28),Z2232,Z2232⟩,(R (R Z3232 u61 61) u64 64),Z4706⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z4953 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1595 93),(R Z5805 u114 114),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u108 Z2486 108),(R Z7760 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3635⟩,⟨⟨Z546,(R Z5273 u86 86),Z546,Z546⟩,⟨Z1897,Z6763,Z1897,Z1897⟩,Z2749,Z3862⟩,⟨⟨Z771,Z5480,Z771,Z771⟩,⟨Z2072,Z7074,Z2072,Z2072⟩,Z2928,Z4350⟩,⟨⟨(R u71 Z1165 71),(R Z5651 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2291 108),Z7286,(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u126 Z3292 126),(R Z4779 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4836 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5742 u114 114),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u126 Z2390 126),(R Z7451 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3357⟩,⟨⟨(R u71 Z370 71),(R Z5045 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1704 65),Z5836,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2582 u18 18) u54 54) u58 58),Z7834,(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R (R Z2582 u18 18) u54 54) u58 58)⟩,Z3716⟩,⟨⟨Z629,(R Z5293 u86 86),Z629,Z629⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6845 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2836,Z4010⟩,⟨⟨Z917,(R Z5607 u96 96),Z917,Z917⟩,⟨(R u121 Z2128 121),Z7182,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3031 57),(R Z4461 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4876,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1391 u89 89),(R Z5768 u114 114),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2414,Z7613,Z2414,Z2414⟩,Z3437⟩,⟨⟨Z444,(R Z5220 u86 86),Z444,Z444⟩,⟨(R Z1788 u36 36),(R Z5860 u114 114),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2657,Z3775⟩,⟨⟨Z693,(R Z5309 u86 86),Z693,Z693⟩,⟨(R u7 Z1996 7),Z6904,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2862,Z4114⟩,⟨⟨(R u84 (R u82 Z1007 82) 84),(R Z5623 u96 96),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z2207,Z7224,Z2207,Z2207⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4614⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),(R Z4922 u86 86),(R (R (R Z294 u66 66) u69 69) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5788,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2448,(R Z7735 u28 28),Z2448,Z2448⟩,Z3545⟩,⟨⟨Z514,(R Z5261 u86 86),Z514,Z514⟩,⟨(R u100 Z1856 100),Z6745,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u84 Z2701 84),Z3827⟩,⟨⟨(R u71 Z740 71),Z5463,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z2055 u36 36),Z7029,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R Z2900 u54 54) u64 64),(R Z4242 u86 86)⟩,⟨⟨(R u30 Z1084 30),(R (R Z5639 u96 96) u114 114),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u108 Z2272 108),Z7258,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3237 u61 61),(R Z4738 u96 96)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4983 u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u30 Z1608 30),Z5814,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u108 Z2498 108),(R Z7768 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3647⟩,⟨⟨Z557,(R Z5277 u86 86),Z557,Z557⟩,⟨Z1903,Z6784,Z1903,Z1903⟩,Z2761,Z3868⟩,⟨⟨Z777,(R Z5496 u114 114),Z777,Z777⟩,⟨Z2076,Z7080,Z2076,Z2076⟩,(R u57 Z2940 57),(R Z4426 u96 96)⟩,⟨⟨(R u71 Z1172 71),(R Z5711 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7325,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u126 Z3304 126),(R Z4783 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4857,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1358,Z5750,Z1358,Z1358⟩,⟨Z2396,Z7460,Z2396,Z2396⟩,Z3376⟩,⟨⟨(R u1 Z392 1),Z5054,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1729,(R Z5841 u114 114),Z1729,Z1729⟩,Z2617,Z3733⟩,⟨⟨(R u93 Z637 93),(R Z5297 u86 86),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1973,Z6854,Z1973,Z1973⟩,Z2840,(R Z4026 u114 114)⟩,⟨⟨(R Z940 u20 20),(R (R Z5611 u96 96) u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7192 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u121 Z3046 121),Z4554⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4883 u114 114),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u90 Z1424 90),(R Z5774 u114 114),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2425,Z7624,Z2425,Z2425⟩,Z3449⟩,⟨⟨(R Z465 u26 26),(R (R Z5238 u86 86) u96 96),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u100 Z1793 100),Z5866,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2663,Z3782⟩,⟨⟨(R Z703 u94 94),(R Z5432 u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u71 Z2013 71),Z6910,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2868,(R Z4213 u86 86)⟩,⟨⟨(R u84 (R u82 Z1011 82) 84),(R Z5627 u96 96),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R Z2214 u44 44),Z7237,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u108 Z3117 108),Z4630⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4929 u86 86),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1560,Z5794,Z1560,Z1560⟩,⟨Z2452,(R Z7740 u28 28),Z2452,Z2452⟩,Z3572⟩,⟨⟨Z525,(R Z5265 u86 86),Z525,Z525⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6751,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u100 (R u84 Z2711 84) 100),Z3833⟩,⟨⟨(R u71 Z748 71),(R Z5467 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z2061 100),Z7046,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2912,(R Z4250 u86 86)⟩,⟨⟨(R u7 Z1137 7),(R Z5643 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z7270,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3256,(R Z4769 u86 86)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4987 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1659,Z5818,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z7784,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3670⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5281 u86 86),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1914,Z6791,Z1914,Z1914⟩,(R Z2769 u125 125),Z3882⟩,⟨⟨Z788,Z5502,Z788,Z788⟩,⟨(R u57 Z2089 57),Z7106,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4434 u96 96)⟩,⟨⟨Z1191,(R Z5719 u114 114),Z1191,Z1191⟩,⟨Z2336,Z7416,Z2336,Z2336⟩,Z3319,(R Z4807 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4828 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1215 84),Z5731,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2347 u125 125),Z7439,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3337⟩,⟨⟨(R u7 Z344 7),Z5019,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1692 65),(R Z5825 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),Z7820,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3691⟩,⟨⟨(R u108 Z588 108),(R (R Z5286 u86 86) u114 114),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1925,Z6815,Z1925,Z1925⟩,(R u126 Z2812 126),Z3915⟩,⟨⟨(R Z808 u96 96),(R Z5600 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u121 Z2115 121),Z7144,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3018,(R (R Z4445 u96 96) u114 114)⟩⟩,⟨⟨⟨Z88,Z4866,Z88,Z88⟩,⟨(R Z1365 u28 28),Z5759,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2405,(R Z7590 u28 28),Z2405,Z2405⟩,Z3412⟩,⟨⟨(R u65 Z418 65),(R Z5213 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1743,Z5850,Z1743,Z1743⟩,Z2629,Z3750⟩,⟨⟨(R u30 Z664 30),(R (R Z5302 u86 86) u114 114),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u7 Z1981 7),Z6868,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2854,Z4062⟩,⟨⟨(R u84 Z952 84),(R Z5616 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z2166 108),Z7197,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u121 Z3057 121),Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4893 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5779,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2435,(R Z7692 u28 28),Z2435,Z2435⟩,Z3500⟩,⟨⟨(R u90 Z478 90),(R (R Z5243 u86 86) u96 96),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨Z1805,Z6725,Z1805,Z1805⟩,Z2668,Z3803⟩,⟨⟨(R u7 Z716 7),(R (R Z5437 u96 96) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2023 71),Z6964,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2877,(R Z4223 u86 86)⟩,⟨⟨Z1027,(R (R Z5632 u96 96) u114 114),Z1027,Z1027⟩,⟨(R u108 Z2223 108),(R Z7249 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z4658⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4934 u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1591 93),Z5801,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7753 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3619⟩,⟨⟨Z541,(R Z5270 u86 86),Z541,Z541⟩,⟨Z1888,Z6759,Z1888,Z1888⟩,(R (R Z2741 u54 54) u61 61),Z3859⟩,⟨⟨Z765,Z5476,Z765,Z765⟩,⟨(R u100 Z2069 100),Z7069,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2925,Z4338⟩,⟨⟨(R u7 Z1149 7),(R Z5648 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z7280,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R Z3261 u125 125),(R Z4776 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4833 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1251 57),(R Z5738 u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2384 126),(R Z7446 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3352⟩,⟨⟨(R u71 Z364 71),Z5037,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1700 65),Z5830,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z7830,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3710⟩,⟨⟨Z621,(R Z5290 u86 86),Z621,Z621⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6839 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2827,Z3974⟩,⟨⟨(R u1 Z825 1),(R Z5604 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u121 Z2123 121),Z7175,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3022 57),(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4870 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1388 u89 89),Z5763,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2411,(R Z7595 u28 28),Z2411,Z2411⟩,Z3425⟩,⟨⟨(R u65 Z431 65),(R Z5217 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1779,(R Z5855 u114 114),Z1779,Z1779⟩,Z2651,Z3760⟩,⟨⟨Z685,(R Z5306 u86 86),Z685,Z685⟩,⟨(R u7 Z1990 7),Z6893,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2858,Z4086⟩,⟨⟨(R u84 (R u82 Z999 82) 84),(R Z5620 u96 96),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R Z2187 u122 122),(R Z7217 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3069,(R Z4598 u114 114)⟩⟩,⟨⟨⟨Z268,Z4901,Z268,Z268⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5784,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2441,Z7730,Z2441,Z2441⟩,Z3519⟩,⟨⟨Z497,(R Z5258 u86 86),Z497,Z497⟩,⟨(R u100 Z1850 100),(R Z6738 u28 28),(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2697,Z3821⟩,⟨⟨(R u71 Z733 71),(R Z5441 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z2044,(R Z6995 u28 28),Z2044,Z2044⟩,Z2888,(R Z4235 u86 86)⟩,⟨⟨(R u93 Z1064 93),(R Z5636 u96 96),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2241,(R Z7254 u28 28),Z2241,Z2241⟩,(R (R Z3233 u61 61) u64 64),Z4714⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4980 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1597,(R Z5806 u114 114),Z1597,Z1597⟩,⟨(R u108 Z2487 108),(R Z7761 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3642⟩,⟨⟨Z547,(R Z5274 u86 86),Z547,Z547⟩,⟨Z1898,Z6780,Z1898,Z1898⟩,Z2752,Z3863⟩,⟨⟨Z774,Z5481,Z774,Z774⟩,⟨(R u100 Z2073 100),Z7075,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2929,Z4358⟩,⟨⟨(R u71 Z1167 71),(R Z5652 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z7290,Z2295,Z2295⟩,(R u126 Z3293 126),(R Z4780 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4837 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1341,Z5744,Z1341,Z1341⟩,⟨(R u126 Z2391 126),(R Z7452 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3359⟩,⟨⟨Z386,(R Z5046 u114 114),Z386,Z386⟩,⟨Z1706,Z5837,Z1706,Z1706⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z7846,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,Z3718⟩,⟨⟨(R u93 Z631 93),(R Z5294 u86 86),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1960,(R Z6846 u28 28),Z1960,Z1960⟩,Z2837,Z4014⟩,⟨⟨Z932,(R Z5608 u96 96),Z932,Z932⟩,⟨Z2131,Z7183,Z2131,Z2131⟩,(R u57 Z3032 57),(R Z4462 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4877 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1393 u89 89),Z5769,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2415,Z7615,Z2415,Z2415⟩,Z3441⟩,⟨⟨Z453,(R Z5221 u86 86),Z453,Z453⟩,⟨(R Z1790 u36 36),(R Z5861 u114 114),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2660,Z3776⟩,⟨⟨(R Z699 u94 94),(R Z5310 u86 86),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u7 Z1997 7),Z6905,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2863,Z4118⟩,⟨⟨(R u84 (R u82 Z1008 82) 84),(R Z5624 u96 96),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R Z2210 u44 44),Z7225,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4618⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4926 u86 86),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5790 u114 114),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2449,(R Z7736 u28 28),Z2449,Z2449⟩,Z3546⟩,⟨⟨Z515,(R (R Z5262 u86 86) u114 114),Z515,Z515⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6746,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u100 (R u84 Z2702 84) 100),Z3828⟩,⟨⟨(R u71 Z742 71),Z5464,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z2057 100),Z7040,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R Z2902 u54 54) u64 64),(R Z4243 u86 86)⟩,⟨⟨(R u30 Z1090 30),(R (R Z5640 u96 96) u114 114),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z7263,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3246,(R Z4745 u114 114)⟩⟩,⟨⟨⟨Z334,(R Z4984 u96 96),Z334,Z334⟩,⟨Z1614,Z5815,Z1614,Z1614⟩,⟨(R u108 Z2499 108),Z7773,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3649⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5278 u86 86),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1905,Z6785,Z1905,Z1905⟩,Z2764,Z3875⟩,⟨⟨Z778,(R Z5498 u114 114),Z778,Z778⟩,⟨Z2080,Z7081,Z2080,Z2080⟩,(R u57 Z2941 57),(R Z4429 u96 96)⟩,⟨⟨(R u71 Z1174 71),Z5715,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7329,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R Z3315 u96 96),Z4802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1361,Z5752,Z1361,Z1361⟩,⟨Z2401,Z7472,Z2401,Z2401⟩,Z3382⟩,⟨⟨(R u1 Z395 1),Z5056,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1732,(R Z5842 u114 114),Z1732,Z1732⟩,Z2619,Z3735⟩,⟨⟨(R u93 Z641 93),(R (R Z5298 u86 86) u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1974,Z6855,Z1974,Z1974⟩,Z2848,Z4030⟩,⟨⟨(R Z941 u20 20),(R Z5612 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7193,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u121 Z3047 121),Z4558⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4886,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1428 84),(R Z5775 u114 114),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2428,Z7625,Z2428,Z2428⟩,Z3469⟩,⟨⟨(R u90 Z469 90),(R (R Z5239 u86 86) u96 96),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u100 Z1794 100),Z5867,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2664,Z3784⟩,⟨⟨(R Z704 u94 94),(R Z5433 u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u71 Z2016 71),Z6911,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2869,(R Z4214 u86 86)⟩,⟨⟨(R u84 (R u82 Z1012 82) 84),(R Z5628 u96 96),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u108 Z2217 108),(R Z7238 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R Z3119 u122 122),Z4634⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4930 u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1571,(R Z5796 u114 114),Z1571,Z1571⟩,⟨Z2453,(R Z7742 u28 28),Z2453,Z2453⟩,Z3574⟩,⟨⟨Z529,(R Z5266 u86 86),Z529,Z529⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6753,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u100 (R u84 Z2712 84) 100),Z3835⟩,⟨⟨(R u71 Z749 71),Z5468,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z2062 100),Z7048,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2913,(R Z4251 u86 86)⟩,⟨⟨(R u7 Z1139 7),(R Z5644 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2278 108),Z7271,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3257,(R (R Z4771 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4988 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1663 1),Z5820,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z7790,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3672⟩,⟨⟨(R u108 Z576 108),(R Z5282 u86 86),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1919 u69 69),Z6792,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2770 u125 125),Z3883⟩,⟨⟨Z797,Z5506,Z797,Z797⟩,⟨(R u57 Z2095 57),Z7127,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2955 121),(R Z4437 u96 96)⟩,⟨⟨Z1197,Z5723,Z1197,Z1197⟩,⟨(R Z2342 u125 125),Z7418,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3321,Z4808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22824 ok22824)
