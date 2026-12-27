import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s33934 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 909820588183601184) (lf 90117)) (node (lf 10847144907794593103878) (lf 1053959969877868630) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035941177349128326) (lf 8412724206189379584058) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808365607) (lf 7674674271766769500168) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 352267) (lf 3506553) (lf 909835981346619440) (lf 352267)) (node (lf 4228259887) (lf 8633913981795782049820) (lf 4228259887) (lf 4228259887)) (node (lf 990904631520952460) (lf 8634085149367948017748) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943823) (lf 891789696731185164) (lf 16040943823) (lf 16040943823))) (node (node (lf 3557007381) (lf 819754091852234763) (lf 3557007381) (lf 3557007381)) (node (lf 101717107859607) (lf 7896161321232462676012) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295802005) (lf 1103489670912180246) (lf 14295802005) (lf 14295802005)) (node (lf 16577847519) (lf 891794094777696276) (lf 16577847519) (lf 16577847519))) (node (node (lf 1279039888305586188) (lf 1026922978950807610) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1564859) (lf 8486511179185817124916) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 7231799291609604079624) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 82466593570838) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1138823) (lf 3473755) (lf 999907975236206624) (lf 1138823)) (node (lf 15637880969) (lf 1035951068658057312) (lf 15637880969) (lf 15637880969)) (node (lf 12101532526851584983048) (lf 963886874261880904) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 131407143297191) (lf 8191246156226359771144) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 819740897712504843) (lf 7453376422963449479230) (lf 112711552868493)) (node (lf 167129056133164) (lf 8486457122796149047324) (lf 167129056133164) (lf 167129056133164)) (node (lf 16040730831) (lf 9150593986731289870426) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 7231952416195958210572) (lf 974947) (lf 974947))) (node (node (lf 5838659603) (lf 1026919677798285323) (lf 5838659603) (lf 5838659603)) (node (lf 66524279136309) (lf 8486529189186280128556) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577650887) (lf 134703730999344) (lf 16577650887) (lf 16577650887)) (node (lf 3318163) (lf 7674593213570546450452) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 119852807815179) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 954863182198407222) (lf 5570601027) (lf 5570601027)) (node (lf 122610245099679) (lf 8191047997842755108872) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244337) (lf 7305739397988488773654) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 7453250308979743342630) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 1117019160485757030) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410282221763) (lf 1053962166686400584) (lf 120410282221763) (lf 120410282221763)) (node (lf 15638257893) (lf 666609713886167052) (lf 15638257893) (lf 15638257893))) (node (node (lf 1302667) (lf 1008892087766876188) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 6715425585324827770924) (lf 12282388627) (lf 12282388627)) (node (lf 14027448525) (lf 1103463281693196296) (lf 14027448525) (lf 14027448525)) (node (lf 1728691) (lf 6272568606372032331796) (lf 1728691) (lf 1728691))) (node (node (lf 2214764553) (lf 954863182198259723) (lf 2214764553) (lf 2214764553)) (node (lf 1414162721943142426) (lf 8264979113515059462196) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16644833494) (lf 6051162634893771505672) (lf 16644833494) (lf 16644833494)) (node (lf 3211535) (lf 7453313349478921994260) (lf 3211535) (lf 3211535))) (node (node (lf 1335331) (lf 954875280517398604) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 8043744286519220420662) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 6272631650169745866760) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 747682203089240090) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3285391) (lf 7305793452179133595690) (lf 1105927)) (node (lf 26941055082509) (lf 8264952078723155656732) (lf 26941055082509) (lf 26941055082509)) (node (lf 12248998395249496195084) (lf 9150548943038434689100) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131407411962059) (lf 7453160222693544607756) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1812111379) (lf 954857684640038923) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 7822257251347178405932) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916739) (lf 1103463281961631756) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 6789095454835348815892) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073885339) (lf 1116992771199516683) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 9150503893848021368884) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 7010429355525432049672) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 8191246162823429537812) (lf 3375389) (lf 3375389))) (node (node (lf 55528894341157) (lf 1008922874092453972) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 918836583665827898) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603338648727339044) (lf 8560036922513145774088) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342663) (lf 7674611231267590848538) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 891813885987192864) (lf 155659)) (node (lf 15503581351) (lf 1008926172358901850) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 8486529196882861523002) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798918) (lf 7231979435594699227144) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1400971) (lf 3416479) (lf 7674701319752812838968) (lf 1400971)) (node (lf 7449468971) (lf 963856087936204828) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 9150621005030519259220) (lf 5436465223) (lf 5436465223)) (node (lf 1958063) (lf 6272640659568023879692) (lf 1958063) (lf 1958063))) (node (node (lf 99516339626131) (lf 98960878764043) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642742935) (lf 8486457131592242069548) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 1103475377529241626) (lf 52232641372183) (lf 52232641372183)) (node (lf 16510730462) (lf 1044916484389994516) (lf 16510730462) (lf 16510730462))) (node (node (lf 121506572181645) (lf 1053944576715079738) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564831) (lf 8634103146174271488052) (lf 1564831) (lf 1564831)) (node (lf 105784551419033653416149022) (lf 8191029983444245594120) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 891795194289324054) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3211615) (lf 1044946171204288544) (lf 1204363)) (node (lf 1044936279761125512) (lf 1117015861950873696) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 50032947060803) (lf 1035944469373550664) (lf 50032947060803) (lf 50032947060803)) (node (lf 8781695141208057757862) (lf 8191264170624869285896) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046280383705464964) (lf 85770967253020) (lf 8560199085085080240196) (lf 7527046280383705464964)) (node (lf 1466419) (lf 8412697168098940895260) (lf 1466419) (lf 1466419)) (node (lf 14966972615) (lf 9150639022727563657306) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 8560145011103226118156) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 1035926879670681652) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639157) (lf 9150638997438796218412) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 1103496271069052996) (lf 122609976533143) (lf 122609976533143)) (node (lf 3514795) (lf 6789167512429386874900) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 125353386082376) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1026920777310076982) (lf 13356277955) (lf 13356277955)) (node (lf 14967038111) (lf 765686706262507528) (lf 14967038111) (lf 14967038111)) (node (lf 3375413) (lf 7453340372176197894166) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 7453340380972290916390) (lf 4630683653)) (node (lf 129205167038635) (lf 1117021359509012586) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314800843) (lf 1053965465221333064) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016103) (lf 7305577262904345001996) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433735) (lf 1035913683047514123) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 8486313016404165951532) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1103473177297993736) (lf 14027432081) (lf 14027432081)) (node (lf 2007253) (lf 7231799298206673846292) (lf 2007253) (lf 2007253))) (node (node (lf 1261038684136980500) (lf 981884780365135883) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 103916399583387) (lf 918833285130944564) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909840411) (lf 6789032397843495747592) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7305766418486741418004) (lf 3326223) (lf 3326223))) (node (node (lf 3422871587) (lf 1026932874287022156) (lf 3422871587) (lf 3422871587)) (node (lf 55530505150469) (lf 8265123229802647207990) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504023779) (lf 7305649318299359805448) (lf 15504023779) (lf 15504023779)) (node (lf 3211583) (lf 855768595756744730) (lf 3211583) (lf 3211583)))) (node (node (node (lf 581639) (lf 3359091) (lf 7453376411968333201450) (lf 581639)) (node (lf 103915460059301) (lf 9150395794262824747036) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082885) (lf 8486511192379956658252) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857656139978) (lf 6125012663782550487052) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5570224147) (lf 981879286095626284) (lf 5570224147) (lf 5570224147)) (node (lf 34638441930791) (lf 954857684640268332) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 1103492968776024076) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 7453178241490100633620) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043492070650799079562) (lf 102263910105146) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548445) (lf 8634031088580233429044) (lf 1548445) (lf 1548445)) (node (lf 990912328639266970) (lf 7674512142180183867400) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3490077) (lf 8560199058696801173524) (lf 3490077) (lf 3490077))) (node (node (lf 15369281699) (lf 1035944469373550603) (lf 15369281699) (lf 15369281699)) (node (lf 56629748359235) (lf 1008908577555415098) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108474425541) (lf 7231889363602151653384) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195211) (lf 7305739400187512029210) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3359063) (lf 909831583300042784) (lf 548883)) (node (lf 11208532105) (lf 1026940571136852058) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 954875276826345544) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777095) (lf 7305793433487435923464) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 42334217805837) (lf 117656804573195) (lf 7453376419664914595896) (lf 42334217805837)) (node (lf 11745452199) (lf 1035913683047874588) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 8634085150467459645526) (lf 6375989323) (lf 6375989323)) (node (lf 16040943791) (lf 8560036924712169029644) (lf 16040943791) (lf 16040943791))) (node (node (lf 810733704834072708) (lf 954862086377865268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 8486466138791496826924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419007622332438) (lf 134703730999328) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991329) (lf 6789140490831622602772) (lf 991329) (lf 991329))) (node (node (lf 990895282651873420) (lf 112159246352456) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12752224440) (lf 9150639001836842729524) (lf 12752224440) (lf 12752224440)) (node (lf 123710025195735) (lf 6125012661583527231496) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375405) (lf 1044917583901622294) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3342687) (lf 6789167521225479897124) (lf 1597587)) (node (lf 25841543503907) (lf 1035953265466703883) (lf 25841543503907) (lf 25841543503907)) (node (lf 99739700883462732043010058) (lf 1008923970718318664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 8560226073697495678984) (lf 1908841) (lf 1908841))) (node (node (lf 647199) (lf 954848892238331932) (lf 8560289158177139441734) (lf 647199)) (node (lf 3557187603) (lf 8486511165991677591580) (lf 3557187603) (lf 3557187603)) (node (lf 44535523156041) (lf 8634112177562782056544) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007267) (lf 8781541968785162420236) (lf 2007267) (lf 2007267))) (node (node (lf 963870386419851398) (lf 1116991671687872523) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1515701) (lf 7896026217641687826484) (lf 1515701) (lf 1515701)) (node (lf 15101255893) (lf 1103492972668338246) (lf 15101255893) (lf 15101255893)) (node (lf 3293449) (lf 8560054943508725055508) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 126453166161992) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 8265060179407863906358) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 882780298318970888) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 8191237156723686408214) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074084997) (lf 3359083) (lf 8560181054193896308774) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 774704902646890524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478226456714) (lf 1117018059967332424) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2040041) (lf 8559955859918876213260) (lf 2040041) (lf 2040041))) (node (node (lf 1695919) (lf 1116978478823964700) (lf 1695919) (lf 1695919)) (node (lf 1387139475112869908) (lf 819749695013699628) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 5839167571) (lf 1103486371437723656) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 8191029990041315360788) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 1008906381418037302) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1008905279020531764) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224209946) (lf 5534689829625983565832) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408153) (lf 7305793440084505690132) (lf 3408153) (lf 3408153))) (node (node (lf 12013838499) (lf 1053954472319729740) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 8412724203990356328502) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772475619) (lf 747672308155727880) (lf 15772475619) (lf 15772475619)) (node (lf 3350935) (lf 1044919782924877850) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3506547) (lf 8560199070791429079082) (lf 1630343)) (node (lf 103365704237220) (lf 8412535038512355262492) (lf 103365704237220) (lf 103365704237220)) (node (lf 112713566560397) (lf 8634112166567665778764) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071985919098699946) (lf 7231817308207136849932) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161191059) (lf 1026915282100977708) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 1026915279751938092) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922681647172) (lf 134700106907668) (lf 186922681647172) (lf 186922681647172)) (node (lf 1693419988264484920) (lf 8781343814799604269076) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1286173) (lf 963872583899070522) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 8634040095779488186420) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 5682272789415183171592) (lf 14832853197) (lf 14832853197)) (node (lf 3244321) (lf 693636808134836246) (lf 3244321) (lf 3244321))) (node (node (lf 15369347237) (lf 1117009265149542484) (lf 15369347237) (lf 15369347237)) (node (lf 56630687883331) (lf 1116994970222919738) (lf 56630687883331) (lf 56630687883331)) (node (lf 1099005867797004484) (lf 8560054936911655288840) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3342667) (lf 7674728324857902694426) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 999906875724562464) (lf 1138821)) (node (lf 15637733513) (lf 1117012562409111563) (lf 15637733513) (lf 15637733513)) (node (lf 57729259970569) (lf 1026932871938015304) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526567) (lf 8560172030501967134728) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9887797121271134789642) (lf 774704900767711243) (lf 7674755362948341383224) (lf 9887797121271134789642)) (node (lf 16040452263) (lf 8486421093999130017820) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 9150621006130030886998) (lf 7449862223) (lf 7449862223)) (node (lf 1949928) (lf 7453250294686092181516) (lf 1949928) (lf 1949928))) (node (node (lf 7822230220957683957892) (lf 981883680853491723) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 8412724198492798189612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134423) (lf 1103496268921569316) (lf 14430134423) (lf 14430134423)) (node (lf 3195139) (lf 747678905225494548) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 116553870278667) (lf 2214846491) (lf 2214846491)) (node (lf 1540280) (lf 8412553067204515938358) (lf 1540280) (lf 1540280)) (node (lf 15101321431) (lf 7231817306008113594376) (lf 15101321431) (lf 15101321431)) (node (lf 3506477) (lf 6789167513528898502678) (lf 3506477) (lf 3506477)))) (node (node (node (lf 872488965) (lf 3391845) (lf 7305793448880598712356) (lf 872488965)) (node (lf 58827831861283) (lf 1117018059967332363) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385788735498) (lf 1117010363385823304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500738633) (lf 666609712812425228) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187975) (lf 981870486713761803) (lf 1187975) (lf 1187975)) (node (lf 12282405043) (lf 9150611967044938924060) (lf 12282405043) (lf 12282405043)) (node (lf 1513254010252525640) (lf 9150621013826612281444) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2023635) (lf 5682272796012252938260) (lf 2023635) (lf 2023635))) (node (node (lf 3825393685) (lf 100064618414134) (lf 3825393685) (lf 3825393685)) (node (lf 34638576050203) (lf 8633895980591412068404) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354475983060) (lf 5460866824533992112136) (lf 136354475983060) (lf 136354475983060)) (node (lf 3244301) (lf 909808493555744788) (lf 3244301) (lf 3244301))) (node (node (lf 999903581552459926) (lf 136348502523976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15235375299) (lf 8265096208204882935862) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212113) (lf 999873890375434248) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424567) (lf 8191246163922941165590) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3506539) (lf 1044928579018031146) (lf 13221601413)) (node (lf 1417261) (lf 8633850931400998748188) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 8265096220299510841420) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545429098538) (lf 6272568601973985820684) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14026940553) (lf 837764098019508268) (lf 14026940553) (lf 14026940553)) (node (lf 99517816152213) (lf 8264961094718503436332) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586627) (lf 1103496267042521096) (lf 6107586627) (lf 6107586627)) (node (lf 7986667575) (lf 6051225691885624573972) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590831888008332066826) (lf 1053942377423388726) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 846779546229620890) (lf 1116991671688036404) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610379350171) (lf 6124985639985762959368) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195163) (lf 8560172037099036901396) (lf 3195163) (lf 3195163))) (node (node (lf 15235113123) (lf 963886874261880843) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839618) (lf 9150611981338590085174) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876069) (lf 7305658325498614562824) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 7453232287984164061210) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79174032212100) (lf 3408249) (lf 891817184522125360) (lf 79174032212100)) (node (lf 103365704188044) (lf 837755297430192156) (lf 103365704188044) (lf 103365704188044)) (node (lf 121510062301325) (lf 9150548947436481200212) (lf 121510062301325) (lf 121510062301325)) (node (lf 1648378493358686254) (lf 765688905285763084) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12013756563) (lf 1116987273641295879) (lf 12013756563) (lf 12013756563)) (node (lf 93696104703966975552176150) (lf 8265060173910305767468) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916741) (lf 1103490770289606676) (lf 14295916741) (lf 14295916741)) (node (lf 2007261) (lf 81367081943060) (lf 2007261) (lf 2007261))) (node (node (lf 18143888187405) (lf 981886979388424203) (lf 18143888187405) (lf 18143888187405)) (node (lf 1432179319744348190) (lf 8486484157588052852788) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15101304989) (lf 6272568599774962565128) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 7453178242589612261398) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113556504708) (lf 1008923970718318603) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 8265096210403906191418) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 1044909887320358920) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 7674755346455666966554) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 1044928579017981984) (lf 155653)) (node (lf 10847144912193109417990) (lf 1117010364392734806) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035945575395639430) (lf 8486511182484352008250) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 56631493189671) (lf 8191183105831576469512) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 614411) (lf 3539321) (lf 999910174259494960) (lf 614411)) (node (lf 7449485359) (lf 9150422815860589019164) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989720716) (lf 9150593983432754987092) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16040943791) (lf 909804095509102604) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704491029) (lf 837768490630152203) (lf 5704491029) (lf 5704491029)) (node (lf 135802102669463) (lf 8043735273822407524396) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 1103492969447112726) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577847487) (lf 909808493555613716) (lf 16577847487) (lf 16577847487))) (node (node (lf 103914386186389) (lf 1035930175722176523) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819292335) (lf 8634085131775761973300) (lf 12819292335) (lf 12819292335)) (node (lf 53332690034775) (lf 7305586267904576503816) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 828744798566613014) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3490139) (lf 1044943972181000224) (lf 1204359)) (node (lf 101166211170440) (lf 1035951066443415563) (lf 101166211170440) (lf 101166211170440)) (node (lf 12101532530700077006856) (lf 981901273039798344) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 135805189808295) (lf 8560181037701221892104) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552966797) (lf 819740903416971292) (lf 8191264200311683235902) (lf 112711552966797)) (node (lf 167129056133164) (lf 8634031075386093895708) (lf 167129056133164) (lf 167129056133164)) (node (lf 13893198023) (lf 8486529214475047567450) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 7453313345080875483148) (lf 974931) (lf 974931))) (node (node (lf 3691241495) (lf 1026919680415924276) (lf 3691241495) (lf 3691241495)) (node (lf 8120639543) (lf 9150611975841031946284) (lf 8120639543) (lf 8120639543)) (node (lf 14430036119) (lf 1103490773108179006) (lf 14430036119) (lf 14430036119)) (node (lf 3326211) (lf 8560036929110215540756) (lf 3326211) (lf 3326211))) (node (node (lf 4228112411) (lf 119856096297032) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 963870381587365942) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 8559982879317617229832) (lf 14967070927) (lf 14967070927)) (node (lf 3260721) (lf 7453313350578433622038) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 909818389160394790) (lf 2483134469)) (node (lf 102816082665643) (lf 1117019159478976523) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206375243971) (lf 1117012562409111624) (lf 129206375243971) (lf 129206375243971)) (node (lf 136904835916005) (lf 6789068428839538032652) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433739) (lf 1026906483658555403) (lf 1433739) (lf 1433739)) (node (lf 12550824099) (lf 810742495758942252) (lf 12550824099) (lf 12550824099)) (node (lf 15101206735) (lf 1103464381204840456) (lf 15101206735) (lf 15101206735)) (node (lf 1108019663920054450) (lf 675621311187435540) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3825475605) (lf 963870384875814966) (lf 3825475605) (lf 3825475605)) (node (lf 105016045559979) (lf 8412553066105004310580) (lf 105016045559979) (lf 105016045559979)) (node (lf 16644833492) (lf 6124949611188743929864) (lf 16644833492) (lf 16644833492)) (node (lf 3244303) (lf 7674674278363839266836) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 981896874993221643) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 8265105215404137693238) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 738665108900970504) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 765696601867157530) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73735) (lf 3309935) (lf 7453367404769078444074) (lf 73735)) (node (lf 1351106279510458404) (lf 8412526031313100505116) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920104460) (lf 8486484170782192386124) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411962027) (lf 7674521151578461880332) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5570207763) (lf 954857688331354156) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 8264979109117012951084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 1103466580496564236) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 7010456383720266088468) (lf 2023655) (lf 2023655))) (node (node (lf 120409073901723) (lf 1116992772475125814) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 8265096207105371308084) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867210) (lf 7231790284410349322248) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391773) (lf 8560181044298291658772) (lf 3391773) (lf 3391773))) (node (node (lf 10773132750418740527108) (lf 1026937272333533268) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276964839556) (lf 954865381221662778) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13134550210374361710628) (lf 8781397851398063046664) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3457353) (lf 8560054946807259938842) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286731) (lf 3473749) (lf 909828284765110304) (lf 286731)) (node (lf 15503646887) (lf 1008926169741606923) (lf 15503646887) (lf 15503646887)) (node (lf 57729259987013) (lf 9150611983537613340730) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798886) (lf 7305766411889671651336) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1663115) (lf 3383707) (lf 7305793459875714990136) (lf 1663115)) (node (lf 4228243495) (lf 981870486714122268) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 9150639019429028773972) (lf 6376005711) (lf 6376005711)) (node (lf 16040943847) (lf 7231871351402665394188) (lf 16040943847) (lf 16040943847))) (node (node (lf 117108525670547) (lf 918833285130780683) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 8634031084182186917932) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 1103492969715548186) (lf 65426780905495) (lf 65426780905495)) (node (lf 16510730430) (lf 1071938082556870676) (lf 16510730430) (lf 16510730430))) (node (node (lf 846763051944411276) (lf 1116994971229945914) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819325111) (lf 9150611980239078457396) (lf 12819325111) (lf 12819325111)) (node (lf 12913153249393756454942) (lf 8559964864919107715080) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244331) (lf 909809593067241494) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3244383) (lf 1071967769371164704) (lf 1335435)) (node (lf 127555698213000) (lf 1117015860944044043) (lf 127555698213000) (lf 127555698213000)) (node (lf 58829040083011) (lf 1053958868151468104) (lf 58829040083011) (lf 58829040083011)) (node (lf 9076843046387410583718) (lf 8560199052099731406856) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046286980976582794) (lf 85771235688476) (lf 8560289157077627813956) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 8486484144393913319452) (lf 3691421747) (lf 3691421747)) (node (lf 16040714439) (lf 8486529217773582450784) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 7674728317161321299980) (lf 679987) (lf 679987))) (node (node (lf 819742003734659206) (lf 1053941277911760948) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136901614297269) (lf 819754093060210740) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804653068439) (lf 1103503967650562116) (lf 135804653068439) (lf 135804653068439)) (node (lf 3383707) (lf 7231889370199221420052) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 125351037042699) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1035927976699035702) (lf 13624713411) (lf 13624713411)) (node (lf 8265145767599913156766) (lf 74770012176392) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391797) (lf 8191210135125922136086) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 7305793449980110340134) (lf 4630814725)) (node (lf 102816082649251) (lf 1117021358502264843) (lf 102816082649251) (lf 102816082649251)) (node (lf 129207314768067) (lf 1117015860944044104) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712016101) (lf 7453151215494289850380) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695879) (lf 1053928084040663068) (lf 1695879) (lf 1695879)) (node (lf 29140480991253) (lf 8633886968994110799916) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206673) (lf 1103475376321282056) (lf 15101206673) (lf 15101206673)) (node (lf 2007221) (lf 7305586274501646270484) (lf 2007221) (lf 2007221))) (node (node (lf 1261038683465875464) (lf 981884783653765174) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 105015911276715) (lf 954862082686779444) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033349713947) (lf 7231754255613330292744) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 7453340371076686266388) (lf 3227927) (lf 3227927))) (node (node (lf 6644097059) (lf 1026932871938015243) (lf 6644097059) (lf 6644097059)) (node (lf 97926681079912863791333380) (lf 8486484158687564480566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772459235) (lf 7453223270889304653832) (lf 15772459235) (lf 15772459235)) (node (lf 3244351) (lf 882790193923620890) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122439) (lf 3391859) (lf 8560181056392919564330) (lf 1122439)) (node (lf 95119232770189) (lf 819740898920677404) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301387) (lf 9150593979034708475980) (lf 121510062301387) (lf 121510062301387)) (node (lf 130857656139946) (lf 6272586616372495335436) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10134659219) (lf 1008900883591462956) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930775) (lf 963864884029227052) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569923) (lf 134700106776596) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 7674539170375017906196) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618172539944263818) (lf 918836587893719098) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685058221) (lf 9150539922645040398388) (lf 12685058221) (lf 12685058221)) (node (lf 999919527894007962) (lf 8191020976244990836744) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522845) (lf 8781559987581718446100) (lf 3522845) (lf 3522845))) (node (node (lf 125905692565667) (lf 1053958868151468043) (lf 125905692565667) (lf 125905692565667)) (node (lf 47834058006599) (lf 1026922976333332538) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474425509) (lf 7305676339897124077576) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244363) (lf 7453313352777456877594) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548899) (lf 3408215) (lf 1044939574134423584) (lf 548899)) (node (lf 15637733541) (lf 1035947767908483083) (lf 15637733541) (lf 15637733541)) (node (lf 57729259986953) (lf 963882476215304264) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777063) (lf 7453367386077380771848) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887652997285959254020) (lf 123154362793995) (lf 7674737348549831868472) (lf 9887652997285959254020)) (node (lf 12819226795) (lf 1053928081825792028) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 8486529212276024311894) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 8781397853597086302220) (lf 16040911055) (lf 16040911055))) (node (node (lf 954848892909928580) (lf 963869285364187188) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 9150548925446248644652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248573974) (lf 134704133701664) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 25770786912) (lf 7305649324896429572116) (lf 25770786912) (lf 25770786912))) (node (node (lf 8117414155484147122316) (lf 112159514787912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12752224440) (lf 837769591081353270) (lf 12752224440) (lf 12752224440)) (node (lf 123710025195727) (lf 6272586614173472079880) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391789) (lf 7453223278585886048278) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3440993) (lf 7453250307880231714852) (lf 1597603)) (node (lf 32438747504683) (lf 1053967664244621323) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 1026938369496236104) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500755045) (lf 8560289124092278980616) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647215) (lf 963856091224653852) (lf 8560289160376162697290) (lf 647215)) (node (lf 3959873587) (lf 8634085118581622439964) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412361) (lf 9150621011627589025888) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007251) (lf 8191264172823892541452) (lf 2007251) (lf 2007251))) (node (node (lf 7896026205551422750854) (lf 1116991672963498036) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622837) (lf 8264961099116549947444) (lf 16711622837) (lf 16711622837)) (node (lf 16711868629) (lf 1103496271203270726) (lf 16711868629) (lf 16711868629)) (node (lf 3326217) (lf 828743699055116308) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 128651921014856) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 8486421108292781178934) (lf 14161600707) (lf 14161600707)) (node (lf 6510223393) (lf 891787497707929608) (lf 6510223393) (lf 6510223393)) (node (lf 3522869) (lf 8560172038198548529174) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221568645) (lf 3391851) (lf 8191264187117543702566) (lf 13221568645)) (node (lf 8633913991695816810634) (lf 8264916049926136627228) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058123378647646346) (lf 1053968763756265544) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925227) (lf 8781316788803793485836) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581133446) (lf 810742500255236140) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11363446580124630417428) (lf 7822239236948668891180) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6107603027) (lf 1103489669972656136) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 8559964871516177481748) (lf 8121147447) (lf 8121147447))) (node (node (lf 32437673631771) (lf 1026920777309929483) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221098) (lf 1026919677798449204) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558295504352788506) (lf 5682263782215928414216) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424537) (lf 7453367392674450538516) (lf 3424537) (lf 3424537))) (node (node (lf 15235063971) (lf 1117004865827602439) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 8486511180285328752694) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 6789149491433807593480) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 6272631660065350516762) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3539315) (lf 8781559999676346351658) (lf 1122313)) (node (lf 95119165653132) (lf 8486322014807327686684) (lf 95119165653132) (lf 95119165653132)) (node (lf 121509793849485) (lf 9150621000632472748108) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 7305604284502109274124) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 1035922479140667403) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 1035922479140896812) (lf 65424633159703) (lf 65424633159703)) (node (lf 186922681647124) (lf 1103483073708097556) (lf 186922681647124) (lf 186922681647124)) (node (lf 16712130745) (lf 738671705165398036) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143888236565) (lf 963872580610506763) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148511) (lf 9150548929844295155764) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832853149) (lf 675614713043927048) (lf 14832853149) (lf 14832853149)) (node (lf 3293473) (lf 6051225692985136201750) (lf 3293473) (lf 3293473))) (node (node (lf 15369412773) (lf 981902375571374166) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 8265060181606887161914) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099005867797004452) (lf 828737101985349640) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3375437) (lf 8560172040397571784730) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1044942872669356064) (lf 1204357)) (node (lf 12416491657) (lf 1117012563684425818) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874249) (lf 1035940071326974024) (lf 57729796874249) (lf 57729796874249)) (node (lf 127008828350631) (lf 8781532959386884407304) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112709673787525) (lf 774704907143184412) (lf 8191264197013148352568) (lf 112709673787525)) (node (lf 16040583343) (lf 9150503880653881835548) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 9150639020528540401750) (lf 14027448523) (lf 14027448523)) (node (lf 1949904) (lf 8560054939110678544396) (lf 1949904) (lf 1949904))) (node (node (lf 954862087519248516) (lf 981883684142137396) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653868811560468630) (lf 8486511174787770613804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038151) (lf 1103492970789290026) (lf 14967038151) (lf 14967038151)) (node (lf 3227907) (lf 6789149498030877360148) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 116557561364552) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 8633913996089433210934) (lf 1597507) (lf 1597507)) (node (lf 15101321423) (lf 7305604282303086018568) (lf 15101321423) (lf 15101321423)) (node (lf 3522861) (lf 7453250300183650320406) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 7674728330355460833316) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 1117018061242564708) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813212455107) (lf 1008926169741606984) (lf 113813212455107) (lf 113813212455107)) (node (lf 1621361843598311524) (lf 6051198665889813790732) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1302673) (lf 981870490002604060) (lf 1302673) (lf 1302673)) (node (lf 12550840499) (lf 8634112140179386712092) (lf 12550840499) (lf 12550840499)) (node (lf 1513262256791076940) (lf 9150639028225121796196) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2023603) (lf 675621310113693716) (lf 2023603) (lf 2023603))) (node (node (lf 2214780937) (lf 100060390408203) (lf 2214780937) (lf 2214780937)) (node (lf 1414164371814629418) (lf 9150404814656219037748) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15034138836) (lf 5534653800828964536328) (lf 15034138836) (lf 15034138836)) (node (lf 3293453) (lf 936830091722620948) (lf 3293453) (lf 3293453))) (node (node (lf 2214846493) (lf 136347495497739) (lf 2214846493) (lf 2214846493)) (node (lf 8338874188302428700867) (lf 8486457137089800208438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321425) (lf 1044909887320227848) (lf 15101321425) (lf 15101321425)) (node (lf 3359035) (lf 8560181045397803286550) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3539307) (lf 7453313361573549899818) (lf 11074183301)) (node (lf 26941055131685) (lf 9150359765465805717532) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 8486457149184428113996) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545428901930) (lf 6789077436038792790028) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 114358941221000) (lf 94567060275244) (lf 114358941221000) (lf 114358941221000)) (node (lf 103916265447589) (lf 8486322023603420708908) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586579) (lf 1103503963624030216) (lf 6107586579) (lf 6107586579)) (node (lf 2040055) (lf 6125012668180596998164) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897410068490) (lf 1053942375476805643) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 8265060178308352278580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 121510733373595) (lf 6272559592575707807752) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244315) (lf 8781532965983954173972) (lf 3244315) (lf 3244315))) (node (node (lf 1351717) (lf 981901276059746388) (lf 1351717) (lf 1351717)) (node (lf 954875284410613892) (lf 8634112154473037873206) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731139264581) (lf 7453232278088559411208) (lf 57731139264581) (lf 57731139264581)) (node (lf 3227975) (lf 765696602269892634) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 3424633) (lf 909831583300042800) (lf 1138699)) (node (lf 1433647) (lf 8264979100320919928860) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 9150566961834990714964) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 828739301008474124) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161240211) (lf 1116987274648551468) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 8412634126500250615852) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916693) (lf 1103492969312894996) (lf 14295916693) (lf 14295916693)) (node (lf 2007229) (lf 828743699054985236) (lf 2007229) (lf 2007229))) (node (node (lf 1279039888305635348) (lf 981886982677020730) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325111) (lf 8634058110177997701172) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 675614714117668872) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 738672804677025814) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 1035945571099918422) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 8265105217603160948794) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 7231952413996934955016) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490125) (lf 8191264180520473935898) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 111055640854560) (lf 286725)) (node (lf 88859811120685952352403462) (lf 1117010363385823243) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575865442438) (lf 8634085135074296856634) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61029808136231) (lf 8560117987306438590472) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155211) (lf 3187075) (lf 1044946171204288560) (lf 1155211)) (node (lf 3154468903) (lf 918820090991411228) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 8486529211176512684116) (lf 1695823) (lf 1695823)) (node (lf 1958119) (lf 1044912086343483404) (lf 1958119) (lf 1958119))) (node (node (lf 5704687637) (lf 837768496066019380) (lf 5704687637) (lf 5704687637)) (node (lf 105015642841255) (lf 8265096202707324796972) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 1103496267982045206) (lf 1761367) (lf 1761367)) (node (lf 16577716415) (lf 936830091722489876) (lf 16577716415) (lf 16577716415))) (node (node (lf 103914386186381) (lf 1035930178205564986) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564855) (lf 9150593965840568942644) (lf 1564855) (lf 1564855)) (node (lf 53332690034719) (lf 7453160220494521352200) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309863) (lf 855766396733489174) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3539291) (lf 936859778536783904) (lf 1335431)) (node (lf 127555698213028) (lf 1035951068926492768) (lf 127555698213028) (lf 127555698213028)) (node (lf 1663051) (lf 1008922871206674504) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 8781541966586139164680) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 6346382602072256233604) (lf 837755296490422283) (lf 7453376426261984362564) (lf 6346382602072256233604)) (node (lf 20401496110) (lf 9150539909450900865052) (lf 20401496110) (lf 20401496110)) (node (lf 14966972619) (lf 9150612001129799385178) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 8560117989505461846028) (lf 974899) (lf 974899))) (node (node (lf 5838725143) (lf 1035926879402246196) (lf 5838725143) (lf 5838725143)) (node (lf 8120639541) (lf 8634112148975479734316) (lf 8120639541) (lf 8120639541)) (node (lf 16577650839) (lf 1103492972131467326) (lf 16577650839) (lf 16577650839)) (node (lf 3350935) (lf 8781397857995132813332) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 123154362794056) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 981884780365283382) (lf 5570617411) (lf 5570617411)) (node (lf 14967070879) (lf 738665108095631368) (lf 14967070879) (lf 14967070879)) (node (lf 3309873) (lf 7674674279463350894614) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630618117) (lf 3408231) (lf 7453313359374526644262) (lf 4630618117)) (node (lf 129204361732267) (lf 1117019160754192486) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314784459) (lf 1026943867054456904) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712016103) (lf 7010429357724455305228) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695883) (lf 1026906486276390940) (lf 1695883) (lf 1695883)) (node (lf 12550824083) (lf 8264952087519248678956) (lf 12550824083) (lf 12550824083)) (node (lf 15101206733) (lf 134699301470216) (lf 15101206733) (lf 15101206733)) (node (lf 2040053) (lf 6789077440436839301140) (lf 2040053) (lf 2040053))) (node (node (lf 3825377289) (lf 963870381587218443) (lf 3825377289) (lf 3825377289)) (node (lf 105016045559963) (lf 8486340042399976734772) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 6272523563778688778248) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 8560117993903508357140) (lf 3260687) (lf 3260687))) (node (node (lf 2885984291) (lf 981896878281670732) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 8634040096878999814198) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 6789140484234552836104) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 84665616826394) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3342703) (lf 7674728333653995716650) (lf 188423)) (node (lf 1351104630041640972) (lf 8486313007608072929308) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495237412451287052) (lf 9150566957436944203852) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411765419) (lf 693631310576697356) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812127763) (lf 963864887317676076) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424645268) (lf 9150422824656682041388) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698602707) (lf 1103475376589717516) (lf 14698602707) (lf 14698602707)) (node (lf 2023639) (lf 7231817312605183361044) (lf 2023639) (lf 2023639))) (node (node (lf 120409073868947) (lf 102263641669690) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548469) (lf 8412670159695316156468) (lf 1548469) (lf 1548469)) (node (lf 999920078253867162) (lf 7305577260705321746440) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3440925) (lf 7674755343157132083220) (lf 3440925) (lf 3440925))) (node (node (lf 10773348923200854310916) (lf 1026937269984591883) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 963872580610621498) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 765686706665242632) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490121) (lf 909811792090628122) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 936849882931986464) (lf 548875)) (node (lf 8486322024707295297670) (lf 1008926172627337306) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 9150620990736868098106) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214755541699262988326) (lf 7453340364479616499720) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1155085) (lf 3277185) (lf 8560172056890246201400) (lf 1155085)) (node (lf 7449468967) (lf 1008892084880998428) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 8486484176279750525014) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 7305658327697637818380) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117108525670533) (lf 918833289358835764) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322647) (lf 9150539918246993887276) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104422856248672326) (lf 134703328296992) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16510599358) (lf 6272631656766815633428) (lf 16510599358) (lf 16510599358))) (node (node (lf 990878240020267148) (lf 1116994970222805003) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325103) (lf 8634112153373526245428) (lf 12819325103) (lf 12819325103)) (node (lf 12913153249393488019486) (lf 8781325793804024987656) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260715) (lf 936831191234117654) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3277151) (lf 1044957166320730144) (lf 1597579)) (node (lf 127555698196616) (lf 1117015862219309152) (lf 127555698196616) (lf 127555698196616)) (node (lf 58829979623499) (lf 1117009263874179144) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266164902) (lf 8781559980984648679432) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980775231620) (lf 918820095219302428) (lf 8560199086184591867974) (lf 7527046286980775231620)) (node (lf 3959857203) (lf 9150566931048665137180) (lf 3959857203) (lf 3959857203)) (node (lf 16040845519) (lf 8634103170363527299168) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 7453376395475658784780) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 963857191810515078) (lf 1053941278180196404) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515703) (lf 7527091336166825705524) (lf 1515703) (lf 1515703)) (node (lf 135804116066455) (lf 1103509465208782916) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 7453250299084138692628) (lf 3178761) (lf 3178761))) (node (node (lf 10671579287) (lf 125353654517832) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 1053942375476953142) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 828737101985218568) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 7305793441184017317910) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 8560172046994641551398) (lf 9463472261)) (node (lf 129205167022243) (lf 1117021359777448042) (lf 129205167022243) (lf 129205167022243)) (node (lf 8043708269824413548682) (lf 1035953265466703944) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908965) (lf 7674512144379207122956) (lf 1908965) (lf 1908965))) (node (node (lf 1433759) (lf 1116978478555529244) (lf 1433759) (lf 1433759)) (node (lf 31339638464533) (lf 9150395803058917769260) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229322190992) (lf 134699301601288) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023543) (lf 7453160227091591118868) (lf 2023543) (lf 2023543))) (node (node (lf 1261038684136980488) (lf 1008906381149601846) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 105015911276699) (lf 963869282075738164) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275530) (lf 7453115184498247565320) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277079) (lf 8191210134026410508308) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 1026932874555457612) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 8634058111277509328950) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 7674584199774221926408) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 891797393312579610) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1237127) (lf 3424627) (lf 7674755355251759988778) (lf 1237127)) (node (lf 103915460059277) (lf 7822239228152575868956) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 8486529206778466173004) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857655943338) (lf 6789095450437302304780) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10403094675) (lf 1008900880973791243) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 981879282807144492) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569875) (lf 1103472078591655956) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 8191048004439824875540) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 954865381221548043) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685058205) (lf 8265105214304626065460) (lf 12685058205) (lf 12685058205)) (node (lf 15101305051) (lf 8559955857719852957704) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 8560226080294565445652) (lf 3178785) (lf 3178785))) (node (node (lf 12148121765) (lf 1053958870366240852) (lf 12148121765) (lf 12148121765)) (node (lf 56630151028807) (lf 1035930175722291258) (lf 56630151028807) (lf 56630151028807)) (node (lf 125909316706469) (lf 7453250292487068925960) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260747) (lf 7674674281662374150170) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 891820483057057824) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 1053962168901124186) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874309) (lf 981896874993221704) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608413863) (lf 7674728314962298044424) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887797112474035109892) (lf 126452897726475) (lf 8560181064089500958776) (lf 9887797112474035109892)) (node (lf 16040452267) (lf 1116978477548503068) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 9150611998930776129622) (lf 6375989319) (lf 6375989319)) (node (lf 16040927441) (lf 6789167508031340363788) (lf 16040927441) (lf 16040927441))) (node (node (lf 954862087519248530) (lf 963869282075574283) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651925142) (lf 8265123224305089069100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038163) (lf 134705073340448) (lf 14967038163) (lf 14967038163)) (node (lf 3162371) (lf 7674584206371291693076) (lf 3162371) (lf 3162371))) (node (node (lf 990895282651824268) (lf 116553870278663) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1556668) (lf 7527109351664846848054) (lf 1556668) (lf 1556668)) (node (lf 15101321435) (lf 6789095448238279049224) (lf 15101321435) (lf 15101321435)) (node (lf 3440941) (lf 7453232285785140805654) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 909817289648767012) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 1053967666459263076) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 1035945568885194824) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 57731273498697) (lf 5534689831825006821388) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9961593105864873558022) (lf 963856087935844363) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 3959840803) (lf 8486529180390187106332) (lf 3959840803) (lf 3959840803)) (node (lf 53331750395977) (lf 9150639026026098540640) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007219) (lf 8560199054298754662412) (lf 2007219) (lf 2007219))) (node (node (lf 2214780949) (lf 837769590141796363) (lf 2214780949) (lf 2214780949)) (node (lf 2039993) (lf 8412535051706494795828) (lf 2039993) (lf 2039993)) (node (lf 16711950551) (lf 1103503967784779846) (lf 16711950551) (lf 16711950551)) (node (lf 3178765) (lf 882786895388868628) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 128652189450312) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 8633995060882726027318) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457250336) (lf 909801896485847048) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359031) (lf 7453376400973216923670) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3441003) (lf 828755793683021866) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 8412490002516081475612) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058124478159274122) (lf 1117019159478976584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076604459) (lf 5682272791614206427148) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9731940489) (lf 819749699509993516) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 7896026213243641315372) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107619411) (lf 1103490769484300296) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 8781325800401094754324) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738724379) (lf 1035927979182309430) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221082) (lf 1035926877187407924) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12765570287405265141786) (lf 666607513789169672) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490073) (lf 7674728321559367811092) (lf 3490073) (lf 3490073))) (node (node (lf 11476983971) (lf 1117004865827602443) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 8634085132875273601078) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442787) (lf 7010510420318724866056) (lf 15772442787) (lf 15772442787)) (node (lf 3195205) (lf 738675004505620506) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4899020805) (lf 3252619) (lf 909828284765110320) (lf 4899020805)) (node (lf 103365704237196) (lf 8633895967397272535068) (lf 103365704237196) (lf 103365704237196)) (node (lf 121510062301381) (lf 9150639015030982262860) (lf 121510062301381) (lf 121510062301381)) (node (lf 61030076833871) (lf 7453178237092054122508) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013723795) (lf 1053936879865249836) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 1053936877918814252) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531270608053633044) (lf 1103486372243030036) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712016057) (lf 747678904554356756) (lf 16712016057) (lf 16712016057))) (node (node (lf 18143888236557) (lf 963872584167505978) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732412989545260630046) (lf 8265123228703135580212) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305045) (lf 6051207670890045292552) (lf 15101305045) (lf 15101305045)) (node (lf 3326241) (lf 6272586621870053474326) (lf 3326241) (lf 3326241))) (node (node (lf 15369281669) (lf 981902372551442443) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 8486421110491804434490) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099004218327990436) (lf 882780298319101960) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391821) (lf 7453376403172240179226) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 909835981346619424) (lf 1335429)) (node (lf 15637880997) (lf 1026943867054456843) (lf 15637880997) (lf 15637880997)) (node (lf 12101532530700077023300) (lf 1053954470104891464) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 135805726941383) (lf 7453376393276635529224) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293082253) (lf 810733698323546123) (lf 8560199078488010473528) (lf 95118293082253)) (node (lf 1071961176664260774) (lf 8265096193911231774748) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027448519) (lf 8412724223781565628506) (lf 14027448519) (lf 14027448519)) (node (lf 15973810384) (lf 909804095509233676) (lf 15973810384) (lf 15973810384))) (node (node (lf 1237015) (lf 1008905281637974068) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 8634085127377715462188) (lf 1515577) (lf 1515577)) (node (lf 16577716439) (lf 134703328297008) (lf 16577716439) (lf 16577716439)) (node (lf 3252619) (lf 7231871355800711905300) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 117656804573256) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 9150422830154240180278) (lf 4765294659) (lf 4765294659)) (node (lf 15101321375) (lf 7453178234893030866952) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 909809593067372566) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 7674737337554715590692) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1053968763756265483) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 1026940568519524424) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621353597059760200) (lf 6124985642184786214924) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1433745) (lf 1008892087498440732) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 9150620974244193681436) (lf 12148170899) (lf 12148170899)) (node (lf 1513262256791076936) (lf 9150639029324633423974) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859795) (lf 6051207677487115059220) (lf 1859795) (lf 1859795))) (node (node (lf 3825475607) (lf 100064886849590) (lf 3825475607) (lf 3825475607)) (node (lf 1414164371814629402) (lf 837768491569725492) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354475983060) (lf 5682227753418909384712) (lf 136354475983060) (lf 136354475983060)) (node (lf 3326221) (lf 7231952420594004721684) (lf 3326221) (lf 3326221))) (node (node (lf 6509830173) (lf 136348770959432) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 8634031089679745056822) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 1071931485487104008) (lf 15101305041) (lf 15101305041)) (node (lf 3391803) (lf 8191264178321450680342) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 7453340383171314171946) (lf 13221666949)) (node (lf 26941055131661) (lf 6715425576528734748700) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 9150539935839179931724) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630361895557480490) (lf 7231799293808627335180) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1204243) (lf 918828891312324652) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 9150404810258172526636) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 1103509461182251016) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 6272586620770541846548) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194837147) (lf 1053942377691824182) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548475) (lf 8486421107193269551156) (lf 1548475) (lf 1548475)) (node (lf 122610245066955) (lf 666607514862911496) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 7453376399873705295892) (lf 3277083) (lf 3277083))) (node (node (lf 29140078338083) (lf 981901273039798283) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026932878448541828) (lf 9150620988537844842550) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139018789) (lf 7674593206973476683784) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260743) (lf 6789167515727921758234) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106507) (lf 3449251) (lf 1044939574134423600) (lf 106507)) (node (lf 3288719403) (lf 8412553052910864777244) (lf 3288719403) (lf 3288719403)) (node (lf 990906280989769924) (lf 8412724220483030745172) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040943847) (lf 855760899175350284) (lf 16040943847) (lf 16040943847))) (node (node (lf 7748434236364146507923) (lf 1116987273641295883) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 8486421102795223040044) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804037) (lf 1103496267847827476) (lf 14832804037) (lf 14832804037)) (node (lf 1810621) (lf 855765297221861396) (lf 1810621) (lf 1810621))) (node (node (lf 1279039888305635340) (lf 1008908580441292858) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325103) (lf 9150566944242804670516) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 6789077433839769534472) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 747680004065984534) (lf 3162407) (lf 3162407))) (node (node (lf 56628540137507) (lf 1035945568885194763) (lf 56628540137507) (lf 56628540137507)) (node (lf 127008023109831) (lf 8265123232001670463546) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616103) (lf 7305739390291907379208) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178833) (lf 909818389160312864) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 882806686598234144) (lf 548869)) (node (lf 15503515811) (lf 1117010364661170262) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 9150593969139103825978) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 65427854647335) (lf 8781478916191355863048) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1269899) (lf 3219847) (lf 7453340390867895566392) (lf 1269899)) (node (lf 4228243499) (lf 954848888547246108) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 9150611997831264501844) (lf 5436465227) (lf 5436465227)) (node (lf 1958095) (lf 7453223273088327909388) (lf 1958095) (lf 1958095))) (node (node (lf 46732801187861) (lf 98965106786356) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 8412670155297269645356) (lf 105015642841239) (lf 105015642841239)) (node (lf 47834326425623) (lf 1103503964563554326) (lf 47834326425623) (lf 47834326425623)) (node (lf 16040845503) (lf 999880487445200916) (lf 16040845503) (lf 16040845503))) (node (node (lf 103914386137229) (lf 1053944574500093963) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 8486529193584326639668) (lf 1564847) (lf 1564847)) (node (lf 52232909938767) (lf 7674521149379438624776) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326247) (lf 882787994900365334) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3162463) (lf 999910174259494944) (lf 1597575)) (node (lf 127554490237064) (lf 1053965467436007520) (lf 127554490237064) (lf 127554490237064)) (node (lf 50033081294923) (lf 1026937269984591944) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870068535266394278) (lf 7674755336560062316552) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7526974222789667537028) (lf 837755301926486044) (lf 8781541999571487998020) (lf 7526974222789667537028)) (node (lf 20401496108) (lf 8265105201110486532124) (lf 20401496108) (lf 20401496108)) (node (lf 16040714443) (lf 9150621008329054142554) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 7453340366678639755276) (lf 811091) (lf 811091))) (node (node (lf 5838921751) (lf 1035926877187244043) (lf 5838921751) (lf 5838921751)) (node (lf 12416639157) (lf 9150620983040286703660) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 1103490773510832196) (lf 122609976631495) (lf 122609976631495)) (node (lf 3416479) (lf 765693303735009300) (lf 3416479) (lf 3416479))) (node (node (lf 4228112407) (lf 123154631229512) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 1008906378532159542) (lf 6644359235) (lf 6644359235)) (node (lf 14967038159) (lf 747672307484590088) (lf 14967038159) (lf 14967038159)) (node (lf 3326257) (lf 8560117995003019984918) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483200005) (lf 3424615) (lf 7674674288259443916838) (lf 2483200005)) (node (lf 102815948431523) (lf 1117021358502264839) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416439491) (lf 1035951066443415624) (lf 120410416439491) (lf 120410416439491)) (node (lf 1908967) (lf 7231790286609372577804) (lf 1908967) (lf 1908967))) (node (node (lf 1302663) (lf 1035913685262712860) (lf 1302663) (lf 1302663)) (node (lf 6863008549520194945170) (lf 8412526040109193527340) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085556881) (lf 1103472077786349576) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007269) (lf 7010438369321756573716) (lf 2007269) (lf 2007269))) (node (node (lf 3825475593) (lf 981884783385329718) (lf 3825475593) (lf 3825475593)) (node (lf 103916399648939) (lf 9150422829054728552500) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909905947) (lf 630578717843881992) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 8781478922788425629716) (lf 3293455) (lf 3293455))) (node (node (lf 2886000675) (lf 1008918476045942860) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 9150548930943806783542) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 7231862342004387381256) (lf 7181492323) (lf 7181492323)) (node (lf 3162431) (lf 828746997589868570) (lf 3162431) (lf 3162431)))) (node (node (node (lf 319495) (lf 3482023) (lf 8781532978078582079530) (lf 319495)) (node (lf 1351106279510409228) (lf 8633886960198017777692) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495239061920055308) (lf 8412724216084984234060) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 129207851638955) (lf 6051225687487578062860) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3422740499) (lf 963864887586111532) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 918828887084433452) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 1103490769752735756) (lf 14430134467) (lf 14430134467)) (node (lf 2023607) (lf 7305604288900155785236) (lf 2023607) (lf 2023607))) (node (node (lf 6862900449933387776138) (lf 102259413696523) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548461) (lf 8486457135990288580660) (lf 1548461) (lf 1548461)) (node (lf 999920078253801626) (lf 7453151213295266594824) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3473693) (lf 8191264177221939052564) (lf 3473693) (lf 3473693))) (node (node (lf 11611185315) (lf 1035944471588290644) (lf 11611185315) (lf 11611185315)) (node (lf 47833655337027) (lf 981886979388538938) (lf 47833655337027) (lf 47833655337027)) (node (lf 1603338648727093284) (lf 6789167505832317108232) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162443) (lf 7231952423892539605018) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3539285) (lf 1044936275599491104) (lf 286739)) (node (lf 12416508069) (lf 1026940568519524363) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874311) (lf 9150639005135377612858) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777123) (lf 7674701293364533772296) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 42333143932933) (lf 9060286475) (lf 8781532985775163473976) (lf 42333143932933)) (node (lf 7449600047) (lf 1026906483658915868) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 9150566962934502342742) (lf 5302214727) (lf 5302214727)) (node (lf 16040943823) (lf 7453232280287582666764) (lf 16040943823) (lf 16040943823))) (node (node (lf 117110136348821) (lf 954862082686615563) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 8265105209906579554348) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248672278) (lf 134703462531104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 15973728446) (lf 738671705970737172) (lf 15973728446) (lf 15973728446))) (node (node (lf 990895282651873428) (lf 1116994971498381370) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819341497) (lf 9150620987438333214772) (lf 12819341497) (lf 12819341497)) (node (lf 12913148743045081579550) (lf 693629111553441800) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309867) (lf 999881586956828694) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3318163) (lf 7453232293481722200100) (lf 1335443)) (node (lf 1400875) (lf 1035953267681312868) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 981902372551442504) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870067985174806694) (lf 8191291192222633558024) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385035) (lf 954848888546885643) (lf 8560226107782356140102) (lf 385035)) (node (lf 3557187619) (lf 8412724189696705167388) (lf 3557187619) (lf 3557187619)) (node (lf 1712209) (lf 9150612004428334268512) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 8560181039900245147660) (lf 2023669) (lf 2023669))) (node (node (lf 963870385950048390) (lf 1116991672695062580) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711622839) (lf 7822239241346715402292) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 1103512763743715396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 7674611227969055965204) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 126452897726536) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1116992771199664182) (lf 15235326147) (lf 15235326147)) (node (lf 6510338129) (lf 855758700152094728) (lf 6510338129) (lf 6510338129)) (node (lf 3473717) (lf 7674728322658879438870) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 7453376409769309945894) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 6715389547731715719196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634004080183119200394) (lf 1053967664244621384) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016101) (lf 8191020978444014092300) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695903) (lf 1116978477548142603) (lf 1695903) (lf 1695903)) (node (lf 1387139475112869924) (lf 6863008545114027376684) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1728595) (lf 1103483072902791176) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 7674521155976508391444) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261038684136964104) (lf 1008906378532012043) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 105015911211163) (lf 981883680853655604) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275482) (lf 8559919828922833928200) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326231) (lf 8560145015501272629268) (lf 3326231) (lf 3326231))) (node (node (lf 11476967587) (lf 1035940071326973963) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 9150566945342316298294) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 6272640657369000624136) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 909811792090497050) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 3473779) (lf 8191264189316566958122) (lf 1368199)) (node (lf 103915460010125) (lf 8264961085922410414108) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 9150611993433217990732) (lf 121509793849541) (lf 121509793849541)) (node (lf 129207784521898) (lf 7010456379322219577356) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 12013707411) (lf 1008900883859898412) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 1008900880974020652) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 1103475377126588436) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121032761) (lf 8559982885914686996500) (lf 8121032761) (lf 8121032761))) (node (node (lf 8043618172539877081226) (lf 954865384912748602) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12684992669) (lf 8486466143189543338036) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 8781316786604770230280) (lf 14832853205) (lf 14832853205)) (node (lf 3211553) (lf 8560289130689348747284) (lf 3211553) (lf 3211553))) (node (node (lf 11611185285) (lf 1117009263874179083) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 1053944574500208698) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 8191120055436793167880) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293515) (lf 7453340374375221149722) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 936856480001851424) (lf 1106053)) (node (lf 15637880999) (lf 1117012563415990362) (lf 15637880999) (lf 15637880999)) (node (lf 44535120437257) (lf 1008918473160097864) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526599) (lf 8191237149027105013768) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887797121270128132100) (lf 136348502523915) (lf 8781541992974418231352) (lf 9887797121270128132100)) (node (lf 12819226791) (lf 8265060165114212745244) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 8634112172065223917654) (lf 7449731143) (lf 7449731143)) (node (lf 15973810384) (lf 7305676342096147333132) (lf 15973810384) (lf 15973810384))) (node (node (lf 954862087049461892) (lf 981883683873701940) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 9150566939844758159404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430134471) (lf 1103490771363348516) (lf 14430134471) (lf 14430134471)) (node (lf 3187075) (lf 6272640663966070390804) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 116557292929096) (lf 1302559) (lf 1302559)) (node (lf 1556664) (lf 8264979114614571089974) (lf 1556664) (lf 1556664)) (node (lf 123710025195679) (lf 7010456377123196321800) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457325) (lf 8560036930209727168534) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3375461) (lf 7453340379872779288612) (lf 1089541)) (node (lf 58827831894059) (lf 1117018060974129252) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233316286277107722) (lf 1053959967663112264) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66527500755017) (lf 5682263784414951669772) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187979) (lf 963856091493089308) (lf 1187979) (lf 1187979)) (node (lf 3959840787) (lf 8634103132980131954716) (lf 3959840787) (lf 3959840787)) (node (lf 12396644407632502292552) (lf 8634112179761805312100) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2023651) (lf 8781695091172493295628) (lf 2023651) (lf 2023651))) (node (node (lf 1543675913) (lf 837769595577647158) (lf 1543675913) (lf 1543675913)) (node (lf 1531963) (lf 8486322028001467220020) (lf 1531963) (lf 1531963)) (node (lf 16711950549) (lf 1103509465343000646) (lf 16711950549) (lf 16711950549)) (node (lf 3195149) (lf 891794094777827348) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 136347495497735) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 9150503894947532996662) (lf 14161633475) (lf 14161633475)) (node (lf 15101321437) (lf 936823494652723208) (lf 15101321437) (lf 15101321437)) (node (lf 3408183) (lf 7674737329858134196246) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 3457387) (lf 909820588183650346) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 8486276978811053899804) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 1117021358502264904) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098570) (lf 675616912067182604) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14026940557) (lf 837764092583575563) (lf 14026940557) (lf 14026940557)) (node (lf 1387139475112755220) (lf 8043600165833586163756) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 5839151171) (lf 1103492968507588616) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 693635708623208468) (lf 7986798647) (lf 7986798647))) (node (node (lf 85231410240267290920763402) (lf 1053942375476805639) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844155546) (lf 1053941275965325364) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610379350219) (lf 6051198663690790535176) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162395) (lf 8191237155624174780436) (lf 3162395) (lf 3162395))) (node (node (lf 12013887651) (lf 1117004867103031372) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 8486529194683838267446) (lf 125908377182341) (lf 125908377182341)) (node (lf 8634112179769926238370) (lf 7231871349203642138632) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162439) (lf 6272640667264605274138) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188989884648439812) (lf 3375481) (lf 1044936275599491120) (lf 1188989884648439812)) (node (lf 846771849111306380) (lf 9150404801462079504412) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 8265105231896812109908) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503516619794991923246) (lf 8559982881516640485388) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161207443) (lf 1053936880133685292) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1116987273641525292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 186922681532436) (lf 1103489670777962516) (lf 186922681532436) (lf 186922681532436)) (node (lf 1121531563521933496) (lf 765693303332274196) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15944730714125) (lf 981886982408585274) (lf 15944730714125) (lf 15944730714125)) (node (lf 1432179320012783646) (lf 8412697181293080428596) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15101305037) (lf 6124994647185017716744) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 6789095455934860443670) (lf 3178789) (lf 3178789))) (node (node (lf 125906229502117) (lf 981902375839809622) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 9150503897146556252218) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1099005867796758692) (lf 909801896485978120) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3440973) (lf 8560181047596826542106) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 936857579513495584) (lf 1597573)) (node (lf 15637717129) (lf 1026943869671735392) (lf 15637717129) (lf 15637717129)) (node (lf 12101424440460528091144) (lf 1117004865827602504) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 135805726941351) (lf 7674737322161552801800) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479126669) (lf 810733704162213916) (lf 8560226100085774745656) (lf 112710479126669)) (node (lf 167129056133164) (lf 8412670146501176623132) (lf 167129056133164) (lf 167129056133164)) (node (lf 14966989007) (lf 8486511200076538052698) (lf 14966989007) (lf 14966989007)) (node (lf 1900752) (lf 1044912086343614476) (lf 1900752) (lf 1900752))) (node (node (lf 3691175955) (lf 1008905281906409524) (lf 3691175955) (lf 3691175955)) (node (lf 3825655861) (lf 9150593961442522431532) (lf 3825655861) (lf 3825655861)) (node (lf 14967038103) (lf 134703462531120) (lf 14967038103) (lf 14967038103)) (node (lf 3293443) (lf 7453232284685629177876) (lf 3293443) (lf 3293443))) (node (node (lf 6375612447) (lf 119855827861576) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 918834384642572342) (lf 5033730115) (lf 5033730115)) (node (lf 14967070935) (lf 7674539163777948139528) (lf 14967070935) (lf 14967070935)) (node (lf 3211569) (lf 7231952421693516349462) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 7231889380094826070054) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 1053968765970890854) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206509478091) (lf 1035947767908483144) (lf 129206509478091) (lf 129206509478091)) (node (lf 1621361843598295112) (lf 6272559594774731063308) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1695889) (lf 1008892084880637963) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 9150638988642703196188) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573325) (lf 1103458883646619656) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 6124994653782087483412) (lf 1859763) (lf 1859763))) (node (node (lf 3825393673) (lf 918834388870463542) (lf 3825393673) (lf 3825393673)) (node (lf 1414164371814563866) (lf 7822257255745224917044) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16644751572) (lf 630578716770140168) (lf 16644751572) (lf 16644751572)) (node (lf 3162383) (lf 7305739396888977145876) (lf 3162383) (lf 3162383))) (node (node (lf 1297089471455674396) (lf 954875280248963148) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 55530505150531) (lf 9150539923744552026166) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709958095056) (lf 6125057697579801018376) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440955) (lf 738675003700281370) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 8560145027595900534826) (lf 13221798021)) (node (lf 24741897609229) (lf 810733699665920028) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104516) (lf 8486466156383682871372) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13355938164155175485482) (lf 7305586270103599759372) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1543675923) (lf 954857688062918700) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 837764093523214380) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698586323) (lf 1103512759717183496) (lf 14698586323) (lf 14698586323)) (node (lf 16712130775) (lf 693635709696950292) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407060603027) (lf 1116992772206690358) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107381) (lf 8633995059783214399540) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 6789068426640514777096) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 7674737328758622568468) (lf 3293467) (lf 3293467))) (node (node (lf 29140078338053) (lf 981901276328181844) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276495052932) (lf 9150639002936354357302) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1603338648727339076) (lf 8191102041038283653128) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3293511) (lf 7453250302382673575962) (lf 3293511) (lf 3293511)))) (node (node (node (lf 221195) (lf 3473785) (lf 936856480001851440) (lf 221195)) (node (lf 3288719399) (lf 8486340029205837201436) (lf 3288719399) (lf 3288719399)) (node (lf 990906280989769868) (lf 8486511196778003169364) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1958123) (lf 882782497342226444) (lf 1958123) (lf 1958123))) (node (node (lf 1220629) (lf 1116987274916986924) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 9150503889449974857772) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803989) (lf 1103509461987557396) (lf 14832803989) (lf 14832803989)) (node (lf 16376365244) (lf 882786895388737556) (lf 16376365244) (lf 16376365244))) (node (node (lf 1279038238836817932) (lf 1026922976333217803) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325087) (lf 8412724202890844700724) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 7010438362724686807048) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 765694402843901974) (lf 3211559) (lf 3211559))) (node (node (lf 10846928735012479320070) (lf 1035945571368353878) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 963883583311200390) (lf 9150566947541339553850) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731273252903) (lf 7453313342881852227592) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211601) (lf 828755793682972704) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p33934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x480c3c25247a48e3e541759044a48f0bc41748fa28fe31f443f84757910a1d5a922d171046a43fa8ead1d50481431e04490c6a487014c86c524184b645ba91fc26122dd080603382008e8b1d1405a523d82e2055a91dc49f01a546de8db80968f9747a43e55239a3061cb225cc0b509721cfa91bd1870fb148d614091c4a46708741c85199a33202d2916c28522e11fa644387e888a3022c22850fb80c602d439f88850e5a01dc00291748fb716bc2c547d7a1f61f5a3a1c0b50e7e1d0c44288750e5a1f6c91683f288ab022c22a5229834601fc9145231893e1a6a917c063245b001c03b522b8a0a466a914c0e505e2466a913c4af0d3548963028746a44700e404b4747816a1d1c41788630cf146c624791b0a43f121c03183a3243d4886031921f88220fd290ec4950bfe46c225cc8850ffa12e23d2c82f0f4a0a9290dc4c901a51d263a480b4a43302d439f88850e5a01da90bc5b121c946c620980632361485612d829ea4271cfc05a472f8e5e21d43d082a486ef0ce41bb5175a2ea0802435c88910d61ab2908c1cf04f147ce8f98784a41f09fc152520d86720dd28ccd19904051f3643087cca2fb005405a917d0e31482e417878ea30b02248c2520980da06d428f812ca40b068c03f9204a40f03ac8eb47e18fa21f82902c37502ae1f3c901c82f0ebd458e8b191e4a36f46dc05a52018e8202d28bfc339016a45fc0ab50e5816a12f4872873ea3ff021c06e816ca3fb13542c1854e8477020411d47bd91121ef28fdc37110bd47e6430878c8e7b200c3e8873ca3ef024c8fac78f23e720bc39d516da2da06fa40ec889103921ee43e887aa3e31d1c05a48079112201a8f7c2ad05a147b6156833ca3d70a5434c51bfa37e45c28f4c8750f0245c28f3c1c704821e24443879f0549479615682ce8efb0c741cc47178e2e1df28f1c32d0721478602680d523bf01ac03c51dd8942034a8edc0d5232547660aa885ea3af01b40d982ff0255217e156885ea3ab02d48be8788a3a706dc06951d190ea1e028e7c8750e5d466e03280b5233604a242fc2cf22b60cf23ddc88b0f751c763c0871d10be19da8e6c2832389472e11e91c98f12467c1504737910e1cda8d4c06d093a46a28e3c5e122f31ab48bc8836a38b02d439f87178e2e470e3ce82a4a383015c05251bf847a1dfc8dec8870f1146668cc8780a357019c8d551bb833205d48dcc0b5012a46de39f88850e6946d613082a0a327021402680a48e4b1f8405a87250e911c863be87850e2e1c8439687df232546ce3a180b4a36302d439f87430e2e1c7439687db2327464c03b51af90ea1f6a8d6c785105e1f7a8d5c1c7040146a62918404a34f0e8c28483faa34b024c8d1c29f23431cdc8cfc8870f3d4676045849b01a51d2e43a874aa3371d2c8ccc8750e85465e15191958e421e928c9c00707e946461098698a31f02d439f87170f3a463614182a4a31721843ae517ba2f61df287ec29f21fa07fa8c4c8850ef9461e4438758a30b073c12b5183910a1f5a8c0c0b522ff1d648bec8870e811fb63ae88610fd945b605a916d0ed905ae043816a8e9b1d344308782a2f722143965179911621a28b9c08922e543be04590eea2ef1c843c248539112214a8bac785016a1c843a351738526094a8b8c1c703fd45be14f80b50f3a45b6442873ea2d7140408b510183e644020b7c08702dd45a6342870aa2b7456c3dd511986d244628b3c09f090545960aa817aa2c721e43d5c8890f55457e365915ea2c31b541f7850ca2bf0ae4171515d83a600d23dac88b0f69456e44587a8a2b3134c27951578ae21bfa8aac12705ed21b643686aca2a7132434d51518eca202643e88089037206c4458760a29f03ec07c86c2a29b049c393c54f103a1c9c409850ea2970cd48a4c6db0eab1b1432886f68e531ca43aa472b8e56206c2a651478a9e0cf48a2c823106a1f0a8a1c4f10a9a4506402913f9116206a89ec155068144ee3838394a273153c89bc6ad103e21f44365135900a20464458810a26716ec34f513186aa0d5c1618250a25f0b44896c7b10e522034279512b86ba44a619a8398a24f4474361512585a2448e3b287ad90fa1eb2890c35d0729447e26a854ea23b00bc01885d6a23315fc88c511b83b20a541285119813e064288bc6d9024e143a88ac6b12195444e1b486fea2230a4c127510f85220942886c57b07a211f2885c571088a11f2884c4d109e1441e00d803107b544161aa83590112073c149825084d3073c134824e8a4f0e041aa40fd8a52149c07e42d985b203bc08850e38762438a881c08b09460ec422a51018d960cc41b282e0a1ff0a8487ec77d21f722143ce50f986c20d623e3c8850f8d43de1b386fea1eb01c420086e907fd1f763ee88610e9943ce06280cb0069074e0e881d30d8543c603884a307fd43be2528454a1db12b406950eb8aee11fa874c4870975209e4428826a1cf15dc24150e5910a1ff2871c08b09461132870c5b90dfd435e04583ab21ad437e24e90dd80e20ea420050db80d6127420050d980d6036403c50d788d2126c22650d5893a0ffa869c6b321a315fc867c36f0dfd433635990cb86d243262bf86fea18f0a5412950c583aa093a861c8791073222441c50c18aee1bfa85fc42d0aa542f607d8168a1770754148820ca173160c85bc4d50a9942d625a83ef0839) (ReplayFast.packedGroup 6 0x1f4c3e247b38fa61eca3cdc7d30f351dae3e9876a904720d44114819906a2062406c83510191fee41a87fa8fcb20d43f24769906a1da242bc86710ad212643388488ff3219c3fc47e390ce1f8a41ec86710791c8e445872290a3222c42848439116210a3e8c7d110c9213e3e8884e90631f4441848038fa2200a417c82f10c52136417884c8e272184389482d90c220b238cc8870e311f5644387d48ef3221c3bc4713911a1c4a356c8730d5921be43886ac90d321bc356472390d21ab200ac72300291c7e38f80148e371c6c00a47198e32005238ac7150029431619c81a3050e0dd285ec2930cfe0e0412b50bb80ce48b2831c19920c5413e044911a9a430224887479f8112444216cc05b05b109a604482688f1f01c486a444d81161132056c085015902a604280a88be71b1c2f9444f8116113a229c08b08a50836037820c84af022412b424f8112093a128c08904a1094e04482528f130224862425581120952200c071080104ae036812a826301b4098413380da04ca053c085014d029604280a481570214055412f80da04ba096c06d025917c636385f08bef1b1c2fb45f58d8e17d2281c6c90a050b8e36582e285cb1b2c17242e18d960b8237bc6c50ded1e0604390bc82d3021c0b44167810e059a0b6c08702d9100e0388402880b01c420243ff80e20ffa3afc3b121e11d6603790ba8e8309bc37f43bb85364772151c27d016b02048e540798f3e01e4824907b20223fbc0cc905d00fe1d6470681411e9603ac692806d025604bc0da90a3016a096412d9037028e0eec84340b5838e09fc033823d0f12221c3a080b5092a0a8a3acd05d20f61d648f483968eb33fbc0e3807f21f90a8e29190a080f31e7c03c875905463f94690904320ae3a7403f81a305160ce40e382410f161e3c43a882f0f021d7c8b89075200a05d483191f71e72096412f83bb20690a8e140904f1fb239d47ef807d04ba071c151504f850201fc8b5904f1bda346c74c9001007205d40a091a51e5a09641309033028e416c1ddc2df00b603ac036812b025e030429185190a4a045c0e9850103f200d42e683baa2d701fc14090411bb63ff4747833902ea00e412e91be8e7f125405a91750e7e1d0444288870e5a1c6403b83e900291d6603c879f0eb23f946fb904320ae01fc0d1833900c60a2c0e382410f121e3c443882f0e821d7c80280b520c63ce4075806d025604bc0da9083092a148c840506380fe03840b981568eb301e43cf87591fbe41046f6807f0346019c800814120c63cb2836c5d30069418e0758055050201b4095812f0176051c82d906d007a00fc819906305be45aa8e4c21d20e141b604285230a3e41a48378495016a45bc39f8259110a02a4396807708221034836847720c53fee3d7879790ce1e5a3acc0790f3e01b43ac8067209e36747e781411dd203ac095812f036a3fec0ce80810502471424a85231fe9414e14082a4a09f0a048f3475981020a040368ddb1fb23ff40d1833902823c7c075812b025e02ec0da9053209e221c3ac878904824704007923ca09f018c3a080b5092a148c827517180ce47e20c6c36704e101e63cf80791fca410c82b807f0672019c14581c704821e2c43a87810f1a3a74802817523ee097c81a821b22e20ba483a40798f3e0a048e492031fbe01fc800878d1d3205d492c8079072d062e0c686fd0315496601b8051206609848d2407980da4964075812b017601e292cce991e5a01048008fdf02ea01fc8d28261249f086c819524785021c5a901c2810102071c3c692031cea0974151c2a30479480e0e3808105020ce412092030f1621d43c0806705020a8c8b8825d05d23a8a906d20d02ea05cc725520d9d0605dc7815203838e480c12e825b1d0f086c74352038502020419c82a3048147de040833904821e3c417873b23ee000c04951f985d245c28fbc08103460ce48fc8156a3930a048208fd90102068c19c8ffd0f1a3a3c12e8175047e1e3c417873b0ebe47223c6c06d0f19464e0409192a33f467c3c451bfa3ee08fa3cfd24f0f3e412483d905d1f5240448df813d210d46fe7f7807f237e47a612d821b206d46fe0e390fd84fe472a3cfc79f1fca410c82b8f9d00fe068c19c828b038e0bc490682408f3f0a048f0879f237e3e6c74c82f121fa40cc800813d0436416a87ec0670386098487e51bf850202040e391bf1ef2398419c9202a393024c00181568543097415051bf85e2071c04080670502472473a825d237d472617881c70102019c140833923d1464e8e4823e8f1b035402680788ebb3f647ca80e50346410419c80810502464c0b881570eba21843c68241038a40bc10d92472409464e06a82812326470412c91c8a49f493c7068fa90276404292bc5ef07b94956019803103f2443408c52538ffa12ea926c07f2499493e9278ddb24a23e528e0c081010a090411f81c504b24704817525182763ff2927c28b249e0bc47bc8f9d1f36479e03f833923cd493e9278d9d1ef204ec7e7479fa0823f64747828101020ce412e823f05471e24443879f05020a8a906c789110e1f24906440780e2101a927c28b00ce01fc9278339038e47a612091e90f15493e7cd924b1bd949360ad91f9a3f20902925c13b2001492633f870ea3f347e43ae520384ba472412047cf905e1f3a3e5c28b00ce068c3e5920c8f0b)) (q (ReplayFast.packedGroup 6 0x1e367ec878d208102d603c91e1016a37dc802878b828204ec79c92071f3902d68f08079016a37b43c58f2d240e492c7cd478b828240020c4c0d7031211e405340b5911a035c7c591e1204e1e2c6858d9d028202d4774478b911a035c8138f8b00f21e2c6818055240e04ec8248259014a061c0c490a09a07066406b81c704fa0204042814102763b3403682ff036604c428f85231ece3d7424a887d0c0a0eec7b5488da3c201e48138f79111a409c7c580791a061e2a7c9c51b07fd340e0e39087240e04ec68190fd1f26412412c90fea2230ea41ed50ff85be46fc82e50f180660f72843c1990176019c13e8081210e050409d8ecd05fe04c429185051eba12242088742a10f05047b2488da3c201e4813888d1ef336740a08ee9240e04ec7bc488da04e3e2c03c888d0f1541ee09d8ecc911b071c34f888d240e04ec87e821d1f2522360cc806704fa0204042814102763d94766806d05fe06cc098888d0a0a148c41a87491eba1cb43f0841100ee001c1f9502b8d8a1bfa813c73f1f9d409613f85fd21fe08027c5c78d1fb138b628481289c4f00bc0fc478b8e7e1e3403c878b01aa035c713819900ce09f404091c50916123471487071c591e2e03c878d0e7e1e2c7c58cd7221e46dc6e54f8b80aa477a446c4851eca122c2468f671ed606dc83d478b8332019c13e80810f1602ec06a80d71ace389c0b981351b0a0bfc09885230a3e387471484950b6245b23c5c1c704fa1e2c11e825904b622347c5478b810a06640e3806704fa02043c591bd2416474490081ff05ce421c6b381351b0a01b40d981310a3e45c471484991c59402e28f81309f17372c02b90f101491cfe3c681c7222245d43c681c704fa020403c873f1e06409c80591c101ae40949038f8b0342019c13e808120564712813c081038e1cfc7818067027e3e2c0d980eb025604b490482e70a46409c85d901d034a428e8bb90a2a38301e4040827d0f1a071c8ba873f1e06344405ad1bf01691cbe3978076816b01540e3827d014a096405a473f80ce038401d8137028a3e2c80582ff036604c4291851f203a409c0d2873ea36f46dc8dfc18703121bfa8dbc2df00ae4174053811b04de46c62bd86fea0571234245902b0e0e409a8d3c1d303f146968e78076a33312ac86e51938e461ea28bac78d038e44448f08db4a2e30a6c0698485095a47c40d28e28a2d720d4929511b8dca1c22888ce8305470974151510f838e43f613e825b0169223602680d50102223412c91db21e302a42bf8369031d428e24a91f0a143340c37f5087809a477a83dc29b01a541260e382a29f2b17bc1ef4819903221ba3c6cffd00f241246ed878d02823c7c903813b1f2941ce06b84770151417602a811b02220294056802f01ae44340fc50499ffa4784747888982ea097413e80811112001444650458086071481bc09323ea08f27f7c3af075a1b0a3e4c27d05491d7637285990e110dd63da87a8847f09f412d81c5016901e603c82e7047e1d743e4823f00f20b9c1ba905d20023fbc188905b206e051c6f650379d3240047ef81751d4e40cc81b827f248e080a81bc5f9043e41c42fe85ff20e641a42558d249fdf3a648008fdf02ea3a9c8198fef1bda04ec0a08f9b1e5a03ac02d82df0222045c817c57d20230da40c84fef9d3240047ef8fa982ea493c753c27f1a37010c1308888911701448ef4375847e071c13f87c900f20b9c1ba8e7504ba08f43c591d121750dd60e3827f06ea090411e833904ba3a9a3e4c23f00f20b9c3ae91e1047e01e43e48fdf20ba37b403f81a32002050479682e702763e6c075805520ba346c13f8085028e416c904906f1f5207fc0e19033111641a443691c89f531e0c3e683789a4b148c20247c9847e09fc8f0806700f20b9c04081c70f9238347f79011027606640a090bb1f523d2c3bf9177237a47c411e825b206e03ac02a8d25010a482485184952142222c0a39086911703ac036830305f60b7c08b84fb0d86074c1da80348f93071c13f82e721761dfc3c191bd0f9a090419c8fcf033a0de23aed07b1fca415c1438339038e09041bac78b063347440ff431186221aec18c423f9fb24124820904306720a1c11f8e8f04ba464a11fcfd92092068c8208287067201e417380850eba376c9288f9500da3ff41ba81410f923c7c8de805501d6090411f81c1001e071412c8035240a40bc0b891c1015a035c44582df0f1b051c822475da092410c3c6875ca1ab019c922488d84fa472a445c01f24a9222603e91a4910f01f491f488580fa46da43ec06722e921d6033919890e7013c8ef4871810646c2436c27f24391c86034872090cf0a2c91448658922469a431c4892441218603e922280ef018c03b415780fe055a0ffc06703fd025e03e8096847b020411e415980fe05620adc07f02b50fde03483f687eb01a41fa409380fa024a219c08308650fce03483f287f701a41fd43f980d20fe2102c0670409080e0338202825301940944431810610c221ac083086910de0418436812b01f404a409980fa0262120c081048110e60418438847f020411f485d90fa21b2423c87d108d205643e88148f7321f43dc475390fa1d4a41dc87d10751fd644487f48f2722243c9476391121d8a38dc8750e351dee43a877a906b22149094715910a1c523f3c88510b91f4e44287e68f8b) (ReplayFast.packedGroup 6 0xf1c1e089a8a52b116c22c8e46a52712ac384529184fe0a0c79243b58a360ed4384861708014a3e02d8116a51b1884106528b81120a4c06952899b1a19546c2519f86ce028413a423b84fa0a7c8cf823a847b09f40e2825b04794a1e24b85fb07e9468e13091a3012d4a160d680f302654a0e28d84a9080949be251926ea5033b4428d8ecaa4ff0d3c3cf527d8a620f6a93dc37b057e0d4a93cc5c30bc149de26884f29087210c41b51c78b86471a93ac5750dfd49ce2728564823703b40b341158236006c08a5271a2a205fa937c3b108010f8e2ef883b10a90f661ec801f07c549b606b80a8a4d70eac1ed52698d6e17ca933c64b146149963d982cea4c71114887526185760d6292fc8071072177c92ec6a709e1496e26f8502a4b30f44281525586ca07cc17243ad8d7a17cc2f8805f075a0f6a929c3650dfd49461b282e2a49f456c8f7524b849243e2923c5cb0cd149162b884450ac547e603f808323ee134c511c81f101213ca4c1c10d0a0523ce2e785cd0069225626f85628aab47e44c18555112a23cc4104895912a288c2dc869a930747e42aa88250f8a260c38751f98aaa208442b91f894270d8437f49fd898a16fa4f4c6890d0e034c4e7c4cb0b7d1fce34480d28aab2254511855513d247e4387869b139e1fcc3dd898293d3225451189e90aaa21643fd85bf139f020c03e84af098a118c4e7455580fe020c2c085950b32284c4fe84d50aa948fe083817ea47b1e6c1325223868a1bfa4f4c07f010615b42ba8a1323ee27a2521c7bb0ec128f6124866a9463172c2f9498380fe02041b8833f0702260a464c24906a52256911889500f601fc041807d0102232451e867f0e121c2c2c08371036e0e041c38983067e1f043e188f31046154450985a30ab2155c0698e75124f035c34d48c98e22290c362807f010228c442d87c511921bfc1ae83651306249c91cc2ad068123265188859104601fc041923d13d247dc50985730ae2232491c89ce94631c4452191f9245228c43258698a47b488c03f8083010215bc2bd857d1426273c464923923f21974384870b0d4e1aa42c083710702451c4c1523980fe020c03e885b10b21dac3fd817d0b66118a916c1cf04a148a604180812425488e36d87111485488643d885491e7215c44a807b11e61b143578a430e22288c8fc87090e1606dc1c3921d8d36480e24f84cb01a547e6041808123f123ce90190f711e5484e2e2865ca407020403e879704ca215c3fc8083240612bc23189cf098a288c3888a430db61bfc1b2892703c228c4903c64b240b0cd437b52038106020434d91f98ce6196c33f8a3ca3ef134c2a951f580ce1f7c8d791772366002c10051e98106124c41a51e78ae215a28eac3a907fd472e02c80a6a393114422a83ab21cd47061fa923900ed46fe01f841900ed46de2e88668a2ff15e40ca517b809a029a8bac0870b361654069802302d11e060d680f302cd157e2af8780a2e31b94385510f89ca15b42c88562a1ff059c0b580fb0ac54286291812f21421e3a836c5d520d943f630b861d0d8543b62eb86c2a14715f437f50a185f60c0c84dc3b507661b0a843c7e107e54206040828722fd41d6040828706724752837c57708f941a68bd8200a0af3fbc1ed5049893a1002822c1170afa0642821c85d103e153281bc59b206b1a1c38450338c0a19da15cc2b905c1409e2548406a00b0ea4291878e9fb301b40d980d29f531b942cc870c9f47016c07582df02213e7634787089ef3172c2f84f6b8cfe19b279cc0d109993a1e2a2815a9bef0dbc13b488986fe034a39fc1b70e7d0a8e1ce83f2816b1a04069407980f202d41518fe520ea22246fb8147200922268219057038e01fc142907523c23a748028199028604f40ba8f391f3a22240759209036640d40969083043e148c84290810bfe125443e471d8e3a46aa1ddc1b300da0eea3c6c523025a00c41ff42a3816a01e43c682a320b63a1c6f6814720013a8e7f783de9d0f416c7ef807f04fe019c8008199028604f47968f9b01d606cc096812b2412148c173906f20d212548f8887522ee17fc0ff90710386087c8194e618036477a681c20100260fd2446c1f90c9a08aa39fc29b21d91cee2e5866e85471e340e382a3016a1cec73a8feb204e051c8f08d9c8e7702043c6827f00ce02d403c873f03321cec751813d0286398472581b301d604ac096920905ce148c75990bb21463ab239dc73f033202043c6827f00ce02d403c91e10e7605040a3813b1e823e8c0d980eb025604b490482e70a46426c85d90a321211e2e1d4851b09520ffa39dc199010209fc0338dff027a050c6c28d67036603ac095812d24120b9c2918e292176428c70e40b580f202d439d9057200a22343c58df6911b3a7482182851fca40140ba8889043640d2444c25f20891cee05a80790f1a2234681873b1112050409d8f2d240e3e6a6e5c2ad0675222613f81c7111200e47b548898282392c903813b1cc11cee39d8e991f5237b239dcf790e7622247ec473b9ef200dc0e3827f026a22246a68d6704ba05d48228045047a372c709920b05be140439d8117013200c422b83da911322247434fd99a9a361402092071acd3e2e75685ff1d693de60e3827f1ed63534743d10f1d0d3dae0ba825d206d22363c680b5111a340e7ef8e75038e0a8a446c73f2001))) (q (q (ReplayFast.packedGroup 6 0x39da95dc08b01121cec042802d00324aea97ec96f25be2304820d30325fe22b445d90412582232a820c0c3011602240158235085a416c7cd86ef05da41c49619040a5cf25bc95b4fd7846a030c044802b010e39649838fd69cb3030c04280890056024472c8e949cab39b472a82ed1cd14b8e96092c8a58f02447eacfd51caa1bbc1768e77258639a27f1c0c3011200ac04382351faf3f747ba86ef05da3f8c7eb92c38c8e083272cce5905da3a2410686ef0c8e3a6a8f4c36907313f264378fc5901a13c26d4c80d10dd237633e869891ab23544b78da911ba0c8496d88d291bb3f2444d87111f8a23727f5cefb1dc205d472148dd8e2223bc46e8fd502aa23a47f3c56d25fd3f560458085005a00640438e6d1fd611741ed8fe69f8b23bc7bbc577260536a646a896f25be4bc4474808706463f2444d81551eee049c47385311136021c47781bd1f8d25be96f831d066a3f544b78fc525ae235419892c323d215f46d451e991a60acc01480190112021c4718117020a0b443d487b10f6a203496391e909e54b0e19888d305660c7497188e325864b9a971cfc91b534bc4474833111a6021c44d8da90202055475c812711ce1c4429888eea587022c04384cf09a615a447452bb87be1202958c6c90dfd47a626988e70e224b0a7e4c9751f913bf69678efd06724b8a7edc83d0f5d3f164b792d711b13efe0f882729eff0aac08082d09ee70aac1684da980520064198811092df0cd47ea92df1b5225bc49b497586d2021404392fc92df1b4c18e808b005200640448331120a0aac76e8111114e040416887a90f622044406871112fa3dcc4b792f112f614c44ba812709aa143c7608ecd0a924c327b9c08b09e649dc2698975221e25ea6d4c3311b523b761b48fda8e8f124c3a34e7da3d2470a6d4c02900320cc408883351faa0c7496f808b0112021c73e88a3113e1b4c1598edd1b5208d419c88cb0e7623140f091e50f521ed417b82f50e22049c0fd88c1116e01e488788bb0a961c8c2e0866e9b5300a400c8111016e02246d48ef71d8204ec8ef8d5a9b5302dc00c80891ee63dfc09b91df1b513dce09a814123be35e276ec08b0112021c7b9873b119608d47ba8edd026a3f0a7b9c89f04b20064015808703f223140f08ed91f7e04d47b94e7d80520064198811125be021404392cf1f8a0cd47ea8331256200a400c8111259e08d4042833902aa39f41c792bb261e246a95dc08b010e4aec2b4856725e24c1450084cf0b0227b4979895ca61f0554014801902224b3c11a825901160214044802b25921cec08081f91422078477981751c754ac6014801902224b3c11a92df261e4b04958530f8052006408892cf010a021c7e2d30d1f8a395409a8e649f8b09740bc8fc4a61b02140438e3704ba3b7a971c085010e4b8c77e530b82f23dc2958d2c90ada4ac2984c37107294c1e456815513894c160458089010e15a42b386bd227619c2981c08b010a131423f53018b8a178297fc08b010e16542b352cf81124b3c97f817502ee3bda97fd2cf010a022471f81731cf14b2696488caa5fb15e40c852fb846a196297cc42d0a994b1e15992c6a5e3022c04392e98ade4ba2488d2f10206040448852f1913e041445852c78db2049c96382f6a5c33ae471a81751d754b1e76083391d71455636c91549fab0c744c789631faa4bc4468815514364be42b789f125c20acc08382d10f62203493b92c7140d4be64c78fd525e223440aa8a1b12c6022c04392bb0ace15a45038581099e137c97989f0a5ef1ec497ac80d24ed4bce36c81270206143c89a84f2a5e30da41988fdaa5df171411a92ed885a1972975c4d325cf041489752dd85a241163d9880e9fb702140148019010e3f6a7ead2dd11a20cc449992eb25ce3f5447f4fdba08a062a7eac08b010a02240438e6703c228ec39d8a4d046a39ac1308fda9ccf021404480871cce3f4c12e8fd4a5d70cc4499896305660c740458019011200ac0ed91e50f521eec1a092eb11fe07e411a873b14994bae1b492caa5d3137c2b452e7810a022413952e5846a10b47ef52dda5ba05c40428029003202240438331022224cc0808e371dbe097476e52e39f820bc475c8f7102f23952970c33112654b7e060802902554b7696b88fea5b70d941cc52d98b021c32307c60f0d853f0604280871f823b6c0bc8e68a5af0d9c96552d5846a0d0432c92d390ae1f02968c83d0bbd4b3e0428089010e39ac7e181791db94b3637e92cb810a022413a52c982aa2852963c08b010e4b16272859f0ad54b0e04588e9221e23ba960c08b01123daa958c711144d3f2638888ee9dfb02140438e6f9cde39f69588efd02ee39f2737ce6f1f914afe04280871f8e39b40bc8ee0a4a71b2c92952bd8e22230295dc08b010e13942b443758da60acc19082d106ea0bda95cc36907254ade37e8398a56b19fc34d52b38e2225f2737cee302f239ba958c17302ea3912957c6e50e194ab635086a70a194aae0eb81d90d854aa6936836f014d1c5603381c30e294a9e24983a30c0a0fea952c44f08aa4a8e2b89272a543020c2488834a53f0a2c0d591b2a53b06bc1a78166a537435c2b284fd0b7a150a94cc4ab08094a5e0e7824e87e303940d08065240246cc8cd871923a20fc410249c98b8a17924d4d28b01a6021c1ac4991935226441e289c89353) (ReplayFast.packedGroup 6 0x4c14988d04523dd0c6e037806d07160afc18d530f80e201b40358fa11bfa04ec804500d80da01ac9878fa51c0204ec806530f80da01ac9878d87027a36da987c147027e3e32986c07100de4c2e2e4862a90331b5440c9160a60f01bc0368385062144d62689305226a445a982c10524ed4c0e13f91f4a5ff09fc43e47218e42080297ec25704a20afc973c36106a94b8e291812ca5bf070c96dc28d04014b268798400a58f12ac20052c388e24afe1d5844ca56703840bb8158a4f71b9c385526b850646ca3f7c4330cee20bc3f75265814a02a492fc363219145a62a4815aa27301940d491f0a12f139c847c3b90d851c7630286550e3941fe0c1811aa0ef131c2df506986de06448bf906781da05ba832c4a70cc20ee4227482190ae2082830c8510f5141061ae927a8bb71ea43d987231106176c3784a9fa08204040828a9ea083298c0818b64a07f0acc0aa91389fc7153c40d817c9fc30d7437f4fdd8d0a3f4e371870885a70f1427b880b101e20f43d985e50d520b4a7e0c3c51f3317142ef4f758d461a948974eab8af216fa733c6e7070a1c32731c4e50ac649bc2974e5d878a497a277c6a709de179272cc191031e01540544a01888a12024fbc6350b86177c22f89df8ff620fa4c2c5f30be2017c93549698ff2119a1f1c5c507c6195a4a8c5c5106e214432b494b86de028c13a493f80b202b249bd08f1c0e103484b48e783b61782471c5c50bc209de932884083ef021404481f704ed23560f6827291634b5c03c48a3a0d201da03cc8a30056030c03c820d0b5f1a1434c4079914625bc03c893f131e24dc46c808b010a022411281db0b5e1cec0f989890d32241433982ab06420b3c3d788570d0a26142e38659116218dc4b445af92de01e449f898f126e236496f85ae91633a9412e9076914725bc03c893f131e24dc46c92df018600ac3268647041a16be959896913020214016801912ea3ddc453896b07ba02441e18e5c80f34b7c46a85af12ea228c29a807911ce226c04280290032021c29b811311c6040c09392e080f325bc29a897525be01e445b88b1119608d405b80290032022429b811323be049c7608f99028a35e2458c535116e02dc045802d00520064044873b118a14dc45881131156477c1ef8127078a3b246c081451f3d01e64b7894b12ea4b7c03c81550052006429b81131cc501e64b7894b0a6a25d496f808b0112021c4a88e67046a01e450085370116022439d92df010a00b400c83df13be15dc2b685bd13ee27140938e5893bf4aec96f80850052006408992ff13ee277c4e280910206049c71a4a018a6a022c0438a1514024bc42b685670ad227b42c084cf25e5399e01480191cce15d408992ce92a30dc44a5897512a1399e29a82b306761efc40492ff13ee14dc4ef8e55820649da451c5af12ea2354451896f11fe23447bb92df0186022c04280890056021c4eb80911cce08d45268fe71436055472a820d0ba21a2c3384e67810a02240438e6b02aa3f9c50d45af9146022c0428089127e23fc2d786c925e2286c73389d72582293411a842d1d3202444688ea186d2428a733d2f1143623fc0458019011200ac2bd8ea1149a1cec51d92b106d20d94468893303f205540f08e669d4323fc11a857b25e2286c36488ff0116021400c80890056021c37f848106d20d941e888d1126607e451d815503c23f4a2d7c8a3127e27c47508fc1145a23fc46a896f25be022c0428eab08fe15c42bf8a1b11a205542d78efda58229322d7c2b30112021c11a8fe11fba3dd42d782eb228d3aae4f888ff137a3bf47554fd786e23f5637191689d57022c04486991faa202c41e88571d56293439d866f0cfa28ec2e08a45078a18d42ef4eab8ce608d47554fd59f82022c04284f109e60ef41e280ff090228ec92a857f1266041c4684fc18116021c26784d323ce286a77ec8ff0186022c044802b0d2a19b45268235258626f44f880c5005a006404486470c9a29142008a3b07be0f1483390610c0a40fa750c8a3127e3a8447f4eab8cb2171c3428a449d43275c4f88a2d018a02dc042802d003202244de83db099a12d41e090651d56097483f4e8b8dbe1d5272ece5d1d420bb47454e63810e021472a8fc1257e0bb49858eb89cb3396473184591cb9396622d845d1f5d252e061802b041a252c4e0c6dd0ded2546014801907263bf41b281109297030c0158649041924fe4b7914891ab228c4b7914912c5228e4b788d50e2247a44e088a312a224fc7f3894a927f05540428089010e4b044ae82351cd602447bb893e93834b7c4b788d50e2227048f48e59118215d48204e59a5e21b248f48e590af63f5c9608fd49cb347a472c86fe9fab030c042802b010e4b244e880911fc539661b28e591faa4b045134fd581860214015808726063f5404892e31fc74c147364fd5a582274272cc089010e08d472c8fd51fc60c847ee9303260d3f8e981890c9fab28340aa8fe293834b7c4b788d50e2247a404580290032022404392e725fa27047ea92c1144e08d47f18155141a15a435986ff06ca046448f810706423ca27eac96f25be4bfc98192c1258e3f5496482351cb14b1e0448087260e4b1c4e882351fb94b1e19092db12193f5606180850056021c96349c181860214015808713c24c0c97f89c113be02440aa8fd4a60b3954377820d0c8e)) (q (ReplayFast.packedGroup 6 0x359c6a9856125850726035806f1ab209fc6ae40e780d6357c37a806f1ab2070c0e580e71aae20dc43b85ef0bc61bc451b40e9833621f2073c1cb03921c8a008c06b00de35640368d5100c222445018f5b074e0a2c17891b3233646bc00880e701d20fec30386031ea50e9e035862d1add0e968d991af07f600441d383a523360bcc7a94f5b8c0a0a348d991af07f600441d383a523360bcc1778f538de21c8c43b462d8e0e35820a7c06b0b5a12cc316914b029e35a4392c0cb01721334035806f1ab201b46a880711aca01842a185410af6496428284dd0a063554234819b1ace020c2478f530d2a35746b792910e4a4a9a7a9c06b00de35640388d651ada23342ff8a2f1481053e2d6914b0c5a053c035807119aa16b42a18f4789fe3d0601180170dfe494c9944f3d8ce63cde3188698829f33cc0a74e15881638523a9c0cb0172008c00b84cd1e4a1b242bd8e80829f452c259862d029e01bc036806b1c02374c6be87530336150c2a08e050a02141434a8dfb1c0e37cc1ce84970c0a4c0c1fd475380d618b40378dd32296009c00b840b0bfe37ec280853907be4d449a6414f8b6a20cc3a9814e9e6b17242f94a2f8c6e18e45174f2b83b601bc03582229e4b008c00b811702263c7e36590c89e3b09fc03091f122ee047c0ff4cf3a2963c72316c62d229633cc78ec54309fe1b2478bc023002e3a0699586fe8c5b3a043168413119a452c9a68f03a6423c22316ce810966452c06580b900e23d7c7b184cd08323d4431688cd269918b631a8637146e0f442a146298c5a1adc3144e8199e612cc8a580cb017201c47818f5f099a01c47af8f371d02076c3888f170dfa11e4724827904c223ea78bc0710e2233e437f864d06ce494c9a54e8180e23a02781ccf30966103447a87ef1eaa3bdc27e8f031e2e3c5610e8f149e2f452c87b871106624d2a781c06f1e42452c2ec83d10bde3c5401e81c31e0609640f2877b0f423cec13f829e9e0702e400b80a91c9a3c0c1308f3a9e071c4447d4ef7a296150a47ac027002e1b2436383df19ed1fbe06580b9099a1a5447a8f5b1e6a3bdc3f78f5308d63f823f7c06f1e3a1814146849700da3b2406580b9099a115c06480c700c2008c012808307461fbc32986551e56094412c836122de1bfc8ab81a10afe05a47724ef780de3c747ad8605051a125c22b80c9004a3bdc7a983a30fde194c32a82571e553bde0378f1d1e6a3d6c146845701920094235846d0dfe391c1b3824f1e5609748d591f310c123d622b846908ee11d437f835d11ea0d9c77b48f580de3c6471e836700de3c9478f80c9004a093c3368f1704ba195447a4ef780da3bdc76a813b1e153bde0368ef720f63c0a77bc605051a125c064806d004a0e8c3f786530caa0944760813b1ded33ce25980cb019202e4038806f004a401c7a18f3f19e63c6c266840d0826115c79e8f4508d211d434a8f410dfe3d1c24783a3051a18143f786530caa3ca412b836104a1401e8a5806d261e10342a185011f3f3e7c09d90069f2b009c00b8f94a0ff00341fd4fcd830e0292789c0c70046005c0c1907f06be0462740c21d1e2539ce7398fcd02ee3a02739c17902e639ca259c4b31b33452c2a044b38b66105c259914b00e201b49408d9926b33eb409d9014a6af1b1c37f52818b6612cc0369355028204ec940535580e201b47c481371e01496626e857b24b14d4632086e926194c762228668a44b01bc038806b1bb20a341458e250e0e382a2d9c071096601ac2d98db29c13070c97f44b38966452c035840f0822102470c93451b3235b409a93429b3314042a148cd8dc64c72259c409082212cc8a580cb018e01ac01188cd1bf6385c669854326a216ac2828e091b3205a40b7857d06c61bfa704c06b00da36040378dd700c201fc0d088671c121c1c70d828d24494d460358cd300da36040378dd72296137c2b785030a8214149a88d9910ce38249a9c38f0dfd4d460358cd30046005c37f82dd030604429a7c0c7004605a492f816e919b009c00b88cd0c9a0f7a9a6c7111481233627e85010822452c466534b91f624bc0f08a36919b1b2437f80c7017201ac01180171fc20d9c1b480a502ce23346c7cd8f1aaa34e40ba8d529b1f4d2c69f81771b1d4d2e0bc81731a79233638888cca69309fc6f9534780e201ac6b6840f1ac94706009800523814d16038806d00d6362c2078d82a68701c40358dbb081e36ca9a0c6db0ded4cfe2e185dea67b0d9c1cc533b80e24cec20884171ea14cee038806b267335942048d62a65b01b4035932c823f048c08f917ca66f1b8499ac32f0ded464e8c982cea66309dc93c532d924a4cb499893339abe04f46a8533180da01ac0a1932f826a35f2996c06d124a01ac6b98d55027236b27c1c023002e044c1b68116924b24940a3813b02823b12492c1451df604fc75d4145826e05147c147cb80da01ac6a8806f1ab203240638023004a0d9c1ae8369071e093c0b38d611ab6354c17887ca8e9b08143a68128918f249486488c6a2af032c05c915709994cae16e932986d20442993c3350ea94c9609b813b1e0d36e6036806b1b1236e409a8d6aa6471b8437b532180e201bc036813b02823afc76585ff1da54c7e09d81411d9d4c76038806f0d0a18b298dc35f0dfd43261b690c8a6330e0489053178ae61bfa98ac1052627) (ReplayFast.packedGroup 6 0x6a44308e4d08e207f67b283a31e76020c13f8061236601d48d78f1d07f6003c0fe919a90c303a41de87ef08ae3cec01c806f1e4201841f68f148fb323ac22b849500da3db4769846908ee06a47b48e5107461f6478183fa8fb3020c0378f230192018401287d9235e1fa439b91b308662184142865304b2094479848eb80d6115c24a80c700de01b403080231ad235446ac88eb08ea11a423b81a91ace0e8c48b8d6d0bfe21943ec87e9086215142a48d5305c206540b4491780d601bc6ac80610d2a35bc6ae92a7235e49aa489c01103ba12540358411122616c46aa491380d623ac0e4806d1aa206a422b806122d523ae03e80831a7211c46b3460f838607fa237c07100da1af435b852e83bb0774280860e8397072c6b242e1818e008c0b7836302d108a607483bd002201c4013801705c211bc47583db07be11a44898f3f04523c4c37f422980d601c4848858100de3fa42b3854913b6193411481db03e613dc48b880f0f660b5a489c46f11d60044489806b004e005c1ed84691bfe24bc7028f951e563712497c06b00da35f40d4806f1ba6125403085ff10ca4c0c6f94913804e005c47583db0636104c2378027002e23ac1ed847708ae0044037806d00c23b1478d8e431e8a06a401c8f951e220fb479948eb8a023bec0368ec500d604ec6af446f80e201ac23785011abe3cfc2088f4288df4034987806b0822183c6af42e181d200440388027002e13f41ed857708ea15c4237934f11d60b8484990911fd2152450485b1201123ae0358027002e13f41ed80e90ae24d3c23784750aee38046ff8d950a9228242d88dac85c3009c00b84fd07b603a42b8934f08de15fc23a86fd00221604038806d004610442098f431f4a42647f6909f023214242a48f9505c227cc36086bb0a5d225e10e80431aad224669984171a4d2216011801706d60dbc0884867838e21f238fcfdb0bcd18b614291aa8c1f009c00b860e8c0f15dc1ed45e386c2059a1f6c27f038609841f645b78172005c7e643ed910a025c1f6873923a20802286c36704f1135e064806b004a096412784d71a82096c6a244d784ba09846e043a784be3792074c027002e1b2436383de80230e9c00885e301d216ec2de806b19b63d0218dc5011e4903a62f1801100d6009c00b80e9063638bc204862d1c2d0c6e00883a70bc603a42db831b081201ac0138017112618b46fd43a18046005c36586c9022d0c6e1d385b70022178c0358023002e33647408e0085df26444df83c313c503a62f1801100e201ac01380171c3e03a420a862d1c2103a617788eb0bc601ac0388dfd1c461bd41d38e211b6600440378dd900da360c06380230a0a14fc28092251c220e8426b8897142e24bc09384d512be1b9c18d816f1316366c8f782ad0f5e1ea442b87bb10224ab48b08a410a1a19cc246870b01d20dc40e3833a8a1b01c40358e250e0e1a2c7058a490672196226bc6d10de221e443b87ab1022143426a8917024e47bc4a3897708431b9c18d43a180d601c471080c7244a01b46c1819b00de37646fe80c90172018408782df22ea37246cd804b038601fc07283a10da21bc443f88771092204428684d70e361c7c8d99177024e123410292ad0c110e86093832712bd0bbe2f1806b00e237f471186f5074e38842db801119aa0bbc50182f38a62181a177c8eb0bc601ac0388dfd074e3884008806f1bb201b46c1806110ce0bcc17782f10de2382c43c887f0f561f8c21085991122489438387051c4a12344a1886b0742244c16f8dc90096070c08f4913922647bc1c08970928701c403785c10c0218bc4fd486780d601c46d9806d1b06066c4338e0b00d601c40368d83018e008c2cc92250e0e1c1444889431c4a0c6c246816f233603946cd486780d601c40378dd900da360c06480c7004600941b88599128649ec373831b12e205bc6cd88670672121c6f58e1d0cca095a475c5e300d601c41d385951c41178e1d3807100da178c20b840d11d601c403685bb1f7204ec81048eb9f6e04ec80f45e3874e178c00848938046005c44986c91d01224e01180171f06045c36586fe8e4b405420890168c5b1404307cf2507b5181e7c186fe8bc7009c01180170bc614041ef83db022e044c36390c88bc701c403685e308224d622f1c51d0b763ec409d90188a3b3ebc09d90168a2b04ec80d450b9c0a102c6fd43a7874e3bda283c36f11d50e9e00881df89fe1b247a0401180220776038806b1aca01b40e5cecb029f04ec78040e78c9a0f72008c14f0022104420980e71eda3dbc2dd88cd1e062882073c011081a072c07388f50fdd039e208806d01cd072e008841100da072c9928ed0839701b42dd80e7a63e3c12008d14b002201ac6b5814f0a0a01ac0378d5900da35446608d5f004e005c28a851d01ce16442db85bb1ad24cec244927d269e1bfc6a98867071e3582073c06b00da35446af8061112628a43928d69268e122420781c9039647c48ca80e707d2357410e8d57112601841968331053e253448e81dd03be047a1d2c5ef1aad039e44980e71441072e036806b1aa2066c6aa40e780d607240378d5900da354466080611eb60e946b782a90c1d00460358d6b1b3201ac0378d5900da35446af80cb1aaa066c2dd8d6926764d1c244840f08121bd400883ef0a0e142c07381c901d201f4041807f1a72)))) (q (q (q (ReplayFast.packedGroup 6 0x9c00881870082037c00b83dd0bb201f4208806f00d6369c9a185ef1b4a36ac0e1827f04c207943bb91890e2a0fa41004123838609fc04b83ed0e72048c18c48918ac205a2442c5bd0dfd1fbe10e8da484d30d0c134475380de01ac03087e90e3210cc32987530fde071c0e28dbe8fdf01bc0358dcf038637023a9c0c9004a09b4128472580fe01f404080c9018e01ac01180250e4a34f46a28349049e0dbc0b3472580fe020c05c806b002e0614954846d1b3916de07485b68e3b004407f932c8b6f032c05c801708ee133495481dd0dfd11ee013801708f616da303c2610125178e20c8d26830f00442f180ff26aa061a2f1c0110282061a137c5ad04dd16de27e83da8a2b15c423f450b84de22f20c2c0c70172008c00b81850bc6029227fc4790dfd12ce26292a884df16c4259422982f202520eec027002e15d4303418780d601c4008806d0307360c09a8db2823f16f49a940e78be21af42814011819602e4038806b0022039c0ee811f030e1334114826f030635947a38f24830701bc036806b092a142c0c18dd71b0238640d485091bea0b762ff827f23ea0fec006801325fd060e285849504de032c05c84cd08ae01bc03580610046005c2058d6d1b7637846fc8f2504fe13fc37f82dd0e4a04446a7818300fa01148dd8da28a17032c05c84cd0dea33cc26bc5430a820b6e2bd84dd0a0508a6065811f0172061c26681dd01ce0044038806f00da01ac0308017199e357c6fe8dd31afa37ec24a850b035214241ce8695269224dc6f9860507f61f843f78d49031211b437f8dff0b6e1c741368de6830f0774073807100d6061c6fe8dfb081238020c3c0e703ba061c16d811f00221604038806d0dea08a21d3c07100d6077e6d88db7081236ca0c3c07100d6061c7088e1f082a388a0c3c3a71c321024718411f83ba039c008807100d6077c0c387531b6601ac6d8806b1b5601ac0368d730a1235542058dbb092a1454137858104fe1bfc10e872509ae047a3f7c07d04fe1d223a9c18703ba01ac6d6418783be0774073801100e201ac0cf8187199e357c6fe8dfb092a142c204839d1c0216f43a987ef1a921c9437f47ef80d6018403e93490e911d4e03580711bfa01b46be8509092a1f841fd86050d2a381a0c3c1dd01ce01c4035826f0a2a061c78b8d648e4b22142db418781ce077428a81868a3b01c403786e90c55072613f81c88a2b008c00b85bd0aea15e408982da830f004407381dd03be061c13786fe88df01b40358d8107e310246c343a7881e385216dc06b267635a2137c06b0046005c36586c9022e33020e4c2851bc9061e036806b04de061c0e48d5084df01ac2058d6303930b741b487ee830f1424064806b004a061c16d81c9043a35b46a787ef1f0622141b185311bf2093c472825d1be10726035826f0b6e08746b641878a12160437e85bf092a02e400b83a7255211b41f881c905ba061c3f741c9833e01ac03081c91aba359c041916e87e31bec06480b900d6005c01282590b6e49946ab8d5d049e096c6ad43a787e2032403580251aba37d46e18d4705ba1fbc442836308de093c1d343f18dfa01ac13f84d7023e224c6b1411f818e01ac0308023073a11bc1b7836106d61fbc0b38d571a72354c0e1804b00fa047c1f8446f91ca11bc29885f511be0f1447844d780d6135c1af83630fde355c1308d3883bf0774073801100e201bc036806b0046005c6ec8dd31aee35646eb85090812102c6ee8de10b7a077c16e8f83110a087408885310b6e0d8c47284d71ba1077e035806f19921bfa0eec1dd00e201b40ef85150b7a147439287528fdf008c00b81108ea704ec7d047258b7a01c4036889305e514760388023002e3c048048d0f1d0114560ee85150a3a01c46798f008a3b077403890088a2b077c0ee930f00e201b43a982f382763b2a0efc1df0832105c0ee80e700e2424c7af8891215e1bd47a08023002e13fc08985790a8508a62a182f30a81025e130809683bf077407381df04510c6e09d8fac845301c40368fad02761c920efc07101ce07748458f5103be1d4a0fec5c90be1077e07381dd00e216f47a88d271e81077611481df098a07720efc41308221034073806d0a2a077c0fe813b0ea63eba0fec753202d077e47a8f550fde3d620eec0e7081a077418d81fd0a3a1bd40ef853e87430e847a047cb85ce21d228ec40d01ce14560368f9e83fb103407381fd063701b4764813b1dfd07f60fe822885e713ec372852e8453104420680e700da14720fec3a1019602e426685bd05e50776209840d01ce01b428a8fb281cf01b40138017045207740fe83db0a02039c18d84131da604ec784431b804e005c1ed850109fa03a43e586fe81cf009c00b80e703fb0c6c0fe47d980da01ac0cf81a91ae507f60ee89130fb207f44758413098a3db2475c06b11d507f648987d900d607f4475c4c51ad107f6114801103ba244c4758509035212540378917125e11dc23881fd1e4124be09d8e38922f115c47581a9043a245c01c813b00de018477a83ed1de5245e09d8ef891d7115c0368ecf08ee38d475d819f1d8601b40358d510072104c769806f1d7e01841f68861843a3af23ecc91300d6077407483bd002201b43ec85091aa23b3c20987ef1da51f66489801103ba125411480e9077a01bc03688eb08261f643f78ecf1e42) (ReplayFast.packedGroup 6 0x2242114c04104511dde2bb92ba8e8f0a64946473986624952293c35d0a4d09a6149826883ef0dac0fb455f8362157a0c4c05503111cd6331904e8e330a443c445b38b661c6405447258c8e1002390c451089e137c1d585028e3b16dc4bf4719803a007c12880d1089d181e302846e8b6f01fc04092388b6702f405f82510066113a28ec34f0729143e256829501a5142e35d83528a0f078413244fda452078491e885a89670cd49a0447b870a49ea23ac0d7015511be8e087208887167c939443380b6046220acb53184e041c54743e999120f1c63943cb83860a2c0ff43a781aa45ea170c56d04df137c2b2426d87521e3a0f2c611258d078e0ea8d208097012c20a85dd079507762e984430cd1061e2bc90ce829b073410640e9849209c2071c28121c9037e02c80a480c3014c8ef40478c0a4b6a008c06d00d6037c0c380e3008e00446b980cb0172009c00b840d01d2018426683a707b613f437f4061881a10440a6806d1f1a01b423a8f86802300440a08060829b103407486fe80c3011c07180df030e004407f80cb017201b40358027002e053469d817900c213341d38d8707b6142c27e819480c3004406f806d00d6053469d8179008201f40378d771986011c071818701fe0324030802508ae08a439a87570fa606142858d8703ba11d42b8846b1b024d3c6c2839d1ae2123c21980e1033246ec0ab865303920cdc12b41dd80d601b466186fe830b15fc0ca414d80d6037c0368cc3008e038c0c3814d074e11ec37f414d80d601b466180cb017213fc266404781c6037c38e81870022032c05c806f00da01ac0308047077a1034024840b08de35dc6b9814d1b16133434a8d7b1b1a09fc24b860503ba06142368d711b0a06643a341dd80d601b40378d771af609fc6b98457029a1bf40308d3b090205e48dd81dd1ae21f6417085611b11011e38e80e300da01ac06f81870022032c06480b900de018401281e31aee35cc0a68d81008e361c26685b708ae11a469d8d85008205e424783a304521cd43ab87d3086210cc2a2865305c235c407081992376055c142833704ae35e2023c06b01be01b40378d770e3a061c0088489268a09bc10e8d75008e070c6bd827f03ca34ec0c2826d1ae20dbc0b988bc83cb09bc008817904c2141c28541e380da03fc20884b3082600ec03680cb017201bc266845703c616dc0a08f7d1f22395c10e8f8107d23dea0f1c06d02823e1a071c0df0e3a061c00880e303ca10340f1888501d301b40748d0083c716ec03681e30a1e06740cf838f1f55143e0368f8f03560e3c7c241e38826103401d85bb00da01bc03081411f0e3df47c88f8f0b6e125472b8f8100fa09fc90087370ef208747bd81c304c2181c08081e283cb038c2dd806d00d6037c0c38011198635cc6c487d9110a143c39281e51a75143e24a806d00d602e400b85b7255206146c0845708da35c41ce8d8501c205cc2a484310fda05620f2c06d00d6037c07185bb1b121f646b985ad002205e40f243e78a9236120f2c06b01be01b40378d77030e12540308d7b04fe45b20eec06b00da01bc6bb80611af609fc90087370c0e08746ba40e381be061c1d380e903ba43dc06f851d030e0e9c07481dd00da01ac6c3840f0e3a4d1437a80111af601bc6bb821d1aea070c37f814d008e09fc2448061004e005c1368d3b04c223ec07188e524fa14c422b83df012e176439c877b03c909b60a680b900da01ac0308017030a02a46b8847101c236146b983a3033245f20a6c0c900da01ac012808100fa01fc6bc8d3b1ae209b41a4824e81c709fc1f783e70da24bfc10086f10efe21dc440871910221ca4071814d033e143a28ec18701be01b400880ff082212ce98f8f8c874f01b4237840d08223eba06fc011026e037a091c57b0a05037e091801101be1c740c380ff017201ac00b81350b660e9c2de8cc51b561bfc259806b198a14723a9c6b30d5e14ba1d3c011024604d41d3451d8a3a34fa2d9c5b30ea615022d9c06b0dea16cc2058db08ea703fc06580b92296150c26e85030af613341d343ed8aee13142cc85be8247004409a8122853f16647ee41238e3a0fb414f81870246004238ac4d309e1048e07480df01fe032c05c806f00d6018409b8da71b6e16dc69f8dab00821474266845702451476035806f1b4e09fc03e88850b7636e40d484950a121c548cd43ed853e1c740c3801101fe032c05c806f00d60fb409b85b30a3a452c4668da71b6e17fc5208a2f07a2133429885bb13f614246dc451d81d2009c00b83df07b61d4c2e4930d0a3a1bcc29f475380de01ac2d987530bfe369a3a9c9e7020a040c4634715871e0bc46d745b380d636ea1f6c13500210c66262869e853f004409a81870822004438e806b06320fb49a18d3f1b560a7c22b84711b6a020c1d187ef030e1044035806f1b4e122400880df008e070c38a8f1d0ffa06a42d984ba853f01ac0378da704fe02e4013801707ba02a42ec85ef04b2369402381c303ca1dec3d0829e87db0c640c3871d0022077420880e9017201ac00b8d3f07da02a486780a687db1044035934307da011c3f743ed80d6104469f84711b6a0e8c22b80e92686077424480df010616b425d86ff0ffe08743a943198022061c38e8041082201bc035831908ae369c9a1821d1b5636941f4c27f2345048e09187ee8633)) (q (ReplayFast.packedGroup 6 0x1b648a65099a1321ea292cd00d08cd1c9e26a872693933f6c4e44dd3878e374a911c6d909aa488a395c72b106d495e6d484f485a7041416952558e4620dc980523d878a3f22912c2ab063e0414168483f85561b6442e47e58fca20fa911d1372171389e02d8e26a4030ef42f251f38b8a19628e0c1e11ff709947fd82d6a377078413293010f3621028d5c1e111c51d463d58750a34712942d5517b9042195a8bac4f514423e628b5c2ab063e4baa8b4c63524f1459e216845ea2af07847035141906200527b2c4d50b063d948fe51319442179a897c3c71e21449615584d3225d445e0828dc4a1cb0aac36a84d11f91434e06784cca19f034414a90c9a2e216ac38744e789ce29027adcf5b2171430e2528450a15f10941de847ca13344fc2a750938dee1b7c29d509190121c52847c0590325422e26a8583222d26ce00889b29bf304146fc5081863a0dc41c94f8d87023e3283dc4a5089d41d61e0910892ff2014367897ea0d319cc384504f8dca3e02810c363203f0e041ca501990f21bc280bc4d3078212d421684f108be40363fc880aa0130d8c1c95007803a00cc1ed4fed80a6089a7f4c64d03ea17da5ddc6d30d9e2eea7e6c60525fd241e00889069f8b0b0c1a94fb397222d842168b7c96631b4c3688b309f630d541ab808905853eae043808906ad0b0e16182c500693e361ab835501121aec7c649e793ce3e027cac38107253e3e1b8870c9307260c2404f8d870244c41ab8f85852a1c2a5e1c6d10da62f0a7c1c5ab095a1c2a39ac3530e6a1b0a7c0c3810e193df61e88f7b8756113a4e0c643138118ae31586271edb12ac1ff46498c9227021dcc3b90be13d9640f8815222d3d7e1d584529eb7205440f42778d4a09da7aac12b0a5d05ee0de817a9e8f02447924f4186b20d5414982509e7f15d42df4f3b8d9215ec7f04f338d7e0d4a798c2ab063e0b3a78bc7ad10760b5478b85e49e570f0c62a4f258556040418f912502fd3c8e86186f09e43173c0f485f29e3b488c3864f1b8b9219042f846e98dd21b0a158c2b10e353c5e1de80ff0a053bc62b784df1603017c02d850292e325c4128491789aa2c02285c8770de10afe15f835a8193245c1c0850b0e1e03247784f119e223e6278ac4d11e270f147e08f119f8a20fa785c4d31e0b13446474ef1894e1142285c35d07021c3c28584a70d123bc422a4f038afe459a77dc3c7137d3bde41787de9de7191c31249718b9e25c2239c05f07bd032623980c912953bc601982509d7700bc1284e8183de1142718c31f05a5213642687de9c5f041c6a789c89a8f351c41f4629841618a270fc6b90e19385e15586d70e4538565c58635171d38463678b369c1700444cb4e0785560b3a6fec6c71fc137ee326869e9bf34b749824df58dde17826f9c6e10ca24cd2232c46513be179248bc35d122d379e02b80ac9bcb0aac19082ce9bbb0edc8474dd98c961a5a6e9c3c5182d37166e282d09ba31b147f04dc59a8e1ec26e1c09108c9370635986fe9b7f15cc0b08fe10d6615926dcc35d057e0dec1aa4db78d7215926d7c3b9075636ae32685f09b4b18c434e4d99802222a26bac057014d34f61558d3c9ac712bc2314d4f907e21043d9880d1a9e0b526abc1f104e1353e35584f49a93035c0534d47901a13da6a0c71116c534f60ed82ce9a773bc478581751ca534862e486410be507be24d81ee99e712d43ff49178702245c386855b13cf1aec29346458c8a279a660c49b089d24de0838936917b0f1c88447418762128c2274473819211cc1b080c90ae2284c35a838106a5142e285870c88e70d841388275117a11cc3a084550d6a00c487c8353035e05a2524c37111c9290e52185b69037206c8fb4a418dca1b0a51bc10b0069260e22a849b09050f4e2bd83d3130528be1b3902a9403215441d8f988a3b03b408840c9819214724f9d1450681147628e8a2f1402285c1b3869b117a11b4264827913e648ca500c0cd019e2802277c031003e045a166c4f709e20b342774a2f942e1a62510c80d107d285e253829514012826371862e94070ee41d585f09403095c019845493f706b4079816893ef21e43d5880705a21aac27949f388aa009c94541fd8c8607f24f3c6dd240926fe26991f7228213c240dc81b247d262e35786fe8a3b091c1b08243011622f422a8027075614744c58279137e11ac34d90bd0d3e0d8491949bfa1ee120c35a84c911124b9a4c5c8bd0116028423980d321ee0dfc35a92e6917b13040f7c4a70d35032645e80c90ae2262a064c08b088226fc051836f02be48440f780c893c748e44edd15b23c926fe2b881611317434c2b2497f8b8e1c8a4bbc85d10aa19724b8c1cf0be9257e1e29108917b22f42b8895f0ac9032612b80c90069257e359857121ed251e1908f72926f1ecc7b948bd926e022c21e88df117a23924a1c637195524de2b88361069e245e37f86af0e19244e3e2834091f70f144e448f5a2a205ea478c64d0bed23ae0ea829104ad23961b3839491bf02f405d8257005e059a466c6db0e19231e32685f283df07bc13c48bd85264a740d7802301a514862bc9068876b14841da489380be495a448c1a3210121960d190748fff0f0c4fb47ef80ce4a7a3f6c0d910e5025e0218096828b05040a247d9834a45a23e9c57114011e2626892f28ef701a443247798362) (ReplayFast.packedGroup 6 0x38b28d6c14102763b0a8a0c5cb0cd5435633f8698911b01bc0358017004a223411150ad8cfe19aa137c56f04dd407e97b8f729fef0dc496c4ff183f2089a7ddc15123d92f6e0b0836306a92f36332844e945305548fe495b8dca01c4036894d89ca256a48ec91d129a0cb4983495b8b3e14ba48ec95b123a0c8c5144bc5826e04d46dd4bbd855a1c8a5cdc5050a812476328806f00d62e6c48e833304552e6e4ad831d063e4c8c4a64a759072214c93c8a17a3e6076c4d2c22f04e12576053827891930d84464495b802226924abc29525564bf2441c0a326951cf61b2873c8b2315cc99544f18cca285a074c36101d110a62b6859082bf15cc0af441f846e435215ec605254e46b410142b7898a19f422742b580a24572087c10f06ba407c087c41f05c62f342788bdf17360ad45de85750a6216fc5e2858109aa2eb415b881f09aa1b442a7815102aa29d41b4818f01fe043c59c832523de1ecc9dc8882856f20548b08bdb0d0a1a6a15acb9b083e0b8c5e685ad12b6255c26982bd178a3ea42cc83710b7e3aac2bb8a75176a040c8a881bb02aa2eb427983c1100a203c4df913f0f761dac21384290a9e0cf40bf858d056e0ad4047914085c715b49cf42bd92ba16742a284d11f7613cc98280ff02062ce453a83650af2063c0b782bd05c53eee2c084f117be1b445cd8805101a44fc2a7815514ea0da41ca8369110213c45ef841f0e0e0e6418e93b292bb13442788bdf0da2107c2df8eab0dfa29d408193ab09e513c620f86c50db614dc29a8bad177a2f14268895d0b7e3aac7c088cd0ada15dc2788a7517360dc41c48bcd176a2014407810302aa05ac1e0913f0f761dac8fb817f067a116c1548eeb1fe2017482b495d883e2eb429b8bbd0a6a2f1426893af102616048b0864517b5256602e91070225107e20f84c51769107e4ae84c3083e3ea44ac93ba883f130c22b84af12ba25645e284cb175a4efc3f986950d0a16745ed840507de1b547dd86db0dee14dc5de84d1078241d440588050fc6204420f8511027604dc80a8f010666441c9c04fbb978a2eb45ef93b92162408c29f8ff726e23eec09d8135269a21cc7b14ff7a1623fdc1708bcd08a2152485653c183da09e29dfc4c312ba256426585bb27421c3a9dec4d502aa153a9ddc4cb2741190634286410d314ee631886370b5e2f6a9dbc10723dd4ed61b586fea767369437853b180ba0f6a9d7c807103a13c42df85810b2a2f3438a854d077a0f04212847d176913c62bb84f107822ed29d6c59d0b7d4eae406888107321a7c18e86310de14ea68b2912323dd4e9e38582951f0a0d5c07c81688fe71a1c3f953a5887a158a8a8c4d3020613cc8a89164a7470e449d0c389070e034a9cfc5950b7d3e561ae8f94a73b027413c462f8cd61c64317539b810a022c2405399810e022c2b44fe9a4de412423e43d587aa3fa29cbc0d501514e562e683cf0be14e4e11a8dcaa72317dc2f985cd07b535ee0a081351af54e3e1eb8fe8a71b0da499d461f8c3e1b0a8bfc36922fd07ae2e781eb0be54e2e2bf9356a703017408b532f84ae02f40688295099a1a7297dc5c725f504261b68195032204249c045918b2249ca6d6c9251b5a4cbc6af5061a0c219629c4c36326754e1e3d9888391061bc29c2c0db0b2e034a9c1c67d0cd54e060438034a0ab021c0448358a063415481882611d294dae045936aa6ff06dc1aa53438b8e08d432e415f82be4d0a9becdaf08a94dee6d7844ea6f308d419d50d38176434a9bbc1ad02594dd602f85f0a6e7073c12a5371835a03cc095536f835e05ba9b6c23513c54dae1d58034a6d3114c2e683ab0be94d9e13883950526095a9b2d35b15990ede1db844c8a8f1ef4435854706794d8e82492c70d394b762b984ed02be4b749a4d07b0ad14b762b993490aca113c0af90f29e0b4b747828c7aa6c305742b2487184fa21c29afc0e111214d6612a9359248d0c5e18b935d81ee1b0a9adcb47046a2e429acc66f0d06093a839c05920e54d5617d86c2a6a313949a45265a4ca45829a7c49f09990c4e189869ea69b362c2848e2286271334250869881e315e481540ef81de03c436142c185820c4a9a5c57f09014d262b98562a68f0ab41558b9690cb071c4325345813a0642290c0d3013a14829a1c4ed0ac94cee2bc86fea39315cc7f0488986fa2222875c36f1f5f027413a4fad89d6113a21dd0eb239210ec877471f8e3e0b3a6c0cfaf1b0210447d65335877a3e62995c1610ad14ca659381e1171d4c961d484029353130c26589a8a643171432b49b9802226e2987c5c50bb54bfe1e392fe8e7b0cc41cc44bb8e7a12ea986c3811f514c0e262869aa4ab17140f082ab24a9453626a914c9e23134478852ff878a307a979c3c725e53c461e286351e214bce1e28c1493d315e44f48708922f134c48b52dd89a6135463c4f85871a3e141a944c7898e12fc0694821904242fa96dc32506462cd2911c2ab244527264e482cea5871c445c852bb8cae4ab6410855084ef09dc2f045db8da6176a834c58120d1480641d87ad05ae0b3c07f86a92402140a954c37b23c50b8e19882e2a53f1604212854ca53b18cc8bc9278a5230c741c8528d8d421782940c5a70e11280650091f28bb70aac19087231f92176c43b82cf0bba1bc28c9c2ab0642464a93dc6730cb149964088876a29b))) (q (q (ReplayFast.packedGroup 6 0x14c41508537062e16fc3c5808d22fe01f42d68d691aca01a4244840f1ada010c6a8819b024206fc45988b70eda4ccc41a827b07d6115c22d8d67094a4e1495f40439ad21e2c6b2840f1ada1224034807d26ee4fb490493f71b7200bc00d803101ba06640df876f0eda461c39b883502ae17a404c809308ae010c1d283dc8bd309ec12c823327dd04862ba93e1023e14c41508537062e16fc2d6819b037e1dbc8c3811d1ad21e2c6b2840f1ada048499983eb08ae116c6b384a5257e15142b0815927ed0fae3b78737112e025218bc5bf0b0202348bf85ad15122a5418b8d6907d635449998127065a29aa1f5c78b1aca12249bb92091aa603740cc81bf0ede1dd48c3880302b212dc2a2845708b6359c1c1c4a5257d0c5e2d6803902760e0c368819905c61c9c54542a18a6216ec1508199033e221c9bb8eec85434f8408f808d22fe0a8418b80390b5a0e0e0df91a50ee10c5e2dd85311ad614dc27c826d151235942848d5126ee354c170929b1d862a2a150d3e1011a45fc298811f0aea16b4364831726ee13e42dd85e9110e06fc150876d1aa235ac41384950a121632150c5e9007201a49bb807d037e1dbc3b6873701260964150813b1da21254760889310690a86034937700fa0fac1508835112614241c18f4c91270e0c76345e9a6ee09b476c43178a6209b49f0811f0b5a1b242f48199037e1db441383170b760b847b090d71eba12444494317823e16b436493e10a6217a40cc81bf0eda209c18b85bb0b5a0b846b590d7092a224c6b343179cde047c2d686c927c214c42f48199037e1db4413876f230e16ec17090d702763b3418b81b31d7a04b406e81589d9b06647688ecd092a224a737c11f0d924f8429885e90b7639ba75ecebd082635ac761c5491acd3af67b785491ed139be034811f0b5a06640df876f0e6e1db49f0807d05c2435c7378d6b1e9a3d9c01c848f012620d412c83829cdf01a40cc81bf0eda01f424a88351cde35841408d5c9cdf435c0cc81bf0eda209c3b787370072024c12c83831e96224e2a4858a87070a041458287072a3c641c18f268bd309b403e85ad1aa63b9c03184131dde16ec776819f092a06fc3b688351d720c5c9fe8ee287070d7438c431780da06cc9d9812d05fe0c24183830d070600a400d8031062e131c2f483dc910f067c0cd8ed085434ddc136813b035e018c76584131da60a842b1846907563dec4498ec31d7a221c9ec8e6e9d8306bc9bb806300fa04ec76882a10a8a158c2c484691ef620b43a28ec304fa39be1418ec10cca3b52150cfe102d5047e77085010a624f84150817502f21b2408f93f290c34aac3cf42a1872e4fec29885ad27c23b849f8850104da39bc9bb817102f20e541b3835d10c23d2476c819d00fa01a48ff8d511ad6357424a8281106a3b7c3ce87190542356a8ffc4131e9f04ec7694f499ac23d242098f4e90c314c49bb826d0a0216b410b88611ac204ec76348619db235ec43084951ad604ec7684861850201a40ce807d1dbe221c4304edf80d206743a2882d027635ac6ac850905e216248cd854523fd3b661798d649cdf05d40bc808d1dda354c7378ee7033e125403184131dde4ff476f8887043a3b629fec2811dbd4fee2dd8ee0a7e3140477093e10aea1b2429884f90b763f8437f90f724a613140bc817527e24fcc1c793fb15ce2f845a491ef0f521eec9249239046a30729fdc4af077a024456f8ac323de1ebc3fc924908be3dec57a842d0ac62bb29eec6d30da22e8a7bdc49b1ef54c7e09d931f1dd710447654ee1a7c205e42ba85010b7e1e2c0ba86c91fc21bfc7758d53028e3b82775c17103624f72770c17902ea023403e8ee71dd6354c77093f7091200e41c78edf1cde0a040ce9218a7f3059c9f1c01b27c54fde7738eeb0822354a9fac2b306794fce9f8933326ee3b829f8c31d028e4ccc9bb8d52a7df093c6ad53ed836a04c28d6c143266535ee8d68d7b1ab94fae323869c9d733ae409d8d52a667249499953e986120c041cb53e7865a08ee1c28396838b071412d823aa7cb390471d823f1c7d3cbe797845b1e594f8e01883dca7c3018406c93e104421a7a7f7c03300620b1c7f753e180c203642ba83970b7e4f7e383869aa7bb0b8c0b553db826a04f472153d9810209f492053d78b92190c2f9537781e64dda9eac04f022d3986098812f017639829e9c4a30762101a9e8d1f507ea4f3e00693cd802621f29e5c3ab20f53bde2fd83fb1dee19da9e4c4990cf54f1e1b38390a78b478411153c3888a479a9dfc56d0b2a15929dcc0eb025d4ece0d98130a4d3041c7b946a18ade110a13bc6a104ed440614c814c95f70aac1908df88667017c0fc41f38c62440457f81f315f60ccc37b86dd15fa18d457341f3866607cc93451018c624ecc57e863315f607cc2f986bf22014ece9d78afb0c722b9a9d7c1f31a410cae195932287270e141c953ab894a11329cfc5d10c4d4e0618e8f948d0308bc6e541ef83de1a0433451d38992474a934d2690ded4d36326869885730d940f982b8a2bf0c9c8af42b9864e0ae250bc5c5107a215c50b85e0a697017c9b551458b3e4d422a7d1450a9d4866031921888b3185486e404b88b2012a91dc0d900d606dc91d532b81120a4406952d9891e0e8c1f940e181c206640ac52a784a6093c0ec86688ef303cc3bc4e2d8352) (ReplayFast.packedGroup 6 0x15d47f04431926623440458085005200644f88119020e392a15cc0c5005a021c21483fe829f03940168019005600a496440e5829e1bac21882b901ca39c452246eb92c6053a072c63101ca01cc0a786eb12c70d7c042808911aa01e2375c329041608aa0a7c0e500e618c40a792d70dd6039471492d711fe24cc044814f2082263c156832d00e600640158631148a08b40ed81f91bfe4d3452686730b8e08d41c292d50cb20e4442a885b06d21eb43cd88d105aa05dc1324955807218fc03b884f909e1cca375c01900561bac105930b1fe12246048846690e30d9c1ae8078829f0394714893312c60aac0608029003204ac18f8edd11a204440808f730f521ed473d8371011602140438891023e4b3c970814f241a068409d88711df122460398891026e05047b848919d723b5a414c4d51c2d053e36b82f505ee17fc0a747e9910a1a7a39bc97b046a2852314c23512f610b44b540e5a7ce039431483810e6d047e739811e8e6f021439b80788c53039404280891c4a3efc03c40e581ca189600c80b723bd12ce71d85dd1c8d10c6318933681cb039431484311be62912218c0e5086218d46f989bc886337cc51d40e58c521894061802b041a022c04480e50862376c75e8de30bf63dac51f4431818200a42ff8a4512aa10c42828133011602249608a3f024e4a246bc44318bfe022c0168019011227fc29989b107be102c6f48e131c360a1424783a30caa3bda072c63101ca17fc2598a4481cb030c015820d018200a4072812b1aed0396061802b041a022c6ed848f010a350c0438d910112373c03480e50862377c3838dd51b4e05d44484431810e36440d0808b1bb60e8c247802d003214242a4858f105620a48d787e907e610c4205845707ba375a75ecdcf0caa378a73fc50107bd39ee4588e258112021c71246298c523f524b7c089010e0cb44b78e2586ba0d5a314ce250c621a143144e6d8f7647b21afc089010e0d7c9304e25870222c26f5c77b246e1f623b9c6e30ba21dca312c6311cda19143718685011237ac0458e1d1c4a189432a85d1149939b67368e291ce328ec31a89bc9cdf13942b54e6d948a38a631884b29c4300cc01882c69c1f1354216883f10aa195a706c57d06d24d5a701c03502ca3ec2700c43d0b26158a6ffc08901161cea6f7c36b03da09c26d0c59f2235367e18e8d9b8df60e6268bc4111a2d365e35a86fb0112021482a827500f136563888b329b2715245be4d898d520b3a6c3d1790bbd35fe009820088e330940838a8c87c311c41f04d7b88ee472a6b8c5c31c2d354e0838a949a37169c81a4ac9954a041453448b78d121a62459c42d2575225e1568893846a0d021a8c3510abe1cd2443c6c906de428a413c51b0ebd0e4e1b383928eeb0dc419d47738d1618923b8c01d21e11dbe02a80ac8edb191c2d7473783e21432395c6e50b521c3238dc1b126fd181e5648b45046a2e322f4c2811a3513e6364856f0dfd12ee2b6857902d1013602693968963015c936445b89a617141e385df085a1caa202c4d525f10c0e2e8938281c30c0c07081771f8d0fae236805524d90f9e2be8502874b131483743838cfa46da18bc6fb0df2063a181c17901c10bfe2ff93d08543125c303426d852a095a118c49d080908a63268a30837f4e8438641598786177a0abc6ab0a210486090817702e639fa090ce7102f23f2a08fc11f1c9103be0778e3c823f3c040ba8ee681df3b6c0ba8ef481c339ec0b98e6c813305e40bb8fd0808714040214095805e0442049c0ef0221010e021814327c2047c02085ad026a0264298807d0d9204842dd878b02ae4ddc9f692091b7200bc0ac8199037e1dbc3b991870e6e1f3c07080950126151422b8259070608a4700845b1bfd08a617382ff060208c41148e0e8463116c7068229a18a0de413d828b049e373a0accd9b1b2a367c034848905fe0c046cb8d91033a0a2c8b64157828616b46c38d831b5a12240ab819d033235fc6b8838f02b2361422d84bb0451056686084a50ac24afa0abc041037e1dbc8c38737012a115c22d8d85094a4afc2a28561256635c2090c4f900864f8408f808d22fe01042d68135013214dc298807d0aea16fc13681571b12360c0cf8069092a06fc3b7876d230e1cdc4138835012605646b88121046235e41198d7f050235ea119c1af069e43fa118c25d1af504860cf812121ad05666c4815101c24a6c1f341578a6215d42df826d09f2010c0a193e1023e01042d680990a6e01f436493772536055c0cc81bf0ede1db48c3873701c2418c04a8093046208cc034883502b237fc2a48e02846738842a48e1c8463109c71484951c39056612c833704f608cc0ac8def0a9237b20acc24f005e4aac181812e82af4f84298937700860264020811f00fa15d42d686c91b42366c6ce819f00d20e8c0df87710ede1db439b92a1012609ec12c81570e3607041188d931fc2093a0abc0dd1cce04ba090c5450b1502660a08043a7c214c408f85750b5a0a842df85370f160c5c0218039024206fc3b78737012a16fc3c58039024216b40df876f0e6e024c98f93ed028e0264258832d1e8504860cc819b27ee4ddc7758ece8133096422b80630b7e1e2c03e85ad037e1dbc3b69187106a09ec98f937727da48249fb8db9005e03740ab824f02b208cc79785450705010e2ba93e1023e)) (q (ReplayFast.packedGroup 6 0x27360348487010627b44e88e4f1c8221344e681970336066471a8e370a3e03cc09649ed80d2121c0418e41109a27b48d9819f033606647278e351c6e03cc90449f1836a04b24f6c84d235e4b6428291d113da06740cd81991c8a38d471b928505ce0c2471e860f043e38ea4f6c84d00d2020c24389cd906a27324e8c083081e3944720884d1c721224034819f106a2742426c27f109927462078e511c8227363ce8219138f483c71e44b784fe122403480bf095a129c7278e4b010638e40cf85b1106a1ff425b840900c2391a25bc489096e018494a49c5826638d24bdc49512f6393a477c8ef0c0a1f7c8bb92de909b086471e463d850239121fac63d07e9156e14a84a70cca113c22880330ab6095c50982508c7b213431e48678102219a028c05121b126c60098046934f1f9c72889891327087c69c4989851a1044150498588d23dea4c0c6951ca125ee24784891c963934045923a92df1c5c10048ab8bfa09fc455808100fe002c71f8e37204a08041a7829304b21e1c12987d10cef194c33b48ab84fe019c43e91f11c1245bc0e081c7105e38ec12c8e3f0cee09a493f879f0ca60d2c7a048a38bfa228c455496b8356068c72785611c6d258e71b8929833238e2492ce4f1247067c71c48a38002002c451491b904e392a3bcc1970336066471a8e3701e615843bc816f06c606123f3d18d0bf60a0c244879d0fce19e2397ce41050610443978e510f4a24463ef8731245e4a1a397c28308220a8471e82131c7600f4397490d8366402a47bc8f71c71241628f8e4e91ef06649b88e3691df18141ce849707f523a692791ec91b30d0c1b7879e91ab0dbc04e819491a7034c3f99231206903860708fea913f0d8444f48cb8a5a1b0a462c57326c122ee7cf8147027e3e1a08cc05502310f8602c86c70d920f82456c05d02310f861d583e091570a3487d48a78cfa4e7a44fd0f9035e0d4a44dcaa1020a299239bc41312a91ba65998ad903c22f4223cc0d708f24d3a314c4d31446153229ec0f902cd10c60aa914686bf494c1b48114827324946d691ad1aaa04e46b94329930a0f62181c03307bd07de26e86e883e734841068226829f17140a1c6d32325044e89682d4816f022c044808706ae0d6c37e86c10ad100ae269810309e5008639e8edd016e00ac04481130042050c44f92cf25ae234c0a78905046a24b46ff8303124618cc494414f870238920a1c11300420d948af896282271cf4089814f016e00ac014801901120444491853d0c660c0c4944113829e02dc01480191bfe044c088853c8227044c6ff814f005607dc19481f302864af20f9c35f0116021c21881f311ee236421681551f9e06f40a188ee88630d7c0458085086218a40488737131210b474181bd028625f239bc085010e055411a8e65037a050c462462992d608d44e8443186be0224043843112d605547e181bd0286271a218c08b010a022404380911d3239ac216815513110ca61af8085011222ec4e288e901221cdc73c81bd141a050e2ba9252822737fc0a780b700520064089853d06be07dc0a188bb11d21cdc9674143816e053c00c8029022614f41af80c10116022421888a7115a232c44d842d046a3cb4800813502863e6c82d8329025510c61af8085010e4b3c218862913da27444c488f7020602440aa8e368c530d7c314842d03e514f648d889f121a24b42168430829f053c7bb80b7123e1c44015414f80563ddc388802b134e18dc31c8a25275e287a05bc019016e053c01482c90a7a05c408888ab23be00ac19280c10a6204b46d685750d924d4c4b748ab8a7a00ac0a7801900520b240b8811111561c44462c02b0112289c6ff8303143e18cc51248ab820200ac21892cf25e2021404386551a761c4450692d7085a1a1447789c7144a08d40848f3b0c662602218c08b010a021c90684311f9e05e473a453d80560c940a7802b018202dc04280290032021c29e88ab03161c4446085750a624d5c8ef812d10e20cb46d648ab829e0b2404280290032021c81781108a7b053c0428087205e22ac015414f859200ac04280290032021c08b818b029e14f4455c8c50c7222aa29ec08b01123dac0a7802b0dda150c16480190052045c042808703162444218853d00561bb47bb8087136a14fc4c98429085a268a29ec02b0dda021c31c85430a7e28d47bb8429139a10b4508414f805618c4376814e8863022c0428087241a3ba20a7c6c70d3e150c44285bb1cce21c2084c57b07a24e6a072c085011237da015c0e5029e10c446a853d143500869788021010a00b401480190056044c08481168a7b4bc404580870a7a145c28d856a821315cc08448d5a5ae10c446a88d106d225ec03c838512de0e424bdc8d1004200b400c808706c60e047d848d588623bf4218814f145a06f407280850112021c4bd8fc313620d7c4c7823511aa23fa4d8c1710052006404389330222040476b497b945a06f40608171136215140628029003215240aa898f06be24cc088810112f63c1a4d8c171011602140148019010e3f3c0aa920d131e0d7c088497b8a3616aa375c42d22f61532218c0e5005a00a400c802b0c8a4b2215cc25f04ba3c3a0a7c0e5018a00b40a7853507fd053e7bb89d725ae23fc044814f06062934072808b010a25d446880910572286c2168e9919d208d44c7835f0862) (q (ReplayFast.packedGroup 6 0x350a0d6c02904f6008c1948031003600bc67082c3035a06d4106838b0c7a39020dac6190c3d06b601880290046006c1618337065209ec06e802f01ee13b407d8e3508aa38dc72581ad0bf2188472481b51bd635e20dad2e703c60d6a0d6c20d07164bf415f40e38e121adc33440b3894e198495240af850e38fa025c27f0336070c100877f0f0645dc3ea882d0096393c24591390b62219c0418e3f1c9619943af91030a0a15142c4404b8956146c94188270f160ffc3088e4b1c8e0e6c0258e50801f0204920400b8016393c0d68d390166392406780bb23be007c7c9400b835a34e40078e4d016639240718e3d032e033c05d848b1116477c71d801f080217e400580ae835b06b40078e4d0166392406784170836391c72890dd0c220a3472941ad801e39340d684871c96122c72780b3104e39220d6c1b5051634e400580e31c7a065c05d888b1c7602be7048e40801702cc72480e31c7a033c041807f015e392c71b83b1035a06bc71a8e45001614141ff428b9c720a2c03f8e37035a3492145c1b501c638f40cb82b721f506d62fc81b51a7202cc72480cf0176100400f91de836b17e40598e49032e033c145840124de0ea47258e47010606d2145c0e3056e38f20dac03f243102ce0078e4d016638d471c81ad1c6e01fc0cb80e31c7a019c0d98e45051606d472782a31a72104451342a381c638f4033800f1c9a02cc71a8489035a38dc03f81970366391414591b323a246bc05d83f923be0b9c0298e611c8e141420482a28167003c726848901c638f403381971c7202cc2848e4f036e06c47228e3705160bc403f91b323a204ec69c83f981c638f405d888b1bb502ce0078e4d1c7212240718e3d00ce065c09d8d39016639140d78e3700fe1fbc49791b3235e0fe420781c08fdf38e409d8d3901c638f4259c5ff0383394411093da8167003c7268e39091204ec69c80e31c7a0a2c00585ff1ca233a44ff400f9c82003c69c80e31c7a09fc0e08e5100ce065c05d896f1c761fbc0e1924323be12cc2fb801f1356271c3d0879d23a220d410080b30bf2436c72449c781c6271a4b7c0bb11151fbe0078d392486038c71e8e3b038607040078d3904fe394405d8e47081639248ef801f21b617e44b741c181c638f4720827f001e34e410f8e3b1c72038c71e822127b638d40d981ad036a35fc7228e371c9e474403f87ef092a07047244ddb879638ea6bfc0e31c7a06cc72282211c860ba430749ff8442390a0e0c4990922394c0e08e4a925f038c194c9ff1c7907061d881e4801f003c728828d0d2a394a007c1c101c638f40cb800f1c9217fc20993d1056f0a2c6bf8e44801f038c71e8ddb1c9e07040cb8ce1056e392c041828d1ca635fc72287ef23a2003c71a85231c723db40a380312142390a007c28b05e221d40ff85f9001e48ac94c42b78762038c71e8ddb0c62033c0668ce124de1d7c87a85f9056e391c01f841900ee1cb48c4862d1c7e0ca488192a509ca058c3abd2ab04ad0ca62e886650c4d0ade3af926f08d2434c3a085310ba20ca20e0c0cf1236394c6ed8e4f092a12447248e4b0762070420c926f1c8e11a415b90d28383246c7298ddb1c9e125472481c10e5a124472583b100ee00dc01f8e470ebe11a493e90d2816702cc0718e3d0bfe12541018e4f036a06dc71a82f11c8907068c487570166038c71e892f0bf218b41008e3f0382003c3d28197019e03340d681b51c6e393c2488e4b076219946efc25708aa0cdc743492f925e393c6edc1b50f4935fe0d987a49a4b04ec71a492f892249bc72540e39c72038c69c821527b638d40d9839681c7065c09d828d028e38d47298e43036606b40da8217041e391471b8e4f1ca238ec720828100fe00f449780e31c9a34947248413092a4862692c6212351038e031841b0916038a497c13b1c6a051c7218e410366391414082171ca206d472785ad0b6239348298063032e1e843ce91cf254246fc7258e4708d2434a37ac0330801162e8c68e5289c31bb42a042e1842638ea152c1b10e190a3671c891b051a39440a38e43054a085c71e42a5819e246c1468e51027638d40a38e430dea24bc724819700c606cc722828f035a38dc03f8745105a47c441791b323a246bc0da8e4f054a4f2432984e10a0a0b82270cd7f07f50b867278e37032e033c2a0853f0b5a0b842c585491c96115422883ab09c2048a497c52323aa0ffc2a0853f0766228e2ba8502854b17e43028d251c910a361528e3d051a1e964978e34851b0a340cb87a511450a960318197054a369471a81ad1c6e01fc41a8dd78f3a373a48dc4970932124c72487c79236393a3d2c4130832106c7248e47200a3932152c7a5032e39141478dd5042a390472182eb054a1e743e383789bab24bc69c47a5835e06dc71b8e4f00fe126472082830f4a44e26e7c2a51c8136961418e409b2314246bcc7071c9d35ce25584069a8738fc13e8e409a77103c25e4ce986e20c741cb474d842a390a102c4ab1b49002e0d3806505e200248d9919b23a2003c10240098012002c3a64aa18a36393a51fce350612391251ac27d242928b607a935c938b141428489c4944f122c90b4a258ca6095a17ec2fd0612288e9ed8e34942b10442dd8e4c9427067414088349423020414391b2941b42ec71f49ff84fe39024f6c7071ca50c0672183011c69) (ReplayFast.packedGroup 6 0xa6c14a82991c8a38fc71e833900ce0afc1088e490c32393c0598e4b0fb212448c0421181fa069472982991c7a084414a8e3f038e02bc72082010bfe394414d8e4521760ba472180f31c6e0ce410e81c51c75084607e81a51ca60a6471e806701e638dc14d8e45052a38fc19c81c7056e034403f80af01ba00c43bf91d1237a461c8d9824102b6123c3298210857f03f40d28e53053238f414a8e3f038e0a6c72280d101e638dc07b80f5015e33842fc90fd1c9214b43c28200834b069472042118a8a115472541a5842239240d28e3d01fa034401882090a46101a108c2111a72018c0798e37056e01fc0578497231d08460798e3701fa069471e82971c8a0a4471f8339038a084471d41a5834a393c24c82be80a3014472642bf856e019c0798e3700fe02bc8d991af23e245dc00582bf1c921814023887500260b9c1fd850502610afe07e80d100161e320d2c91b056e03cc71b807f015e03f4068803100160694724860510ea0b9c80542b781e6258a0d2c52907fd03f671c81a51c920ca4729803101fa12642468e4f1c9a14a43c740fd81e638dc0cc82bf01fa392c1948e5305860adc71e806700fe02bc06e8031005e1d148f8918b105e219c33d8e3f0ca6377a15fc1a51c9203f472585f90a464f4a0d2c0fd1c960ca472982c3061e391415b8e3d00ce03cc71b807f01ee02bc0188605092e38e40cc91f106b620bc33b863c81fb0ca4729830f1c8a0adc71e806701e638dc03f80af01ba00bc24980fd1c92181471c81990e8a47c41ad8867231620bc7278e3f0fb20afc33d40fd858600c41ff83291ca6124c15b8e3d00ce03cc71b807f01ea02bc28280fd1c9e06942a48745105a163a1adc07f10ea0b9c486432985860c3c72282b71c7a019c0798e3701ee03d4057803119c21c0c38386c31c9e06941948e4b2542375a194c6610c790b0e15b8e3d058638fc0e38485061e019c0798e3700fe03dc08e80af01ba0ddc72484a9094612ac727856b1c96394c0d285490caa47c43a4887d06b649348bb87f10bfa42ec1948e510e72193c5bd837519510dde1cf8e4d056e38f41618e3f090a019c0798e3700fe02bc1bb8e53095a129c7278e4b034a15243a2882d0fb50dde0e3848501e638dc057801b008e18143c388670fc206941bb8e4f07461294725439f858638fc24280bf061e391415b8e3d01e638dc0578029093a0eec24f8e491ca6393c30281a510cd0b0e0798e371252121415b8e3d00ce03cc71b807f015e006c3a291f123661d248c59177235e1fc41618e53073e128c24d8e491c9a18144d88377817e218c1bb439f81e638dc03f80af090a0adc71e80670e8a462c3a487f10586394c8d991af017e037400d802f1c960d6c12b83370fb2393c254849f1c923934302921f06ef477c69c435b9c96394c242807f015e019c3a487f123e220bc32992470652152472784a920663922194c4850062006c21c8435073e115c1ee8e468587121406e802f095612b42538e491c9e392c2a487d907460b0a187c2b71c7a019c0798e3700fe03d405780dd005e0dc40d1832907f2462c1878485095612b425387491c92393c72587f10a921f641d1833906b610e2187c3f923160ca40798e3706e20adc71e80f701ea00bc67083770bf243f4724852d061e38fa296c1a3015e037401881c70672219c316815b091e1dfc2a28e4b237a11543298240861f1a2c187437780620ca429680f31c6e02bc0d182b71c7a03d407b80290046002c069861b07f21f341b8802f0c3e0c3c1bb8e3e8c3f019c67086530e021b0c331861e8a5b0ca40798e3700fe02bc0d182b71c7a019c01880f501ee00a4011800b01a6186c3a487f107f2462c1b880dd005e338472786231c9615243ec83391c7e0c3c33186530d8610e41d18e490a5a35ca311ce370c4618f622a844f0ae21592311c0670ca6199430fc8651c7d186e670861b1c9e12542488e491c9602ce6b980b31195186e30c8e490912393430d848f1c95186e264867f20f518662948d7287f302bc3d18dce86b7194c1878e3e8653394c0798e3703460adc71e806700fe02bc1ad83f9236646bc19485050a46392430293cd07f50ca60798e3700fe02bc0d182b71c7a019c1fc91f1105e00c430c8e4f065218142018e48865302bc9e48653065118661fc8031204e39249f682b71c7a18140798e3700fe02bc0d187ca87f303d40798499092e124c7278e491c9603f49e9435b8dc60d6a194c0f31c6e068c1b882b71c7a03d4057802f06510d6e2fc8e5301e638dc0d18371056e38f407b80f5015e00bc67086c30ba20ca61878e3f10ce03d407980310932123424b8e4f1c9a392407e878e861f095c9738250856f4fa407b80f5005e338410682b71c920bf630d86230d850ade07b80f5005e08340798e37015e0ada161c439057f0cdc51242b799c206d4729849700d201fc71c8e410332463a0d6d195231902be13d80af1b4a394c0178329035a19f410642a39c7204ec9ed82151a710a2e72680d91ba906b61948e410502391417e8e38815f02bc6d28e5282530a8c09440af865209ec06e802f035a128425584ad094e39347248e4f1c960a2c10682e7051a02bc71a85091c5a0a8e3ee92d8815f00bc194827b0516083467080f301ee0c3c1848e4512ae02ba146c41113a234e2145c693035b09ec01781ad04ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c02591c5090e122c3e3404b8106392c25183b11c7203dc728802100d6002467088270ebe49bc87a85170bf20ad471d804b1fa503de07b8e350432087c1108e411c7a38ec721884d05da1c5c30740f78c62084428280f71c9a087c4c08e3b1ca6148c9218e490432391c4778e3c81ef084471c80090016338407b819f033a06647278e451c6e14a42958e49139a392c25287790ac211340b7834d212d0846004800b025903de72080f7040b39240eac00900164b8a07bce39139a392c00480f71c8e01ac029936b091201a40058ce1043e04b471d85250a324f649558e3e835738e400485b12412393a07bc489109a00240058409073a087c096812b1c76141417383f30fbe45dc30793e91c79011e7248e3d01ee38ec0e181ab1ca6011c8e887a1231903de13f8069090a002400589a71ca6129c2568e4b1c9e020c1d1828d12464f448f88835236617fc8bb872d235e39441f989c505ce03dc4c941ab84fe129c72584ad1c9e0a340418485096e34e401e89232431003e72984ad1c9e01a424281cd03aa38ec71f827d1246003a0adc4af040900de20d803681fb06a40d58a3e806f018c0418283090a12e490c9295006e0ea487940fb8276051c18040f98b9617d2059c12d025614642929354815f0ea40f24013801601bc39891950042034c14c858b1c8100266708031001239240098e3701f203ec0578485092e12542478e531c9e392c2b084550cc21c0436140af81fa090471e80091c9202cc71a80af1c72066c09d80f3096634e207ec0b31c6a06941208e3d001239241088e4501fa0a4c14d8e411c7e394c04081c71f9903f607e815b0516394a07ec2411c7a084472280091c9203f472782a3048238f40098e37016638d403280af005e219c71f927f04b245bc72042a38c0a27b2108c0091c9202cc71a82411c7a019405782f104220a8c729815b2366473c8e882b70bfe0fbc72883cb01ee264c71d42b7815e090443a8e3c8547090471e80091c9202bc30288750517002472482411c7a181433980fd1c9e004c71b80310102020c2aa8e3f1c9612942b084550cce2822108c2411c7a03f472780131c6e0024724803101a2084404080831c7e392c14a856108aa394c333860514121552108c2411c7a02cc71a8065015e46cc8e882111ca60a545064211801239240578605040507063978e48836b1cbc72940fd802638dc2c081c104220b9c01780fd1c7a0a5c1068ce101f603e40da8fd2842303f471e81c1052e02cc71a81a90012392428480131c6e03ec07c80af01ba00bc6708e2d0e9e1f848cd80810106003471f8e4b07f60d3c2fc88eb041a199c18586c2838339140e080091c9203740598e35042238b43a787e10e9603f471e81a90a12004c71b80f900ca02bc017919b1422003471f83fb052217e410686e70629070610880091c9203740598e351c5a1d3c3f080fd1c7a06a428480af03820fcc006919a842303f471e80b31c6a06a40048e490a1202bc17382eb1c86085410781c11a7238ec01e80770e66084490c87e10bf241fa0e0c217042a39442098d3881fb03f4720415b802638dc018802f0102020c71f815b1c9503f60598e3503520024724850901fa34e471c82dd0381068630280f282b7129c332825702ca1152079d1f5279e0fea009c0131ca602cc71a81a100fe00247248065015e056c3a487e101e6129c25684a11c96393c72683a30a120a341f940f3816638d40d080af00fe01940ad87491062090471e80f305da390c1788e450026394c3838e4f001239240598e350a1206840188ce10b1e16342a285491c9611341c78e390dfe16c42358e4c82b702cc71a82411c7a03cc1788e450026394c00482b71c9103ce07980091c9202cc71a815b1c8a0a2c4bd8dd48517056c72280131ca602cc71a81a100fe002472480af01ba36448cd415b81e602cc71a81a100fe0194057815b23e21f3c1bc415b801239240598e35004600a4005828a81e7004c72982411c7a02cc71a81a10012392405780dd0062034414d82951c8a38fc178833901e60a8c0ad848f0a8a392c3488454802700247248497048238f430280b31c6a068403f8065015e47c43a491770fc20afc0238013024e0fea15fc0091c92125c0598e35034202bc03f82411c7a181443a42b7892a35e2151c0b31c6a01fc0d080af00ca47c43e790c485171214244828b01a5090605982a31c6906960cd8e38801302cc71a8dd5001202cc71a82b7016638d471c81a51c7a08549ed41a5834a09040598e351c72066c2fc800919c20bb4721821b0442390471d8e511c1222ac03f8e531c6e187430b914e856f391417882eb0e9a38f2120c0fd1a7238e40d285f9016638d400d93db23be085410d80d91236390471e8e3b1c9a012c72941a5806206942004211815e1d6471f8081243106960598e35003602fc8ef8dd4801302cc71a80af01ba00c400484850952128c7278e4b0352020c8cd8505080600242548e4f016638d424281a9015e128c725808300ca47c441784ab1ca617e433c40098036002472680fd21b234e207ec0b30f49002601883ff154200c420085f907fe13a428280b31c6a02bc06e8ce10352122c8cd807f001238dc71e80f905f903de03b800503fd03ce3ad91d1038e0bc40ff40b3815e03740188ce101e603d407b8e3700fe03f415b81a51ca6) (ReplayFast.packedGroup 6 0x6ae1e385de82671b4c09981ab08f62f220d6c22f067506ae09986d10da61b343ae870b070a2f020d4c36f031d04ce3428132834b0d940d0c3270721056e241847f07561152099c6d10d9e1b4c5e58c9f191a04a62cc8e66824b00c400f811081fb06c48d140fb846a40c207bc36906ba059a079c07d04fa09748b740b1850a219a028c2ad03c2225c11a850702ee0b52025c107262213da023c6cb276900fe3dd8680807b18e42f34037849219ba009c4450cdd003e05280bd01ae442c128400d81ae0292005c36300131b248514007822a36b2002c3690729000e23680aa8003004c108800500021cb472080091c7a09fc02582110a0a000c28f8e4f000e0032000ce41001238f41088505120a09fc24a8923009634e403180f3006e393420880008013012c69c8009001603ec09540018e8600040cd400d892a460c0258d3900c60fec00689231069001e01b80da800b148c724400380260814004800b000602c400340038012002c01e800305ce001471a81330a3e2492002c1a50079000e01e80051c9a012c69c8e41000638f413f803700a22604729846f081a391c10187870fa2003c15e8e4b0cee2612007c00900161414092800e807b002400580078026001c282812c806f181401b4007802601b401e848f092a392c0038e4e807b00147268e41000638f413f80f3034200de2ff89811ca5001e0028e4d093e012c69c800b233a00dc2068a15000d00de0028e4d1c82000c71e827f009634e41508e5313020a542ff8e3f0c5a1e1c8c487e10e5a48bc1fb40139c6a012c6ea40079c8e11a4266400587ca39040018e3d04fe012c69c800b1312011c20884891ca6001c71f8089052a034c0368e35034a223c03191b324321d0c8e88005024e07fa003c0031c7a012c69c8e411312394c1f28047000e391414d8013034a38d47ec808712c5004e0018e3d038e0204244804b1a721044720827f00c6002400591b30e86474428281ff024e003a003c0031c7a071c0408489009634e42088e4104fe018c004800b000e46cc3a191d10a0a07fc178800f825a38d2003c489009634e42088e41000638f413f80090016069c71a800f03fe1e1c8c4872d00ee001c0968505210d003e0d38e3505ce23da001c04b1a72000c14c8e53006e39340e080371c9a000c1488e3f04f60344720804b1a72004c22c8e47007e105c00740138006390401b8e4d052238fc0258d391ca2106c01e82091c7649bc009403d807a01dc3989195146900de00182911c7e0a647298e41009634e401b8e5101ee38ec11f8a350ca619543d08e4b239e26148df8e4681ef390400180371ca2004c0258d390532394c104926f1c92463420991951221004e0e6804b1a72000c1488e3f0532394c06880c300de00247258655002646fc723805f006a0ea41d78e490ce2104c2fd820918a500de00182911c7e0a6472980371c92185493780f71c9500de00182911c7e020414b8e450532394c13d8e41009634e40318497006e03f47258985075611a486b865322820f744b5805f23e238ec905823c81fb000c1488e3f0532394c07bc65504264f9201bc003052238fc13d8e41009634e4723803f081a003e0258d39042601dc71d873104b6465a001c06f0016000c726919d1c9600dc0078e48806f000c726806f00161274069802d0042394430a9048801f000c726806f1c82002c0078e4f093e4cac0698e3f0042260472986550042394471f823f05c1003e0018e4d1c82012c69c800f0826260472989230506012c69c80631cf9003e2478083000639340378e41009634e40078e511302394c1418037243200f417040378012002c07e81a90355003e720804b1a72002c01080d30942394c0d68910800701bc720804b1a72018c00580f71ca2008420d80d3090a00dc0ad8e490fce394c00784ad094e08347278e4b05ce03f404180031c6a0c2491a8e448007142409492d900061f84399819a806f012c69c8e511c82002400581b51c92188425484a307fa394c7278e4b0416081c09981c5006d06d62fc804b1a7239043f38e53094e1a34725921f0fbe46543e482a71c7e09640f140f7809634e407b8e4903aa184c0da41d581ee392472082131c76012c69c803d03361cc48ca8a351c7e1d640258d3901f703ec71c40f7809634e4004800b042e390c09f80f6838b06a471a419b882201da07bd2e31c690146209846e809739040258e4d01b2222c07b8e5100a2394c010806b0096393406c800b033612740698e3b038a38f410a8297072d071607b8e5104f617f40e18201204a474412d87a11c7e414c1498e4480a303dc728802100d6012c72680d90016066c24e80d300120a6414a829b1c7a38fc72280511c764f940e2841f05ce0bc40d5c12b1c69014602580508337012c7268e4901ee39449218e4708160e740cd8e53231a1f5c943419b81ee39440cd80d9004201ac00584a101a609ec14c82951c7a38fc38b862c8337036407b8e51004201ac00585ff0bf638f4729829923b9066614080691426470a025ce39009638f410a8a23009638f407b8e510012002c0d5812b0612391482981d50f4e392440184891a75012e07b8e510012002c0258e35035606649718e48833309fc244840f0bfe12f440091af23a2340a025c27f01ee394471c819b00963924244840f05fd012e71c819b04fe)) (q (ReplayFast.packedGroup 6 0x4dc473140c78dca167c6d0851f0d16398a05cc34f02d501c6516812c80df362c0a38f9080db04fc09e8dba80d715d429f4027a27e28a2012c1030355008e35b85f0802f08d4500401180220c7499e873d11190046008914b13721c4448e8025133a1b44065890700d601b40118e0b0aea0e8400b402380222bec98a89390842259200bc011018e02e4038806f0046005c364802711520ec41b380f706ba0e3c0528965023e03bc7ea86130bfe26ba013c0b9002e009a036c0b9002e03fc08281011c163664364802786d245fc0c3802680d7032c8a589b9002200944ce8011260e24e4483806d00d6008c00b81271afa4cb47ca81450222259495c837106e9032e8a589b90e2224740128365076214fa013d0c1015100968a589b90e22247400880cb018e009c0118025053e256c9868fa90eba166429889af133e05bc4b28371070a42f4339867f1c161b3c269893913664a9415985c71f9208441de8235074a236c1ad82ee8e9715bc92d448989120fca0c5c0a90315028e1b780a304f10bbe4c882ef132d1d160a893be8e8701748474739906e21043dd879b0f660142218c4d508611cce2d1826e8a530a4c294473185660ab459940e787a215ec07342a185424e848b8438b871606d2246c48d23991cbe04880008abb157425283b686a70d841a9472d810201f40418e988e571cac7da84911f711cae24a848f1f7917d636184ed0be906a62bc81a88beb13ac01a4433886622b42fa471f806e129c51e471789961a6a03bc501022900e603b803900760002349c4a71799143e044850e8d1b306c62d83c518d91a068b186f08cf71b248d8467987020d741a94677819212da032c06500ce3e5a15cc2b9000119c656e831f1599199e0f0828c8cc7020403e8e968c5b0e140d041ab878e351c0d540df88fe037c23e4623820e13441e392568c3f049439042e989aa0554174461d8b2a3f7230dc6350b860562114c4d50b0620620f5c1f10c9a08a40f586988c33170c91e4617a08a45620f6c1bd22a1056e37e815a83d70dbc0f8864d0b2e37ec0f581ec8c2b191c46e4613a70e47ba1d4c6e5075214942004097812e46848da460f83e217dc34c81eb146237ec0f6c4ab03d917e60aa84d30a9f153c9fa45e78202040c59f45dfa62245622dcc80506e239b22d8cac9020604045b545a59e122f147c845a18a7a449c0b3459783e223c22c7d0650ac5110e272859f08861b943868a41035e14f22c5ce630a3f147c3c092728a5b13942cf8da10d421b9425b87810a5e398c34587408a5719fc6d045298d761ad436087568a4b169c949428b851615a20fbc6c903ed125e01784968a2f0da49ce448b819a122a101c6b1040511e62dc8478899b15b470044bd865a0e4a01cc03900ed12ee2bb9076896f15bc44a44b38dca346a255c0d71af50e361c693a68947073c997449780364b72245c387219d12161ae8f8c87670ea41d9850281fb158407e446f80b64572236c065034e47c222cc56121dd10e614a86652459080e35b86bf04050ebe2e18633075d10d63f290b487a70f449ca85f10d7a173c1f383d3146d107e342847a881f452c207441ba30a43aa207c37725862e0a1fec5a320690fde36e930b041e3cd21d7c3af22110f2e0a8856887770acc8aa437786ee0fdc5b4437786ee3f745c683cb16be2d5c1dd8b910a6a2dc426890750daa0fbc40288110a22049c6f98b3887f30da489443f78a6e0eec5c843cb86ee0de21ddc377125624b41e583bb06d23aac37f84c309961abc0df43cb86ee0de45af8b571fba2e3431b86cf1cce2ce42ba856d16d22dec1e08715101a220419186f087770ddc1bc8b571fba2e3431b8a6716be0ddc7ee8b8d16ae24ac49685bf0986132c9d08fa90e1e23945b882310d2a2b2c05583ef01223aba1d8c6c924e90de62bb89fc86ef16ec34d869f0c6216542cc868516f62dc45c684d506f22e442c0837724ca2d5a1bcc53506f10ebe968880a86f319145b8853716d213445ab85bb0b022e3436a83ef22c2204c40b880710920de46ec895f17110de65c68b570b7619cc1d1837917110e8e2e186350c110e7e050843a86f3192c34f43778b322dc436886f1063a1a6c383839686b70d9c6ab434d8bc23f6c17e40e38b4a038a194c0d30b461a3c0714327864e034c2d281be864f168c7ce42e58b422312163d0e10dfe11e413c427381ea0b1a0f6c27904e60d84136418983da0dac17282790312011a18ac05d1cfd0c3e09382f8860306f40938148822f01742809107022d0bfe32585f285fb0ab416a4297852e0832174c42d1042195a170c38503490b763888aee859b19cc6d042c3856621aa15fc1e110721eac6c485e0857b0f1416642b7a0da19ba15ac51f27d90a9e09285d7223a007408842a3855a1c7a007c5cb002603e43e981cf00ae09ac00742a1a7421cac3f942918dc6166c3498708851b18cc998428b82ce05b40d88562850b426c1ff427b96a62d241e38b4a84b70b7c94742419136040c0808b66847f0164751423d8cfe11ea10cc6e30e19064e02d80570325084632c92d30675082e1b384f884133a1422e901a840f01546a4414982020c7c0a487511ee5081632593368407426c20142018b0613547ad916083ff488437841d58cfe45c20e6c597118907162228f6a838312ec37f41b58cfe1c2a05ac6830169) (ReplayFast.packedGroup 6 0xb5c3548df486d70e9417ac4c51d564f7c00240a3802a028c6168627184e11ac6158c2d06ce131434d869f0ce61a143188c29142e1b3c0d6887f08be2e82051c015014616e417a8c43151613fc61e846b1882310c1b384c50aee1a6c34f92530ce618c45a78a17020e06b43d7894717490bd617a8a9502aa0dac5ac810722b2177c402831d0f764f1c1b891ec86d70d9c36590c103db07b462542f58c160d9c314836b0caa05543888b51020e177c18e82f488d7004496b867f09121a6c87b84c9098211ac9d087730cd10dae31484d306ce18b41b586550e222e9c62482b30da617146d4802a8cab1c44546462989a60d9c262857708b61a6c34f92530ce61a1431881ad0c2e18a408383250bbd18a65aa8b2b081e1b3c53a83232031185e5498a5f261e29aa305cc510842314426984c50aee116c34d9253189e1a145a98415189a0ab44bf91588b7300545f384d317e20e945f88beb06ce15dc22d925317de2cf42e281ad0bb62e4a27fc7111875122600892c10cfe1abc35881b50e1242b40f7869b036e0a4c90d40a3a1a21abc051894b039e122412bc25704da0a4c385448980220dbc86892cb12961ac4357867f036a07bc122869b23a61c221b5c36b0d9619fc34d84ff2781118e015810324e1116e26292b487e7185c17e43c9820a0c7c2ef43bf845e19aa17acb5108e245642dc839083871d7c31741ad870a478a00ad14b002906a6008921c81ef0a4c95383b710c100967b580f72159005600a8c15183e2f846088c1909a606b401286851fba3f542ae847b0b020dc460e8b9f0b8a1b4c8218f370b8a21743df82f5035100960d684d31832307c60d85c30c661b3c0128c1d10ba21bc39181a90f7e203443b867308f62e7c0e187090e1616041b8904305eb195419d41c38d761b9460992770de203fc18e832124a22d220d6c2b3055a2e7c1708b48835321743918855106e47cc980822f046a076c0c68ae6804b307c60d86cf1832170c269867f047a2e7c159885d0f7e00942c0903f20862a1421283690cd21ac499d8711182d009611e8b9f056619fc924870906e21adc0d690ac802b00443ad81a9002a1b8c3428fdd1faa11ec1c483870ef2009462089a31846310c9798ba50b8a0acc36981c30c621a7438892031875070e3888d871876134414f8c2e804b3f742c0868508f600946158c2d174210b42e282b30da6410c26a8c21053e189a012c685004a315c79b8628804b1a1479b802482530acc369885c804b00447ea838707121a147ee86e308b626d43888c4924064faa00ac011035200544d18c2318864bcc61f85c30c660ebc3888c2f187612cc150859909963aac0128a8a802b06a417a8129185630b461486330d9e005423d8ba105661d342e2842d10ba21a442a883d0cba4bbc93c822f15d2076c0c64015985617142168995133219cc34383e3264211441df83c910aa216441d88470ff649e4304860b03861d3c26a84db002a1f841f98489092a118c4598155150e3a9c1b483950e0e420a3a7c74f0dd504a6269812918ae315431486310efe19cc34c477f8b8a10b437593210b0221547338baf05661b5c42e46298b8a134c1e38f9908b620dc36686e70e460acc5d7412989a60f1c094863318a61714314867308f62eac15986d31f9118a621683c72642424442a412989a644bc1e38c530b861b3c1d78d870e2230dc1598c4902522eb217ac67f05ea30b4314874d89aa30843ae86268c5308f45d08c2d1852170c5dd82c310f2117a313c7111849117e31986f106421cf45a542f5847a19fc1e384d305ea31545d785c305661b5c79b8d8685eb08f433f8f3709a60f1c17a8bab05661b4c6c387110b82311c334875d084a30d445e880b100a3bec3fc913f02aa117c85b874d15210bd61e385c30d9e0ebc6c3871105662e9c3ae8ba2835330f46138c5109a618a4627842d0352313437186851fba3f5423d858106e22ea42a682b30da6207c43d87b910ba17043bf86310c4e07ec37782f48eff1b4c378831d0bf247a454741a9885a134c62885c70d9e1dfc339847b17520acc434885d0e46215c40f88050cba42fc279823502a2055407f8af1151e1c440d48c448eff10b437586570b022154733885d05662ea2314c62918791de62e8838321c63bca314cc510842004433f8c27135a1a6c38b84c3274206d492486b70b0219a439e8005084a10543144189866206221f1c42d07c51576323855c8ee71adc0da475b97d62f8c5f38bf1078e134c3ad8bef085a1dcc5f68fdd0b02450a3b9c3c7075e18cc5f286e508b51d6e5f184d30cfe1c54402913f0e222fa43ae8be5075e2fb47ee929f07051d4631885ae8e9f21742c082b31cce2e8222dc42d078e116c83483e28abb1dcc8718382876f1ae41db855d1f391d3625785811d55198661d87111885147e62884218e2231121d2c71117d10e8685590a90a923fca13dcb5916962d5413d8b53075e2d3215bc011278605949228445069e0adc336873f0992026c28a435b84923ccc01b4055815a24fc02a8502846702b449f805701f1004e2b88445002608cc2b342ef985a4bfc62841c18ada165435e86b70ac6198409f41ab94be07845474147a39e1faa0a2cd53185904fe2ca8708827b112419440fd81fa19a207bc5d3275503be7c086af06ba279c0b281630381032e29f86e524e6))) (q (q (ReplayFast.packedGroup 6 0x297c54481ab064213540a1828d0b821e0c54847d9a7ba2cac5358ba3055a078426a87a71756170c94e47d7a7ba2b0c5288aeb15a20ab426a83210f4e2bcc2e186331c2e142a3eac23509be16549df84b702a210941a092d324251f4e3d387d10d5b171411a86ac8fa3314c19187cd8b8618cc7a947b9846a25da3afc0150d9215d487b87c715be1ee459e81e10f9a2f9c2ca8fdd1cce2fb45c9875f0f9f0aac14647cd967a00542988be50d9215d487b87c70a8a13543e793e70f991f3e56f81e10cfe08f45c982ab0642050c14685c10f062fb23e6cbe515be2f9c59e8bef172613540f0814e8f8f10843e38b5317d61f2c54780150d9215d487b8af10a6230cc3688325020247bc30987af0c62215c2d78c4d0d32435433992fb189d1f2e00480148f8f10843dcc36507620052254c42d09aa05544f98552850b12a414247a782aa3f747ea858106e2451a3d2c711188d1e867eb8c348d5b244c356478d8dca167c386478b8c6243521b6c6c90afa0db23c3c371077503de07b80248f0b055484c474d82a205543a68c428f070e0c37181c28eff0c94595475f864a2cf23adc5c10cb11d3e26a8d708e9b137c9df473f846a484a20ac59f08291cd63ab82748d53169c069469d870a01e4263466186d206b231ed36f000918be5f8860b10bd18b60b7901080130da40044629870e0c52313c1e10545188e7f783dc8c17182c5ac46179c420a12305c1e115ed063e0d7818e802b4c6400a42a189660a822fcc3811f063e022afc71116a1143e2af8169058a1cd2077c59501dd0cc61988f948023004428745f580224e8a2edc0110be911be008846e864f004419343d380220f4a05ac01101690a8600882a08b1700449a5456b8022234a290c0111c05147e00888f2837f00440df44e780223f12263c0112741122600887f288c70044444443b8022131a194c01113510c56008852084f7004494542458022480a0f6c0110e7d034e00880d2806b004401a41c58ba6139a09ec595248900568a5801480a316549df8fad0acd005600a813d00a230b411d862680a3005409e8571048a071400a813d048a038c2b89253047607b413d83151872315c54a8b5909a217141568107262649dc18e880b100a203c3cb87bb0e461ecc02886d915ee0e4c5d743158e2230c46248b5109a21b442e282ad08e24bd4437427b802a04f411d851e848b004409e80150ae20da486686ff27321abc1fe8245228a0a8422084c9013e3c0c18a8194848b005409e823b0a7107162cf8fdd0829038e008867f258211140e2827b01c609148a9832884f719fc22281c5263a4a9c35b8293036904f60f68015027a309c61686270022266c2ca856d1fba399c1718c291742132c26185c305664e840df858b0e1e1ae43578c2b0ce64efc87b815125aa2ba209ec015091204f413d84e50dca167c2598da10e1a3f741c484150df216842b5863d20ca1d04018852f01664ada13dc5db027a12240f6851f08c60b9c1c282e11faa09ec156843b0e22374c61883af0b71176e24480150b2a15b47ee84150a7d04f600a92c10a5604f42c5853888eb11d434d458b80224b042ca924927760b8a244c0150ae6122427286e50b3e3f74733815f118a04ac7314489802a0fac1f9836903da12240d684638b1630e462b8463175e13442e2880d05661b64437458b8e22374c6188c49174e2f0c26885c505663f22244c3f30a3d0fae00883690ae619fc96086ff0d5e1ac41fe81b50e1219a49d08561062e4d1480883eb0d350fce1b4857307e61bfa09ec01101a202fc067813c88c7307c45e8c388877307c61c8c55152a1b542e18622882b1b942c543f380223f9c2ca86b30d5e07344f4436d86da1bfa1cfd0ff0acd0dae3de8fbb031d07b68a581ec847716541bc41ed802a2fc41d285950ada3f7473380ca802b452c00a41dd83b614320a2c0111eee13142ce869b0cfe0e7c3f940a389a604140894015802a028c0a28c2317c6309c6168ae90c4e15dc17a9253150e2d2c0aa81e103ba0c74190823b17410776156828d10be3f5c614414583ba198424481dd002a028c1b581ed028a0054051836b091207740f684150caa1c44577845f16a107b61f981ed15290fce17084210caa0554269829105661b4c3888aef07e631242e2823502521efc1a043f382aa134c0819159100a1eec391834105fb170411790ac85231c445d341dd802a028c1b584890aee494c0ee8c3d15da2a2c5a781e1020e0bf43d8880d24ee0fb461741dd802a15dc929848901460dac0ee814598a22bdc5ac814503c20fca0eec4d3002a15dc92980a306d6122420a85f90876182c2ed83210b82170c2ef81070c2e2a4433f81dd0dc60a7c14883ff0c5d10ee262823d070a399c2318a9308763f545288235011a2a4431991ba8c172b4422f8a6a8bf315dc929841509a6297c2318b2b0da60de42c085f9207e0dc42e18fd516a9118e0aa84c5047a399c21d808d08c510565a984150bbe0c74190823b1751122600a82f50cc200541b480a306d63c7c2448b5922d606b45d7448985ea0da478f84890e222bbc5a881e1055a182c2dc8ba7051a0e14948460b89a61b4c2ed83210b861a043a88c468b73311c20f8ba689130bd4210436b97d62f9c5f88adf06d629e422f8b3d0d960d9486083a488bf078408391591016203c41e87b305aa) (ReplayFast.packedGroup 6 0x11e62b686fe88eb0d749544377804218c434f869909420dda054c01b015111be26e852e889309bc25283ca85cb13941724447a54e19b2210c74b27f209ba1e5c4df0ade0e9614580ed0ad10e0e9a887811cdd0dde26580d2847f11f411f847e86eb11bc281436d80be3fb21b5c73d03f10bf626f82fc82db03b40b643659cce12b423d43518f0a47ba198c5930ac6133475584470892330217ec6c91de2469a173c3710421044e268810702250b8618e933c858f276c6e5428d82a205541378c3a83bb0acc093915506ea1edc07f836a835708bc0c641898372034a00ad14b002903de30f907a818f0e040da8f810bf206c44728484808f06d41c383890cfe454c2b540258cfe03dc0da4015802a1b24023802506ba0e0479d8c1f018e2bdc0b89021152a024407e848502a206245ac814f1e4a2eba0a7c38106ba1b9c733814f08f50626198802481fb19fc0ea81b524921aec35b80fd06a9031e0a18025808e314400a8bf103ba312c0d58af70f962a540c486fd06ca2d6430582ad004a031c62b85c5046a1ce42f086310d3219cc96a91f302aa215462184df1e2d031e54a8bf1137a19fc11e80e3175e310c0aa9153054230e42c184d505ce0dc42a7402597e20ab454a8af7183e02441638c570cfe009462184df018e070c62a85c31e2e1e543fb8507045e3dac34d84251ac5009611e8baf17e215140124189808e1f2c54a81ab15ee07746258bf118a2005433d8c1f03122d6430582c718ae08f41468bae858f0ab404885c5046a09941448791068221440a881550cba310c21292e8851b19ec5f884f9188600962ae802518aa30e42e186d70b06135481f4189808e06ac57b87cb152a307c04881dd18962fc4628801505c206245d781bd188605547b2817d18721d9c012885725de315a144c5c50f7e1f0441d879710ae1794283845d0cb906ae02381dd1896314400a86c904160d9c44384bd0cf62ebc4728bf118862a5415981ab18aa05541b8838927ea05ac3df87c10f8620ec42b8823051106ae2ae81aa8513310c8fe8c390dca307c12c89b71376170c1468c571d0210b4990865d1fca154414486750b0a45ba146c3670cfe435434d87090c62239c16341dd808e2fc462880150d9215d429893e721ee30e45d78af70566077454a874d07620d945ac860b051a3f5462a85c305ce310c26f85951e2e49243df889718ad0b9e7ea8c550b860acc36c84d5207e1ab42c0924918ad0a365ac86c90aea43dc1b8831f0c5d077600a81a58d9215d4889414f86a24102023c047002a3cec1c08fd5029e05c40d281dd204219543888aef182e311c5a880910b8618cc0f085e110823e543cd831d04ca0a3411782a90cf107761988046834b0054023842102e30d741d8414f808e050e1c088e4808f1f1c0a1804705ce08f41c284bd034a198432a871117d22bbc2dc8b511892170c31981e10e721782023c04702861f1c00a814f02e20e9438881dc85bb10941e541dd95de30ec3988ba716a20bf40f084df0ade0c840a8920103ba1a842b488550386109439f8c4882e3050c02382dd02e200541b2867b09fe06262b7852d0a81053e00a820b09fd011e0a187c7029e011c173823d08f619cc25e818905c205543888aef0b722d4462485c3055a4b520c4c6610ca9011e0a781430f8e011c0c482dd02aa0a4438882fd85662bbc5a8832103c207747eb885e85bb050c3e5865483bb2bbc623866716a10626023814f02861f1c00a88870caa05540c48290835743dc1b3847483131db419182b30e22311c5a88f25051a02340ee4047916215140a1801506ca011c16e8291035600541b2867b0f8e053c0a1818905fa05541b685450d920e0c37284b30542137422880bd01761d5c0b58711182e4b9462442fd82aa0acc36984d50fa506ae33d802517360e0a012c67f0d921b9426e81d50e122184012418983560052023c365029e050c00a86c9008e0a4415982fd03120ddc23ac6e30d0a3f747ea87a70d360e1c26784790e690dde1b280150cf606244588143029e0a4417e87c706ee0e0c36486e50542137405e87571bdd0e0e3888c3086ef055415986d309aa1f442e2871110ba305c40f90be831319fc0c4869a85fb00540a181ab86da19520a7c3a502871f1c3e5875f0e7a050c9f38015029e06ac17e82b307060ddc15981e106420b3c14687a90f7611d437186851faa04fc1b89393188111d66298c3f112e137c3a2437786ee1f545a743838d9215d487b853103860e0c23a8b4c87070acc0f08321051a1dfc61f41c38cfe1b8c2e881c307051dfe26f8595277e49240a891fa88eb15d436486ff0cfe43dc5a784df0b2a4efc07192490f0211d45a4838f01220c8c0938e5a85fb14c49ee8b2b174a07842ca8fdd17561dfc31986808357297c0d58a6b15160ab4190828d0b2a3f74548414f8a624f74364857521ee2b0c5288aed15a20c842ca8fdd15e618cc080861282874f9c3e387cb0ebe1cf400a86c90aea43dc29893dd0fae1f640a1814f02aa0bf426a8b4d186e0784190936c85fb055415987a70d5a103c62981e106420a320a7ca5f151206ac54984d5029d050e3af87c7002a14c43e5873d0aea1b2487b87d70fb20acc9ee878302aa050c26a8b4d03c20c8414687a110bd050e0aa82b30f4e0c8c15987cd03c2050c17e89e28f9b1f345aa47838cfe)) (q (ReplayFast.packedGroup 6 0x58e0b184a90ace1b0438d44a982c615a20f3c01d03ce25721bbc0c90acd0db608093a885d3171c96a42e587120012148c42d01cd08ae3698e1083d708b4115814d05321a620afc2e509ca057c7aa41dd884a39ba0b8c71114dd03de1c08fd481cf0acc3dc40238e7a008c1b687510c62039c5aa863316a603dc0f583b10f22183a07bc75101ce008c5aa863316a60db470680e70046297c207836d0ea22d543198b530c624e542e380f7169205c445b85310eb64d3434f8377169a2cf43398cc10b3a0ba425b8b4e82e3039c01180f7081e1d445aa863305222d4a07bc02301ce18c418c855e81cf039c1b68e0d03b9039e31880e70c1e0772073c0e703ba0db425480f70642008c9f3817115ea2a4c3038c1c82e318c41b6802303ba039c07b84a9055605c42e384ad0ebe1d3445b8531269a0ddc57586730d0e1674707937b096e2bb23afc1dd01ce03dc15584a902e2171c256836d004618c445b8531269a0ddc54486730d0e1674707937b096e2a2a3a6c1dd01ce03dc15584a906da05c42e384ad06424f9c303c0910aea17443cd44ad86da008c3188a8515ce22dc3ad934d06ee2f8433986870b3a4b549bd8155096e3052254c02309521c4462444a981ce07740b8829186da18c49ca80230ea24f9c3888a8d15de305c45b934d01224e3c790931904a6083496380ad17d208d474b85ff1d1103de01180e706da077431893950d924f9c0108bad15a229ac5cf938f1e4202440568035052215d4080800101da03dc5d28453085a39d40aa86ff06ba2e4a148d3e700460a420eec023002905c6011875115222bcc0738c1b01224f9c00a8bab0e221e8462340e780460054318831901cd008e1b687510c7218dc0118b871c1a18e431b8b870c62183c31b8a6502e218dc5ae840f0c722e1c31893e7166e07743ad934d0a622d1430386870d3e2dbc159937b0b7612a425b8b7883bb18dc3b341718c6e18c418c876680470db40118e0d00460db425686390ea24f9c96d86370c724f9c5eb857d06d200141b8853102e2324c0ee8c08895b0db40118e0d0f09008e1b68023095a182e2ba86c921ed12b63a8877f0e99008e3a8836d095a182c3af83210c620c642ba85d10c6e4f9c0118b25157631c4048879a804700841b686311e424e5418c87510046295c54c88b704a21e843ad934d06ee29fc34f86870176167411a8cc1037e12dc35b8aab0be210b4021900080470db4318832106321d4429888b70f061e840488b1106ee049c1c4859d02921c3402180228f430db42ba85d106424f9c3cdc631116e3c841bb869f01760e242ce84af23be1c340f986b703b617c470383bd12d21eba3c1c631116e4e5457e875b06ee3dfc5fa869f0b3a1ea466087bb096e225c0aa8c628ebf15d42e88631063202b49ca863727ce00845398adb1e4200d40808bb30122000431780ed116e0ddc1c4859d0371182e1b684ad0ea218dc9c7863101ce02b49ca860b0e2232c2305c7510c6e182c3888ab08c1718c4790860b0c6e1d443889319163631a4601869f012208d49b183131d2e03642098d4481cf1d441b686ed0c620f441ba85f70a821adc07344ad8ea218e431b8ab527ce2f5c65b8b210e2212b4155836d0a62324c2cb8c6d012205c460482350952328c07b81511e49165e318831886db165c1b687830ebe1e6a3c8c36f0c622d54319879116a51d7e1b7875e8f370dbc318879100291e0e2cb836d0c62183c00a44718ada11c230fc61f04e11a360838dc48b2f0db43a887830b2e0084318869f0996130c26380048b2f18dc31c868d0b2e12ac642468d8c6e18e42558b868b2f1a34255c1eb0b2e07c46fd84ab04f11a3631b863927ce2f5c19082ab0d191e0e1b6878306de18c43c287918d8e43440f8939d06251e163a8874c8f071d443a6836d0eff18c4307475f8af24d5c00a475b804218c41ae869f0996130c23183948d1b18dc31c8631156a041c6e283190b1f0f04346436da6320db2238c6b70b1d0db61b686ed004218c434f84cb054214fa1b6c36d0abe0db400a84710eb61c446128be906d20f249ab8573187511c61b680150ea21d6c19082ab0f4a1c44624847115de2fa42e382d1046a1ebc42b927b26991d6e9f3829086db18dc3a8875b0e9a1d9c31893e70ea218dc3af82ab1e4222dc106871118fe0da41b6935703b615cc0518c9e86db17cc2fb911506da4e423adc6370ea21d6c3b3c71117011d6e3a8874d0c6e4f9c318875f06424d34339871118fe32c46018b1b156208d40258107128e0ef43d785f110ae1d6a3afc71117a51d3638884ac8a1f1cfc18941b186ba1b8c1c0848501de3e0438581b10a1d1d162e483748e7f035c13a473581ae35d22c9c42d046a024474c40f78aea137c13785690b2603da375c115000112ee7d485990976131a356c56d051519d69db810725ed163e35e85950b1e04fa333c36f26ad19562cd80d288df015c02d819485b7167c2b78e6281cf18c416d857b01ce4e547f4862f08de167c877905d13050dd61e885f081cf15f431880e70bee042c1ba41f583ea07a401a45d180360f5c2e883758c624e5436380210be21af435b837485f70bec82b462f81d6044402d85d08c3f35d413a460b84a202f418945d1804218c42fb85f307ae147a1e6c3cd0be116e634f858589921304069454f8b8e1baa256c6391285) (q (ReplayFast.packedGroup 6 0x32c18886ed026225420b6c6fd037104c6343813103be14fc2ba816d03731a1c38389cf0d3905b62ba86891cf60e541ae869f099616ec244870d0d72079428193b902da06e20f2c77111ed077e7d488350d3904c600a869503ca15d429883b1253221c49d685bf02621c1c1cb8221122224fc3b781de83cb0f6439e81150d2a19fc00a853f0b323ea4986838900f216fc37e86f90732088446d80ad003a006c00f85d7016702cc0f281de92a325442dd869a92a31c3c30ec7170d36130c34e434b8c62046e86a80228197187418886ed01de165439e856d023619fc21080ca823703bc2ca856d0e1e1d744a1838902ce046c9f1874b0a7d05162bb814483af075c1a547b98ade1ee21afc6fd06bd055e36c81568ef319f43bc452d8ade14b2317c62f0229252e39e91a685b71b9416d414f829e36e2144c1e10511011e96080468fef1c443fb47d78fae33024a3c6d31b29250e6db8708924b25d41b48eab09962492482c23516811f3e5ea87cf19611fee15985c3066313447a941cd92ea15e419881cc889b00dc38f844c884315d426f890d084224123fbc7f70ff519de7108ddc810f021c0458566826f04dc7c441c18382167c33b43b7876e19a2085c6bd02160f9a054c0a90c1d24e62bc83691cb12416486874a86234f9c48242c1858227c4188462d8b3e399a307c5790c1e18b2245c369262d094e2458252909b21343df492f958a181c5a0492d85660d02495c36f0f9524a60838f7513ee1bc21fbc14307ed249626187dc9247167c827491d8e222b6248dc67f2281245e36786d317a503f61ae838101f9244648885bb09861a542658913898e1c3a488c69b275a236a486c1250891241e8068dc2920b23c43268d21116e3c8447bc20d0f4d23ce3188a310045176e62e80911619101664a8ca519761014637451f8a3e176a477cbf7085a2ffa473c0a10ad50a163428fdd050a282243dc0ad0156006c43d48dda4de4b1c33648db8d2a036c24448d398de32942168cba83531c1c0d448cb8e22294a0e9c1d321d9057e37291450b3e057a432cb0716062c2448b8864918b31742168c8a915b4aac12b48aba33e028490882568e77109439d48a98e222ee244dc89b178e1b545ee489b8dae1b6464c489581223192449c38902cd223e3188f79004522362728a40905f19fc96088508f4b49dc64744f59e1613d23afd095211a1e943af47a7905e089a356c3a5089e41ec067811b0ac917861f785e0884310849f186ac85df209c1774741896a10b43ff47218e4232ea337c66f0cd21a4494b415f8e82057a274c4e90f4d222e2168fb49113000469f81371cad047e08f84131b1d220600e820c90fb431c8b9870a90f702ec0b345d38cd619b42e9844c854b05ac0d782a490ef1bb42a14875856644f2437c2b91e1921a600c8866816b02d43354867805a0f7c9cd47738ee642b20e0c56f0829009633f86e50a56009209ec67f004b009438440138b2a070409e80131c3d21962e182c290c7087486a48518b0a1a6a426c87b0de1212662b8c1f085a310a0e6c1cd01a51fae93791990cd10fc61f887eb1ad9211e94c82310d2d20b631a933e8b1f209c41686370b1d210e445883589961a7a417d2430d3d0ad69b882b504dd1c866058235164510867af93cb08421c82225c1610ae613ac225856884bf097c59445e18b86182442185e0905b18dc31c8c84904f209c64383c1078a31ba413c3c3078a3172410c8ff046a263a40bd05f20fa097475448038a763a2c2a1468f8dca1a3c9404801a2b23222036c06d1c0a403c09d8fa68ff731f41e08c668fef0f0c1e28c588fb72ee45e887db17a90bc67d2908905e2411a3f9c40d20791fc63888b1c8b4b14044ac43f18b4a05047a741df87e21fc40ef81350fed048608f8d8f081a048400087f302ea3b923f8c1370fe21fca3fbd3391ad11fce77f840d1e011fc60a0813b1d92103476547ef80620f7a3f5cbc51b150f7633d83dc8fbb131c1ca43f19b021f741f88d828fcf15d487b405d80ba0f7a3f2c40d20a101be1c3856a80db01b403747e19b9237342048dc68fbf254498047dd882e10347db40518ada01423edc3c51a8e3f023ecc3c52262257a27dc4fb0d85051626281450b7d1f5e01881668fab20e44298f99215e4c823dcc4df0f720eac2b447d383b609921d7c3c5075d1f4615f90188f9b1a9c27a429189a60a423e5c6c7262d0396072939d01a50d2e35d826d06961c2a3e3c64d06311ee626f934904dd1a9616786a50de107de2e481f682170434085851e8f4f447452046a98b521aa23d2c7ed081a38123d0c103020a297a0c5c131250a4ee405d818a8f37024411a8e9a8f231c445bf478584e209e43ac93c48f07133c091452587de41aa1dac52507691a761c0869c828b16540a2477f86ce4d121d4c3a926491d9e18f8f7e817306bc05c4529898a439a1adc36106b514963728524892f00c424b43cd8b9a0f321a5c34b0a511486197839083e719340f9438d819a0e321fbc36726cd0f4e32183f6816f02dc290410982120f4a273cfab09cd1d7e84690950812427a3adc0a104f11d3685590b1081a38ca224c3cb089e033c08d84488843033c2104157824e055c8aa45a7a2e2169c263460f8af245fc07690108c0f0acc449455f819a16aa25bc0d70c3d127e24f84a10e1112b636986cf17ad) (ReplayFast.packedGroup 6 0xe1c1c485850d36122438188aa838702d40138321007a04c4071840f0bb21c4400a8b63158a2d0478983c51e2a08d42698b6d14020b345ba40e3816a009c19085d7007a1764458846b0cfe454c15081c30e2200545b18b6d075e2e02013c027270202d2013c277016a00f401386c90af643dc03c80e3056f0c74023867f0d6e454c334843f098e0e5a071c7110bb22f545998b9714de1ba41db8ad8804f009c13b80e30bb21c445e48bd51772134c7898014804f09dc071803d004e1c445e48b3314de117c5dc4027916211ac33f8ad9159e2b4c5608a4f15ae454c0839159054220140138ad481c709dc01e85d901c61c445998a6f1772041c3ed801484ef02d401e8131863a131434d8145026105c674886051d5d04a6960867f01c64c7435e86b7056e06d205ac0b50c72048e2ec8014816b1cf401e81710d9215ec87b8171007a3cec0948277016a12ec09186d31239048e05a812904ee12ec03c803d02e215ec1ad87110eda048c19886330a150cc6150915309920cc2091c4df0de2184c43c80ff10724cd4091435b8e222b8a094c171007a3cec13b894700f202d413b81710b8a00f46ca835b0e222b145308b410e62189c07bcb7501ee05543df92d5025219cc26a915305422db2313c35b0e2215ec26f9019089b1ef4429892f05bb0b74909435b8e222414562427782e21b243f38171089a14c41ad86d10da609dc56a435b82e202d41ad803c889b00f405a81710a622cc41adc57b098a1a6c198c6730faa40620b8c17102860cc405a835b089a22a4155871123562c12226c92908990d6e1988d410662365436987110de221e472e8b50866305c401e82bf86ba0e0486086af1f0244ec38541df8ce61f520b8c0b5007a0afc1b3835b0cea05c415583310e22238c0ed892913c22fe43ad82a103be31da198c3310e222a72198c2ab11c6076c36983670b8a1c4419888c1154e1d6c15041718cea0d6c31381708ceb0d6c15f803d016a17143298d950da60d9c388891f16c62d0439883310d4a2db21adc03d028a0afe05a82bf06b6113425d871112522c1225dd1ab0e224d1a226c171055646ac465435b816a0afc03c85c5007a17646ca86d30e222b145b18b41046a1cc41988b6d0542454c3398a01078a005215fc03d00f21bb4262869b0d0e12ec29f40b5807a02d415f86c90af643da15fc0b5028602d41ad82bf06ce00f4226871125ae32045598c050cea3244352c2a10dca22aa226c14500790e9e2bb877721ee1ad4358844c8357076c0d5435b816a103c15fc46b007902d605a835b074e1a943f882bf04ee4062352c03d1e76011c33f86b90d6e1b3433487d10d3611a409180ff0e22184c571463396362b64587874f16290e9e1ad803d08b6043c36986f110f21eac15f8f730202296213bc1e104ed0d6e01e80b51e76103c2eb80e3008e19fc35b86cd0cd608bc37888790f7a1c4407bca6116662d0443a8b74816b02d41ad83a701fa1fc40f0871101ee1f3a1d3c0fd081d0d6e1ad85d7021e1a9452c892916150d6e01e845b081d02d61ad80b5074e18cc3888929190118ce03c803d0bb2189c36986330d4a19fc8a982a1038624a43788ae110ca21e2352c6d30fa118ce071803c8c4f24a445443a786b601e401e840f1b2a1b4c33f91530542070c3888b6316822db43fd8b80816b0e9c0b886d30e22294c05a8a7a86b70d6c2eb840f021e1b4c37888790f560afc9348b0a8baf116c01e435b807a176400a845b081e2a8c52c8a81078a189a01bc445006e0d6c35e82b6889b0924464871f233e118a01ec5d90e7a00f215dc2bb0492492c226889f07ef00c40b4403d8696175c192803c876f1ce4980403d87ee18cc2eb803d002e076c1db801703b62ed447182ad01ee2e52319c61507ef175c19285d7007a005c0ed83b717661b3c1fb45d78eda00f400b81db16ba18cc93c883d10fe2cb41918b2d06671b4c378403d869600f4192816d0e220c8c599416d863a4cf409880ca807b05b400b81db002a0f0c01e8841107a1ecc43f86a484571dc4199416d802e08ac388816d0e222ccc36985d68457005400b81db078600f441e887f0de208ac14f8b308baf076c1fbcf2324f10ede15586d3270e0b3a1d3c71114c10a4e35e83b6844f19fc3ae41df82021b4430940b583c21a02059c0cd052602d200bc76d27ce0c440598017095a077a0f2c091085a3ad20efc34b0e7a06e696d87910de221e43d587110371005e18880170c72005200bc7110eda077c00b84bd0166245c188818d0a1a1d641d3814304464d1c00a831d0de221e441c87ab05a2079430d8101152d07960808ab0802f0d2c00b416d8eda2e0200bc76d0e2207940598311044e11d423d823d0ce6005400b83c315f205b454b4017802e0c940b6810116362b8c3678612802f2acc53d801714a5089e48b83250de221e43d582bf14a61d9c56c41e58eda1c440efd3e701661cf45c086cf16b60c4459983230de221e441c861b002906e6557876717a105b60f0832502020afc16b88790f5e1bc441e928c81674f9c0594061a3be0184027874a82630e640b68396819718741cb40b381661a1405986470d3102ce39e8311019606341b3850d0eb21e148f082270762005408a83d9026219fc34a913b07ee0e542df802f006607641c486f9016504c696b869b0e2e130c26388e48197))))) (q (q (q (ReplayFast.packedGroup 6 0x49dc2688113100a076c9948cb905ea1c8a009c013197208cc5228289854213246fd4233964e06941d78c89157a003c6598c730122315425a83c124b213da009c1a5075e4f9c5ee82ab05923224522932904660b5463987af107a004c65e8055854219fc8a9401391f63152007c1a5157a1cf45c7800f19724ca40098cbd00aa322471783c518a901560098cbd0e7a003c65c8b2727ce2f745c7857500aa14c464c8289194e012c79d8c0c85131b6426a859724a901560078cb9002632f42e2873d26522c9c0d28abd18e6024402a8ca7085a3cac2324055834a004c39e80ef00a9004e39e800f19724ca459393e717ba2e3c15581a508b631cc1198289194e14c40094289834a2c9c55e873d171e4f9c5ee845b18e602441448c0d02aa3c92144c73d001e32e49948b8f034a0d741448c730cf632241d793e717ba38c462a428986ba1cf40078cb926524f9c5ee8b8f055606941d8823388ae32241d783e905aa353c3d885e5101a1f32007c73d171e069455e8b270d8e117c65e85cb001e0d747f085210aea31cc11983af0122000421982c501da149a007c289194e069455e93e717ba1cf45c78b27181a05542d581a508be32f42148c9927ce2f7439e8b8f063e003a22fc289194e4f9c5ee873d171e069455e8b2708be30340aa86070abf1efc3d6876688bf2c9c2148c99034a2af41448ca70d8e0d747f085210aea31cc644842d08be3152214c289194e1cf45c781a5157a4f9c5ee81010ece1ec4406853110010a2639e8b8f034a2af459393e717ba0a242bb842924c6157a2d5cf4718e515de59381a527ce2f7439e8b8f0512004e64c8abd0ece1ec44068e551912137c00993bf0abf31cc0a88f4685131f1c144856d0e7a2e3c0d28abd164e31cc0488055075e157c214910f09ca21ec6d786ad0001157e64493e717ba1cf45c782ab034a2af464c889b09a231541e081131f92076c17ac5c1118d01565938abd18e602442b68b8f09be0154486810100010a262b68dfc834b149414482f50abe15dc64c81a5191232e463993e717ba22f440785a38f6648920d2c1a5051115de2af8cb905924ca414485770b4632242d585d7a7ce48945ee45ab8f5e1ec441e880d24ba17922d1c531051115de29883e88abf0a2416ec6c727190a26144857719710a269f38bdd00122c9c2af8cbd2042303411a873d171e0aac16e8c7306d24ca41f48289139242046e54577801232242af8cbd19660b7463983690d8e4c5c653901718a9157e0048c890e7a2e3c9f38bdd07d645ac65342dd8a8615fc1b492b080972c9c11a8b8f0556137c2e293291e2e1efc42a82dd0c0d003e55e800f077a0f440258c88801f2af407c800f03b6329c8f2815509aa1ea44f1913f045e1cec2a945258e7a2e3a266c73d16b111be54f803d0b61100e63d8c650782310a0b7c0130b2a15dc35986fb0d5e159409f870d035e0a6c0b780a111be09d215cc2b910dd025600e809486c70da49c541ff864a4f9c18f8bae836f06dc13d41d58b92190c36e820f0c55048e091873d1699048e09193e71745048e1b181231866075461a86d726322f942018aeb229630e49a686730cfe30dc01185c7046a07fc32c4403824611ac61943b9820206f49d44363824630cc18e93e717460c8461c864f268109ce11a906123dd093e19a933c83ab1a14091934d186507460e88272832733044c283b881ef06540c880ed27a9015e292864d039e03dc46c927f00ae14941b581930afa087440140f78a4a03dc14a929706c648ca07bc69b0a4a087407b80570806402494b40f78afe03dc1b5836908dd03de2bf8057099a14940e786c70bde4d5c2f5925f0cfe03dc13481ef049e07542af870e80af1494326836b00b6015c8bf4525a1aa13368109372887f133420584191b650dae0e7836a81ef03dc2228883087d144e0f0851283bf13142bb83190d3618c40ef43ff8c2e0ffa290c6c72181144e39e8b3a8a17184494c44cda02a104c6d844bb80361fba201c0bd1e710e8e1d18402870b22ec09d840d1f410b0637383850582399a203c8a30a7d0316017801b03f100b6062802d080e00840448a45140e26f429288211499122655c8c0b194a234c39081551fbd11ae0f8831088bf41d41e08906889b225458b422da3b6379c116443f8b9603e4222866e886b190c37b43e78b0a120a1dbd12303010ece55f810719150ebe644810715790ae600082b904c23c9a1d1c12507650e2e0808a5a825b05545be407180e24474096437b86f60d742904365963e06f452d427786ca09da086c57d021a1d0c1f3435b83c218d42f04331878610d430d42ed83c20eda006c05700190b3681c903b08221f8215bc6e7071604f213bc5ab1ccd070e02d81f883530da43be416f8aee4e6426680d281ef15fc1b18dc101ed04c62d193a481ef11142c840e3a1d6118a054c939015205ba01ec03d0d923a8401340b587120e1c263856b0d6e07ba01ec6ed0a86009c0028389070e25d40d48924804f02d4377873d016a4e0401e80e30af61b2405a802706421b4c2ec88b121ee04c40e1840f0b8a1c445628b4114c208d4159801501ee1db45c08b410d9215ec87b8ac5046a171426f8415089a2db4409884507de0e8c306867305da454c34d85130982160448941c3807a02d445882b681c7038c05a831d007a22c40e18367278e) (ReplayFast.packedGroup 6 0x294006845906ba3f8435a91048033073c043400d805e028401b85710136007c00c869f1e76003200cc0a5005e028400c80370ae2026c00f8213015e19ec26f8ef105fa12a48f3836b068a02d434a829d0b0902d6380869a815f0034239847c814b15c406483770ac61acc35c8f1c801b11cc0068480814315c46fe40378ae200dc3638129118e23c41ea86bd0d7e1adc2e793990a3e05948f389851bf500662b8801925e2219a01bc0370ae23f8435a86788117144c5ec40898df61ad41ac403786ba00dc222857101160324044802f0dfe1ad47a083550e36092c2c293de81371b2c98d408b8ac20322043d1eb04a100de0178571006e1bfc1a1834923ce137c27580870a2a120404583de810f15c4017803723921bfc1a48343010e029406f808b803a022c34a829521aa0942045d1e70d721c2a043c0370ae21bfc1a491e709be1ae41a384c9047d00de04485710d661bec35a86af095200dc0438514806f1acc2b884a90d5e1ad437d8089006e021e7c28584806f1acc2c886c90d96479c0b28119005e476c1a785710112151422b80df08fa02f404d869b0d3e02bc01b8653049a00d41cd80870116018c0a08cf119f633d467e8cf908220a0404184870465022e66c8ccd19a2335c66a8083090e0662043cceb198a34446898d0f0076066c0a38436806f1b241818250805f15c41b08037005e058c965808704f209c4050824300222142043c02f0ae20d8437f92cb02c600dc043824304d602d2043c6b506c24b2c13a8353014207b434d84c108c500be01b83610ae2158421e802f0dfe0d8435a871b25ce0d6413d80a10992091a017c037088210f42b0808b0ae20d84017801b058a02dc38d835904f6090c050827907ce006c2b8935703f900de2b88087006e15c41b08dc10ac500de01b80c8848f0d8413a82790906091c2c54429884a12bc3ff40cb863a4cf425c873d0852003c5c580cb081e17149f3867112662cec18e845f1f2a2d1c9b282b3072e0dc41c4838726f208443df867310761a6c30d8585086910a632384288197032c30a800e81970c74274867f019513a633f873d170a12e45c58933063a3e5439e92b508be0e5c1c483870b0a111c21a842519e512e632684298e7a24cc9f3831d07a71db41d1c1eb05370e5c34f869907120a6c38180d90ad507fe025822d07a60c7c191873d1709012e3b693e707a61cf41d183b7063a4cf43388f95173a43545ef8bd90a262cec00781ff22d218d439c804b06d20fa21dbd3e7007a4b6a1d1c3a3045a4f9c18e869f0626036432081ea874708b49f3831d07aa1a7c26491df03d61d14401422d83524f9c1d1853507d21cf43be8367045a0c941918429022a0f7418c83b7002d10a629883a2845b4f9c1d185350efa0d9c39e867103520fa418e8319086a0244116842888bf07fc5ac4435a7ce2d8418f8bb6885314c40bac5b10dd502669b893b901323bbc0ba8f08874716bc1d143b795822cb46f3872e874706a49f384290e7a0e8c0138325166a0c4442183b687470f4c29f81a907a60fa439e93e708522cec0808bc7001e0c742ba8baf07460fbc21a8f630c6a2f640f5938f0d3e132c8ef4435a7ce0c740f587ed0d3d10ce76985ff1d7d10a61e98323063e1cf45ac831f06460f4c39e8b73024e003c0d483e907de14fc2ba83a30e7a4f9c18e933d03d619c418c91e11cc22d840488e5e87d30fa418f83230e7a29a21f4d3e714ee0c9439e8a5c87bb040c0808b2e87a70c749a041cd8e1202a435c81cc81ef478407b412b8b3e233207ac12b01ea13a21dbc31d03f34f9c0f5401f8066007c0fc41fd87ba11ca02fc6dd03fa4f5c21a83d300be4442139c3b704e6093c58243b7876e320c1398b05007a11ac63e43b784e612f4582427384e608f433f914b269a320c01e8c7c84e7452c641827326322fe2139c73d16c60ab46408235007e31f49f38641269a2ee463f86730642171c139821106e204040028a9c829b053414c9190875f165409f829b0e190e462d3911a85eb0d9c9ab42eba0a6284c3ce4233833a12e20d5ccff0dfd06968638698816b161428a404b855a0784980823511c620dc18e87bb0eea0e4201fd3e70079004e3d08a8702022d2a007c013181a0e04472800e802700fc00784ab002500fe292800f1492003c009800919120d9c363933b196624ac653836318e631541e09017197a1c5448d803f1009004e007801306ce2914023c8e50cfe1a6c05a80d70a1a218c1cc40138a4a32f40098c89008e21549f38bdd056632e40078c55078a012c99e8699063a19cc4e481ab23e5012e65c8c5527ce2f743188fc10b462102023c5250f5a175a009c525001e082c6538009157a05540098a4923d9004e55e93e70abe2f72007d3e717ba2c9c0d28abd00260bd46398f3b181a0acc39e8b8f046632e40258ca702aa003c65e85c505da3cf496a400f80260bd46398f3b181a069455e93e717ba1cf41198cb9001e32cc5c7804b194e055499482b3148a0154023867f1932226c35b866b0b0613541178727228e0bac4f1423385ea31cc119808d002615ec1e884830992003c52282a10a8108ce39e8b8f034a08cc55e404b8af6012c0948cbc85eb149459381a5157a0244119c00f19664f9c5ee811382021d9c0de83b68027149464481a5157a4f9c5ee82c905560ebc0098c991136)) (q (ReplayFast.packedGroup 6 0x29c2098d671ad61dec6a840a787ca0fd45d581270e5502962ff84331dea04ec6ac40998246104c6b38d590bfe0262009c019005a0bfc02f801300b74cdc0a640138032008401680c900a614d43e386c700ea004c02f80430072048c2099007014a17fc2fd805b026a369a009c03900260fbc052c019004200b4064805f01fe1f1c1ed80530d8e04e439e86f3014a0902009c019004200b406480ff0f8e0f6c02986c702721cf43798013014b4e241028fee808700b406487c70042006402986c7008614dc1f88075a20e14d409793230dc20bea036cf630282388a02fc7c700bd00e600c87c70072017e29b805e8073006410287c70032014c29a8847008614dc01c8021220e04bc036404380421f1c39e81168073014c00c8535108e1f1c01085371aca3c048838205025e0bca016c7c70042006429a8537220e00b4102812e805b00b401080190a6e1f1c36386bf0d6e415c02c85cd2762172429a82030b9e1bb402980b501360fc401c8001039601d46b58d510a1202642ff85fb1ab2010c6b74099992e32342168c5e80eb176439b403980a6006429a85c9040600e4036c183028204da01cc5d90f8e014c00c86ed004214dc2e693b10d8e1afc35b905700b20fc401c81410826255444440398f8e014c00c85cf0b92008429b85cd27620fc401c85ff0bf6016c09a8da7008636f202dcd8d1aee010e14c9337041900e600c86b70e7a008429b87c70d8e1afc82b80590b9a4ec42e4917f048100b600c85350d6e1bdc01085370f8e1b1c35f905700b2441c2e693b10b92080c04d8f5f0dda014c05a85d9007200b41f84039a3ae2332016c02d0086104c01c884f0c7d010e80e813b1f6900b66da8d67026a3612014c41308324292010c0190be21adc99340198d3e0b7400c873d0f8e026c016806b004204047d9402181361f1c00c802d1092132c01480750aea17440538531272a1e3c39e8053008600846aa8077087d0086014807509961f1c2ba85d1014e00842d2805a804302d426580290042130c2f886b7037d010e04d87c70032212439e8053008618bc08b841908260c6c21f40438f8e006436385d90002010c39b8f00808701b4021841908263d4203ac53f016a0064016809b0f8e1cf408a85b1013201ac01484cb045a1b1c2d68505014a06ec09d80af1886100c03a84131eae3b448028f60815f2314015880f0f6602bc2168b610bbe1d9c4778475176d02be015880f0f66103c2ef8767181e11d45ef40758922018c0418c6519522df4621840318f6162421580750d1a20ac15782b0814b16c408a8f07110a0d9c05581750bb611342a488f50055026600c873d0b62045404d87c7005a01ac0418053016a35546b581bb092208b408a85b11abe132c3e3809b0d8e16f417a8fe126a602ac0d28d611aba05d46ad828704ba23e48b7402d8f8e026c0c980190e7a014c01680990a6204542d88d66813314fc02987c70136064c0168db50052132c00c86c70aea4e542e8878f014e38746a6806d0816010c709406d952a307c04887e715ed00b600c8641001e00a401087c70136064c26584c3016a399c26382a111ca211c79088b701560834016901d0bfe3ff2016c0290042132c15080b50136130c29f81bf0d6e17c426388e50f8e064c01680431d6500b60cf8641005200843e3809b0326132c26180b51cce06fc15087dd0d6e211c1ae8f21116e17c49ac820d0e5a14fc0218e9d1d5a21b474740298f8e026c0c984cb0032014c05a8029216640a4715819f00c60b7479084ab010e02ac052908520e23ad4150825d01e62c4c2c38b1680531b1c9c680530052026c3e380190e7a1b1c035806d1ada04543f3802c80db36ec07f817307e227ec6d1402981361f1c00c873d00a602d401480ff02820fc481682dd13f601ac7e881011b2500a616e80291e12006439e87c7022a081c03b85311e36082480d8847183e1034811402981361f1c00c802909960b742de86c726ae3f841c7836700d6018c04180ab034a01b457f8c7518ca2fdc11a8817085e0bac82c406d80c6020c0368ca91652109c048881705d63a7a036c8ef085a1e6c58b406b957e2ab42168a9a805b026c00c84cb0f8e02ac0c980a5098602d40df82a10d6e14fc2f885a501d900a602987c70136064c00c873d045a1b1c702900f213a01b40a08f450b7a045c01480eb0bee3c6c2f893890cce4a3c0858531005900a61168125022a081c7528531022e1e3c846875f08ba307a00cc31103e2006434384c30d2d006602987c706221b1c04d8023271a379c08880b51cce006439e822d0d3a1c347d486bb0d6e1b3433c85f1077a01ac25780770a7e1bc4076887910fe1eac3fa87e3005227ec04c841d01be108a04cc31103b6008c09180af08ce02645358f3114bd01ae03585be8223132c06d40ed9e12016e0218000805302d436380530136008c9c683110e7a0fc4036805b022a04442ba802901da1a6434f88b726a61a1c265818881bf4ecc03181411d0a40b480190131fa2026424a935e81934dd42f940b79ffe3a540bc8f2880a7193405a87c7108617cc2fb85cd00a6490c79f83da816b193489940af983e2d245f086d10d01029601088ff11a229344eb81e51435028602d81108137193486a4037952a2fc45ac91d9188500be1bf9120801b408409480370ae2026c01780a1003e) (ReplayFast.packedGroup 6 0x4cf41cb836900e202541af82a70386088c14b830b060a13ea038c1390366024c1848307061a088c038801f0a32074a049c1b301ea4eca027c08b0c8e19348a5804b043e478428680cb1b360e6495b839706d20dc48b9815b002e03ec02780b701c2058c9b2815115ca0e2c474404f854e1fb402780930e061a6a0adc36902b60a9c439804f01261c0c8a9415ba3c2064c921815b082a00e42a04193a3c214a426b4163809640c415c810126b503ee55f8a5b01f62a0a065d14b0116087c8f08625017e14341cb8687054218742a0408b8eda07e4312829a8097012c18f832301960c748a4404b809619440b183250096022c323800e80df0e24037408b8326012c3268163063a47a41f48101064a4f9c5ec85c327024f9c5ec804b0c622e743be836701160d320b1c04b0ca2058a0c9c6510095058e02580cb0c9a0eda060c73d0181037e06f83670d9243dc9668163032609e406b92b48327218c99e418b856a0b6a06fd31901bd062627383f706ad037e99e83670cf614c437284dd0d9222b4138821d01bd04b60968b4683070b343f084170fe5051e0a384a304e9051e39a869e808b051c54d403b808a00ec000417598862d645f88c4b07722a520b8c59f070625320b7c7110211058e34786e5037e0e4434886a882af118c1aa414d84e62f448928c9c82970f7c02c827882930f74536810514b9051e5b08c6506da2fda09fcd9d1ff210447fa40a19c4e028209bc0150db6481a050c2df014102d621f80b480ab4b0402a40c38c6a0cc2059c60b074d010606180b2807700ec020400381ae000a098c5710261021604288e6826b1b8c14240e586de0392097c10709a605541a88ff711d1045e080817a82234f9c18e8111127a19349a686850745044618e864d2682193419093e7063a26f41e9410b925209ca084c0f3170a015c2358b7f097a00f2079c24f00ad03be197839280af009c8a58b84804f015c013809b0212008c20780ef00ae29840798b810d9e2b1498c901910a61ef42e386cf00a64f9c3988235068221ac32e815102aa133c21291e716e90426562840f0046015c5308b5b0622379c048931900a64dcc11a864d1d3503be07993e7007e2dfc18e891f0c9a0e8a02bc10900ae4f9c07740579236015c1884109807e2dfa079c64116fe107c01e40ef958a4084029803d16fe2ccc20780ef0c822e02077c6c70da6171c1b18e0d09162d6c139829116e903ae11a86e50b3e3684386867306e20e249bc82110f82170442b888d0cb614f40ee402796fe4f9c013408f885a05549d488e923de06743d787a90f62215c89f87bb0ed242fc2a8923902fe1a9c26c84db046e08e40478657093245f2024c1e10b8a0ab411a91e513c627243d787a900921e5c42b87bb0a0e196432e8dcb02ee11741478493034646e2064c8d50efe03fc0a888e8818338840e2405380a602be05780350192301c075827317d2030460186370d9e1bc443c87ab0e7a2d044948a7b06d206b46f28b9681db10041d485cd1b55030632080c081d7076c18880c0819303043278035066a424a01ac035180e03045f4873d16824f9c5cb86d30642190460186370de221e43d58d3d062100d601a80c18182301c01f8c00818330046f980c0806b14cc01a40c1818200f460340c18e7a2d043288335240a1b7c29d80c90181014e39e8b40806b2fec5f4897d0c9637cc9ca81ff172e049c0758c03108e0fbc39e938f1e422d0401a80ed0f521d9c53d857d00a634f45f98df324ce4d5c602849706de2ff49b4818b111503b639e8b4117f62e5c3da881102ae0dc419a80c081d727040ea8f3481bf0d9c287869e818302bc5fd8b97024e4d1c16486d917d24ae453d8767020205243d487b101821ed439493b90a02049417c814b11760e140fd84170f1e0bc2064d347015e2e5c5fd837122aa1edc3d5876723d229ea060cb9717f6049c76293ed119902be9f3831f172d029e57f87ff164502960b88eb6814734dc2068d2c808301040248d4a80730b8c265823b0026165405180a50d3a1cf41f980ef0072492421040399fce0294051869d0b2a06fc2b686af07e60b8c077924900710296051859501de15b406880bf019e0b8c24d84bf094207341cf40a38b2a03bc2b680a307e602942b180a709360b8a053c56d0b2a03bc05183f3014a158c7f380af06ce029c37f86af075e04fc19386650e7e0b8a05ad023203610346dd40af81de15b40b790f6814f15b42ca80ef014602942b18367089e00c40b380bb0fb9029635c84ed11261c32051c56d277e1acc87b408b81162b7204ccf5b211501d606082771161017e26f85650e963bc428e405b92be288430d40538c960422028c4750079010e25a846713be186a01cc4c30b2a11c40288443007206bc466853e80731f5c87f40138c9a004a00ccc5707de326a009c0130ada1f1c0108019016a158a00cca03003100b62fb85f10b9a07d2010c4df07590066009856d0f8e026c83d8cc10b7d004e326801900be14dc00986c70f8e0064010809b1ebe00b40648075220e010c01c82ff03b614d402980b500b6029c99186e10656096c04c9057014a02bc1548413187e30a40518b54815f35ac2848d50814f006401682ff00421f1c02d80130d8e026c7af80c900ea0f6c1cd8043007214d43768053016a176439e81170132029431d884b2306))) (q (q (ReplayFast.packedGroup 6 0x21e40498099097a0c4446b879300fa02043e940998e7a004c00588790f7a16dc0b740938f7a1eac03f80810e7a024c2db892d1201024e39e800b120624d46f281db062102268fb897880c301fc041890f23ee2462020c40f0b6e261a00ed1f713c9002e005801d0e7a14dc03f807d0082243c0258093115e0404070896d06f63c944a040418e7a14d4362804100c24e3444e40618a6a1cf4020804b020a0384030880f0f664894044809386d203c2044c8a506f62282030c10523f214d4362927713ea122c45a404180821d943d6880900c2041c27986ab00960b42030ce551229010603f807d00c1007600580a70082292c005922910b2007447e83670132182c4f7401d814a0072020c01d0082233c04488fd00fe01f404080ab06ba26342db87c10f861e5c3fc87690a0e48fc51c89ef01261f4c07c40ab811223f40558041119e002c03f808300fa1bfc23c85751432206c4f740ab80fa020436586c90df61b1c49889ef147202643cc850681130104467800b00fa02041b3860b13de02643e180ab131a02cc12480c108f21b2c0448ce51262059408c810719dd03064ea88cf00fe020c03e8a1923ee20943b5923f12620aec07485c10b96076c51c83c708c902ae1b3807f010216dc19f834112620dc415981a112c1026602088cf001601fc041807d0ed2208c91f91f71262286436584788083026400580ab1496061c358873d126200141b8857906d201ec99e831d03de03044c680e1019203fc020818f01a5030612480e281571cf44988099000a002c2bc8369015628e4914885b0f8a16dc4c6837f06fa43dc35a8329016f4f7c75540ab8026002a053c0131471029603e808109f9026647e800b06d201f404082dd14721cf49f3893112c2141c3ca87ad0efa455a00ec73d1261002e05b801d0016286439e8931015627bc04c81bd0149026600e80b70016286439e8931015627bc03f807d0132281426a85831fc6029600488ce81331cf402580b7003a002c50c893100fa1b2400480df119e044c1dc8961029e2632005c73d014e032c077804b010601fc00585510b02154c35586a30d4e133c85c807d013214ec0048e67014a22d204cc5810d8a020c04085330dbe3e0488d8e67119a25b4339894106e216dc2a387c10f6e215c17b865f023a27ac297868f0d160304200400b80fe207c41288150ed61f1408b85b70c8a155404c800b0a6622bc810896c8133020c26a85830132458449d837b12cd002e4ec8973001622d2077c07f0106243c2998915121213542c191fd0132207c4808815065e45843248554819747e40558103113a0da4065890b0afe40aa065c08300fe26fc1e08908814f1b1403e89190096032c4fa853313ba268408280e112f20dec4a480a70226270c92f88b8814f020c03e80a681c3493c2db40cb8096246403f80cb13ba03bc4bc85b70f861da408b80e081df246402580cb13ba0dec4a4830101c3002445c40cba60a4c5440789790f660dec9128948816f00745158a0b016e27e426a807f01061cf42a980f3104a1f142db805306f6253c36d8f810b02453205bc73d0a6603cc13980ab820a47e2053c4b5078213dc8068460814b044c4a240958aaa01fc03e8081014a02547348e891d1a156c2fd8e92814b1554045807f00fa020473b8e9b0ab6029204ac07d0bfa17fc75886650cc5022e041807d1f163a3a012c1610ae60da403d807f010601f40408fe11b7e1ad46848d0b19c612940ab8693124d007603f807d0e7a009400e8931263226342db87c10f861e5c3fc87690116233c91f817f13de03fc3a580930d9215bc87b88fc81270ef4041807d0102141c51c8dc307a22752045c73d12624c644c685b70f82215c02f8a3924520fac525405f86d21f2a00ec01d00bd0186081817e80bf1cf4362848b113a01fc03e8081037a05f43b087bb00be240c1a082b327ce240202fc73d0d8a122c44e86db06ba0dec1c08f8109f224040958581121e1e2448a401d8db61cf403f808300be096400e808b0126018404a8115014e0dec7c08dd1029215642ab8ee8814f013c39e8081126a179c316832f05821c6479440958d8a15bc7f093e71269018602f801d011601fc0304093811601f4089408b8db6022c89588a4811701f404085b70f821e5c28392071185017e362848b00be22641b380ef09f22284457808b114a48948ad85b681171b6c1c08f810256160489a88b480bf01fc02f856f145e374446b80619486045a02fc07f00fa04040bf876510121eb40278f7305a21aac279894101de2382027c73d0095009639e807f00fa28ac079801d117e009447680ef1e4a253a012c73d01e6007445f86db00fa0204012804b02023fea012c1e1240e287200ec6c50915001e7ca804f004a022c95a8651267a013c012801327ce185404591e9095e1a5426184c50996001c10f8017001e477c00e801710e602ac00a83970f3e19b42e9842500c211bc15c80a6800f012c0278615004a004c04586950986131404991e9044608ac2dd85bd07320e5c134866b0ba61af402f85650f02001a049d3e70eb219ac2ea8297072d022e9f386150d3e1a640f5884309961a0c8ef88810449009695b804f011601c487b854100aa0092045c6151be61d5432886b90d3e424c0f587ed256e490c28140718d92150a027c04f0116191c3268d9b0732) (ReplayFast.packedGroup 6 0x1bc443c87ab002e019c0358017007a1cf41db801f1e760afc0a180370e220532035cb990ece29f2033c8530f7a1eac01e84ad0e7a0edc00f86ed23de11bc364857b21ee04045388a55156a2aa40338ab7046a181c2e382c30a961972033c05508b6150201fc73d000d00ee79d8f95043a005a016d19f230a1d6a013c70b22a6131a00fc01f0b3e00e4270401f803e0fac733803d005a007c01f80390e7a1c440848bd1025219fc9248321002e1c241b881db0d6e0efc03f401f9cce00f401f802d00721cf4011801f0e22042450f8bd104160c84139802712522aba013c3670ae600ec0ae898b0e1a0ff41c3806f0836039200fce67007e01e400f803b02a2008c01e802d00721cf4388802717a22c64656805306421b4c4268896807715cc2b289430ace1ae427584a70e1a113c88c84c6803f399c01f80790e7a00b40338017003e031401d81670176033c1c48395037e113c37e86b90515019e01d80670ce61c3c38491530d7204c434e403b8e7a399c01e802d004600e41378711004e2abc01d8bd080cf3f74733803f007a00b401c873d02a21c446558b19195a014c39882e8807f00e449184e0805b00b401c86ed0a721b1c31689231b421e341c48067007e15c41b184150b92110a01fc03f0621019e3729145258a05c429e83b5111900fe37286c70e7a19dc253844f20ca1a4c345888d11ba07444a6403b8642042a01bc711004e0414139402d8ade0bd400e40298c5a057a012c69f096e09d2010c61f03ce09b200ec01d0dca1b6c0098540803b193401483d100120f5c05683bd0136004c39e86c7004200b49f384b3003614cc7be887d0a5a01e415280490c820a841d4869f095e03640f58f2103e60c740ed85ed0d860aa40e8801d004a008c1f84025804a05d416783f10f5e047c3fc8aad1536459c55f402d80260302010c3cf07a2004c35e86c109ba008427185f3007e01d40fa40298012026c0098f1b00520704016864b0a8100b6004809b0d8e00a42b78fe10e96137c1d28daf08923c6c0e0801306ea150435b920680533c6c004809b002601244b8934d0d0e0294053937d01924f9c03c82a1017602ac014864d0bee1a7c06c80b28053032426e85030dfa14cc009800900921cf404d934d0d0e4df44b880a527ce01e415080bb0156029c1528f1b072a4adc1b88707063a4e3c32680ed11e200b410d820f015a076c06e8029006e1c4408480af151a0a3442f4029816a048401d802306ca2a0c0358abf046a00a46f6403b8e9a067c065806d007638640a08f58807700ec033840d092a0e746f881c9038e0222065d04d0fca3782064c013014e0306993854081674c9c00e81ea8157161488640a78d6e36aa052c01b0cf21aec0634049819a03441c386892191006e372835d209e12141c0892320420e342d481691d76006a005c00b00910266005846c812b002c5094093801649aa047c00b0919022e00592348113002c8be408780161d22041c00b22dd020663a8aff046a2fda03fc109058e014a03ec6d506b501ee1c488e480cb012c169406180c2019203bcb7d001e2ab46478bff18f63c1436a8107177a20143d24065a296310a030c4ff0026005202bc0bd017e0c52028c6fb072901166548abf181e4ef464d4041820e4c4c93b8b9d126e203a01fcf810bf20d7438d4035807232ba00dc16b02d2006c0c4401d85be045416f812508a607c46f3820f043a007400982d905be07a47d180ff03b60c74196800b1ef2095401a888f0e22019402b80530c261b4c0998bd514de023c5d840358a8207dc007802505ae1ebc3d8879710ae1da401a806b157e296c9a18a82806b00fc01a8c6b037a011201fcae5162e0d948b240358122060413281bd196a08d401a4025881e2d845348b7d168e164c566401d85be01da005c00b003a01440308023007e00944a980410665018600580a50016014401289530da6010400e834b0de10096028802500fe020c0408a0f08f6399c11e841f0ce6160451985550b8e4ab432f4051804a002c3268dfb269a11ac188805100464f9c447861521ae437c83985552202022a028cdfb08d60c449a6864d010601f4040805109623a6c21c8eb480a34d346fd84a10c9a3c842358025010602041e690d508aa021c83840418016254c190873d124100969f380250d8e122c041807d010219342358dfb1e42010486a80871d36000c8384041a69a37ec005846b0c9a1b1c01188f3111e172c30a91010fd641cc2aa808b088a0252012c00b007a002c38880391439007643c8093003a1cf43de80250d9215bc01f8fe1011100fe01f800a804b1ef43b1802500a2002c01e87bd10a648a411e804080a30144005402580f601fc041807d0102248404489e5001a48fc461857302c23f846718dbf004a1ad46858d09094a112c5ed85b308c609ac28b401d90f22074005807f01061cf404c806108ea00f400e8a0e813321e43de881d10a61cf400580990156029c01e40ab80fe0204507808914663cec4e590bf0d4e4bb2053c8530f7a48a423a8040813321e439e809903b61eac11e800b007a254c6f289208133214c40e87bd0016026404492290082029611e803c81131c744904061903a1ef403f808300c202942db8088814b20743de896d0b6e018204cc00b00a20d74005807f0106283c8fb89e50cf6002400b4093a632)) (q (ReplayFast.packedGroup 6 0x2df2000c0051b36004437c86fb0d8a1b24365821b23c203dc2d88017044208543d386fb04f21be436386c5035633b46788cf7000217741308b22802f1b2436581148023008c00b86c90d8a00c466a80150022334c204804119b1004601180170d8e1b2425d80112412330a008c6c70d920f64011803119aa01a4666876d00ba00dc23b805907c21a6c66c83df00be004413f827d1992332c9f387588023331c66b8487199a005c0088033199628d4383919501323342019c033052a19fc1284011802e1bec12c875b04e2020c0cb801080bf1b2c10e804b199d00de02e8023023a00c401b80890d3500de65f86c70d920f6422b8ccd0df21bec34a847f075611cc01b8cc7012e09fc13e8cc90142332a02ec0230d921b1c37c83d910d200c466a8069199a005c34f869908d2132466b81ed091e33440d3808a8047008c018c0170d8a1b24018851b0b7614e2018c0170d3e1a6c28d850a8047005400b86c70d8a1b240118031082e10344138d330b761fda018c0150d8e1b241ec80308047005400b86c50d92008c02e8417081a0104699405d802a1b24018c0170d8a01040534023802e1b143648023006201062dd854280631b2436285430d361b2436386f910d2005400b8d0f006234c41d583e100ba11cc06d8ce719f2028c0f6817900e900c600b8d0f0b5a34cc34d8d1f08ae018c24390e90ffa02543838d2280471b1c36484bb002a005c208805f098a344c09d92091a09005e36486c7002e1b14054804107b1005e0548023002e00c402f86c90d8e1b1400a84c500a300144134041898a150a018c6c50d92150c68685ad006201cc09d8d00806334340cf8d1d002a018c0378d270d2a12546978283010e20c4686819f0d8a1b2429f85050b19008e00a801701521b1c36286c90062341c0398543004634d2018c13b1a29008e20684c507b234aa00bc0a9002e1b243628539098a1b1c1ec80a519a5005e02080a90d8e1abc36286c90ea6127400a805f098a132c1ec8d9f19a6333c17793e71b2e014423180170d32337404f858f114e008a00bc7530df21abc36486cb043a191c39280171cc600c4277863d062d017e36280708083336c05486c50d92366c29f85050a46150c66a849500d2333436386c9098a00541ec8cc500be334c0cf8cdd073a1a5466f8093235e0fec10b804081531be436286c90b7e150a053cd271a52104466940a5800a0bba051cd171a31028633281e2813f188437a874681131b1436485430a7e16ec3a940759a3e348c2f48ce680e71b1436485230a7d01be03980a300bf017c2f18cd480bf102c2098cd28083332466a860519bd005609b8005263200540378af6802b4f9c39e8b5908be2fc412c804118862ebc00a8641013600740078c57007630b42e386d7025e134c0738a9506c62122020c4cd002a017c98c93e7175e0aac54a801502221b1c0378af717e2026c00e8c57185a03ac020812280df11ac00a405b80b6452c2ec8015078a1cf42078005076613dc405883d0eda20b4007405b800a452c645405386de3ebc2b5403b800a014c39e86db007a00ec0098b8a807700f439e86db00762d843728b730dc6003c037805b16b100ee01d845b00a500f600280750076014c22d86db00a600e437286e300761adc33f866927a61b9c8568759007a3c14007806f002a0bbc1ec83ef209644248538601100a385c044805b176d01fe40887b5055620a409382f90c06144201ec6db0dca014c01c86e3001e1b9c366803c8077014c01d84c50d361c041bc403b8dce001403a801500761b6c371800f00ce014c01c86e51e0a01bc36682ef011201fc31a8d8705560b2c3ec8bc681132f648728c9480771b6c00286e3001e01d4372806f0e7a2dcc01d8b8a80ff00e400283c50c6a13d48ba88051c2e043a03ac01300a501be029801300de1b6c3718005001e014c01c8c7b0dce2efc3728c790e7a2dac64385c3105220dc58681e122d230b2037c73d0db61b940298039000a2dac3738bbf18f6321c371800f0b8631e441487a90d5e061c3b38aa480db18d4176406b8186319201ecf0518f200f409140678b86171c65d40538db61b9429c403d978e325415586188077103c7888b5880572f7c64d83b3203d007e06f801a800b001423580050026001400e8876800b001401d802b003e1cf48108067007a1c440848c9d17a2014c1e4827280cf002401540578322419c0ca403f86d2446404f9067030900160158369003e25d400282e5007e3aac2cd93190c520e5201fc02b000a0b944ba801f0b764c6402b803f093e06fa01fc02b000a1abc0c3400580560b94015801f007e00141c0860f0152035c05b403f8056007c0028975070e0e0421d860f1d56027c32a403b8cc200aa01bc473029500ae01b836700561a7c9658699116e128486a931911ca0e2426385b90996051c00b4037a63200ec9f3802b00f200dc2ce86990d12091434f403780ce00ac01d93e700f200fc01b86ed0e7a0de42df80170986132c11583a3037e028435c840680cf00ac01d86fd0df21fa201fc835054100ee015803702364f9c01e873d095a06e201bc5af0057191c318801f0e7a0edc01f832d043a00f400b84ad0de221e43de8807006e2cd45bb8a6300562d94364803b0af643dc9a98b43158e0acc0aa83410c0e08bc3b9840e806f1cf41db803d095a) (q (ReplayFast.packedGroup 6 0x291c00a801900fa18d483c808f069a05cc2da404d800a011c39e840f002e2afc001805b09be15bc156803d16520dc419c8fd5001e019c78b87950a0e05dc1a680498c6a0052023c0050e7a103c00b8abf0006016c1568cb5008e0dc400284df0ade000c7ea800f00ce3c5c3b28116808f001439e840f002e000c02d84df0ade0ab419e87bf1e2e019c3b6800e807b001439e840f002e2afc001805b196a037c25e8035993600b61808bde805305440aa87330021008e007814300d50026002803900221cf42078017157e00246454017802e221c0028022802f001400b80239916001404b804f0e7a103c8108c0f055a4bac6fc80110052326a00bc0050e7a103c5948e0d0006078400b802d004645c42a04023800a4084607804f0e7a103c5948a4d1c1a000c0f091e50f521ed404b8017006a11ec5ef857d06d20dc4382885f0776054464d84dd0722008c0869011009a035c00a80930a36060a01ac00508f62f7c0279021181e446c38787871935005e0029021181e013c39e840f23ca1ebc41e8e0d00061a1400b800e805b004c01640338c360052016c0052042303c39e840f0352018c594800303c247943d78797007216b4172860f011a1c4c28382670f461f22006c7b90e95002601d812e800700b4006867f0c2a1a6c0078015007e325401986b70cd2109400184c5025232bc10080108007003439e8b8b006600f40048ab9047a185435b90ad0eb219fc34d802d0cd2000c0078015007e32541f78231164631bc0488eb11d1a180401a4033801a19fc016803f047a1cf40da838107120e1c30e8c0b105e0264019403f8dca089c295805501fa01ca006c00d06d201b42bf8058801b1db455c8cbb001a325400785c7006b1cf45c593e717b20c043b380350f5220a4008402da6320d9c51d8047197612f45ec80650e7a2e2c60582ad001a32543298015007e00b40c6822f11d6095c03a81d703b2133c03b800f0b8e20fc40c87bf0b023e3c19d403f8e7a2e2c01e86e30ade15d40078011195e171c114402d86ce28ec01680bd01a222dc10e85f4805b00b401c820b0a7100b651d9185005a2ae41b38275002a12f4605873d00220a940aa807b0ad6021405f80d701aa234c7408089027d00b61728052801b194c51d82a1017600b498c8c0b001a00fc036400d9572194c016801102aa01242c085990019012639e8b8b055a194c01680110dca399c3848fdd255e2f64339800f06e21b5c2e391ed25aa1efc591885d01be134c643402d94760a8405d84b30dca1cf403784e50b3e248c3168fdd00be4b1400092a4801b32bc2a2873d171600b41c08143001a3f5400d847511a6003c64a8bd900ce488a016c73d171615140248cbb1476302c1568061012e2ae40aa8083001e019c04d8c950542454c33992d516460d9c016409b89aa026c88f40838e7a2e2c1568a3b1faa1b8c3428371004e10c42598c9480c3302c6578545197631bc030800f1faa3f7437190c30106005480b8c8701be094c04e408386e21cf45c582ad192a10c40418ab880c31cf45c58c0b055a15140338061192a101426a809b8daa44da030c0670a8a234c39e8b8b18160ab40248cbb0dca12cc228809b0ce611ec5ec86d72086133c2698061190e037c04ec083054a122204dcc6f0a9e22cc2698155190e2ae406f809880df025c03780992042302a04cc33706d201b402c857d0ae600ec039406d86d201b4041ccaf197631bc0048083190e004480b8014812f15fc1b48058801b0d740068f3b00ba00ec07e801b018d01be1b3806e812b078416b4001800219da049c0010c45022600083fe810f000415b40838002122a03bc001026901d600088ac80e7000409e4071800211e2037c001262d01b6000933a80d700040d840698002053a032c00121ed018e000818680c300043ab405f8002168202ec0012181016600086fe8087000443040418002221201bc6d9061d00ce5c58bd9195e32541808ab880470004580894a8023008c1fc80108047001402080150002004401b836f03b600cc6528279011a008c63283c300b2191c0078043030e328202cc00106de09e404e8187062501060198ca5002a00dc39e8b7d0022221c0328c7a806f1cf45be803717fe0ab40198ca5162e07840118c6500c20f0c02089c905461e2c65440418352004201bd021002100ce008902117fe008c632801100c2383439e8c7b16fa0f0415691e9063a445a018c00124bd008e00090cb00234f9c0084017a2d20052008c0170022452c0118005155a2f3c6528c7b055600c458b8061078a0b843464031820e078416a87af0f6220f44068061078a0af43464023800a000400b801122963294011836724ea452c650836700c2037c3b6867b191e01ac00740238046452c58b81e1179e0aac556873d006232a402589c9235618c418c801507863192018c0010aea18547f08015001e2ffc31a85c302020d32011d14b179e2ab46508b1703c201840118ca90b8a00c463283c3096a17944ef88908063018479d876d17fe01b4007402380c201246508b1703c20aac33f80fd0c2a111c95a90d517fe003c21290d70c62170c36b8cf3069a471c63280ff0f05005e008800508d6007400b914b14361cf404d864119524c6400785c7051201da00bd14b002632842358b17179e2ab463280910225004639e914b000a) (ReplayFast.packedGroup 6 0x4c649f3914b000a000c0008009007e1502001c73d0eda003c32985c7000a001c01e8045003201a41598003007600dc0058581001a00442cf806109a2206400a400d8eda003c36b85c70e7a134c073903f085a005c04b80548007001439e80070032011401e82b30ca601a4004810900f21db400785c7003a000c00984b30dca002c00a859f002200343a08054801b1cf4022876d001e171c04b8027002e19cc03692d4800f00540028021003e002401a8025003a000c3b6800f000e025c02c80c319e610b400d818b0021001e004803500560074001876d001e194c023800700b2030c679842d001a006c008878105b5001e00480350e7a19ec0148007060200441c7878d003500860028025003a000c011873d0eda008400740258012150a011c2ad0556008a010c04b009246aa009c0090a81002e384870d0ce60b9a004c76d002a1cf48a58009002601ac39e914b00160fb4004802100c100260058597005e002c1f6914b02da002400d8021801600948a58013000600042e281df260621143398685001e1b5430483ef002900268a580130006002c0128001004200241568597235500860f080950f5e20f42cb930080134f9c012914b0002004c00180150202002415591ab0c6218d42d7800e8013002c8a5802300620022005c02f2296004c00180250002008401c80110e7a015402c800b0a62014c98c806f27ce00b415684d503c2013c2e2805b0db220fc07387950f7e10bc1319379112e068c045400ba296008402f801300060094000873d00aa00bc02c81e1001601340328e2e8017452c010802f00b21cf402a804f004a0004009800300720da42bc81a905ca408402b802d00de023400591c0805f452c0024025a296001433f8227004200e4008914b0026000c39e80250762116c02a8053010e016426a805b03c200bc81b81b500e60d0c2e9402fa2961b8c0078d710f523cc2012c45b007643543188039044e452c03380210026000c39e805500a6021c02c805b03c21b641558779238e003a010c0392296115c012803b206e008433f8293036a174c002838100850086012803b2296004c0018039002200042e2842d0042019c01787090b02153440f883b002a186c0ac8751001d00be8a58039002200042168013000619cc3429321005e003a010d14b0002004c001829f0eba0054010800f0ce618d43ef4025807200448a580130006009433986850cfe003c000842d264200be42a883b0065009601c84572296004c00183b1004a00041b3835d00e6157400a86b7001e1a6c2148668804b00e4008914b0eda003c21680130006005491387fe804300040ed80150bb21cf401c875d053e14c40088673001e18d401083ed00a20f8c02a81e100b1008600a829f001e18d43ae86730a6200042ec836700ba01444d28a00801b115c212842d00220f2c006400580ee05142358075014a0084012933d000a1a6c33980210c6211ac001822f14024ad4000402586ce010403b402186ce01dc038801100c601d400a846b00064b5c34f86990632009426184cb014a0f6414a80d3072a00bc05c81b7004213c433e800f0c6a0e8203bc54300eb0d9c1d880df0a81001610e818c80070014001406f800a0202036c005025901ae0028e14801f00140074069800a4d92033c0051e09019600292fe80c300145b9405f800a317202dc005176d01660028afe80ab00145b04053800a3182027c00513a501360028a9a808f001452d4045800a2d1a01ec005167500de0028b6a806b001458f402d800a2fda015c00515c9008e0028b9c803f001456e401b800a2c4a00cc0051599005e0028a688013001453b4001800a1cf420780170002303c0048c8b1f2a0c7400c801b00d200aa00cc46b0031002600c846b000a00046078009003e326c65a8017157e1cf4207806900590006002873d081e0ab419b8017001232d455f804f02020ee416880110f621da40bd815127ce00140048cb5002e2afc39e840f17be0c0464d86e51b42167c96292a3094e00042274009800a1cf42078017157e00e40088023009e040416b87a9227e00242988c9b09aa00d4607804502aa160442f8e6706e22f7c10c86d900fe003a01ac005003200242ba82f51652005c55f873d081e0d7423a84850a422f7c0a88f4718e90026002873d081e005c55f804f0046040416b87b1101a322c0048e55181e4c3464d4023800a008c98c8c0e8047001439e840f002e2afc080804f0072004400c815523de00243d487b10aea1eec3b482f52472097c0bf4019800a005c55f873d081e000c00c81e116520d9c01e80390046012c0088c0f0202055498488e88033001400c80390022005c55f8023181e055439e840f27ce2f7c155800300961d9c004885f13c61ea42988373227e1ed464d8045006e13542c38d710161008e00293e717be00e40088003002e2afc39e840f261a326c26a87670f5235c40114019800a000c39e840f002e2afc65a805b007a0064607801f00d200d200cc005002e32d439e840f157e0064008802980960ee200cc76d000a005c55f800300b6011c0a886a1193609bc0148cb5149a003c00a80190186131c383915318e90066002873d081e005c55f800300b60ab42b784df001e019c78b8833008e0544350856927a6013413785811936054c01e8b29196a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33934 : (runProg 6 (evenMask 217) (s33934,get4 s33934 0) p33934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h8 h12 h64 h80 h84 h96 h100 h108 h118 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s33934 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R Z7428 u80 80),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),Z4608,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1814 u100 100),Z5566,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2626,Z6843,Z2626,Z2626⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,(R Z7712 u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z4975,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u118 118),Z5770,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2854 120),(R Z6939 u80 80),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u12 Z452 12),Z4255,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1375,Z5268,Z1375,Z1375⟩,⟨(R u108 Z2177 108),Z6202,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3254 127),(R Z7075 u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4400,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5398,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2401,Z6756,Z2401,Z2401⟩,⟨Z3501,(R (R Z7191 u80 80) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3738,(R Z7471 u80 80),(R u65 Z24 65)⟩,⟨(R u84 Z1016 84),Z4654,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1842 u44 44),(R Z5663 u100 100),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2658,Z6866,Z2658,Z2658⟩⟩,⟨⟨Z289,Z4063,Z7776,Z289⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),Z5016,(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨(R u71 Z2013 71),Z5821,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),Z6993,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z497 12),Z4291,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1398,Z5298,Z1398,Z1398⟩,⟨(R u108 Z2223 108),(R Z6510 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3326,Z7102,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),(R Z4483 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),(R Z5444 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2440,Z6776,Z2440,Z2440⟩,⟨Z3547,Z7250,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,Z7572,(R u1 Z40 1)⟩,⟨Z1049,Z4702,Z1049,Z1049⟩,⟨Z1902,(R Z5683 u100 100),Z1902,Z1902⟩,⟨(R u120 Z2693 120),(R Z6890 u88 88),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4096,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z5193,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2059 120),Z5958,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2963 121),Z7041,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z557 12),Z4331,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5333,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6717,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3384,Z7131,Z3384,Z3384⟩⟩,⟨⟨Z811,Z4516,Z811,Z811⟩,⟨Z1723,Z5473,Z1723,Z1723⟩,⟨Z2507,Z6794,Z2507,Z2507⟩,⟨Z3594,(R Z7294 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7660,Z88⟩,⟨Z1088,Z4945,Z1088,Z1088⟩,⟨(R Z1946 u46 46),Z5723,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2757,Z6911,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z392 1),Z4215,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,Z5225,Z1336,Z1336⟩,⟨(R u121 Z2117 121),Z6030,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z7058,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z635,Z4363,Z635,Z635⟩,⟨(R u126 Z1535 126),Z5371,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,Z6739,Z2336,Z2336⟩,⟨Z3451,Z7155,Z3451,Z3451⟩⟩,⟨⟨Z882,Z4564,Z882,Z882⟩,⟨Z1763,(R Z5521 u100 100),Z1763,Z1763⟩,⟨(R (R Z2582 u54 54) u58 58),Z6816,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3651,Z7338,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R Z7446 u80 80),(R u1 Z12 1)⟩,⟨(R u84 Z950 84),Z4622,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1819,Z5572,Z1819,Z1819⟩,⟨Z2634,Z6848,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,Z7736,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z4993 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z5781,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6959,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z472,(R Z4267 u100 100),Z472,Z472⟩,⟨Z1384,Z5272,Z1384,Z1384⟩,⟨Z2207,Z6246,Z2207,Z2207⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7080 u80 80),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z696,Z4408,Z696,Z696⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5404,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2423,Z6761,Z2423,Z2423⟩,⟨Z3519,(R Z7195 u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,(R Z7477 u80 80),(R u65 Z28 65)⟩,⟨(R u84 Z1020 84),Z4666,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1876,(R Z5667 u100 100),Z1876,Z1876⟩,⟨Z2662,Z6871,Z2662,Z2662⟩⟩,⟨⟨Z296,(R Z4074 u100 100),Z7806,Z296⟩,⟨Z1235,Z5030,Z1235,Z1235⟩,⟨(R u71 Z2021 71),Z5833,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),Z7007,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,Z4296,Z519,Z519⟩,⟨(R u84 Z1422 84),Z5308,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2233,Z6610,Z2233,Z2233⟩,⟨Z3337,Z7108,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z723 7),(R Z4490 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5448 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2446 127),(R Z6781 u80 80),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3563,Z7259,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,Z7599,(R u1 Z44 1)⟩,⟨Z1058,Z4714,Z1058,Z1058⟩,⟨Z1911,(R Z5689 u100 100),Z1911,Z1911⟩,⟨(R u84 Z2701 84),Z6894,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z328 71),Z4103,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1288,Z5203,Z1288,Z1288⟩,⟨(R u120 Z2072 120),Z5978,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7045,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u44 44),Z4339,(R (R u12 Z569 12) u44 44),(R (R u12 Z569 12) u44 44)⟩,⟨Z1481,(R Z5352 u100 100),Z1481,Z1481⟩,⟨Z2310,Z6721,Z2310,Z2310⟩,⟨Z3390,Z7138,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z825 1),Z4530,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1731,Z5481,Z1731,Z1731⟩,⟨(R u121 Z2535 121),Z6799,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3608,(R Z7298 u80 80),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,Z7667,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1107,Z4950,Z1107,Z1107⟩,⟨Z1951,Z5733,Z1951,Z1951⟩,⟨(R (R Z2766 u118 118) u125 125),Z6919,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z4224,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1346,(R Z5248 u100 100),Z1346,Z1346⟩,⟨(R u121 Z2125 121),Z6078,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),Z7062,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z647,(R Z4376 u100 100),Z647,Z647⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5378,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R Z2346 u125 125),Z6743,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3456,Z7161,Z3456,Z3456⟩⟩,⟨⟨(R u84 Z894 84),Z4571,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1768,(R Z5525 u100 100),Z1768,Z1768⟩,⟨Z2589,Z6821,Z2589,Z2589⟩,⟨Z3663,Z7355,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R Z7455 u80 80),(R u1 Z16 1)⟩,⟨(R u84 Z999 84),Z4628,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1825,(R Z5653 u100 100),Z1825,Z1825⟩,⟨Z2645,Z6856,Z2645,Z2645⟩⟩,⟨⟨Z267,Z3939,Z7748,Z267⟩,⟨(R u71 Z1167 71),(R Z4997 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z5798,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2866 127),Z6969,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z487 u76 76),Z4276,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1388,Z5280,Z1388,Z1388⟩,⟨(R Z2213 u44 44),(R Z6326 u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7085,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z702 u80 80),(R Z4470 u100 100),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5413,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨Z2428,Z6766,Z2428,Z2428⟩,⟨Z3527,(R Z7200 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,Z7502,(R u65 Z32 65)⟩,⟨Z1024,Z4675,Z1024,Z1024⟩,⟨Z1893,(R Z5673 u100 100),Z1893,Z1893⟩,⟨Z2666,Z6876,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z315 7),Z4084,Z7830,(R u7 Z315 7)⟩,⟨(R u57 Z1245 57),Z5037,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2031,Z5843,Z2031,Z2031⟩,⟨(R u121 Z2951 121),Z7021,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4307,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5318,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u108 Z2269 108),Z6630,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3357,Z7116,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),(R Z4496 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z5457,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,(R Z6785 u80 80),Z2463,Z2463⟩,⟨Z3569,Z7269,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3801,Z7616,(R u65 Z64 65)⟩,⟨Z1072,(R Z4925 u100 100),Z1072,Z1072⟩,⟨Z1921,(R Z5696 u100 100),Z1921,Z1921⟩,⟨(R u120 (R u84 Z2710 84) 120),Z6899,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4116,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5210 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z5994,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z7050,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,Z4344,Z599,Z599⟩,⟨Z1490,(R Z5356 u100 100),Z1490,Z1490⟩,⟨(R (R Z2319 u46 46) u61 61),Z6731,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3433,Z7145,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z845 65),Z4540,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,Z5488,Z1755,Z1755⟩,⟨(R u121 Z2544 121),(R Z6807 u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3613,(R Z7305 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3840,Z7676,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1124 u88 88) u118 118),Z4960,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z1957,Z5743,Z1957,Z1957⟩,⟨(R Z2771 u125 125),Z6924,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4230,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R Z5252 u100 100),Z1358,Z1358⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6126 u88 88),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7067,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z652,Z4386,Z652,Z652⟩,⟨Z1553,Z5386,Z1553,Z1553⟩,⟨(R u126 Z2382 126),Z6748,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3471,(R Z7173 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u84 Z903 84),Z4584,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1779,(R Z5530 u100 100),Z1779,Z1779⟩,⟨(R Z2607 u118 118),Z6827,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3670,Z7372,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R Z7465 u80 80),(R u65 Z20 65)⟩,⟨(R u84 Z1006 84),Z4643,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1834,(R Z5657 u100 100),Z1834,Z1834⟩,⟨Z2652,Z6861,Z2652,Z2652⟩⟩,⟨⟨(R Z271 u8 8),Z4055,Z7754,(R Z271 u8 8)⟩,⟨(R u71 Z1174 71),Z5007,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),Z5809,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u120 (R (R Z2926 u88 88) u118 118) 120) u128 128),Z6976,(R (R u120 (R (R Z2926 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨Z491,Z4283,Z491,Z491⟩,⟨Z1392,Z5292,Z1392,Z1392⟩,⟨(R u108 Z2219 108),Z6382,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3319,(R Z7096 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),(R Z4475 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),Z5425,(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128)⟩,⟨(R u127 Z2433 127),Z6771,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3533,Z7228,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,Z7539,(R u1 Z36 1)⟩,⟨Z1041,Z4687,Z1041,Z1041⟩,⟨Z1897,(R Z5678 u100 100),Z1897,Z1897⟩,⟨Z2680,(R Z6886 u80 80),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z319 71),Z4091,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1265 121),Z5045,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5855,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u121 Z2956 121),Z7037,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4322 u100 100),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1461,Z5323,Z1461,Z1461⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6713,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3375,(R Z7122 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z754 u80 80),(R Z4506 u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1704 65),Z5466,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2482,(R Z6790 u80 80),Z2482,Z2482⟩,⟨Z3575,Z7275,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3808,(R Z7641 u88 88),(R u65 Z68 65)⟩,⟨Z1076,Z4933,Z1076,Z1076⟩,⟨Z1925,Z5710,Z1925,Z1925⟩,⟨(R (R Z2741 u54 54) u61 61),Z6905,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4200,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1322,Z5215,Z1322,Z1322⟩,⟨(R u57 Z2100 57),Z6010,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3034 57),Z7054,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z621,Z4354,Z621,Z621⟩,⟨(R Z1498 u125 125),(R Z5361 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2325,Z6735,Z2325,Z2325⟩,⟨Z3443,Z7150,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z856 65),Z4555,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1759 u100 100),Z5497,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2560,Z6811,Z2560,Z2560⟩,⟨Z3644,Z7326,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3859,(R Z7698 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z4967 u100 100),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z1965,Z5759,Z1965,Z1965⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6934 u80 80),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4245,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1365,Z5261,Z1365,Z1365⟩,⟨(R u108 Z2164 108),Z6142,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3205 126),(R (R Z7071 u80 80) u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z663,Z4391,Z663,Z663⟩,⟨(R (R Z1578 u32 32) u63 63),Z5392,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u126 Z2390 126),Z6752,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3489,Z7182,Z3489,Z3489⟩⟩,⟨⟨Z915,Z4595,Z915,Z915⟩,⟨Z1790,Z5544,Z1790,Z1790⟩,⟨Z2613,(R Z6837 u88 88),Z2613,Z2613⟩,⟨Z3675,Z7383,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R Z7432 u80 80),(R u1 Z5 1)⟩,⟨(R Z942 u20 20),Z4614,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1815 u100 100),Z5567,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2629,Z6845,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,(R Z7720 u88 88),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z4977,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u118 118),Z5772,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 Z2855 120),(R Z6940 u80 80),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u12 Z453 12),Z4259,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1377,Z5269,Z1377,Z1377⟩,⟨Z2187,Z6210,Z2187,Z2187⟩,⟨(R u127 Z3255 127),(R Z7076 u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z684,Z4403,Z684,Z684⟩,⟨(R u96 Z1584 96),Z5399,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2402,Z6757,Z2402,Z2402⟩,⟨Z3503,(R Z7192 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7472 u80 80),(R u65 Z25 65)⟩,⟨(R (R u84 Z1017 84) u88 88),Z4655,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R Z1844 u44 44),(R Z5664 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2659,Z6867,Z2659,Z2659⟩⟩,⟨⟨Z293,Z4064,Z7784,Z293⟩,⟨(R (R (R Z1206 u8 8) u32 32) u56 56),Z5017,(R (R (R Z1206 u8 8) u32 32) u56 56),(R (R (R Z1206 u8 8) u32 32) u56 56)⟩,⟨(R u71 Z2016 71),Z5823,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z6995,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z499 12),Z4292,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u12 Z1404 12),Z5301,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u108 Z2224 108),Z6574,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3327,Z7105,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z719 7),(R Z4484 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5445 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2441 127),Z6777,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3548,Z7251,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R Z7582 u88 88),(R u1 Z41 1)⟩,⟨Z1051,Z4703,Z1051,Z1051⟩,⟨Z1903,(R Z5685 u100 100),Z1903,Z1903⟩,⟨Z2694,Z6891,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z325 71),Z4099,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),(R Z5196 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2064 120),Z5962,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7042 u88 88),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z558 12),Z4334,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1475,Z5334,Z1475,Z1475⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6718,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3385,Z7132,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),Z4523,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,Z5474,Z1724,Z1724⟩,⟨(R u57 Z2509 57),(R Z6795 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,(R Z7295 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,Z7661,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4946,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5727,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2758,Z6912,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z396 1),Z4216,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1337,Z5228,Z1337,Z1337⟩,⟨(R u121 Z2119 121),Z6038,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7059,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z641,Z4364,Z641,Z641⟩,⟨(R u126 Z1536 126),Z5375,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2342 u125 125),Z6740,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3452,Z7156,Z3452,Z3452⟩⟩,⟨⟨(R Z885 u20 20),Z4566,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1764 u100 100),(R Z5522 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2584 u58 58),Z6817,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3656,Z7341,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3712,(R Z7447 u80 80),(R u1 Z13 1)⟩,⟨(R u84 Z952 84),Z4623,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1821,Z5575,Z1821,Z1821⟩,⟨Z2635,Z6849,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,Z7741,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z4994 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z5784,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2862 127),Z6963,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z473,Z4271,Z473,Z473⟩,⟨Z1385,Z5273,Z1385,Z1385⟩,⟨Z2209,Z6270,Z2209,Z2209⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7081 u80 80),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z699 u80 80),Z4414,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u127 Z1592 127),Z5406,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2425 u63 63),Z6762,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3521,(R Z7196 u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,(R Z7478 u80 80),(R u65 Z29 65)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4667,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1877,(R Z5668 u100 100),Z1877,Z1877⟩,⟨Z2663,Z6872,Z2663,Z2663⟩⟩,⟨⟨Z297,(R Z4076 u100 100),Z7815,Z297⟩,⟨(R u57 Z1239 57),Z5031,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2022 71),Z5838,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z7011,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4298,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1424,(R Z5315 u100 100),Z1424,Z1424⟩,⟨Z2234,Z6618,Z2234,Z2234⟩,⟨Z3341,Z7110,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z725 7),(R Z4491 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5449 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2449,(R (R Z6782 u80 80) u88 88),Z2449,Z2449⟩,⟨Z3564,Z7262,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,Z7605,(R u1 Z45 1)⟩,⟨Z1060,Z4715,Z1060,Z1060⟩,⟨Z1914,(R Z5691 u100 100),Z1914,Z1914⟩,⟨(R u120 Z2703 120),Z6895,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4108,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1296,Z5204,Z1296,Z1296⟩,⟨(R u120 Z2076 120),Z5982,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7046,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R u12 Z570 12) u44 44),Z4340,(R (R u12 Z570 12) u44 44),(R (R u12 Z570 12) u44 44)⟩,⟨Z1484,(R Z5353 u100 100),Z1484,Z1484⟩,⟨Z2313,Z6723,Z2313,Z2313⟩,⟨Z3425,Z7139,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z827 1),Z4531,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1735,Z5483,Z1735,Z1735⟩,⟨(R u121 Z2538 121),Z6800,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3609,(R Z7299 u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,Z7671,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R Z4954 u100 100),Z1108,Z1108⟩,⟨Z1952,Z5736,Z1952,Z1952⟩,⟨(R (R Z2767 u118 118) u125 125),Z6920,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4226,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1347,(R Z5249 u100 100),Z1347,Z1347⟩,⟨(R u121 Z2126 121),(R Z6110 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z7063,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z649,Z4380,Z649,Z649⟩,⟨(R u126 Z1544 126),Z5380,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2347 u125 125),Z6745,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3458,Z7162,Z3458,Z3458⟩⟩,⟨⟨Z897,Z4575,Z897,Z897⟩,⟨Z1770,(R Z5526 u100 100),Z1770,Z1770⟩,⟨Z2590,Z6822,Z2590,Z2590⟩,⟨Z3665,Z7356,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3718,(R Z7459 u80 80),(R u1 Z17 1)⟩,⟨(R u84 Z1000 84),Z4631,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1828,(R Z5654 u100 100),Z1828,Z1828⟩,⟨Z2646,Z6857,Z2646,Z2646⟩⟩,⟨⟨(R Z268 u8 8),Z3947,Z7749,(R Z268 u8 8)⟩,⟨(R u71 Z1169 71),(R Z4998 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z5802,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2868 127),Z6970,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z488 u76 76),Z4278,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1389,Z5283,Z1389,Z1389⟩,⟨(R Z2214 u44 44),(R Z6330 u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64),Z7088,(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64),(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64)⟩⟩,⟨⟨Z703,(R Z4472 u100 100),Z703,Z703⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z5419 u100 100),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2429,Z6767,Z2429,Z2429⟩,⟨Z3528,Z7209,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,Z7506,(R u65 Z33 65)⟩,⟨Z1025,Z4679,Z1025,Z1025⟩,⟨Z1894,(R Z5674 u100 100),Z1894,Z1894⟩,⟨Z2668,Z6881,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z316 7),Z4086,Z7840,(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),Z5038,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2035,Z5845,Z2035,Z2035⟩,⟨(R u121 Z2952 121),Z7024,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z545,Z4308,Z545,Z545⟩,⟨(R u84 Z1435 84),Z5320,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2271 108),Z6634,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3359,(R Z7118 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),(R Z4498 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z5459,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2474 64),(R Z6786 u80 80),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3570,Z7270,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3803,Z7620,(R u65 Z65 65)⟩,⟨Z1073,Z4930,Z1073,Z1073⟩,⟨Z1922,(R Z5698 u100 100),Z1922,Z1922⟩,⟨Z2719,Z6900,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z333 71),Z4192,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1312 u58 58),Z5212,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 Z2089 57),Z5998,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),Z7051,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z602,Z4347,Z602,Z602⟩,⟨(R Z1495 u125 125),(R Z5357 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6732,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3434,Z7146,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z847 65),Z4545,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,Z5489,Z1756,Z1756⟩,⟨(R u121 Z2550 121),Z6808,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,Z7308,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3841,Z7677,Z141⟩,⟨(R (R Z1125 u88 88) u118 118),Z4961,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z1959,Z5745,Z1959,Z1959⟩,⟨Z2825,Z6925,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),Z4235,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,(R Z5253 u100 100),Z1361,Z1361⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6130,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3107 108),(R Z7068 u80 80),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z653,Z4387,Z653,Z653⟩,⟨Z1565,Z5388,Z1565,Z1565⟩,⟨(R u126 Z2384 126),(R Z6749 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3473,Z7174,Z3473,Z3473⟩⟩,⟨⟨(R u84 Z905 84),Z4590,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1787,Z5535,Z1787,Z1787⟩,⟨(R Z2608 u118 118),(R Z6829 u88 88),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3671,Z7375,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R Z7466 u80 80),(R u65 Z21 65)⟩,⟨(R u84 Z1010 84),Z4644,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1837,(R Z5658 u100 100),Z1837,Z1837⟩,⟨Z2655,Z6862,Z2655,Z2655⟩⟩,⟨⟨Z286,Z4056,Z7756,Z286⟩,⟨(R u71 Z1175 71),Z5010,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),Z5812,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u120 (R (R Z2928 u88 88) u118 118) 120) u128 128),Z6980,(R (R u120 (R (R Z2928 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z492 u76 76),Z4284,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1393,Z5293,Z1393,Z1393⟩,⟨(R u108 Z2220 108),Z6470,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3321,Z7097,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),(R Z4476 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z5427,Z1659,Z1659⟩,⟨(R u127 Z2435 127),Z6772,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3534,Z7232,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,Z7541,(R u1 Z37 1)⟩,⟨Z1044,Z4688,Z1044,Z1044⟩,⟨Z1898,(R Z5680 u100 100),Z1898,Z1898⟩,⟨(R (R Z2688 u20 20) u56 56),Z6887,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4092,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1268 121),Z5047,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2054 u8 8) u56 56),Z5858,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u121 Z2957 121),(R Z7038 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4323 u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5325,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6714,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3378,(R Z7123 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z759 12),(R Z4507 u100 100),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1706,Z5468,Z1706,Z1706⟩,⟨(R u108 Z2485 108),(R Z6791 u80 80),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3589,Z7276,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3809,Z7646,(R u65 Z69 65)⟩,⟨Z1077,Z4935,Z1077,Z1077⟩,⟨Z1928,Z5712,Z1928,Z1928⟩,⟨(R (R Z2743 u54 54) u61 61),Z6907,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R Z4206 u100 100),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨Z1325,Z5217,Z1325,Z1325⟩,⟨(R u57 Z2102 57),Z6018,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7055,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z625,Z4355,Z625,Z625⟩,⟨(R Z1499 u125 125),Z5366,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2330,Z6736,Z2330,Z2330⟩,⟨Z3445,Z7151,Z3445,Z3445⟩⟩,⟨⟨Z864,Z4558,Z864,Z864⟩,⟨(R Z1760 u100 100),Z5499,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2563,Z6812,Z2563,Z2563⟩,⟨Z3645,(R Z7332 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z3860,(R Z7699 u88 88),Z194⟩,⟨Z1129,Z4972,Z1129,Z1129⟩,⟨Z1968,Z5766,Z1968,Z1968⟩,⟨(R Z2851 u63 63),(R Z6936 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4246,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,Z5262,Z1370,Z1370⟩,⟨(R u108 Z2166 108),Z6146,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3206 126),(R Z7072 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4392,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u96 Z1580 96),Z5393,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2391 126),(R Z6753 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3491,(R Z7188 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z917,Z4602,Z917,Z917⟩,⟨Z1791,Z5552,Z1791,Z1791⟩,⟨Z2619,Z6840,Z2619,Z2619⟩,⟨Z3677,Z7385,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,(R (R Z7438 u80 80) u88 88),(R u1 Z6 1)⟩,⟨Z943,Z4615,Z943,Z943⟩,⟨(R Z1816 u100 100),Z5568,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2632,Z6846,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,(R Z7721 u88 88),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z4991 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z5774,Z1977,Z1977⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z6944 u80 80),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u12 Z456 12),Z4260,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1378,Z5270,Z1378,Z1378⟩,⟨Z2189,Z6214,Z2189,Z2189⟩,⟨(R u127 Z3256 127),(R Z7077 u80 80),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z686,Z4404,Z686,Z686⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5401,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2405,Z6758,Z2405,Z2405⟩,⟨Z3505,(R Z7193 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,(R Z7474 u80 80),(R u65 Z26 65)⟩,⟨(R (R u84 Z1018 84) u88 88),Z4656,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1871,(R Z5665 u100 100),Z1871,Z1871⟩,⟨Z2660,Z6868,Z2660,Z2660⟩⟩,⟨⟨Z294,Z4067,Z7797,Z294⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u32 32) u56 56),Z5019,(R (R (R (R Z1207 u8 8) u20 20) u32 32) u56 56),(R (R (R (R Z1207 u8 8) u20 20) u32 32) u56 56)⟩,⟨(R u71 Z2018 71),Z5826,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z6999,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4294,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u12 Z1410 12),Z5303,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u108 Z2225 108),Z6578,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3328,Z7106,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z720 7),(R Z4486 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),(R Z5446 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u127 Z2443 127),(R Z6779 u80 80),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3550,Z7252,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,Z7591,(R u1 Z42 1)⟩,⟨Z1053,Z4704,Z1053,Z1053⟩,⟨Z1905,(R Z5687 u100 100),Z1905,Z1905⟩,⟨(R u120 Z2697 120),Z6892,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4100,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),Z5201,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2070 120),(R Z5970 u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7043,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z560 12),Z4335,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1476,Z5335,Z1476,Z1476⟩,⟨Z2295,Z6719,Z2295,Z2295⟩,⟨Z3386,Z7135,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z817 1),Z4524,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,Z5477,Z1726,Z1726⟩,⟨(R u57 Z2512 57),Z6796,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,(R (R Z7296 u80 80) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,Z7662,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4947,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5730,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2761,(R Z6917 u80 80),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z398 1),Z4218,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1340,Z5233,Z1340,Z1340⟩,⟨(R u121 Z2121 121),Z6054,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7060,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z644,(R Z4374 u100 100),Z644,Z644⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5376,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R Z2344 u125 125),Z6741,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3454,Z7158,Z3454,Z3454⟩⟩,⟨⟨(R Z887 u20 20),Z4567,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1765,(R Z5523 u100 100),Z1765,Z1765⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6818 u88 88),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3658,(R Z7347 u88 88),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R Z7448 u80 80),(R u1 Z14 1)⟩,⟨Z969,Z4624,Z969,Z969⟩,⟨Z1822,Z5579,Z1822,Z1822⟩,⟨Z2637,Z6850,Z2637,Z2637⟩⟩,⟨⟨Z247,Z3890,Z7746,Z247⟩,⟨(R u7 Z1148 7),(R Z4995 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z5791,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,Z6964,Z2863,Z2863⟩⟩,⟨⟨Z484,Z4272,Z484,Z484⟩,⟨Z1386,Z5275,Z1386,Z1386⟩,⟨(R Z2210 u44 44),(R Z6318 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7083,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z700 u80 80),Z4415,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u127 Z1594 127),Z5408,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2426 u63 63),Z6763,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3522,(R Z7197 u80 80),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R Z7486 u80 80),(R u65 Z30 65)⟩,⟨(R (R u84 Z1022 84) u88 88),Z4668,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z1879,(R Z5670 u100 100),Z1879,Z1879⟩,⟨Z2664,Z6873,Z2664,Z2664⟩⟩,⟨⟨Z298,Z4080,Z7821,Z298⟩,⟨(R u57 Z1242 57),Z5034,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2023 71),Z5839,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7016,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z541 u76 76),Z4300,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5316,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2235,Z6622,Z2235,Z2235⟩,⟨Z3351,Z7112,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z742 71),(R Z4492 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z5450 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,(R Z6783 u80 80),Z2454,Z2454⟩,⟨Z3566,Z7265,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,Z7610,(R u65 Z62 65)⟩,⟨Z1067,Z4716,Z1067,Z1067⟩,⟨Z1919,(R Z5693 u100 100),Z1919,Z1919⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6896,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4114,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1302,Z5206,Z1302,Z1302⟩,⟨(R Z2078 u100 100),(R Z5986 u88 88),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3018,Z7047,Z3018,Z3018⟩⟩,⟨⟨(R (R u12 Z571 12) u44 44),Z4342,(R (R u12 Z571 12) u44 44),(R (R u12 Z571 12) u44 44)⟩,⟨Z1485,(R Z5354 u100 100),Z1485,Z1485⟩,⟨(R (R Z2316 u46 46) u61 61),Z6725,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3427,Z7142,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),Z4532,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,Z5484,Z1744,Z1744⟩,⟨(R u121 Z2541 121),Z6801,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,(R Z7300 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3837,Z7673,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1110,Z4956,Z1110,Z1110⟩,⟨Z1954,Z5738,Z1954,Z1954⟩,⟨(R (R Z2769 u118 118) u125 125),Z6922,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4227,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1349,(R Z5250 u100 100),Z1349,Z1349⟩,⟨(R u121 Z2128 121),Z6114,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7065,Z3071,Z3071⟩⟩,⟨⟨Z650,Z4383,Z650,Z650⟩,⟨(R u126 Z1545 126),Z5383,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2377 126),Z6746,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,Z7165,Z3469,Z3469⟩⟩,⟨⟨(R u84 Z901 84),Z4576,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1771,(R Z5527 u100 100),Z1771,Z1771⟩,⟨Z2596,Z6823,Z2596,Z2596⟩,⟨Z3666,Z7357,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R Z7461 u80 80),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),Z4636,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1830,(R Z5655 u100 100),Z1830,Z1830⟩,⟨Z2649,Z6858,Z2649,Z2649⟩⟩,⟨⟨(R Z269 u8 8),Z3955,Z7752,(R Z269 u8 8)⟩,⟨(R u71 Z1171 71),(R Z5000 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),Z5805,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2910 120),Z6972,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R Z489 u76 76),Z4279,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1390,Z5285,Z1390,Z1390⟩,⟨(R u108 Z2216 108),(R Z6338 u80 80),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3317,Z7090,Z3317,Z3317⟩⟩,⟨⟨(R Z704 u80 80),(R Z4473 u100 100),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),Z5420,(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128)⟩,⟨(R u127 Z2430 127),Z6769,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3530,Z7221,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7516 u88 88),(R u65 Z34 65)⟩,⟨Z1032,Z4680,Z1032,Z1032⟩,⟨Z1895,(R Z5675 u100 100),Z1895,Z1895⟩,⟨Z2669,Z6884,Z2669,Z2669⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4087,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u57 Z1253 57),Z5042,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2041,Z5848,Z2041,Z2041⟩,⟨(R u121 Z2953 121),Z7025,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4315,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5321,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u108 Z2274 108),Z6642,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3372,(R Z7120 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),(R Z4500 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z5460,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z6787 u80 80),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3572,Z7272,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3805,(R Z7633 u88 88),(R u65 Z66 65)⟩,⟨Z1074,Z4931,Z1074,Z1074⟩,⟨Z1923,(R Z5700 u100 100),Z1923,Z1923⟩,⟨Z2735,Z6901,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z361 71),Z4196,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5213,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z6002,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z7052,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z609,Z4352,Z609,Z609⟩,⟨(R Z1496 u125 125),(R Z5358 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2321 u61 61),(R Z6733 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3437,Z7147,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z849 65),Z4547,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,Z5490,Z1757,Z1757⟩,⟨(R u121 Z2551 121),Z6809,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3633,(R Z7309 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3854,(R Z7691 u88 88),(R u12 Z156 12)⟩,⟨(R (R Z1126 u88 88) u118 118),Z4962,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z1961,Z5748,Z1961,Z1961⟩,⟨Z2837,Z6926,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z427 65),Z4238,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1363,(R Z5254 u100 100),Z1363,Z1363⟩,⟨(R (R Z2161 u46 46) u58 58),Z6134,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u108 Z3117 108),(R Z7069 u80 80),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z654,Z4388,Z654,Z654⟩,⟨(R Z1574 u32 32),Z5390,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2386 126),Z6750,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3475,Z7176,Z3475,Z3475⟩⟩,⟨⟨(R u84 Z906 84),Z4591,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1788,Z5537,Z1788,Z1788⟩,⟨(R Z2611 u118 118),(R Z6831 u88 88),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3672,Z7377,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R Z7468 u80 80),(R u65 Z22 65)⟩,⟨(R u84 Z1011 84),Z4651,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1839 u44 44),(R Z5659 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2656,Z6863,Z2656,Z2656⟩⟩,⟨⟨Z287,Z4059,Z7757,Z287⟩,⟨(R Z1177 u88 88),Z5014,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u71 Z2010 71),Z5817,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u120 (R Z2929 u88 88) 120) u128 128),(R Z6986 u88 88),(R (R u120 (R Z2929 u88 88) 120) u128 128),(R (R u120 (R Z2929 u88 88) 120) u128 128)⟩⟩,⟨⟨Z493,Z4286,Z493,Z493⟩,⟨Z1394,Z5294,Z1394,Z1394⟩,⟨(R u108 Z2221 108),(R Z6502 u88 88),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3322,Z7099,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),(R Z4478 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z5429,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2437 127),Z6773,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3545,(R Z7242 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,Z7547,(R u1 Z38 1)⟩,⟨Z1046,Z4695,Z1046,Z1046⟩,⟨Z1899,(R Z5681 u100 100),Z1899,Z1899⟩,⟨(R (R Z2689 u20 20) u56 56),Z6888,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4094,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),Z5049,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5864,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u121 Z2961 121),Z7039,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z552 12),(R Z4324 u100 100),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5328 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6715,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3380,Z7129,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z771 12),(R Z4508 u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1712,Z5469,Z1712,Z1712⟩,⟨(R u108 Z2491 108),(R Z6792 u80 80),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3591,Z7280,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,Z7654,(R u65 Z70 65)⟩,⟨Z1079,Z4937,Z1079,Z1079⟩,⟨Z1931,Z5715,Z1931,Z1931⟩,⟨(R (R Z2744 u54 54) u61 61),Z6909,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z387,Z4212,Z387,Z387⟩,⟨Z1326,Z5220,Z1326,Z1326⟩,⟨(R u121 Z2112 121),Z6022,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),Z7056,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z629,Z4356,Z629,Z629⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5368,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2332,(R Z6737 u88 88),Z2332,Z2332⟩,⟨Z3446,Z7152,Z3446,Z3446⟩⟩,⟨⟨Z869,Z4559,Z869,Z869⟩,⟨(R Z1761 u100 100),Z5501,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2576,Z6813,Z2576,Z2576⟩,⟨Z3647,Z7333,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,(R Z7703 u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z4973,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1971 u118 118),Z5768,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 Z2852 120),(R Z6937 u80 80),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z436,Z4247,Z436,Z436⟩,⟨Z1372,Z5263,Z1372,Z1372⟩,⟨(R u108 Z2173 108),Z6150,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3209 126),(R Z7073 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4396,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u96 Z1581 96),Z5395,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2393 126),Z6754,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3498,(R Z7189 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z932,Z4603,Z932,Z932⟩,⟨Z1808,Z5559,Z1808,Z1808⟩,⟨Z2620,Z6841,Z2620,Z2620⟩,⟨Z3689,(R Z7417 u80 80),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R Z7445 u80 80),(R u1 Z7 1)⟩,⟨(R u84 Z947 84),Z4616,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1817,Z5570,Z1817,Z1817⟩,⟨Z2633,Z6847,Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,Z7735,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z4992 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z5777,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6953,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z459,(R Z4266 u100 100),Z459,Z459⟩,⟨Z1379,Z5271,Z1379,Z1379⟩,⟨Z2204,Z6222,Z2204,Z2204⟩,⟨(R u127 Z3257 127),(R Z7079 u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,Z4407,Z695,Z695⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5403,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2412,Z6759,Z2412,Z2412⟩,⟨Z3506,(R Z7194 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,(R Z7476 u80 80),(R u65 Z27 65)⟩,⟨(R (R u84 Z1019 84) u88 88),Z4660,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1873,(R Z5666 u100 100),Z1873,Z1873⟩,⟨Z2661,Z6869,Z2661,Z2661⟩⟩,⟨⟨Z295,Z4068,Z7802,Z295⟩,⟨(R (R (R (R Z1208 u8 8) u20 20) u32 32) u56 56),Z5022,(R (R (R (R Z1208 u8 8) u20 20) u32 32) u56 56),(R (R (R (R Z1208 u8 8) u20 20) u32 32) u56 56)⟩,⟨(R u71 Z2019 71),Z5830,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z7003,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4295,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u96 Z1421 96),Z5305,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2226,Z6602,Z2226,Z2226⟩,⟨Z3331,(R Z7107 u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z722 7),(R Z4488 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),(R Z5447 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 Z2444 127),(R Z6780 u80 80),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3551,Z7255,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,Z7592,(R u1 Z43 1)⟩,⟨Z1054,Z4713,Z1054,Z1054⟩,⟨Z1908,(R Z5688 u100 100),Z1908,Z1908⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6893,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4102,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1282,Z5202,Z1282,Z1282⟩,⟨Z2071,Z5974,Z2071,Z2071⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7044,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z563 12),Z4338,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1478,Z5338,Z1478,Z1478⟩,⟨Z2308,(R Z6720 u88 88),Z2308,Z2308⟩,⟨Z3388,Z7136,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z823 1),Z4528,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z5479,Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z6798,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3606,(R Z7297 u80 80),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,Z7666,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4948,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5732,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2764,Z6918,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z401 1),Z4220,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1341,(R Z5247 u100 100),Z1341,Z1341⟩,⟨(R u121 Z2123 121),Z6074,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7061,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z646,(R Z4375 u100 100),Z646,Z646⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5377,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R Z2345 u125 125),Z6742,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3455,Z7160,Z3455,Z3455⟩⟩,⟨⟨(R u84 Z891 84),Z4570,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1767,(R Z5524 u100 100),Z1767,Z1767⟩,⟨(R (R Z2586 u54 54) u58 58),Z6819,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3661,Z7354,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R Z7451 u80 80),(R u1 Z15 1)⟩,⟨(R u84 Z998 84),Z4627,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1824,Z5582,Z1824,Z1824⟩,⟨Z2640,Z6851,Z2640,Z2640⟩⟩,⟨⟨Z265,(R Z3927 u100 100),Z7747,Z265⟩,⟨(R u7 Z1149 7),(R Z4996 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z5794,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2865 127),Z6965,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z485,Z4275,Z485,Z485⟩,⟨Z1387,Z5278,Z1387,Z1387⟩,⟨(R Z2212 u44 44),(R Z6322 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7084 u88 88),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z701 u80 80),Z4416,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u96 Z1633 96),Z5410,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2427 u63 63),(R Z6764 u80 80),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3524,(R Z7199 u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7495,(R u65 Z31 65)⟩,⟨Z1023,Z4674,Z1023,Z1023⟩,⟨Z1885,(R Z5672 u100 100),Z1885,Z1885⟩,⟨Z2665,Z6875,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z309 7),Z4083,Z7825,(R u7 Z309 7)⟩,⟨(R u57 Z1244 57),Z5036,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2030,Z5841,Z2030,Z2030⟩,⟨(R u121 Z2949 121),Z7020,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4306,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u96 Z1427 96),Z5317,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2241,Z6626,Z2241,Z2241⟩,⟨Z3353,Z7113,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z745 71),(R Z4494 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R Z5452 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 Z2462 64),(R Z6784 u80 80),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3568,Z7267,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,Z7612,(R u65 Z63 65)⟩,⟨Z1070,Z4922,Z1070,Z1070⟩,⟨Z1920,(R Z5694 u100 100),Z1920,Z1920⟩,⟨(R u84 Z2707 84),Z6898,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z331 71),Z4115,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5208,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z7048,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u12 Z572 12) u44 44),Z4343,(R (R u12 Z572 12) u44 44),(R (R u12 Z572 12) u44 44)⟩,⟨Z1487,(R Z5355 u100 100),Z1487,Z1487⟩,⟨(R (R Z2318 u46 46) u61 61),Z6729,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3430,Z7143,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z843 65),Z4535,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,Z5486,Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z6806,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,(R Z7301 u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3839,Z7675,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,Z4959,Z1119,Z1119⟩,⟨Z1955,Z5741,Z1955,Z1955⟩,⟨(R (R Z2770 u118 118) u125 125),Z6923,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4228,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,(R Z5251 u100 100),Z1355,Z1355⟩,⟨Z2145,Z6122,Z2145,Z2145⟩,⟨(R u64 Z3089 64),Z7066,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z651,Z4384,Z651,Z651⟩,⟨(R u126 Z1546 126),Z5385,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2380 126),Z6747,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3470,Z7170,Z3470,Z3470⟩⟩,⟨⟨(R u84 Z902 84),Z4583,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1773,(R Z5528 u100 100),Z1773,Z1773⟩,⟨Z2602,Z6826,Z2602,Z2602⟩,⟨Z3668,Z7364,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R Z7463 u80 80),(R u65 Z19 65)⟩,⟨(R u84 Z1005 84),Z4642,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1831,(R Z5656 u100 100),Z1831,Z1831⟩,⟨Z2651,Z6860,Z2651,Z2651⟩⟩,⟨⟨(R Z270 u8 8),Z3967,Z7753,(R Z270 u8 8)⟩,⟨(R u71 Z1172 71),Z5005,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z5807,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),Z6975,(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),Z4282,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1391,Z5290,Z1391,Z1391⟩,⟨(R u108 Z2217 108),Z6374,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3318,Z7095,Z3318,Z3318⟩⟩,⟨⟨Z705,(R Z4474 u100 100),Z705,Z705⟩,⟨(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),Z5424,(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128)⟩,⟨Z2431,Z6770,Z2431,Z2431⟩,⟨Z3531,Z7225,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3775,Z7533,Z35⟩,⟨Z1038,Z4686,Z1038,Z1038⟩,⟨Z1896,(R Z5676 u100 100),Z1896,Z1896⟩,⟨Z2674,Z6885,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z318 71),Z4088,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1254 57),Z5043,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2052 u8 8),Z5853,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z2955 121),Z7036,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4316,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1447,Z5322,Z1447,Z1447⟩,⟨(R u108 Z2280 108),Z6646,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3373,(R Z7121 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),(R Z4505 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z5462,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2481 108),(R Z6788 u80 80),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3574,Z7273,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3806,(R Z7637 u88 88),(R u65 Z67 65)⟩,⟨Z1075,Z4932,Z1075,Z1075⟩,⟨Z1924,(R Z5703 u100 100),Z1924,Z1924⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6902 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4199,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5214,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2097 57),Z6006,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3033 57),(R Z7053 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z620,Z4353,Z620,Z620⟩,⟨(R Z1497 u125 125),(R Z5359 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2323,Z6734,Z2323,Z2323⟩,⟨Z3441,Z7149,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z854 65),Z4548,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z5494,Z1758,Z1758⟩,⟨Z2556,Z6810,Z2556,Z2556⟩,⟨Z3642,Z7320,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3858,(R Z7695 u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1127 u118 118),Z4964,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1963,Z5754,Z1963,Z1963⟩,⟨(R Z2848 u56 56),Z6930,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z428 65),Z4240,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1364,(R Z5256 u100 100),Z1364,Z1364⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6138,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R Z3119 u128 128),(R Z7070 u80 80),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z657,Z4390,Z657,Z657⟩,⟨(R (R Z1577 u32 32) u63 63),Z5391,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u126 Z2388 126),Z6751,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3488,Z7178,Z3488,Z3488⟩⟩,⟨⟨Z908,Z4592,Z908,Z908⟩,⟨Z1789,Z5540,Z1789,Z1789⟩,⟨(R Z2612 u118 118),(R Z6833 u88 88),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3674,Z7381,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R Z7469 u80 80),(R u65 Z23 65)⟩,⟨(R u84 Z1012 84),Z4652,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1840 u44 44),(R Z5661 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2657,Z6864,Z2657,Z2657⟩⟩,⟨⟨Z288,Z4060,Z7761,Z288⟩,⟨(R (R (R Z1203 u8 8) u20 20) u32 32),Z5015,(R (R (R Z1203 u8 8) u20 20) u32 32),(R (R (R Z1203 u8 8) u20 20) u32 32)⟩,⟨(R u71 Z2012 71),Z5818,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u120 (R (R Z2930 u88 88) u118 118) 120) u128 128),(R Z6990 u88 88),(R (R u120 (R (R Z2930 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u12 Z496 12),Z4288,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u12 Z1397 12),Z5296,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u108 Z2222 108),(R Z6506 u88 88),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3325,Z7101,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z714 7),(R Z4482 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R Z5443 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2439 127),Z6774,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3546,Z7249,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,Z7570,(R u1 Z39 1)⟩,⟨Z1047,Z4696,Z1047,Z1047⟩,⟨Z1900,(R Z5682 u100 100),Z1900,Z1900⟩,⟨(R (R Z2692 u20 20) u56 56),Z6889,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4095,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),Z5052,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2058,Z5954,Z2058,Z2058⟩,⟨(R u121 Z2962 121),Z7040,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z554 12),Z4328,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5330,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6716 u80 80),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3382,Z7130,Z3382,Z3382⟩⟩,⟨⟨(R (R Z782 u8 8) u32 32),Z4514,(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨Z1718,Z5471,Z1718,Z1718⟩,⟨(R (R Z2504 u80 80) u128 128),Z6793,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3593,(R Z7293 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,Z7658,(R u65 Z71 65)⟩,⟨Z1082,(R Z4940 u100 100),Z1082,Z1082⟩,⟨(R (R Z1945 u46 46) u54 54),Z5720,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2745 u61 61),Z6910,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4214,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R Z5223 u100 100),Z1328,Z1328⟩,⟨(R u121 Z2115 121),Z6026,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3047 121),(R Z7057 u88 88),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z632,Z4362,Z632,Z632⟩,⟨(R u126 Z1533 126),Z5369,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2334,Z6738,Z2334,Z2334⟩,⟨Z3447,Z7153,Z3447,Z3447⟩⟩,⟨⟨Z881,Z4560,Z881,Z881⟩,⟨(R Z1762 u100 100),Z5504,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6815,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3649,Z7337,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,(R Z7707 u88 88),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z4974,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u118 118),Z5769,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z6938 u80 80),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨Z440,Z4248,Z440,Z440⟩,⟨Z1373,Z5266,Z1373,Z1373⟩,⟨(R u108 Z2175 108),Z6162,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7074 u80 80),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4399,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1582 96),Z5397,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2394 126),Z6755,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,(R Z7190 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z938 u20 20),Z4604,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1813 u100 100),Z5564,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2623,Z6842,Z2623,Z2623⟩,⟨Z3690,(R Z7424 u80 80),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33934 ok33934)
