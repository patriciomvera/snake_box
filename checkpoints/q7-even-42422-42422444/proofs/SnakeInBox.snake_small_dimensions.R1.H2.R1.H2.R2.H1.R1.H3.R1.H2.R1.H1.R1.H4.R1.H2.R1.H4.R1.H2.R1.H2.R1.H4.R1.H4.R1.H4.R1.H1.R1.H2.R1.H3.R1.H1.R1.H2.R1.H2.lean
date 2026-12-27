import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s38123 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 963869282075574296) (lf 1335331) (lf 1335331)) (node (lf 140200551833759) (lf 8855392018564662329398) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862871) (lf 7231799293808627335180) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1155085) (lf 3424565) (lf 1155085) (lf 1155085)) (node (lf 3288670247) (lf 1080992560946429976) (lf 3288670247) (lf 3288670247)) (node (lf 972891882010476680) (lf 126458065109076) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 61029942616103) (lf 8191327228716233981974) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10403094675) (lf 3375461) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486540) (lf 6863008542915004121128) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644407632502292496) (lf 9371909876321398472788) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856897071) (lf 7674728344649111994430) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1286173) (lf 1116978478555529244) (lf 1286173) (lf 1286173)) (node (lf 103366241058964) (lf 8265096202707324796972) (lf 103366241058964) (lf 103366241058964)) (node (lf 122060220711062) (lf 720652914447876108) (lf 122060220711062) (lf 122060220711062)) (lf 958549))) (node (node (node (lf 1335431) (lf 3260687) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044227608610) (lf 12482723864) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 55531042021443) (lf 9150666024534118629430) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332555735073) (lf 855760901994168332) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 918828892453707908) (lf 3277119) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121824421) (lf 100066027552796) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772278987) (lf 136354475212896) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642341) (lf 855771897110446112) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117110136348821) (lf 3539307) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 7822338313941447966760) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 9150639019429028773972) (lf 15101206673) (lf 15101206673)) (node (lf 140203907735759) (lf 8781587032269226901566) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 121506840682645) (lf 1144014369970962486) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120623129) (lf 7896026217641687826484) (lf 8120623129) (lf 8120623129)) (node (lf 136903762043093) (lf 5903624711100845686792) (lf 136903762043093) (lf 136903762043093)) (lf 17181909208))) (node (node (node (lf 9463472261) (lf 3490077) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 16107044888) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295801989) (lf 9371864826031473524794) (lf 14295801989) (lf 14295801989)) (node (lf 141302345441441) (lf 855765300040679444) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1433735) (lf 3375437) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 136349911810076) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510062301387) (lf 139654620758136) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407411765419) (lf 7969849213937586257956) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 118209782210711) (lf 3408249) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318524526761) (lf 9371972902526925963304) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762974726248130400632900) (lf 8855464099248444571744) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 1071975465952804952) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6375596059) (lf 1008918473160097803) (lf 6375596059) (lf 6375596059)) (node (lf 12819325099) (lf 8265096207105371308084) (lf 12819325099) (lf 12819325099)) (node (lf 14899822746) (lf 747672311913824264) (lf 14899822746) (lf 14899822746)) (lf 14020074998952721350716))) (node (node (node (lf 1237127) (lf 3309863) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 1117009263874179096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777987) (lf 9371999934020294885434) (lf 15503777987) (lf 15503777987)) (node (lf 59930430971973) (lf 7010510428015306260502) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 9731940489) (lf 3359063) (lf 9731940489) (lf 9731940489)) (node (lf 33538124898317) (lf 9150548916650155622428) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449731147) (lf 8634103159368411021388) (lf 7449731147) (lf 7449731147)) (node (lf 16175177963) (lf 999890383721447462) (lf 16175177963) (lf 16175177963))) (node (node (lf 1677893641) (lf 3408255) (lf 1677893641) (lf 1677893641)) (node (lf 1482899) (lf 112161729380396) (lf 1482899) (lf 1482899)) (node (lf 52232641470535) (lf 9150639028225121796196) (lf 52232641470535) (lf 52232641470535)) (lf 1153054011731837104)) (node (node (lf 53328528793629) (lf 1144000075715018776) (lf 53328528793629) (lf 53328528793629)) (node (lf 12685058205) (lf 131953610063926) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 5903624713299868942348) (lf 14832803997) (lf 14832803997)) (lf 140203773386943)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 1144013269854748696) (lf 11208532131) (lf 11208532131)) (node (lf 1144019321196232862) (lf 9371909859828724056118) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 17114587351) (lf 7010483400919983849484) (lf 17114587351) (lf 17114587351))) (node (node (lf 81000834017453136196747268) (lf 3227961) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7046766631) (lf 92369446043676) (lf 7046766631) (lf 7046766631)) (node (lf 118761216049288) (lf 139652204838996) (lf 118761216049288) (lf 118761216049288)) (node (lf 108203214782563847118798918) (lf 7969849208440028119066) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1269907) (lf 3506533) (lf 1269907) (lf 1269907)) (node (lf 3288719403) (lf 7822257249148155150376) (lf 3288719403) (lf 3288719403)) (node (lf 14027448525) (lf 8855446078252865290324) (lf 14027448525) (lf 14027448525)) (node (lf 110621361578709332567834702) (lf 7453376422963449479230) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 51129505521691) (lf 1116987273641295879) (lf 51129505521691) (lf 51129505521691)) (node (lf 3691307031) (lf 8412724198492798189612) (lf 3691307031) (lf 3691307031)) (node (lf 48934106603545) (lf 720658412006014998) (lf 48934106603545) (lf 48934106603545)) (lf 8121147479))) (node (node (node (lf 1597603) (lf 3162391) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 1035930175722176536) (lf 95119098552483) (lf 95119098552483)) (node (lf 11953940565910645915652) (lf 116560715481146) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 12986944728738600452128) (lf 5903633724897170210836) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 253963) (lf 3178821) (lf 253963) (lf 253963)) (node (lf 792726454291169416) (lf 8412535038512355262492) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388921925) (lf 131956697071716) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282196226605860044900) (lf 1071944679627227168) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 954862087519248530) (lf 3342703) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040452267) (lf 8634031081983163662376) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 9372062998708729348180) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994799) (lf 8781650082664010203198) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8117288054694580748428) (lf 1144016568994218042) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8120508441) (lf 117659824472116) (lf 8120508441) (lf 8120508441)) (node (lf 15101272277) (lf 7010438362724686807048) (lf 15101272277) (lf 15101272277)) (lf 17181909208))) (node (node (node (lf 10000375941) (lf 3277089) (lf 10000375941) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 963882476215304216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311429) (lf 8634031091878768312378) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005191840) (lf 8191327227616722354196) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1695919) (lf 3178833) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 8412634117704157593628) (lf 129205167038635) (lf 129205167038635)) (node (lf 8117504253868195217548) (lf 8634031101774372962380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 129758144315562) (lf 7674638259462424887334) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 963870386419851398) (lf 3506553) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 132503030833321) (lf 98967589650476) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726248130400518164) (lf 8855473106447699329120) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 62129454063665)) (node (node (lf 10805829787) (lf 1035945571099918422) (lf 10805829787) (lf 10805829787)) (node (lf 1548349) (lf 8855473082258443518004) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 7969849198544423469064) (lf 6510321693) (lf 6510321693)) (lf 1941725))) (node (node (node (lf 79790579942186610048679940) (lf 3244331) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 1117010363385823256) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489704943750) (lf 116561923440716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678058756990325784612) (lf 7231979443291280621590) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10805715081) (lf 3277145) (lf 10805715081) (lf 10805715081)) (node (lf 90673421238059478307651596) (lf 9150620974244193681436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448523) (lf 8634112166567665778764) (lf 14027448523) (lf 14027448523)) (node (lf 16175177957) (lf 792726999885283370) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972959257) (lf 3539327) (lf 5972959257) (lf 5972959257)) (node (lf 1532067) (lf 125355869110316) (lf 1532067) (lf 1532067)) (node (lf 65426780905495) (lf 9372063007504822370404) (lf 65426780905495) (lf 65426780905495)) (lf 1153054011597390000)) (node (node (lf 53328528744465) (lf 1008898681950502936) (lf 53328528744465) (lf 53328528744465)) (node (lf 69823216705591) (lf 8265060179407863906358) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 6493920523659648335884) (lf 69825498701911) (lf 69825498701911)) (lf 1153061708313116862)))) (node (node (node (node (lf 548883) (lf 3260681) (lf 548883) (lf 548883)) (node (lf 1368227) (lf 963870381587218456) (lf 1368227) (lf 1368227)) (node (lf 4765294659) (lf 8486529194683838267446) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 765688909446594572) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 95118293049477) (lf 3391803) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727649128485) (lf 8412471988117571960860) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175328513094792527882) (lf 128657222615126) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15973802150) (lf 6494001599448057430048) (lf 15973802150) (lf 15973802150))) (node (node (lf 46732801155093) (lf 3178857) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 117659019165736) (lf 3154468903) (lf 3154468903)) (node (lf 16174948559) (lf 8634103163766457532500) (lf 16174948559) (lf 16174948559)) (node (lf 110621361578709332299202606) (lf 8781541996272953114686) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85837127663781805736280084) (lf 1116991672695062580) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12282290327) (lf 9150611975841031946284) (lf 12282290327) (lf 12282290327)) (node (lf 66526963769429) (lf 855777395541000234) (lf 66526963769429) (lf 66526963769429)) (lf 8523800631))) (node (node (node (lf 1409359877) (lf 3293463) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 1144016568389681176) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543875) (lf 126456320278586) (lf 15369543875) (lf 15369543875)) (node (lf 141302345490649) (lf 7010456383720266088468) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 647199) (lf 3211591) (lf 647199) (lf 647199)) (node (lf 96768366002312) (lf 9371783744745506291740) (lf 96768366002312) (lf 96768366002312)) (node (lf 42336231399437) (lf 131956831289446) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196226605860028456) (lf 7010528450110397169700) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 47832447000599) (lf 3482023) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 8412679160297501147176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151123) (lf 8634103164865969160278) (lf 5839151123) (lf 5839151123)) (node (lf 140203773452463) (lf 1071964470836527172) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8117414157133615890572) (lf 15033491552) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1531963) (lf 128654940913716) (lf 1531963) (lf 1531963)) (node (lf 14967087307) (lf 7010483398720960593928) (lf 14967087307) (lf 14967087307)) (lf 1007725))) (node (node (node (lf 13221666949) (lf 3195173) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 1117004865827602456) (lf 1368103) (lf 1368103)) (node (lf 56630687883331) (lf 9150548933142830039098) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913040483) (lf 7010483406417541988374) (lf 6913040483) (lf 6913040483))) (node (node (lf 3288473613) (lf 3293521) (lf 3288473613) (lf 3288473613)) (node (lf 1053944578930204834) (lf 9371864809538799108124) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707854109071898083468) (lf 9150548943038434689100) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742797) (lf 8191210143922015158310) (lf 7315742797) (lf 7315742797))) (node (node (lf 18143619768329) (lf 3391869) (lf 18143619768329) (lf 18143619768329)) (node (lf 1080961229026328744) (lf 100067101294636) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 120960776315028) (lf 9150639026026098540640) (lf 120960776315028) (lf 120960776315028)) (lf 132507192107217)) (node (node (lf 10671579287) (lf 819740897712504856) (lf 10671579287) (lf 10671579287)) (node (lf 4094074925) (lf 9371783759039157452854) (lf 4094074925) (lf 4094074925)) (node (lf 1843421) (lf 7674728314962298044424) (lf 1843421) (lf 1843421)) (lf 2089087))) (node (node (node (lf 9740061028098951421958) (lf 3178801) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8486285992611741450374) (lf 1080987063388209176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335815) (lf 126457528238156) (lf 14564335815) (lf 14564335815)) (node (lf 15839568068) (lf 7969849206241004863510) (lf 15839568068) (lf 15839568068))) (node (node (lf 14027071633) (lf 3277151) (lf 14027071633) (lf 14027071633)) (node (lf 103915728511141) (lf 6715389554328785485864) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 8855491109851092566092) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 855777394668585002) (lf 15906676909) (lf 15906676909))) (node (node (lf 10404098780955983101962) (lf 1105944) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4094074917) (lf 136350985551916) (lf 4094074917) (lf 4094074917)) (node (lf 122610110881943) (lf 9372063008604333998182) (lf 122610110881943) (lf 122610110881943)) (lf 974947)) (node (node (lf 123705863954589) (lf 837764092583575576) (lf 123705863954589) (lf 123705863954589)) (node (lf 11732696719070832541726) (lf 8855355989767643299894) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 12913153249393488019486) (lf 7453151215494289850380) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 17249067233)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 1053942375476805656) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 9150620988537844842550) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051153) (lf 7231979437793722482700) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 774704907479523460) (lf 3522875) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288670217) (lf 8633850931400998748188) (lf 3288670217) (lf 3288670217)) (node (lf 129206375243971) (lf 125359358771296) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454243941) (lf 7305766425083811184672) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117108525670547) (lf 3359083) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 128654135607336) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 8855473099850629562452) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090799) (lf 8781560010671462629438) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 88521223397517) (lf 12214255627) (lf 88521223397517) (lf 88521223397517)) (node (lf 3691421721) (lf 9150638997438796218412) (lf 3691421721) (lf 3691421721)) (node (lf 12691792317210438565912) (lf 7231754255613330292744) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 2039929))) (node (node (node (lf 4630618117) (lf 3244315) (lf 4630618117) (lf 4630618117)) (node (lf 125905692598437) (lf 15033171992) (lf 125905692598437) (lf 125905692598437)) (node (lf 14295867589) (lf 139650460008506) (lf 14295867589) (lf 14295867589)) (node (lf 123709890961569) (lf 7010555462912068419604) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1302673) (lf 3342663) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 123155772080156) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114947140) (lf 136355146301546) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133265261609034) (lf 7969786163542802956324) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 84023517546408279848181766) (lf 3473779) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11216124826914795126824) (lf 8634085125178692206632) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 46734814781461) (lf 9150666042126304673878) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372026984762365821102) (lf 8781650087062056714310) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 4228128799) (lf 16644104312) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 7822338320538517733428) (lf 34638576050203) (lf 34638576050203)) (node (lf 14899970250) (lf 738665112659066888) (lf 14899970250) (lf 14899970250)) (lf 958525))) (node (node (node (lf 188423) (lf 3162407) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 1026937269984591896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504854511622) (lf 8855464078357723643962) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 59930430972003) (lf 720658410730946582) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 5435957257) (lf 3424597) (lf 5435957257) (lf 5435957257)) (node (lf 33538393350187) (lf 8634031075386093895708) (lf 33538393350187) (lf 33538393350187)) (node (lf 6376005711) (lf 8855446073854818779212) (lf 6376005711) (lf 6376005711)) (node (lf 7584194605) (lf 891803992664358950) (lf 7584194605) (lf 7584194605))) (node (node (lf 48929945346057) (lf 3506557) (lf 48929945346057) (lf 48929945346057)) (node (lf 1080961228892078224) (lf 9150404810258172526636) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1761367) (lf 9372063005305799114848) (lf 1761367) (lf 1761367)) (lf 132507191877809)) (node (node (lf 14966579351) (lf 1026906483658555416) (lf 14966579351) (lf 14966579351)) (node (lf 12685107381) (lf 123157516910646) (lf 12685107381) (lf 12685107381)) (node (lf 15101305045) (lf 8191327221019652587528) (lf 15101305045) (lf 15101305045)) (lf 14093884496544902398014))) (node (node (node (lf 106507) (lf 3309873) (lf 106507) (lf 106507)) (node (lf 1384489) (lf 1080989262411497496) (lf 1384489) (lf 1384489)) (node (lf 14027366537) (lf 139651667968076) (lf 14027366537) (lf 14027366537)) (node (lf 129757741613220) (lf 7453367393773962166294) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1543675923) (lf 3408225) (lf 1543675923) (lf 1543675923)) (node (lf 130303739076749) (lf 8633850937998068514856) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 9372026965513663807564) (lf 16040714439) (lf 16040714439)) (node (lf 62129856929895) (lf 7969849220534656024624) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12550643867) (lf 123151744958475) (lf 12550643867) (lf 12550643867)) (node (lf 12685058213) (lf 8412634126500250615852) (lf 12685058213) (lf 12685058213)) (node (lf 999917878962077846) (lf 74775045931016) (lf 999917878962077846) (lf 999917878962077846)) (lf 811091)) (node (node (lf 123156108132508) (lf 1008900880973791256) (lf 123156108132508) (lf 123156108132508)) (node (lf 140200551866551) (lf 8265096208204882935862) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321423) (lf 666609717644263436) (lf 15101321423) (lf 15101321423)) (lf 1157564758855909600))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 1008905279020367896) (lf 2617548835) (lf 2617548835)) (node (lf 860289795624386718) (lf 9150539923744552026166) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 140202833862863) (lf 7453160222693544607756) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 42334217805837) (lf 3473717) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786663433) (lf 1117021358502264856) (lf 26940786663433) (lf 26940786663433)) (node (lf 114362498449544) (lf 128657088397396) (lf 114362498449544) (lf 114362498449544)) (node (lf 65427989127239) (lf 972859989864153110) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1220755) (lf 3391845) (lf 1220755) (lf 1220755)) (node (lf 8707709974640019669132) (lf 100066832859176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716465226540220432) (lf 8412724220483030745172) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 69826572574799) (lf 7969876249829001691198) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 18143888236565) (lf 11275395112) (lf 18143888236565) (lf 18143888236565)) (node (lf 1499191) (lf 8412670155297269645356) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 855760903269236748) (lf 1777753) (lf 1777753)) (lf 958517))) (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 954865381221548056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 9372026953419035902006) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332287299617) (lf 8781505939988143390732) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 253969) (lf 3309887) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 7527091322972686172188) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772246211) (lf 139653010145376) (lf 15772246211) (lf 15772246211)) (node (lf 62129454227497) (lf 8781505950983259668512) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 117110136283269) (lf 3162479) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040468655) (lf 8265060171711282511912) (lf 16040468655) (lf 16040468655)) (node (lf 16174948497) (lf 9371999948313946046548) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735727) (lf 972881980096708670) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 103914386137229) (lf 12482723847) (lf 103914386137229) (lf 103914386137229)) (node (lf 3557105689) (lf 102266661453876) (lf 3557105689) (lf 3557105689)) (node (lf 15101272279) (lf 7010429355525432049672) (lf 15101272279) (lf 15101272279)) (lf 2097401))) (node (node (node (lf 10000343173) (lf 3522845) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 16643981336) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543813) (lf 7896161328929044070458) (lf 15369543813) (lf 15369543813)) (node (lf 141302345375905) (lf 8781505944386189901844) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1695879) (lf 3391821) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 139648446742556) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082829) (lf 8265096220299510841420) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857723322570) (lf 855774096133701668) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 819742003734659206) (lf 3424633) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 132503030849709) (lf 9150638995239772962856) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400632852) (lf 9150612004428334268512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 1071978764487688286) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 4228112407) (lf 1080976068271767559) (lf 4228112407) (lf 4228112407)) (node (lf 12819325083) (lf 8412670159695316156468) (lf 12819325083) (lf 12819325083)) (node (lf 1810525) (lf 7010555456314998652936) (lf 1810525) (lf 1810525)) (lf 2105581))) (node (node (node (lf 1368199) (lf 3326247) (lf 1368199) (lf 1368199)) (node (lf 100616656707747) (lf 1144030862041055256) (lf 100616656707747) (lf 100616656707747)) (node (lf 15503843527) (lf 9150666026733141884986) (lf 15503843527) (lf 15503843527)) (node (lf 57731139018789) (lf 7969741119849947774998) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10805715085) (lf 3408215) (lf 10805715085) (lf 10805715085)) (node (lf 33538393350181) (lf 8412724189696705167388) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989319) (lf 8855464088253328293964) (lf 6375989319) (lf 6375989319)) (node (lf 15906726117) (lf 8781650069469870669862) (lf 15906726117) (lf 15906726117))) (node (node (lf 5972893717) (lf 3441023) (lf 5972893717) (lf 5972893717)) (node (lf 1532087) (lf 116559775957036) (lf 1532087) (lf 1532087)) (node (lf 47834326425623) (lf 9371999957110039068772) (lf 47834326425623) (lf 47834326425623)) (lf 1085498367919390896)) (node (node (lf 53328528793625) (lf 819747494782369816) (lf 53328528793625) (lf 53328528793625)) (node (lf 12684992669) (lf 136351656640566) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 6051198665889813790732) (lf 14832738461) (lf 14832738461)) (lf 140754603065566)))) (node (node (node (node (lf 286731) (lf 3178761) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 12214255640) (lf 11476967587) (lf 11476967587)) (node (lf 1144019320927797406) (lf 8412724203990356328502) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14967038111) (lf 7969732107153134878732) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293082253) (lf 3277113) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241161) (lf 7527028272577902870556) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 123159664394326) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 855768598575562778) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1220629) (lf 3359079) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 8264979106917989695528) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 9150593983432754987092) (lf 123709085573325) (lf 123709085573325)) (node (lf 110621361578709332567834670) (lf 7674737351848366751806) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 15944730714125) (lf 819754097288069172) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638307581975) (lf 9150593961442522431532) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 855771897982861344) (lf 66526963769431) (lf 66526963769431)) (lf 8121147447))) (node (node (node (lf 873787397950718084) (lf 3211543) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 1053944574500093976) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940565911115702276) (lf 117660227125306) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 12986944728738332016672) (lf 7010438369321756573716) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 385035) (lf 3195205) (lf 385035) (lf 385035)) (node (lf 96768366002340) (lf 102265050841116) (lf 96768366002340) (lf 96768366002340)) (node (lf 51132727140427) (lf 136354743648356) (lf 51132727140427) (lf 51132727140427)) (node (lf 13282160193960349040680) (lf 6494001601647080685604) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 954862087049461892) (lf 3375473) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819226791) (lf 8855392010868080934952) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 8412724221582542372950) (lf 5704933443) (lf 5704933443)) (node (lf 140203773485263) (lf 1071961172301643838) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 8117414157133615939732) (lf 14228185172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1405152774043533336) (lf 123157382692916) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 16711885013) (lf 7969669054559328321544) (lf 16711885013) (lf 16711885013)) (lf 1040507))) (node (node (node (lf 11074117765) (lf 3293473) (lf 11074117765) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 1026932871938015256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377182341) (lf 8855392020763685584954) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746397716005126304) (lf 972858890352525332) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 927837191354318982) (lf 3211601) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 8486421093999130017820) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8707800064226900869260) (lf 8855392030659290234956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130857655943338) (lf 792724800862027814) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7896026205551422750854) (lf 3187075) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833297) (lf 7527082324569524437036) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510599237781) (lf 9150621011627589025888) (lf 121510599237781) (lf 121510599237781)) (lf 13577312605488510992464)) (node (node (lf 10805829783) (lf 1117010364392734806) (lf 10805829783) (lf 10805829783)) (node (lf 4094124085) (lf 9371999930721760002100) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 855758702970912776) (lf 6241820749) (lf 6241820749)) (lf 1941693))) (node (node (node (lf 9739988966106397196292) (lf 3309867) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875314855) (lf 1144031961552699416) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027382981) (lf 117661435084876) (lf 14027382981) (lf 14027382981)) (node (lf 107598678076771388835266596) (lf 7305766419586253045782) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11879456905) (lf 3342681) (lf 11879456905) (lf 11879456905)) (node (lf 90673421238059478307602444) (lf 9150638988642703196188) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448519) (lf 8855473095452583051340) (lf 14027448519) (lf 14027448519)) (node (lf 16175177933) (lf 7231979454286396899370) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972893705) (lf 92361661284363) (lf 5972893705) (lf 5972893705)) (node (lf 1532051) (lf 126455380754476) (lf 1532051) (lf 1532051)) (node (lf 103367511432038939215151174) (lf 9150639029324633423974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 974965)) (node (node (lf 10625473221738958618640) (lf 1026913080728420376) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216705583) (lf 8412634131997808754742) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701855) (lf 7010429357724455305228) (lf 69825498701855) (lf 69825498701855)) (lf 140203706269886)))) (node (node (node (node (lf 548899) (lf 3293449) (lf 548899) (lf 548899)) (node (lf 1400995) (lf 1008906378532012056) (lf 1400995) (lf 1400995)) (node (lf 5033730115) (lf 8634103147273783115830) (lf 5033730115) (lf 5033730115)) (node (lf 140202699579551) (lf 7010555458514021908492) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 112710479093893) (lf 3440955) (lf 112710479093893) (lf 112710479093893)) (node (lf 2751766537) (lf 9150341751067296202780) (lf 2751766537) (lf 2751766537)) (node (lf 13893214411) (lf 131955757547606) (lf 13893214411) (lf 13893214411)) (node (lf 15503769766) (lf 7969759139746015428640) (lf 15503769766) (lf 15503769766))) (node (node (lf 46732801187861) (lf 3228009) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 123156577386536) (lf 4228243499) (lf 4228243499)) (node (lf 15101206733) (lf 8855464092651374805076) (lf 15101206733) (lf 15101206733)) (node (lf 132507192090855) (lf 7674755366246876266558) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 85837127663780156267462668) (lf 1144013270459334708) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105015642742935) (lf 8855473077860397006892) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 1071961172771455038) (lf 53332287332377) (lf 53332287332377)) (lf 7986798679))) (node (node (node (lf 2483101701) (lf 3326231) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 13690830872) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289283) (lf 128655343566906) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 7010483405318030360596) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 647215) (lf 3227975) (lf 647215) (lf 647215)) (node (lf 96768365985928) (lf 112160655638556) (lf 96768365985928) (lf 96768365985928)) (node (lf 51132727140421) (lf 136354877866086) (lf 51132727140421) (lf 51132727140421)) (node (lf 1925227) (lf 7969759141945038684196) (lf 1925227) (lf 1925227))) (node (node (lf 84022336846697872777953286) (lf 3359091) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 9371909852132142661672) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 9150611998930776129622) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017742) (lf 8191291226307494019142) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302559) (lf 15435874315) (lf 1302559) (lf 1302559)) (node (lf 34638710399019) (lf 131953475846196) (lf 34638710399019) (lf 34638710399019)) (node (lf 14967087259) (lf 7969714090555602108424) (lf 14967087259) (lf 14967087259)) (lf 1007709))) (node (node (node (lf 13221798021) (lf 3227941) (lf 13221798021) (lf 13221798021)) (node (lf 56628003282983) (lf 1144026463994478616) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027664488512300269574) (lf 8412724206189379584058) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7181475939) (lf 7305631311597431685142) (lf 7181475939) (lf 7181475939))) (node (node (lf 5435957261) (lf 3342673) (lf 5435957261) (lf 5435957261)) (node (lf 1053944579064422562) (lf 8265096193911231774748) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695823) (lf 8412724216084984234060) (lf 1695823) (lf 1695823)) (node (lf 7315742765) (lf 855775195645329446) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214797335) (lf 3416479) (lf 2214797335) (lf 2214797335)) (node (lf 8855234388183685070992) (lf 8412535047308448284716) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 118761551593620) (lf 9371999954911015813216) (lf 118761551593620) (lf 118761551593620)) (lf 132507192107185)) (node (node (lf 12819095707) (lf 10469212184) (lf 12819095707) (lf 12819095707)) (node (lf 4094074909) (lf 112162400469046) (lf 4094074909) (lf 4094074909)) (node (lf 1810645) (lf 8191246156226359771144) (lf 1810645) (lf 1810645)) (lf 69826438225983))) (node (node (node (lf 11342520453) (lf 3211569) (lf 11342520453) (lf 11342520453)) (node (lf 8486322021408760414342) (lf 1117015860944044056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027382921) (lf 128656551526476) (lf 14027382921) (lf 14027382921)) (node (lf 15839568036) (lf 8191210135125922136086) (lf 15839568036) (lf 15839568036))) (node (node (lf 14027202705) (lf 3318163) (lf 14027202705) (lf 14027202705)) (node (lf 97318390243469) (lf 94569274638376) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 9150639015030982262860) (lf 14966972619) (lf 14966972619)) (node (lf 15906480301) (lf 8781505956480817807402) (lf 15906480301) (lf 15906480301))) (node (node (lf 10404224882845061103626) (lf 196619) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4094074901) (lf 139649520484396) (lf 4094074901) (lf 4094074901)) (node (lf 119311441649815) (lf 9150666053121420951658) (lf 119311441649815) (lf 119311441649815)) (lf 974931)) (node (node (lf 123705863938193) (lf 11543085080) (lf 123705863938193) (lf 123705863938193)) (node (lf 11732696719070564040734) (lf 9150503894947532996662) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 105785658228184424395685918) (lf 7674512144379207122956) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 17249018097)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 1080963973643681816) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 9371981917422762115126) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 7305766414088694906892) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 918820095555379332) (lf 3277117) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7046832169) (lf 98966515908636) (lf 7046832169) (lf 7046832169)) (node (lf 15772262603) (lf 126458870415456) (lf 15772262603) (lf 15772262603)) (node (lf 66527500755045) (lf 7674701306558673305632) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136283283) (lf 3391851) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 131952670539816) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 9150621005030519259220) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735783) (lf 7969930293024530235454) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 86322065875085) (lf 963870384875814966) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120623157) (lf 9150666019036560490540) (lf 8120623157) (lf 8120623157)) (node (lf 12691900407449987498008) (lf 7453115184498247565320) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 8121147497))) (node (node (node (lf 2483200005) (lf 3293467) (lf 2483200005) (lf 2483200005)) (node (lf 99517145063557) (lf 15301640216) (lf 99517145063557) (lf 99517145063557)) (node (lf 15369609413) (lf 8412634134196832010298) (lf 15369609413) (lf 15369609413)) (node (lf 123709890896033) (lf 7231979442191768993812) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1433745) (lf 3162443) (lf 1433745) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 125354795368476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947084) (lf 139653681234026) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133265261609002) (lf 792723701350400036) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 84023517546408279781031942) (lf 3506547) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 91882494582086001678942224) (lf 8855446054063609479208) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51133264076869) (lf 9372062999808240975958) (lf 51133264076869) (lf 51133264076869)) (node (lf 9372026984762097385646) (lf 972888577166475338) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6375612447) (lf 16643981323) (lf 6375612447) (lf 6375612447)) (node (lf 11585104751533025091626) (lf 8265060178308352278580) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14899970202) (lf 6494001586253917896712) (lf 14899970202) (lf 14899970202)) (lf 893021))) (node (node (node (lf 319495) (lf 3211559) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 1035944469373550616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 9150611983537613340730) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139264581) (lf 8781370837496880168982) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 3288604689) (lf 3473749) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131661) (lf 8855392004271011168284) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 9150593979034708475980) (lf 7449747535) (lf 7449747535)) (node (lf 7315693645) (lf 8191291208715307974694) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893719) (lf 3539325) (lf 5972893719) (lf 5972893719)) (node (lf 1499317) (lf 9371765739143089799212) (lf 1499317) (lf 1499317)) (node (lf 52232775721031) (lf 9150621013826612281444) (lf 52232775721031) (lf 52232775721031)) (lf 132507057660081)) (node (node (lf 14966841503) (lf 1053928081825431576) (lf 14966841503) (lf 14966841503)) (node (lf 12685107373) (lf 125356540198966) (lf 12685107373) (lf 12685107373)) (node (lf 15101305037) (lf 972852293282758664) (lf 15101305037) (lf 15101305037)) (lf 141304358887647))) (node (node (node (lf 221195) (lf 3326257) (lf 221195) (lf 221195)) (node (lf 2751782949) (lf 1117018059967332376) (lf 2751782949) (lf 2751782949)) (node (lf 14564237449) (lf 117661971955796) (lf 14564237449) (lf 14564237449)) (node (lf 1892455) (lf 7674728322658879438870) (lf 1892455) (lf 1892455))) (node (node (lf 1812111379) (lf 3440993) (lf 1812111379) (lf 1812111379)) (node (lf 6936768500368374268044) (lf 8855211866882985787432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 9372062994310682837068) (lf 16040845519) (lf 16040845519)) (node (lf 69826572574827) (lf 855780693203468336) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671579283) (lf 126452897726488) (lf 10671579283) (lf 10671579283)) (node (lf 12685058197) (lf 8633995055385167888428) (lf 12685058197) (lf 12685058197)) (node (lf 122060287959190) (lf 666609718516678668) (lf 122060287959190) (lf 122060287959190)) (lf 13651140118578578866258)) (node (node (lf 1008894837821505680) (lf 1116987273641295896) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 140200551866543) (lf 8412670160794827784246) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114603743) (lf 8781316788803793485836) (lf 17114603743) (lf 17114603743)) (lf 3162371))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 1026919677798285336) (lf 2885984291) (lf 2885984291)) (node (lf 1144019321196298414) (lf 8486466144289054965814) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202833862815) (lf 7674521151578461880332) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 81000833945388945089052676) (lf 3522869) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727649128487) (lf 1117024657037197336) (lf 57727649128487) (lf 57727649128487)) (node (lf 118760544960648) (lf 131955623329876) (lf 118760544960648) (lf 118760544960648)) (node (lf 57731273252903) (lf 1071939182069088278) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403111059) (lf 3424613) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488437388) (lf 8633895973994342301736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716473473078771728) (lf 8486511196778003169364) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 69826438324327) (lf 882809987549134910) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 18143888236557) (lf 1080956277062172679) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228309031) (lf 8855392013067104190508) (lf 4228309031) (lf 4228309031)) (node (lf 53332287348821) (lf 882782501033508876) (lf 53332287348821) (lf 53332287348821)) (lf 8523817079))) (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 963872580610506776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953868503918561476612) (lf 9372062982216054931510) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 12986944728738600517712) (lf 8191327223218675843084) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (node (lf 97318121824393) (lf 7822239228152575868956) (lf 97318121824393) (lf 97318121824393)) (node (lf 1053955576194228418) (lf 126459138850916) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 66527500738601) (lf 8191327234213792120864) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 810733704834072708) (lf 3285391) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11745452199) (lf 8412670153098246389800) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353681) (lf 9150666041026793046100) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773485287) (lf 8781623061066245931070) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 121506572181645) (lf 12483354682) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120606761) (lf 112162266251316) (lf 8120606761) (lf 8120606761)) (node (lf 136904298930391) (lf 7969660047360073564168) (lf 136904298930391) (lf 136904298930391)) (lf 17181909208))) (node (node (node (lf 11074084997) (lf 3178785) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 17046683672) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 8265096210403906191418) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005191888) (lf 8191246162823429537812) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1433759) (lf 3457357) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 7822338307344378200092) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 8412670172889455689804) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857723322538) (lf 8781505953182282924068) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 963857191810515078) (lf 3449251) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132503030849705) (lf 9371999924124690235432) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762974708232082422267924) (lf 9371972933313251541088) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 62129856716849)) (node (node (lf 6375596055) (lf 1035944471588290644) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 9150539922645040398388) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 7674638242969750470664) (lf 6510321749) (lf 6510321749)) (lf 2105565))) (node (node (node (lf 1630343) (lf 3162411) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 1008923970718318616) (lf 127004935774371) (lf 127004935774371)) (node (lf 15503909063) (lf 9372026955618059157562) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076773038304280644) (lf 8191102048734865047574) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11879456909) (lf 3424599) (lf 11879456909) (lf 11879456909)) (node (lf 26941055082509) (lf 9150593952646429409308) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 9150611993433217990732) (lf 7449731143) (lf 7449731143)) (node (lf 15906726093) (lf 7010555475006696325162) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214797321) (lf 3473791) (lf 2214797321) (lf 2214797321)) (node (lf 1499299) (lf 117659287601196) (lf 1499299) (lf 1499299)) (node (lf 65427317907527) (lf 9150666049822886068324) (lf 65427317907527) (lf 65427317907527)) (lf 9445818464107209818288)) (node (node (lf 53328528777241) (lf 11274616856) (lf 53328528777241) (lf 53328528777241)) (node (lf 851282596235411612) (lf 139650191573046) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1826911) (lf 6124985642184786214924) (lf 1826911) (lf 1826911)) (lf 140754603065534)))) (node (node (node (node (lf 548875) (lf 3211529) (lf 548875) (lf 548875)) (node (lf 1351843) (lf 918834384642424856) (lf 1351843) (lf 1351843)) (node (lf 9371806279240076607646) (lf 8634085132875273601078) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587343) (lf 738667311682322444) (lf 17114587343) (lf 17114587343))) (node (node (lf 112710479126669) (lf 3309881) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670245) (lf 7822176177757792567324) (lf 3288670245) (lf 3288670245)) (node (lf 12175202411205714526218) (lf 125358687682646) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407143297191) (lf 8781505947684724785178) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 29139004497941) (lf 3408231) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 112161460944936) (lf 4228259887) (lf 4228259887)) (node (lf 132505178595533) (lf 9371954912317672259668) (lf 132505178595533) (lf 132505178595533)) (node (lf 110620845065368920025317422) (lf 7969885257028256448574) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143888187405) (lf 12080701492) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819292327) (lf 8634103141776224976940) (lf 12819292327) (lf 12819292327)) (node (lf 53332287348761) (lf 855771898385514528) (lf 53332287348761) (lf 53332287348761)) (lf 8523800679))) (node (node (node (lf 1089541) (lf 3227927) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 1080966172666970136) (lf 125905424130211) (lf 125905424130211)) (node (lf 13758931139) (lf 123157785346106) (lf 13758931139) (lf 13758931139)) (node (lf 12986944727638820388896) (lf 7969669061156398088212) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 647179) (lf 3227973) (lf 647179) (lf 647179)) (node (lf 792726454291169416) (lf 8633913981795782049820) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 59928820162635) (lf 139653278580836) (lf 59928820162635) (lf 59928820162635)) (node (lf 13282196222757368004648) (lf 7010510435711887654948) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 954862087519248516) (lf 3408241) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16040452263) (lf 9150539916047970631720) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 9150593984532266614870) (lf 5704933395) (lf 5704933395)) (node (lf 140203773485231) (lf 909834883848290372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8117414157133615939724) (lf 14362402902) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1405189058061565992) (lf 125356405981236) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 16711950553) (lf 8191029983444245594120) (lf 16711950553) (lf 16711950553)) (lf 1007723))) (node (node (node (lf 13221601413) (lf 3326241) (lf 13221601413) (lf 13221601413)) (node (lf 8412526037914533249156) (lf 1053954470104891416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 9150539925943575281722) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397715736690848) (lf 1071938082557460500) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1187857) (lf 3244369) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 8855355975473992138780) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8707854109071898132620) (lf 9150539935839179931724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194667) (lf 7231979452087373643814) (lf 7584194667) (lf 7584194667))) (node (node (lf 18143619768341) (lf 3219847) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030800529) (lf 8412526040109193527340) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311307415701) (lf 9371981940512506298464) (lf 119311307415701) (lf 119311307415701)) (lf 13577312605488510992432)) (node (node (lf 12819112095) (lf 1035951068658057312) (lf 12819112095) (lf 12819112095)) (node (lf 4094124077) (lf 102266795671606) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 8781505937789120135176) (lf 6241820701) (lf 6241820701)) (lf 1810621))) (node (node (node (lf 9740061023700435124228) (lf 3391789) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875364007) (lf 1026943867054456856) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564253893) (lf 123158993305676) (lf 14564253893) (lf 14564253893)) (node (lf 107598678076773038304034852) (lf 7453340372176197894166) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 14026940553) (lf 3162463) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292645) (lf 9150666010240467468316) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 9150621000632472748108) (lf 14966989007) (lf 14966989007)) (node (lf 16175177901) (lf 7305766430581369323562) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269787) (lf 98965106622488) (lf 1269787) (lf 1269787)) (node (lf 837769598329962642) (lf 128654404042796) (lf 837769598329962642) (lf 837769598329962642)) (node (lf 103367511432038939215151126) (lf 9150666050922397696102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 958547)) (node (node (lf 87046200935750735069642768) (lf 1053934678895296536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216705567) (lf 8486421108292781178934) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364418639) (lf 7231790286609372577804) (lf 69825364418639) (lf 69825364418639)) (lf 17249067257)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1026920777309929496) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 8855464076158700388406) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918370892693662) (lf 7969786150348663422988) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 112711552835717) (lf 3473723) (lf 112711552835717) (lf 112711552835717)) (node (lf 7046766629) (lf 94568469331996) (lf 7046766629) (lf 7046766629)) (node (lf 129206509478091) (lf 136353804124246) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857387475110) (lf 7010555469509138186272) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 83417800140907063963435012) (lf 3309929) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 125355600674856) (lf 7449468971) (lf 7449468971)) (node (lf 16174948557) (lf 9150611997831264501844) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735787) (lf 7969903271426765963326) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85837127663781805736230924) (lf 12214255623) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 104465886920854) (lf 9150620983040286703660) (lf 104465886920854) (lf 104465886920854)) (node (lf 66526426865689) (lf 118755511042136) (lf 66526426865689) (lf 66526426865689)) (lf 7986798647))) (node (node (node (lf 4630585349) (lf 3162395) (lf 4630585349) (lf 4630585349)) (node (lf 99517413531813) (lf 14227767320) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311491) (lf 131953878499386) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 7969714097152671875092) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81605370723245044590002182) (lf 3260743) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1400875) (lf 116558702215196) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 139653412798566) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030076604459) (lf 765702103586127908) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 84023517438318590189256710) (lf 3391859) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695672361) (lf 8412724196293774934056) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972369477) (lf 9150621006130030886998) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372026984762366017710) (lf 8191327255104513048646) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214846491) (lf 16107044871) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399003) (lf 136351522422836) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832722075) (lf 720650714149552136) (lf 14832722075) (lf 14832722075)) (lf 1007677))) (node (node (node (lf 7231862348606289805445) (lf 3260709) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540153895) (lf 963886874261880856) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736546106338197510) (lf 9150593969139103825978) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181492323) (lf 7969714098252183502870) (lf 7181492323) (lf 7181492323))) (node (node (lf 2214731785) (lf 3375445) (lf 2214731785) (lf 2214731785)) (node (lf 1417261) (lf 8412670146501176623132) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 8486511192379956658252) (lf 5436465227) (lf 5436465227)) (node (lf 7584194661) (lf 8781505954281794551846) (lf 7584194661) (lf 7584194661))) (node (node (lf 48930482233367) (lf 3441021) (lf 48930482233367) (lf 48930482233367)) (node (lf 1080961229026328720) (lf 8633895976193365557292) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 120960574849172) (lf 9150666047623862812768) (lf 120960574849172) (lf 120960574849172)) (lf 141303419363537)) (node (node (lf 14966579355) (lf 954848888546885656) (lf 14966579355) (lf 14966579355)) (node (lf 4094009373) (lf 116560447045686) (lf 4094009373) (lf 4094009373)) (node (lf 1810637) (lf 7674755336560062316552) (lf 1810637) (lf 1810637)) (lf 14093884496544902529118))) (node (node (node (lf 11342585993) (lf 3244337) (lf 11342585993) (lf 11342585993)) (node (lf 8486322024707362447494) (lf 1144037459110920216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14564253833) (lf 131955086458956) (lf 14564253833) (lf 14564253833)) (node (lf 15369535652) (lf 855766399552307222) (lf 15369535652) (lf 15369535652))) (node (node (lf 7674638256168252833928) (lf 3342687) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915728511117) (lf 8412490009113151242280) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 9371999943915899535436) (lf 16040714443) (lf 16040714443)) (node (lf 8855504637150434525356) (lf 882798992432857130) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671595675) (lf 117656804573208) (lf 10671595675) (lf 10671595675)) (node (lf 3557072917) (lf 7822338316140471222316) (lf 3557072917) (lf 3557072917)) (node (lf 122609976533143) (lf 9372063010803357253738) (lf 122609976533143) (lf 122609976533143)) (lf 1007715)) (node (node (lf 88521290514576) (lf 918828887084204056) (lf 88521290514576) (lf 88521290514576)) (node (lf 96114251522628260181950494) (lf 9371864823832450269238) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913288357382309134366) (lf 7969660049559096819724) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 17249018081)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 1116992771199516696) (lf 55528894341157) (lf 55528894341157)) (node (lf 111063963566275) (lf 8855491097756464660534) (lf 111063963566275) (lf 111063963566275)) (node (lf 53332690018337) (lf 7674701295563557027852) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 918828891648401540) (lf 3162431) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 57727649128457) (lf 8412526031313100505116) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893198019) (lf 128657893703776) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642343) (lf 7969849211738563002400) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 99516339626117) (lf 3441003) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702699) (lf 136350717116456) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 9371981933915436531796) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192058063) (lf 8191291221909447508030) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 103914386186381) (lf 1035927978913873974) (lf 103914386186381) (lf 103914386186381)) (node (lf 3691323417) (lf 9372062976718496792620) (lf 3691323417) (lf 3691323417)) (node (lf 123709622509781) (lf 7674476113383164837896) (lf 123709622509781) (lf 123709622509781)) (lf 8121032793))) (node (node (node (lf 4630683653) (lf 3375389) (lf 4630683653) (lf 4630683653)) (node (lf 125906229469349) (lf 15435874328) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758931077) (lf 8855355991966666555450) (lf 13758931077) (lf 13758931077)) (node (lf 141302345441489) (lf 7305766418486741418004) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1695889) (lf 3195211) (lf 1695889) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 128653330300956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939107644646129676) (lf 136355548954736) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288167125515646877738) (lf 7231979450987862016036) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 100615985488019) (lf 3252619) (lf 100615985488019) (lf 100615985488019)) (node (lf 11216124826914795094032) (lf 9371954888128416448552) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972254741) (lf 8486529217773582450784) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372022478413690945710) (lf 972891875701358672) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2080595991) (lf 17046757502) (lf 2080595991) (lf 2080595991)) (node (lf 11585104751533025091610) (lf 8855355988668131672116) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122060556288154) (lf 7010510420318724866056) (lf 122060556288154) (lf 122060556288154)) (lf 892989))) (node (node (node (lf 581639) (lf 3227943) (lf 581639) (lf 581639)) (node (lf 88859811120682653817520134) (lf 1053958868151468056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893165251) (lf 9150620990736868098106) (lf 13893165251) (lf 13893165251)) (node (lf 57731139264549) (lf 6125057705276382412822) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 5436088337) (lf 3490133) (lf 5436088337) (lf 5436088337)) (node (lf 33538124898341) (lf 9150539909450900865052) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302214727) (lf 9371954907919625748556) (lf 5302214727) (lf 5302214727)) (node (lf 7315693613) (lf 8191327237512327004198) (lf 7315693613) (lf 7315693613))) (node (node (lf 18143619751945) (lf 3359103) (lf 18143619751945) (lf 18143619751945)) (node (lf 1532085) (lf 102266124582956) (lf 1532085) (lf 1532085)) (node (lf 52232775720983) (lf 9371981942711529554020) (lf 52232775720983) (lf 52232775720983)) (lf 141303419117745)) (node (node (lf 8191210140627843104918) (lf 1080949679992307736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685107357) (lf 126456051843126) (lf 12685107357) (lf 12685107357)) (node (lf 15101304989) (lf 5534689831825006821388) (lf 15101304989) (lf 15101304989)) (lf 141304358887615))) (node (node (node (lf 352267) (lf 3375413) (lf 352267) (lf 352267)) (node (lf 22542605918217) (lf 1080990361923141656) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564335753) (lf 123159530176596) (lf 14564335753) (lf 14564335753)) (node (lf 57731273482311) (lf 7674755344256643710998) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1812127763) (lf 3490145) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 98967321215016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 8265105231896812109908) (lf 1712209) (lf 1712209)) (node (lf 69826572574823) (lf 972874283515314224) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12550660251) (lf 136348502523928) (lf 12550660251) (lf 12550660251)) (node (lf 12148056213) (lf 8855355984270085161004) (lf 12148056213) (lf 12148056213)) (node (lf 118761685827734) (lf 666609718919331852) (lf 118761685827734) (lf 118761685827734)) (lf 991349)) (node (node (lf 123156108132496) (lf 12080021528) (lf 123156108132496) (lf 123156108132496)) (node (lf 140200551866527) (lf 8486457137089800208438) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321375) (lf 5903633720499123699724) (lf 15101321375) (lf 15101321375)) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 1116991671687872536) (lf 2886000675) (lf 2886000675)) (node (lf 1144019321196298398) (lf 9150548930943806783542) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 14967038159) (lf 7010456379322219577356) (lf 14967038159) (lf 14967038159))) (node (node (lf 81000834017446539126980612) (lf 3178809) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2751782921) (lf 1144050653250650136) (lf 2751782921) (lf 2751782921)) (node (lf 118761216065672) (lf 136353669906516) (lf 118761216065672) (lf 118761216065672)) (node (lf 61029808136231) (lf 7010483408616565243930) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1237139) (lf 3457381) (lf 1237139) (lf 1237139)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078755344) (lf 8634085149367948017748) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 61030076833839) (lf 8781532989073698357310) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 33537319477275) (lf 1080956277062172683) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228309015) (lf 9150539918246993887276) (lf 4228309015) (lf 4228309015)) (node (lf 66526426882133) (lf 720658411603361814) (lf 66526426882133) (lf 66526426882133)) (lf 8121147495))) (node (node (node (lf 1597587) (lf 3195157) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608580) (lf 1008908577555300376) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953940561512599404548) (lf 112162668904506) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12986944728738600517664) (lf 972854492306014220) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 647185) (lf 3547567) (lf 647185) (lf 647185)) (node (lf 97318121808009) (lf 8264961085922410414108) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 128658162139236) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 972865487422292000) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 954848892909928580) (lf 3309935) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819226795) (lf 8486457129393218813992) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906966672) (lf 9372026969911710318676) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 131407411994831) (lf 999903577860980798) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 6936696433977169445004) (lf 12482723851) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8120606745) (lf 116560312827956) (lf 8120606745) (lf 8120606745)) (node (lf 16711885015) (lf 5903633718300100444168) (lf 16711885015) (lf 16711885015)) (lf 2040024))) (node (node (node (lf 13221568645) (lf 3244321) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 954875276826345496) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 8412670162993851039802) (lf 117111747289221) (lf 117111747289221)) (node (lf 8302034753247350751392) (lf 7674755343157132083220) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1695903) (lf 3490125) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 8265060165114212745244) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854109071898132676) (lf 8486457149184428113996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071986469458493610) (lf 8781587017975575740452) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 963870385950048390) (lf 3473785) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97318390276241) (lf 9150666016837537234984) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762974726246480931749908) (lf 8634112177562782056544) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 62129722695761)) (node (node (lf 6375858207) (lf 1144030862645379156) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844155546) (lf 9371900851529957670964) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510321741) (lf 792708308187611144) (lf 6510321741) (lf 6510321741)) (lf 2105533))) (node (node (node (lf 1122313) (lf 3195179) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 1026938369496236056) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044291) (lf 9372062984415078187066) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280612) (lf 7010555464011580047382) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14026940557) (lf 3490135) (lf 14026940557) (lf 14026940557)) (node (lf 90673421238059478307651620) (lf 8634103132980131954716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449862223) (lf 9371972922318135263308) (lf 7449862223) (lf 7449862223)) (node (lf 15906726061) (lf 7969786166841337839658) (lf 15906726061) (lf 15906726061))) (node (node (lf 48930482233353) (lf 3506559) (lf 48930482233353) (lf 48930482233353)) (node (lf 1499283) (lf 123156845821996) (lf 1499283) (lf 1499283)) (node (lf 52232641372183) (lf 9372026978707803340900) (lf 52232641372183) (lf 52232641372183)) (lf 1153054011731607728)) (node (node (lf 53328528777233) (lf 963862685005709336) (lf 53328528777233) (lf 53328528777233)) (node (lf 1564735) (lf 7822338321638029361206) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 6272559594774731063308) (lf 53332690001999) (lf 53332690001999)) (lf 140754602934462)))) (node (node (node (node (lf 286739) (lf 3227913) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 954863182198259736) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 9371954895824997842998) (lf 1597507) (lf 1597507)) (node (lf 17114587295) (lf 7969759128750899150860) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552868493) (lf 3359035) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786647049) (lf 8264898035527627112476) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 126458199326806) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15973802182) (lf 891797395594592282) (lf 15973802182) (lf 15973802182))) (node (node (lf 46731190542357) (lf 3457383) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 116559507521576) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 8486529211176512684116) (lf 15101206735) (lf 15101206735)) (node (lf 110621361578709332567638062) (lf 891817186803892286) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 33537319477269) (lf 12080021515) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819292311) (lf 8855464070661142249516) (lf 12819292311) (lf 12819292311)) (node (lf 66526426882073) (lf 87969185464352) (lf 66526426882073) (lf 66526426882073)) (lf 8523800663))) (node (node (node (lf 872488965) (lf 3277079) (lf 872488965) (lf 872488965)) (node (lf 99517413499043) (lf 1116994970222805016) (lf 99517413499043) (lf 99517413499043)) (node (lf 14295802051) (lf 125356808634426) (lf 14295802051) (lf 14295802051)) (node (lf 123710025179345) (lf 8191029990041315360788) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 385055) (lf 3162439) (lf 385055) (lf 385055)) (node (lf 92919873962120) (lf 9150422815860589019164) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535388921869) (lf 128658296356966) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196226605860044840) (lf 747687705076613156) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1237015) (lf 3457393) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 9371900844932887904296) (lf 16040583343) (lf 16040583343)) (node (lf 5839151171) (lf 8486529212276024311894) (lf 5839151171) (lf 5839151171)) (node (lf 140203773452495) (lf 972885278631592004) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8117414155484147122316) (lf 15033171975) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1405189058061467672) (lf 126455917625396) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 1117015867454570708) (lf 675614717875765256) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 1007675))) (node (node (node (lf 11074183301) (lf 3178789) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 1080976068271767576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 8265105217603160948794) (lf 1630279) (lf 1630279)) (node (lf 9445746396616225063072) (lf 6125039690877872898070) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1140957193) (lf 3260753) (lf 1140957193) (lf 1140957193)) (node (lf 1053944579064430763) (lf 9150503880653881835548) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8707854107422429315212) (lf 9371900864724097204300) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742821) (lf 7969849215037097885734) (lf 7315742821) (lf 7315742821))) (node (node (lf 1677910037) (lf 3375485) (lf 1677910037) (lf 1677910037)) (node (lf 797232803100295312) (lf 8855247897879028072492) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 120960776315076) (lf 8855491120846208843872) (lf 120960776315076) (lf 120960776315076)) (lf 13577312604388730732592)) (node (node (lf 14966595743) (lf 1144050653854679160) (lf 14966595743) (lf 14966595743)) (node (lf 4094124061) (lf 8412553067204515938358) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 7453367386077380771848) (lf 6241755165) (lf 6241755165)) (lf 140753327849660))) (node (node (node (lf 9740061028098481635332) (lf 3457325) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6715398561535624495238) (lf 1035951066443415576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13356277897) (lf 125358016593996) (lf 13356277897) (lf 13356277897)) (node (lf 130307497435301) (lf 7674701301061115166742) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11879587985) (lf 3211615) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292621) (lf 9372062967922403770396) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 9371981929517390020684) (lf 16040730831) (lf 16040730831)) (node (lf 15906676941) (lf 7969849217236121141290) (lf 15906676941) (lf 15906676941))) (node (node (lf 85231410240267290920763402) (lf 196615) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1482805) (lf 131952938975276) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 9372026979807314968678) (lf 122610110881991) (lf 122610110881991)) (lf 1007735)) (node (node (lf 10625756950164884619280) (lf 1080956277062172696) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11732412989545260630046) (lf 8633995060882726027318) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825364418591) (lf 7305577262904345001996) (lf 69825364418591) (lf 69825364418591)) (lf 17249067249)))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 1106053) (lf 1106053)) (node (lf 29139809902627) (lf 1035927976698888216) (lf 29139809902627) (lf 29139809902627)) (node (lf 13356277955) (lf 9150611981338590085174) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 792710507210866700) (lf 1843297) (lf 1843297))) (node (node (lf 112711552966797) (lf 3506491) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727112224777) (lf 8412490002516081475612) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980291) (lf 139652339056726) (lf 13758980291) (lf 13758980291)) (node (lf 130857387475110) (lf 7231979448788838760480) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 99516339626131) (lf 3342697) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 126455112319016) (lf 4228243495) (lf 4228243495)) (node (lf 14027432081) (lf 8634112170965712289876) (lf 14027432081) (lf 14027432081)) (node (lf 132507192090831) (lf 909831585313407038) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88521223397525) (lf 12214919222) (lf 88521223397525) (lf 88521223397525)) (node (lf 3691421737) (lf 8855491092258906521644) (lf 3691421737) (lf 3691421737)) (node (lf 66526963769369) (lf 5460866824533992112136) (lf 66526963769369) (lf 66526963769369)) (lf 7986667575))) (node (node (node (lf 2483134469) (lf 3195163) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 14362001432) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377182403) (lf 136351925076026) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709890961617) (lf 7010510426915794632724) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1187975) (lf 3293511) (lf 1187975) (lf 1187975)) (node (lf 58827026571307) (lf 117658213859356) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388872717) (lf 131957099724906) (lf 44535388872717) (lf 44535388872717)) (node (lf 58830516477995) (lf 7010555471708161441828) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 84023517546404981246148614) (lf 3424627) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11215841098488869093392) (lf 8486511172588747358248) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995625029) (lf 9150639020528540401750) (lf 51132995625029) (lf 51132995625029)) (node (lf 8855513644349823500462) (lf 999907975907491910) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214846487) (lf 16643981319) (lf 2214846487) (lf 2214846487)) (node (lf 33539064422427) (lf 139650057355316) (lf 33539064422427) (lf 33539064422427)) (node (lf 14966939803) (lf 6125057697579801018376) (lf 14966939803) (lf 14966939803)) (lf 958557))) (node (node (node (lf 73735) (lf 3326245) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 1008922871206674456) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504384708614) (lf 8486529196882861523002) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876069) (lf 8191075027137100775446) (lf 1876069) (lf 1876069))) (node (node (lf 3288473609) (lf 3391829) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131685) (lf 8486457122796149047324) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 8634085144969901506636) (lf 5436465223) (lf 5436465223)) (node (lf 7584194637) (lf 8191246172719034187814) (lf 7584194637) (lf 7584194637))) (node (node (lf 1677910025) (lf 3473789) (lf 1677910025) (lf 1677910025)) (node (lf 1080961229026295952) (lf 8855256905078282829868) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 990910679573102740) (lf 9372026976508780085344) (lf 990910679573102740) (lf 990910679573102740)) (lf 141303419363505)) (node (node (lf 12819095703) (lf 1008892084880637976) (lf 12819095703) (lf 12819095703)) (node (lf 11658617006051033448476) (lf 117659958689846) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1810589) (lf 936823496263729160) (lf 1810589) (lf 1810589)) (lf 14093884496544902529086))) (node (node (node (lf 756683911430455428) (lf 3260721) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486322024707295297670) (lf 1053967664244621336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564335813) (lf 136353133035596) (lf 14564335813) (lf 14564335813)) (node (lf 129757741613220) (lf 8781505945485701529622) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1204243) (lf 3375457) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 8486276985408123666472) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 9150666036628746534988) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 972870984980430890) (lf 1957999) (lf 1957999))) (node (node (lf 10537361555) (lf 123151744958471) (lf 10537361555) (lf 10537361555)) (node (lf 11363716799950764670996) (lf 8265060173910305767468) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 122060287959238) (lf 9372063014101892137072) (lf 122060287959238) (lf 122060287959238)) (lf 1007699)) (node (node (lf 1008894837821505680) (lf 954857684640038936) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 105015911309471) (lf 7896161326730020814902) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321431) (lf 8191020978444014092300) (lf 15101321431) (lf 15101321431)) (lf 17248952545)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 1144014369366392856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 9150639002936354357302) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 7969849200743446724620) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 918828892453732493) (lf 3244351) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7046766601) (lf 9371756723147742019612) (lf 7046766601) (lf 7046766601)) (node (lf 129206509461699) (lf 131956428636256) (lf 129206509461699) (lf 129206509461699)) (node (lf 66527500754985) (lf 8191210140623480274976) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117108525670533) (lf 3457387) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702695) (lf 139649252048936) (lf 11879702695) (lf 11879702695)) (node (lf 16175079633) (lf 8855491114249139077204) (lf 16175079633) (lf 16175079633)) (node (lf 132507192058031) (lf 936853183077679166) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88521223348365) (lf 1116992772206690358) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120623145) (lf 100067638165556) (lf 8120623145) (lf 8120623145)) (node (lf 14564384981) (lf 5534689829625983565832) (lf 14564384981) (lf 14564384981)) (lf 13872496543863466164312))) (node (node (node (lf 4630814725) (lf 3440925) (lf 4630814725) (lf 4630814725)) (node (lf 125905424130181) (lf 15704342552) (lf 125905424130181) (lf 125905424130181)) (node (lf 15369674949) (lf 9150503897146556252218) (lf 15369674949) (lf 15369674949)) (node (lf 123709622460577) (lf 7969849205141493235732) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1302663) (lf 3342667) (lf 1302663) (lf 1302663)) (node (lf 90068884532267569981440010) (lf 131951865233436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 139654083887216) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407546245323) (lf 7305766427282834440228) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 118209782145171) (lf 3375481) (lf 118209782145171) (lf 118209782145171)) (node (lf 11216124826914660876304) (lf 9150611973642008690728) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 51132995510293) (lf 8634103170363527299168) (lf 51132995510293) (lf 51132995510293)) (node (lf 1974385) (lf 999913473465630800) (lf 1974385) (lf 1974385))) (node (node (lf 4228112411) (lf 1008918473160097799) (lf 4228112411) (lf 4228112411)) (node (lf 11585104750433446215706) (lf 7896161325630509187124) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 14765605018) (lf 8191102041038283653128) (lf 14765605018) (lf 14765605018)) (lf 761917))) (node (node (node (lf 1122439) (lf 3260711) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952419553286) (lf 1080980466318344216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430036163) (lf 9150639005135377612858) (lf 14430036163) (lf 14430036163)) (node (lf 55531981545509) (lf 7010501420816051503126) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 5436219409) (lf 3539285) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 9371900838335818137628) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 8486529206778466173004) (lf 6375989323) (lf 6375989323)) (node (lf 7315497005) (lf 972868785957175334) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797333) (lf 3383707) (lf 2214797333) (lf 2214797333)) (node (lf 1482915) (lf 9371783753541599313964) (lf 1482915) (lf 1482915)) (node (lf 48934106488855) (lf 8855491123045232099428) (lf 48934106488855) (lf 48934106488855)) (lf 1153054011731837136)) (node (node (lf 1318945) (lf 1116978477548142616) (lf 1318945) (lf 1318945)) (node (lf 12685058221) (lf 128655075131446) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 5682263784414951669772) (lf 14832804045) (lf 14832804045)) (lf 141304358756543))) (node (node (node (lf 614411) (lf 3391797) (lf 614411) (lf 614411)) (node (lf 57727112241189) (lf 1117019159478976536) (lf 57727112241189) (lf 57727112241189)) (node (lf 118761216065732) (lf 125358553464916) (lf 118761216065732) (lf 118761216065732)) (node (lf 61029942616135) (lf 8781587010278994346006) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 8707655931444491223180) (lf 8412526037910170271784) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 9150548947436481200212) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856897103) (lf 7305793463174249873470) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 837756402579759250) (lf 139647037456408) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 9150503889449974857772) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917878962077846) (lf 720652914045222924) (lf 999917878962077846) (lf 999917878962077846)) (lf 958565)) (node (node (lf 123156108116112) (lf 954862082686615576) (lf 123156108116112) (lf 123156108116112)) (node (lf 140200551833775) (lf 8634031089679745056822) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025162959) (lf 7010438364923710062604) (lf 123710025162959) (lf 123710025162959)) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p38123 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x337a84fc0f3213b13ac065509b81e6426627680caa12713e4065482d8a3e193a40fc0eb0195206e02b80b500ae206c40f894b127a202c4168069212604ca84bc7450a05425628f8768a12709e41c1826ea12322bc405508f81ce027a846c0e70131422e81881ee9f8f3f1c05a508986223ec2843c5cf1ead42160799080a10722c445ec94d1179420618e80caa0ff015c05a881b1296202c03680051f650d2e1a580ca8beb1f4c2fa4fdb81e641ea459c0b51fb604d2035c0b51036207c4a5893d101622cc035800708a541f61c9840ca0f7018c18f80caa0f314643b4407180e2406c0f75071837e01ec83850778096028283ac0ef0c9d41ce1c58860a0e303f41c59016a0df145c065506d805e021a82dc0d709ba416a7fac4d500ae3fd2835c05708a941a605a881b12962324281506786520b4a832c057000e01aa412c8250169418e0268098a0c3015c0a88134a0bf1ad4248505d8c3e3d7a82dc29d1003015c40048038ace138c4018458a06705448195059903602d282bc05700e1415605a881b1296202c0364fb39f66096a829c15710c141467bc833c926b254c49a877aa09f015c13e803300d141361dc83eea097203c43a4fab9f5601c2824c15101aa0a0c1858860a08f015c035504580ae00d40354feb8c3e14127dfc0b9018a1f4c388873f06ad218602b8fd911e6218412c800f000a3efa7ecc057102620c47f54fc79fb2097a450c92511413f0e05a8fc303dd20e67ef88388fff005405a8fc70ffd21ae479886aa0870c8c39e504180c207642b88144915b24f445648b9914a22e240ec81d01693d7e05a85051ebe206a413c3230ebd0456018805701aa060c0358827022940fe80d81eaa07b203c40c503b81fa04ca15dc3b9057524be031892ea07301f415d5037860a0c0c18e82d2a06b2584448c953112140ce02b80d5036e07ac09990319fbe211a801c0e505e6400a817c20f064a0b4a56cd02f021a044456c502f94ba044c4ed502d863e09ba815c7c11282254c4a850298b461922813c4650b01202640488dc925f0c7c49750259fbe21a24a1c9451285208e41180b491cf239c47f896691af254c46b47d98f1e17a43ec502387d20ef2262c4c5013925764af895d1f35209e413894d101901de0748076a04313bc065480581c220127d4c0b91f5121964a58864a03f081c3438260a03b24f442e501b908e203e49e880ea03305440f5501780b202d47ed813a911f257c447501581e218fc0fe501390ce3fa419d4817929a205a808cfad0675403e438833c9eaf1dec3e08f571265403680487d8a0171df47cd90098f823d5c4ae50079e922402802c6671f731dec7dc8900a007012c04c500184520aaa7fbc94d10cd3f667ec885c9fab016c7fb4859809a0272402c0410131200e45c80b5100a20923fec85910c21ff4401880b116e3f527ffc81f0169200605a881b103e1ff4400880b11663f567ea806c9ffb02d422a881f1ff724f44594ff990c223cc45b4ff7840e096a7fac41508a93fce20a856708b53fc619382d29fdf055c7e84fed80b2035c14c8157016a206c40f87fd1002202c4168feb80d2000c0994fe9929a21ca7f3c1cd08113f9602180769fc713a40654fe19fb602d27ebcfd701693f7e49e882c9fbb036c7d74fdb905a3f6649e881e9faf20847ba813290f3200c43c4fd5800e1152414c94b10513f4e02c803301aa05447e8c0691f5702d47d5880a9f9f074c2044fbb9f7621627e6c1bd02653f2e4a588589f93017c03b4837929a20da7d2c0b91f4922be4a588ae9f8f253440e4fc5864210227e1cfab10893f0607f8142905f20bc492885e9f7f04cc0348fbd90523eee4a5880a9f73257c499403b86ea00ec10f4fb7900621827dac9611237254c48d4fb390c202d440188229f63081c12c4faf866e3eb605a88711f57252c40d4fa9809202627d3c063065624be104826e900f201c4974fa5817610227d1c7850fae3d2e7a5879e880f13f42634405880e03142024fa18fde1c6c3f24f9f8872177c2a745a18b421e92404c80912913e762e481e50c4d3e6e3c28f6c90ff254c43f4f99841a00aa7cbc6270f0214a447d88d90a853e563c887d89edb1eac3ec48818f823db44404937926e1dea7c9c83f11b3251446c4f9181de0d3a7c7c8d511c3257c4704f8d878e0da41664f8b928a22027c4c7970b1a04c42b64f87864e0b2a454c3250599109621280151152252c3fd4f858dca3e0e2ea849b098d3e063d587d50e9625744af892a9eff250c4a288fa9efb1fb43d14ceb80be03ac153807699bf337c67586990d4233b2675ccf70d3633aa66fcce519c61a7466f4f7b86763de642c894b10e122764a5889c9eef22d47bac925105d3dce061802a9ee31dfc3368f6f8f8224147b6c94512a93dae3af87690646392627d80ca9c8b176c2664e2f9c9238bc2af8e4491db252c4764f6981fe049a0ffc5db09a107e60ff80b903f13d9e5b883db186d3d962d687a89ec703bc1aa4f61915e3d7e4a588c88c870c8c39d463b8c8618ec3e74f5d847a19e22bcc46b0af108ce123823300553d6e2f183e30f9d3d662f187ce9eaf257c4a74f55841e0b2a7a9c9411207254c4814f518bb61f3a7a7c68d1e893d36287852101953d2e49f8f4992be25727a3cabf079e30d27a2c20f064a09da25cc6d70b8e12e23cfc77d0f3d) (ReplayFast.packedGroup 6 0x457e345890f113545761dc83f4902f205c458515b882a456622a9157a12201b28aac1cf01e2426208ac0590ace04547bb813aa2a70c341f75151806a035c14e806ca29f0c3441188a307dd45362ee81b0a29700d422a9149a122411a8a3c04101354516191875909de1cda8a1c1050351450630385b8a27f0744082817ea27b1bcc267513b8e8219fc386464d870e04ca323c64d0f8a191a89cc10906ba05fa89bc1b9207d44d60e1838b026544ce2e885f70b71021e08081c9032e05fa01cc0d3007212dc04351318f3a1aba897c2d7040a404a893c7f1224d21a6188820707720e2c434512d8aba04ea895c5e10f9d44a61c590caa24f168c3008644a24b03bc0fa51239172114a890c5db098d447e7dd825aa0770e2c81d882f04b144767f9825aa2370a1c8445119806601ba434c869057d445e39087e2a22b080c8278fbb04b1406e80d825c910322041bb511380c2075c06551118fe218043f3510f83b2050a886c6e50d91442e00c8fc8a15b10241b1840a8ebb0184856475b8eba1d6c3e751098dd61f3a883c1db080544161dc81bf02dd440e19081db213539260ed8e48a203040c09350ff8b3e3e7a87ec41108a543ee38b80caa18b075c03090c4a1f3096c87bc01308a943be27d90eea1eb0e0c12f50f386161a043a1870c9c930cbc724501b9ff211620f6d01b03d943c6445885ea1df1f8487542f987123f3217bc2f905ee1f3a125c20d049540c630e855d03da40c409a4f7b86161a043a18f7b04b510a612d885b10c622ac45c89170852115c2c386aca1db159c09d50eb865e1cea874c3830805439e20b8468a1cb1564871c67b08d1408e106824e90d3408c43450e1880a437e201832f0fc5437634290db8822115286cc6e705f90bfe197909285f70bfc3e582faa1af14543b450138612404c15e50d58dca1f3a869c7e1065e102a868cf6f0cd5433e4148fcca19b0ec4201509f901e415a262c0e7098941c626b88fea0db0584034506b80d23ef47e647a58fda1e92830c7f10c021f8a82fc0e900863f2282dc95111fa189282cc3af0d3a256a824c63503f9408e80e9088a03f05447e6500d84b23edc409806ca017097c7f9cff908a93fae3ce83ae9fcb203c036481b80c6206a7dfc4e71f7d01c602b80709f67016c7d94fc780b63f1a7e9c7ab20193e8e03f905a8ffb01743fe4f95836e3f4a44fc05b113d0aee03e82ba92bf13647f5495b861a0cf24acc07f20bd17d627385f492af0c5c838495580ba407a08ac4df1fe503ee07d811492a71eac805494f80ca427a4a6c1b720c1252e0db9048928b135c835493d80f241b249bc7af204524c63d58fa292531eac7ca406d80ae01b2034c05700d101be02b806e8d7b1eb435e46bb8f5a1aea35cc7ad0d7119a63bf86688cd71dfc335416f80f605ba12cc05b04b1021e03c8086811301e404442bd80fa0af20b8c07b02e105ce03d817288af017422b445580ba1152247c07f091d114e02e845288b7017422d445980ba116212ec05b04b9098602d826084b7016c12d425f80b6097a09dc059027504d602c8134826f016409b413980b204e2099c0590265123603f848c810b01e404244b989fe12e21bbc78306ed15163c085448a931e042a445478f02151a2a1c7810a850afe03e82be892301fc24847d58f561f521ddc7af07750efe3d783be877b1ebc1de45418f0215023ebc7ab0fad19b63bf866c8ccb1dfc33246678efe199a493c0611fc924964a2893691cb25144724905928a2412491c953129d230e4a988c290db254c4364913927a244a444c93d1111214e49e885291ff252c82c40159296005245dc94b1245229e4a588ba9133229c44c4885914e2212421c8a7108523f647f88fc91bb23fc46e48c791fe231a420c8ff1081247e498891e921f24c448748c592622312483c931120d1fee4af87fa9233257c48c490b92be242a452c8a51251245e452891691eb229447a48eb914a23aa469c8a511a523ce4798926922b23cc48a488d91e622321ebc92507ad23c649288f091d32494474488b924a222a424c925109122ae4a688aa90a3253442847c192b61f024a8c9590f81253e4a887c09277253c3e0493992ae1f02499c9550f811dee49d877a913724e43bd47fb92661dea1ebc89b07ad00563fd8014a07f035402b903ea1970ee40df831307dd422602d90889f9b03f402c8fcca19303840208fc8a05b018c81647d98f561f6203bc05f00ed3d3e0318f4e84df018c137427780c609da139c06304e509c6031827084eb018c13a414380c2050a0a4c0610291052e030814a828f01840a3414580c205127a2c0631e89431e3f887cea18b0cbc810503fa07e01a2861c1cb1f8301847e040718c4601c2437c93110dd06a603081cb0285069e0d487cd034d43061ef86f305f942fe2d387a0a17b0c3485dc0db066d3fa61c28fb090cf3fa443350b98de6131a81dc1bf00b60e2c81d50538c6607e2234c06508d14136141904c914723cc451504d81ae414a7d8c31700b606fc826885d1f6142de1c48860913f0c5c0df83b91f620fd442ec85d127a227a45fc8a5117d33ae0228ceaa16b14542634835929620d2859c027089942c661b90af97460e9c51050ad8396032a855c029089942a627d907aa14f0c7c1ab50a582d207ba851c4f70d2d208606f8fae816b208405a50a1895e)) (q (ReplayFast.packedGroup 6 0x18ae130882f027509564ce89710b5602fc7be80c30b4e18546df858300ca018c02f92a3254a18ac76d8f330eb20ac44c18255132d18ae05f80c30c2a018402f862a933b25c405f8f7d0186169c30a85ab0b06018402f8ed725464a94315c99d139a27144e4924b0a52077c3154dbf80c6018402f8dbf02ae399276bc0c301820194031867b0e763ccc7708ed70cfe3b8a799cf331e6e1a0479c4f338d0a1a1c7a14edb80ca018c79f8f330d0a3b6a951c0c1017e018c030839506c610228e2c3e3238918ae3158f89a5463e22953c06500c61c6c34a4f5987c23d6233bc6f1048619da952c06500c61a4a951c8e111ed4a8608891be844b080c45888b710a23edc48a822504ba0e6c356529f854a4a767e4801b04dd419640888b520ca114a94dc6c10d1d454e0dc9152a5330a0419e529786163eca85bc157216d4a563fe825aa5270d8c16952918bae06c2947c203251b0c6412d528b82560494944c5e10a9d3f967f288cca22f1fbc88b52878e4e1a3a83ec32b20f94a1605e80bb0fc21cf2068c30f01a23ffa941c21104dd4a0614d833ca4ff0f747ac527d837a03f409d527b80b20714411419981c6066404c5279816e1064028802a8ecf0c4413047638ec61f0c3b35277833604b293ac5d509264502814d11120c20cbc30087f120520734939c5a30c8a47947a651758c021fc42ce864522ea15da54ed17b24c9296649c891f0d71281624586b893b3281452c89d902222b5252cc10d02262962502ca05153a043c5e1527180c2032a937c941120619927c9c08307aa3e4a936c71b0fc549ae3c3879ea4d316ac7cf52678ca61992932c5dd0c95498e0e691dca4c31ae47da87d4a4bf1e143cf525d8ef214e433549638b8a258a92dc7cb0f9206b40d580490139496624d84cea3631b5437d865323621ae292bc6f90caa1ae2180c3e30de6025c18052558862110c0154f93832a3e4c2a350b3803242ca929c04d01414946199874ca23f447c036524f870e3ab2926c8d511c215b273dc5c50f020fa47034e058ca21dfc7ab4e019cf638142548e009cf712bc2588e7a9da339cc1c48ed0a49704c472b81651b5949268ef86268b4b16943d052479e921f5a922c3e9238d490e21192418ef648fe46e8540a47b23743bd523b8dd21f3a91cc5e3099948de19982e8a46b1bdc3eb4883920e220a919c5d90b3a1542918ce2105be3b0a709c2df05ae384a7c7c6530ccd150e29485890a85237e2e6879702621624087856d1f1e150a442c88511bd48be49c88070e9548b636982b9077e1aec915c91f112948a649c89070cc9486648f86baa2b713748ad4e8785720d2e1a586ba9c1340243eb4e078f5e0f3490c41838306381a0c5ce3f0316387a0c1c1831c66062c7044e079c0e3a1a81ec899077906167448e9d030a387a49ec02f208e40f449e48099012150a8c4d1891265489e8d385408ecb1c543b24e318efa1e7c4a0890312461dd43334e079c6206347034183830606146f55225864a083c1385223a08a48867de8132a43f0c7c10482a104e148763b887790ad5486e3d586d30e0a248c4b091fea4331b4c15c893b111e0eea90bc8f90c4d485603e83091045484e8d483e30135484626e841508b6420c248520f8c661852906c0f30a4d482e3438458a41303f44595207894a17542dd5205862e071c7ff415982b204e2901c61b0be548060e983c502fd47fe3c687d6a3fb03bc8fdc1cd019547e607781cf019547de18e82ed23eb082c16551f1a3e2371c1438ecaa3e703a40228fc8a3e30a6c14082991b8147be36a91c092bb257449f51ed88be00aa8f2c06123c9459e2ee859d22cd47ae329866aa3d31d344038946a293452422951e79bea05646ee51e580ca15fa8f1c0f101c637ca8abc4d722ae1162897c6b5225d47863468276a3bf23f44a851dd864e032a8edc0f901fa377a459c059116547663f887e2a3af180420251d586120cdc4339038a3a70c2410282d705794746272867f08a9473e3a2833ca39b0744082814a9fc306dc7f08138a397074c1e28327080547261e28f8686b3039404e435186b202ec1a851c785721bec77951c58bc6025c0d8464389f6190a8e1c5d70f9d3e5e3df85851f2d398e1c38e62a383194433351bf8a5216142a150058d16242c48049638a52258a3dcc7bd0f721ed43289004a37b189c8ddc8fd12cd258e2c287d90a8623644b151b98bb2153a8dbc7f30f4504b6080817e825304b400c8128a36b1bec3eb51b38dc21f3a8d8c665235f241448e51ad8fe61f3a8d5c6e90ed146a6073809ca34f23744a851a58fea1e828d1c5d30aa1468624d9132a33f177c21c8554a33b235c48186650ef215028cdc7f70f9d20b63fb882ca33324e448f86bca32f144c7c251958baa126c2dc51938bae46328c8c84112a1463e46b85e911f218928c6c1790b75462e3e587c70ebd462646c8542a30f22ac46544bb89fe1b5c25d5185883e19928c1c11f0aa90d2e48c893a86870d0c1a5518187b61f3a8bfc7230e42032c8bd85250c9545f639180caa2f707cc0f880caa2f30cbc39b51778b5219128bac46b0a9d45ce16486c4a05740ac3cf516d80fe01e48b6517182420e028b7c943123945b627f84baa2d713b429280caa2d3194c35e5167824215428b2c05b116e3fec7db8fff0016096a8b1c07f09c223fa8b0c5d50b7d) (q (ReplayFast.packedGroup 6 0x151c9bfc8dd12114df627a875ea6e34dc45da537b8d3a49aa9bcc43b0ce14dde20f8670a6eb1bf434e8930a6e70e6c5f0537187a62b029b7c4f50e7146468c88194a6db23742a3536b8ca21a6436a9228a6d308e433c5367a34e151a9b2c78d0dfa1f5268bcd171a3d4d8e07983569a2f1bf468b5361862e42da9afc6fb0e0a352268cc6fb0e0a34629aec113022227825e4c6fb0e0a2f229adc36b00554d668ce8940a6af044c08889d2a0d3037c83453558d9e32629a9c7f70c954ba623292e898af315c61a535184260b4a1dfc3cb077d347637c8d1ca69f1bec3508f4aa69b249448e86bca697030401553498df624c29a3c05309a14d1648f89650fad2f163be878117894d0e37e91fea68307240fa533f8392032a7f0c0591fc14cf63428f4aa3331eb48cc533b8f56248c4a0925ea67345bc93551afa35e199a99bccb9074a2c6299ac9410f3d4cce0f28a3aa6632e8c1e78a9aa65f0e6c1d383a513c54c963bf9324a65b32ac1cd8bdaa65714a48af53298b16295228bc517264f10f426853258f5a1b3c3299198a6470f2c1e98aaaa6430e6c5ef531fa63e1b343678ca8a63f329c36a8cb6a63b0ca439c4bcb8f561eb45e54a078b22164c50341ed81aa07b27c9c5cd1f2540c60dd903080e30364038531b81b24b52964c4f5259144de0b29136a00b1a64802524b8f1a492a832c0d920c94a661869298a16f0a1c85b5281861a4a02068c07901a148b61e6922ca39f037c8e7520580b64812901c4d92405455e06c9156822b071408a515d8626457289dc4e5227540ee18b903a9ef70a147bd504d86164132744c6cf1d114aee37392baa5431714950529f863e4a7a98cc1c102e549662ea9258a25b0714896520b89ca482a8fec32123f9237e29488dea41f073c907464d838619328b6c6d722d942563fb9094a1af1bac86b42bb86260aea4afc0dd12bd256e06d895a92ab13844ac45f5838e17d20aec31512a903ee0ae80faa61b175c98653178ba64632965c4d52595394e2f18e52a4af072c0a251eb8d9e47aa83ec1d720f9484e3669256a3df1a648f751e1865a4782869c1db21a546fe2e291be81cf039c9094f658dd219ca3fac7f51ec94c4e37186c28b4b1fd42d2526d8fde49b27aac3251ea94c2e985931301394c5625284190aa94c4e00d801d059a032425253118f861f8a987c68725294c360bc85bca61702ec05e82cd00521292984c4ff0c494c1e3c187af079624e2982c1110a854c0e2cf854ea60316a48dc52ff863e09d297ec02500320932035c06b000200348a452fb841209ca97cc6d50cc93cce799825ca5ef1b8c33952f582a23ce2836c38902ae0a1c07c803120da04cc05780a304be3eec034506d80620a1c4188f751f6e204412f80a520d94bce7de9046925f0a8449752f18822115a977c2d721794bb627a83290d821cda94acf3325294bae101827b04b11d9e1038766a5d318242bb52e78c1216ea972c3cb13f94b8e3f887e6a5c330a41e78ab4a5bf0f3c55b4c578d421a7462b4e89884647aa678ce8919e21b5c36a8ce099e33a246af86db19e13a2636686d10d9e338a0c5c18b1d1136964ce8dab029e369296ec5d90aa14b6e3c987890f1e35c26cfc1631b3d4b6607980ef0c8d33a636a91ef0cce194c67452d781d60d5a676cd1b084633b296ac6230a094b4e05980b104b220bc09c52d184060c5c12c514781c2451a7b4c0431ed14b3e0ea812c9e971e147a587d4a59b17142c88e30a597104c254848ca5931b0490348a9841e22a2213c03f0cc6109a963c7e308114b1637284990d854b0e1a786ed06ad4b0607781f503fa0d3c1ab91598bba0f8c3fb9158a57f4afc63e858719414afe2c2858b190d4af60eb840a8e6b082413b47338e66032439a52bb85920bf2802c65123de1bf48024839907205ca7afc30d01be38b63a48f5e90e736940ab8e2c80770a3401d8873066d4ae62c4858d0b1e342a95bc6db0cc94a36343928ca56b178c0d852b38bbe15528efd1df0c5918f631b863d0f9d4ac61c191caa55f0714956c56702694aae2ea84cca5530e2c4a541ed82a207b4034524b8dfa1a22904c2071f653f561888fd4a22b09f488a487390a221ca8acc6ed0f9d37560aa81b703dd36766ea84b11b39413e0f6904ea2971fec49f4f438ca61b3c3334f3f8ca2199279cc31720e53cde0db8ddc9dc720a40994ee18f0a1f5272bc49b0d85394e379809709a1393e20a848c9bb306f49044dad843a1b7433649ab817e02dc0fe89c884ab37642d389711b5a055c12a47fd9efa4a8a12acdad017e02dc4b881fd1bb2160c12a84fd00ca017c77187fd02ba16ac24189ab083e26b43cb8529249a15123fec0d9018602fc032806300c2395c72c8e531c9e185414584d70d0a1ff47998ee104b53cce009800522b13b8618c83171cb61f847284dad817e030c030805f1e663b846d64f3392e23b8c09889ac9dc702fc05b897103fa376400f8017132e16ac1ad812b13913b867be86149db71ba43384ed7806a411c21388ab10192726030805f1391021640b80849c5314a42a04dd984aa13f4032805f090d374e208914a9b7f030c05f806500c215f430a4da780ca018402f8dd91b5a157c6e9425584aa1e9a6d0c15b1b4d27264ce89c902be27360a98d9e939301844ce805f138b369c0a78da0933b05940b081571c51) (ReplayFast.packedGroup 6 0x3dbc93345179efa145aa48c49726b5145e2eb817907ba536c3e1835d24d245848c994d9092e519c2d3836b28fe5244a6880490a2e07f2a6dd0bf29b305e41ee91612326124ca338614a43324e43299218a0df1424837509380ca424aa6bc5e129ab05e42df53e1a7c224ca661c77f28392dee6618b7aa9a71da46758482a84f108ca1354d1835606b4024812aa5070cb494154cf8a524932a66c7970ad9532e05e861480474de41ae83dd02f2175c011919306d616fc27994b9894a0074a5c54c98d9a1b4c5b754c7875228caa62c39f14153e267c48624880f122c20354c38b2a28e2a60c45f083905360a68626a7e323e44b093f0a97f08f433a54bd8916107c26354bb92561d2aa5cc12b01c54fc63c785e927e152de2f49364a96b01340d754b3922a1ab2a58c4430ce933662e58cd89a9b1be46a654af8b4e1e9aa56c7f3217d2ee62e385c5177152ae37d87910fa952a649189610fa9529e2058f8ca94b1eac3d68d74a94713cc25254a18b8e31a2a4fc7210a221d7aa4ec465090d526e232868ea933119434940e3835606bc071809ca92f1dcc9135495847e19e2a49c6092325513ea278bb497fb1e2c3c38bfca187430c2bc54919b7e4d6a1cbcbe3072e2c72a47c6ef0ce152362768493098d5226279861498371e143c5878718351f7e0a28394804710fc1ae85e129124c5c0bc860d0c1e15542df83630232047c3ef84a5276a00a4011930b07f61f8406586750d1e092439a80750562440c241548b8caa1be435d4ba18f161e245d054898bc20f7498b81790a9e16fca3384f30b3e1852a43c6930d1e09a439c4f1d9756165c2c58a009d3f521c78e86231d3d521e30e861b1d354d6e1b4935aa90b52141cc83a316055216505839713c9520e3c5878917ad4c2e1ee8f8d078e02ec98593b2a903162c2cb8a36a8ff06ac0d780e303f951f6a258be30732290a9a5d34b17b1519611f8674a6970e6451c47df82f20f74a3284970fbe0da49a58f8ca8f71f0c3f2547988321292a3bc6fb1dc151d62f09302a8bb517436986cd173551cea3986d10da62dfaa39cb990dbe33ca5abc6d30d9a2d5aa38c26b0d2151be2d587a6a8db1bf434e874aa8d732841cd8bd8a8d310fc76d5467818a076c7c653798dde4de2a32c6ef24fd518e37784450ce1518604082e8a8bf32dc36c8b6ca8bb35cc36c8b98a8b717a47ce4b978fda1f8a5c6cb970db21b545c65459861e3eba5cbcd5f0dba2e5aa2bc787205551560a18580a3031bb48c0545387360d8c5ef4ae78dd219e254ccae70dba2a62a28c3d116cd510e1e8821d288537f60988dfca87f0874a1f544f87a22dc2a26c04901ca02629d1c0c92745512e1cd83a7141551267a9879ea88f1bdc34a82a50ec540ae3be902aa88b120c40284d0a88724cca1fcf8b120a0ddca1f866aa87b50f46505441845a19ca677c7850f0e33ba54bc6cf0da62a5aa0dc6cf283550fe20f810b0aa950f62e48ac0a87750ec56785c715c950ee2e785c919b550d6a1a85c70b922b22a1cd43718da173c55c54378b8e1724559543599a6173c57154338ba6014ca18c04f0aa950be38293e91f6a47faa16c34906094ce636793e90d364ce2a15d3e91f6a5082a14c6dd1245509e933923fa47e24229f1d3e3153550161e99404a7e31f549f886248cb7196c7ab54258dba2db2a11c6db0846489aa10c7050f1a1f52a0fc423233950761e8821d2761506e3698b689413043c50453fb8bb64feaa0cc6f70ec5505e2b38df6a82b147c3b1529f81d64a7aa09c915116d4f369e68908a82317a43ea417d82fa16eaa07c39b16a150362e28aa6a81714dc4924b4d8d9e1b4c5a65409973e0e844fe4827904e1da2821d0430ed1501e06281f4a44f1e0491353ff8f024ffc4a8540587a22a52a01c5c5157150061a680caa7ff237498253fd8a32192a9fdc5190c894fe628c875ea7ef0d341a280caa7eb11942bb53f38a2a1d7a9f8c4fd0dee1d7a9f7c7c50b754fb60b685baa7d7161c2c88d2a99871b3c66153e98caa1c1435c5235a46a1d7a9f3c51f0ebd4f9637b868ea7c70f545a4485390a6087a9f0c9051d114f7627a80ca96f74f7436e86db16f54f765c686df19c1330e36986d116f12b4e3e0808310860652563cc7d0b922ad2562cac719862b142e38ad2998717242e78cc2958f172c2e285cd158d4f6e9ed93dca7bf2b742e78ccca7bb31a42e78ab4a7b7172c2e68ab2a7b3321c9c78ba6a6b32ed45d58bad174a2ebc2c884230d364d6493553d78d3649aa9eac4e90c894cde99b8bb0a7a70e941d389e499cb1b443678ce4a7a30e9c51d53cfa56e3d4c92f53cd91ba15229e5c789192d4f261cd8be4a78f0e6c5e953c5973e0e7c57e53c385664f068a38304a77f2b041d389d2a77b495433853bb89d212929dcc3490ed1469e8d38548a76f17a492453b5883613c425253b383fa06b29d8c7ad0ca61b3c9d7cf6f0ccd29663d686530d9e29629d6c3a714714eae909916f26f54ea648291eaa74f46ec31253a5a6662aea9d1c0c708153dfe7bf879ea743177c2239182a73f021c324539d8736265a9cdc3cb18514e661e58c34a72f009c00e812aa72b0f2c61c5393803a09329c8c3a714694e3e1cd8bd4a71b0e9c522538b874e29029c4c3a7147d4e1e21d8e52a70b1e2c5ef51698d9e45a29c1c26b0d294cc69919330a703)))) (q (q (ReplayFast.packedGroup 6 0x385416f8eb89c17382c16b82e51c1d382e70582db1d6554fe5b185c516cd52862e294a0aa7b0f8408b8177035d54ee0bb85ba869f03241a75539863a0c8c3625537863a0b2aa9ac1d102890d3e05e834eaa67082c168487390e605840a78daaaa63074408281429cff10640154e5b9cfe187c72d54ff826a002447f40f981f204d215ec6b50579514e7b6892929fd2f163c18bc4a5b74b6ca29552f9b7e47929e9d3d313fa0ea457e5489a91216faa96c32f0e79547ea8f8b9caa57159c6ec5529892e131a7b9c5d702ee3dcca93d4a30b7d3dce2eb94ed0b7612940bb8f72aa4b05d42dd5523879a30e2a90c4172a15544ea898b02aa3f35d415c8c66aa3b1b2438c82caaa37045c0155519886e542aa8ac3652a29131602684c4aa2f02ec05e873caa2b0d9c015551387d22c1aa88c32d04e1543e1968276a9e753cca3f550d986e0fa45f1550b86c20d7c015550998be1c1462e55078b8a171c66754e5a8965392a82c5e1005604642a8519b8bba466aa81c097247154065228cc1074e2edaa7fc78d183153f660d879e80d701740354b1d976a2c741d18a42a9f72f8c58e839d148547c661483e917a936ee8f8829f05360a246dd517f8f0a45faa7cc0bd018e07f2a7bc1cf0c2953d61d18a44a9e7073c0d5513d8bc644f2a76c5d70b71539e1d28b1aa78b018405f840907290e5e997839717694cbe99793c4a897539c2c394e70b2a28daa21c3632896510aa73cc7b0b1e28d2a21c35d288653a2a72cc87192a162452151a5a34a0d8ca2554a78afa443c2bb53cba4be4f2c3cf4c238f0a1e2c611544b86ba49fea259408a34b0d8c1ae94e924fe469401154538f1a34d293fd27f0b52008a9a7c0bb0172102a990c6530d7149fea53835d06c64c8493f835d294e1e64011945323261794a798bb3269e2eda91ac78512c248d2a00c4650b461212990d32117610fee936871b1f42147c301876307f65002a5cc7ab0f5a348a6abc5a31aad519e37d91e924bd49fe01187f724fe519aa53d44306ba53cc5da546786ba0dac01185dd07ba05e48c985bf0bf252e2a29c5fb2325510e3fa8022a7af168c41653178bee464a985c78f29da1f528bfc78f0f22301a804d009268534ae4b087d697433ee48f74a6d87f61c8c3f24a67a3de32ca28dc7f10bba45fc3f142d98d321be416c450b8a36142c06543fd94da163c69543698b160ff2011d4e706d2008a28bd3d117590ff62cb8a6686d30da41b1851728d60d745d5836986d20ff4a2983690a2e32e21fec36906ba2ec21b4cba106ba0da41fe52478efe510a5d0c3630a2e51f41b1835d07fa519ca738ba11e3a4c2c2e38ba506ba2634923530b86ba0ff40bc91930bae16fc245860f29ce1b3c3d6898d248e4c2c9da87e10d1e2ebc34d93d729ca40ac4a0891b22d20b745a44f8d8e9240421b4c3dd0bc20d8c1b58369262e05e42df94930c163e34a53811f018202ec01581fd092e02740d654e7a9ce145ca79c36328f9539e1ae94e6a16b1bac21c90b4a9e3099434954ef94ca33f42c78a56a9db239c2b654eb91a621328dec6fb237920861868820a9d351f45da54e78a2e2ed2a13c6cf29c950762cf8550a81f08ac11d802aa7e709ac2308692a7c329741d08bfea7934f245db4b458d4a2d129e3c6eb27e5355e232847e87fb175c0bc83fd07ba0d8c1b594672326182ca5380bb1aad4ec628a938f8dd613429c2c423279a3a2295fc6dd0d9e2e627dac6fb29563ed435d43fda57e0ff4011c02306c64dce5ed935f874228ea95fc3fd0046145c6555243874228e28dec6a105b10ff6a4983fca2971fbc38d926d0ec2440c3af4f8f8c221f8a16cc6dd0efe0b64491893b276224b448c874d05ae537216cc2d9125a240c48d8f8f05ba537243ec0df0e8a0c3c80843fd86ba0ff428b8c7d26be32845b38c9d19162eac36e821d257e1e24a72869b0d42326c64f8fa107f221f4990940f0fde1dfc9b9941d0dd60e6c34d8bdd0e364fca1fec02307fa2e34a738b7a87fb0d8c9c791bd0b2217141ae877f0a2e008c8a594e707fa4dcc5b28b6d16c21e2429487ad0ca6490a9b9c21d07a24f1c99093598efe1eb49f043fd931a2ec45d49359174a14a47d0871b24da509c1fe83fb0c1a1a940658afd259b0d342918762a2970d8c2c8877f29d24b345b28b6d16de1e248a552cd8b8a1dfc10e83d126e61a84966941d270953a61b1877f17622ecc5d08ba922971eb432986a10a52452c3cf51bda71e17141ae877f0a2e325465c8b71176a14a43d686cf0ca60f4449991bd06c62f8aa73c7ef24fd4e3e28b835d190e31ec5d38b6319064afc3c4821d0dba539434d86a1190232147d083f9271d53963cf8f531f1d29962ca858714c949fe375927ea9c728d41d08bd4a92323942b651098fde4422923c5e102f216fc9d094909257491c49554e188ca1a52a28c39d162521f632987ad0efe14a43fd890110fa47ac29f8376a6bf51445d54d5783fa53426a6d35f1a9a355a8dec797124946be8de8f6c85c713fc8ef42d98ca61d3416c82e3235e53725c6cb8d0d9a1b4c3678b8ea9bf1e447e94f8d87ba06aca3f80c5039a3e329a2d34529bb194c35d528b87a22da228bc5d702f23df41ee851728ce464c2d386070b7e1294013801d0832038c1ae928aa8cf175c0bc83dd232616fca339488a9b7171463f54d98f5a) (q (ReplayFast.packedGroup 6 0x3744124eab9d960a6c14a82891d553b2eadc827b051a3b2aadccebb05023abaadbc26b055556d632280f10c9156ce3c085cd124556c635094d89fe737b46f28def09ca080c2088ff2ab5700ccad555af853a415a6d5c15302ca05a46d555ad84260b2a825d04b066d56ae1478068a8f313a4a3c55a983aa05faad3c1d9029127360af89ccab4b21e44ad49cd83be26744e64fad861e3eb48e751d5840a0b5c8ea48699bd637746ef8de510d2379aad1c1b7211604caad0c07d06120b5c7d7559f86120cf272ec3851cb9093623c847b0c9d0926022824d04921bc4338559dab3a1a1475f86631dfd567675686631d9906a60d4801900ed566e107832504dd51fe4d0804501763f22853c0eb214d06aea3f81cb035554d60829534ab3303a40fe559789e2106c23455958d024a3c43189170d550896342822508a9564e8b284552b2300340098fb2ab1f328c52281e51585563627384db0c494b2e3a592cb2641562e24d9160ab1317442fd85baab0f03fc0a3557f865a09d29eac5f927aa16e2abdcbd307362e92855c0532156093aab8c4d50a054f1611e87a30f8619ca9ced49508054cf623982b0a2ef176428f87f722ed4a8e3e58672a433119c34951df8d421b5488dc77f1c621dc43b793aea1e354c42c050ed8c121f8a84cc121234527e684c89f90b2227da5c5cb871716164c4fd50998b2e16545c048ef8be205c441b88ee875b0e1494090f10759425e254874aa0db177c268482189b2071c4105055894616e2803d343200e47ba79acf4505553b761e789229d4b037c26c8fae9d03194c483891f2ae2199a717c0531cfd389647c89610c4a1d043ea4da78c1253b24e5c77f243127263d781e5079e477a4e3c6db19e526f60e480f11fc526c60e4817e935b037c84b49ab80ae41524d4c24906ba3e1a4d0c2a3041209ba213c4a9084d267e1c4911a9337138c87e499381da017c0ed909893230c94065498b89ba10542294981837a04d24bfc1c521d925f6360931c92eb1b9c11c867292db1c543b047fd8e2a1b121d2c5d30b75005e00b83a512da25d44c595830ffa26424bac017074a25b41d08f7d13210e961d2939d12ea0e647be897c92eb3df44cf489392e20e644cb43a592e20e9c12ac7fd137107de06b806c818720448234017802e263406080630736265c1b193c4802f0e9406189cb03ee007c00b85ab025507de4ba80c39362030c4c889930bd20952061c97f073226844bf83a51352030c05f8615136209544cd89b104aa17a405f80b7139207dc2eb89811126236495085ab138d26861d289b1003e005c09589ab0b5626824d5c97f04aa26a64c892a30732267a4c0c06300c20e541f383630b7626a40b6957e92ff26ac4d843a5818602fc30a89b100c2017c1d2897f12ea26044d5c97d2af609524c0c58d10e525d64d5897492ff018402f897f12ea165c439497f80c2017c03280630b1621cc4bf957b1b4e3cd476e8e811c5e4cf483643a5937a007c00b812b018602fc30a9587135a26346d382550ba616ec4d88061074a38944c09589032e3a044be81511d49389600f80172b150e966d3801f002e162cac585d30b760184740801f002e04940cb819b1d4a38940a881b7005e0e9481f5587ab0e26c2ac5c181024956264d8858d12f9561e2f489acab0b095c3455583874e2632ac0c4e504063fca984c5c7261155fe1e583bcaafb14a42b5533d8d0e4cf2abdc97f0bd225d24e7c56d02a6189a4d0c9cf0bd2272a4cdc99b0bd22682732c387070a3992abccf6f256d55de3d787fa901320243cf55758fde1f92ab9c6cf1206246c8e09571a80a085415a82fcaadf235c71451738dce45ca76bc4111dad55b627e8482aad70ca41099292aad31a34a88553d86b60932802c78d2009473e18791cea2bb06fc8ae504d87124132a6ec5d72a7938563708e1494db1fbc536513d812e44f2990c6cf264153562eb94d4a80b1b3ca6e50b58bbe42d29f1d40527c54da63789368a4cf1b3c93352bb87b64aea92cc6e524b145b62e3916c9d73174475c553b8bae54ea118c6f104613ace3d58eb2a4af174c2a7517581fe495a8a7c5d922e93efe18d8fbe844b0a541124fd780b23f5a827c1b9229d132e06a904e8993132c3e484c8a5030e149685149861a208c43c92809fe71a1c7f9928ca0cb05448328f75129a004400191489bb301ec6ec5567808a3e62a14c77f2851559631291bb1ed955563f885d12aa9558e3c4858f0f3d558639887e4aabf19c4a209254aabb0f7c3e7555b81e240828bec72122f9556624985b8aaaf0c8c8fc55558bf6192a821d0430ebd554e9bb9226a8cb0d9c1b292a527e64954a329514aaa355446b986d719e5554636686d119ed25764ae925eaa9f02ec05e8738aa9303140638738a92b0d1438f876288931ba42249494a9d30d1438c876281c3038404e546ba8d62eaaa3ec5d72a915026a74947d281155361ca82a10ce54b6e3c292daaa97076c2045549a9da16fc8a081d5019554662259518846308c433955478e261c7c169554580a204aa58ed3d31639550e2f4905a848f091ca8555419dce541e58194c587422792773c3a929890b9e15c82e69d7317dc2dd4eb38f5e1eb46304e158e261b1266dc7c70361333666d8d0b0b8e333266dc5c50b96336a66ed5071a1a172c66e4e0f8f8e1d82705ce0b1dce) (ReplayFast.packedGroup 6 0x1d0c34082850616414412d4f7b8e861a04142830b1f6601f403d800b1bce377c7bd825b078a0c9c16a8863059e2294359870c9f670c2c02d8fb32022080410382d51bce0f047c34b978d0242b4b2049ad850a06cc05889ad09fa2e5c8f196879bc206d40dd9686972f13c403287430d020a1418591dd1bce3f544318fcb114a202c38686b3276a12fc6f6915108e6365a4d6c7430d0202c40d9830b1be644ec6f7806509e2106cb448deb172e47746f38fd510c6234c45289ad0e1a129c35984a4ad13071c0df9687ad0237da5cbcdf3227637bc20d806506661d0c0d9830b172e377c0de81c11bba37dc2ba814502920064a8a4b978d021bdc05882510b6e37dc0e281bb1bba37840828b972402379c7ea886311a6229428285eb0e212e5e07491932a623e94158835b172e2c72b42cde101ea06e47248deaa23f37cc33d830b215a019c199907f09ae136c26c8def1bf637dc032838f1bc203d47248deb255237740ec9686a15b0004005911e871f19ec0e784f700ca1a346f28df906160a14b429155019637cc0748d971f760e3c6f84fbb80fe135483f438f9bf203a46cb868d1bca0a1433d81cf071e37acb438ddd215a0e2c6f695c31f764542b43c46108ca0a1433d806502920e0cae18fcb101601b40169514871f119407481cf09ee1f849078489215a0e3c0a4504da09a3772b42cdf90d1a3794142830b0cf60ca439887291bce01f41038fd51f66218c46981cf09ee119430a86170c6a37cc3a484d50a0e37c425393b4ad07070c6ee85752a6959fe82b8d96a15b105c3468de51bf20194aab8de9050a3774b3f94a30b6e1acc36090ad10d159fe3468de500ca37e4aab8de90616129c25f8df301be1d248568deb038659fa856c1cf065e1f84856567facfe5a062db8ddeacff37ac03295571bd237e43468de5050a11b420c81cf2d0215d4b3f814929461c4c3608de706c60ee461e5681a0e611bc6cb567f80ca106421e84652a2a0522839cddd23ce41cab3ed13b1bf159ee1478de2a27744ec14d91cea27719fc187874501be135c43a887110f63fec45d88d323a2116489d8711135a141420784150bd21acc2538df1294637dab3cc8b710264744003806cacef21e419e5675851237e2b39c7410e8637cc6f48321129d59c61c98f45205e57a483e566f87c6022c0d8566d869a1da407682b293af27544eb859113bd59ae0398488a72b4e545db566994662e941d38c76accf5954b2f8b48accb1bb41a49616acc732642c88c7eacbf59541e68ba2acbb2f6c1f48c2eacb72d445ae83e916e5404e06f90129cab597cb2e4db3acb609d26d0cda11b66055c72a4da182d63682b30d50d1981597ea8691f10b222f641f48c2cacbb322465185911981406606a9018a04b0aec812927cacb71cd41594b8b990e2b040898bb493f327e45c556599412298aa92c5d72a49595e3f795deacab0f441e58b5caca7178c26352e5a5ca2882723d6531c8e12c46f95653896e12a46f8565187720afa7f2c0d91fca55c2b27c1510271593627c95690d1a00a4234564b99da356ab24c1b70abe04e296ac4d725a924f63019116819f033c49e5647895255c435a9645919622f42475643833616faab8c4a92ae1590618c828b20fd4d767ba8ed1902201ba757c4e71f29399638986909b8300442294db79b823abc14f8db69b830a4c14a8dc0953f39947684a09a6ba282454f563f93ca2c4c0f28a88ac7b073c0fe49cd821205fa4e2c6e12a721c643b0499d933a27344e2563b8b9a173c663562f8e3658bc347562dac5a0ac2171c5c705c518b627f862caaa714a4aa956398b5220b2b1bc43f260158d62ee90c6ac6710fc98151d581be4752b18c7ef278d58be3f78edb0dd211ac3af562d846a0d5252cc77f14b13d6e3798f5aac5709ac15856298b523e7ab13cde30cc637b2b12c5d10b7d588e7fd8454ac4309ac349561f8dde19ca9dcc7c70f964ee2b0ec029004e0db28d6c6ed2359586e3d686d10b9e248ab0cc02722c25126ad485b895cb51249334add95ba171457252bb89a2133420f848b2361026e16483db25760c0c072809aac2f0f7c11a82fcac2b1f243af56138846499ab08c6a11481583e30f81bb03dd583653984ff14a1582e2d185f70c89582627c875c94fb1a6c53e5607840609f412e56058692435a7dccfb90cc9580e2ba9596ac0309dc15452298ca248a2a6cc6cf29b11846308911694b734142cb8a5a94df16442ca8a6eabff16442ca8a70abfb050c0128276abf71c8c3b055f9aaae1d7aafbc5230ed13eb606f8facabeb1e443d583e9079e382284bc6f9212e484aaf9c34706093a061998e80a2570f8c89555f186560d7420155ef820600aaaf6d161259f4b3c2dc42e7879a0b9aaf5d19d266957a6392868eabcf012405055e58de2090c33955e3847257863788672888b177c222854eaaaf13ecaab55df8c261f9aaeec7250d2132be5b58caf057230c2aedc5a90899038606b829d0e92567a020c04101c1576691985d90b3a575e028854eabab0fa41dd55d38df61aeaae8c1010b75573e2f08554ab9b1a6437e878d1f01448628c9120ab971c4c36155c9870a570aae3d007150d571669a8a7f0b12346aae1c31704bd570624b841cab7f1a14ac955bd8d0a0c5c80555bba9e2486401555b9996a30c41f48bdca61f13949874ecb8372))) (q (ReplayFast.packedGroup 6 0xc4485b50cd82a2050c6ee503986120b5c8669038ad9f37ecb66c67f1bf1527e2ac8567293d5b2e0e281c1037637746ef91431bc15b2645788292d920e0c1c98ddd02ae04e2b64cf4f1e8a37bc33d8458ad7737e43a4833309fa077c07a807508ea37d4311816905365aeab63c5751bed417626c905cad8b136c6f956c3878a076c193838d08055b0685b8de4ad7f03ac6f496bd053637e2b5ec0e91bc203b46f980eb1bd201d423a8df91bea1d240aa86232d7727bc4f496b98fee1da43e4882cad6f00440098135105e096ab5ac8b5116e3dd47db8135001e096aa7fc8cd11923f7ca7f481f80be207ab4dc38307265a6c6ee56b38fa20e0c1d883f907e237aab58c3b12d5f06040bf56ad83720c3447f5091853e11548489056ad5701f41898ffe871f029c05884d709aa136426d8def1be237dc6fd95972aae0e3c6f4508586160c446f490851bcd5aa627787e10c5e1852b52c29f1bf15a7e22a91d10cf61a146fd8de5054a4af4a88511d80be03a423d81cf1bda11d423e8def1be6104426b8df90d5216c46f484fb01960c1c194832d1bce37941038685050a4472082c1b3036e06d46ee8ddf0ae204140a2568b87263792ae2c1d9028954b63428df8a9670a5c019915a9d97083c10482fb1be6135c02e8df90d523b2c6f0549f82963772765c20f04120bec075907b1be60c7c6f3807d00c6429c961873f06061f1c1ed8f6b293e37dc204895f1bd6234c1898ecaa82f136c6fd52d38412378c93892bd80363f228c3cde71bc637a417d82d7230d49c61078de7042a03ac6f482fb05ae11bc6fc86752c4e461e1488af4a037377402c8de7065637047e480cd01d203ac6f08de9036e0a34ad04fe19c92505a7c0c209054609c209bc28d026d3706271968b1bed04de6e08de502b604dc7c0830701660c24186830f1bce37ac6fd820f131611646f8867b0d8213d413b952d07f240ba09bc063116a22e47ba88152c9204dc09c8de10006028c0e181c500d237ac6fb8d97065603a44c98e491bf216c46f94f819b8237940ad8f811b2e035cad5880b105204dc09c80110162114a7c0c15b1f02135c06f8453001a3f846f084511bf13e06031815b1be6406c05884e509c604e46fd8df710620cb4b4588a310f222348aa8deb1bc20fcc4ad90bd075e3fac3c286d91f01406e87e84791bd937060ad830b0712080c97592d310be218c7ba88b91b8204da2dac41109ae16c435486631bd2037c3a488e90d0a379419685b508a6406c27a8df12ae2461c213501b81d2017c3ae80cb1bba073ca0b45b58cc600fc20888b11156109c6f888b9102a22dc48a8f5f1b2e16c435484f51bd21d242da86aa9ebf036403645b58cfe37ec3428de5065a018c45c88151ff6135c02e80df22a216d46cb80e9019606cc0e68fff061a37aa474d69f08a91aa62d884511bea11ec6f6841101d2135c6758de32c4e00fc14a82251bca0a9494f8fc906b6006ca88867b0cea115457f89eb116e0e9ca5945b188a237d423d8ded082237ec89d87411bd233ac3548de288a311442d846a9852a5a822d8c44f0b0613f423f445181d2017c26b805d008e1aa40068013082a37c42d888e909ea49c434284511bca0cb43ae80cb1bba06cc0e781cd1bee37ac30d8f5f1bd2406c419879d02b623ac2cd527181d2017c26b84590ab2157c2ad8ddd1bee072c03b953524e2555c72482791bbe0cb46f48deb037e379406f92968b63011c35484151be2160c26b844f1bf644ec33f8de90f3a4af422c85590ab637dc03b85b10f4e0a942a886952b894af63a0867f01d222dc48a913104f23f22354d2bd1bf644ec33f91d10e8237a445b891522621e7413c8289052a1aa46f28de30cae24bc104953ca57b03a426b88e908aa114c342855f0ab637946ee8df7065a072c27d927091d303a402f84d7116a22dc7fd8f751f6e2334474901b1bd25a94b53501b81d2017c191955723fa032c3ae8df71bd607246ee91db070e25fa474cffb119a22dc7db88b511e223a407484d7019213ec6fb855b0c365a9c6f4879d0b36056c6758fc91bba378c13c82a51bca1a1494082032036096c6f58383015e4af43e89202ad4f037c3a48504ad4b186c6fb81cf01960c1c194832d1bce37941038685050a096a8c0cdf508f637b22dac67b00f6377c03f8df100fa379c89d86851bf6379419484f50d821cf4976902f11521fbc2da9180ad470a64acf56a18cfe589c8e8969fa8261aaab4ec29f00dd5a6e0a98fccad3310542098def08de37b2904c07d24115a4e6fc87432d321a1c272847d1bea1e743578911115e3f2cb495699850a37e2b4bc2812d2a21d48e756958d0e13947fd901d2d271154009928cad23037c18c8283261d5a3e6f69479897e51e2b46c0db03763deab45c4d7132637ca2d9c5b31bce3f5443188a50e1a1ad4b20c5b71be116ce27b81db00be0c9c8ee83c501d237840db8ddd227e16ccb3795ac935b028c34082851faa218c45290510d6a26b46f850f39be63ece2398dee90fb1d0c34082850616016c100800b002600141038de7064e0b3416982d5078a0cec6ef88751ff6203c8e8806d1bde365c43e8df709ce07047d9487d80ca0c9c27b81db132647746f980e909b621f40da8de0a0a31d0c3408285061643cc38584e70fa237dc0ed9641040e379c193905104be5a261c1840aac83) (q (ReplayFast.packedGroup 6 0x1aa40d481fb1bd637ec3e985e50eb91aa60d486a91062223419b92d32ad10cde0d481fb1bd637e41528de9070e0cdc6fa882f82b63faa3aecf911bea15747c881a903f61fac2bd8b328d5306a40fd8deb01d2017c19684f9019607248ed8387225906a64178df5035216c623a8dee835320bc6fa911d1bee11ec6f685b1035209e46f28df901d2017c342841109c6115445b8ffb1f6e23347ea8de7065221a46ee81cb0eba556c27a8df31be21aa46f480df0e9255c2434cde5035209e46fc8685105e37d423d8ded082244746fb84e308aa22dc7db88b51eea0e2412e800f12fd20be2d881a904f237946fc80e900be1abc6f688691be613bc43e8def082220bc6f39263065237ac8aa875d1bee3774271838b2b7920be6f28df910fa37bc34285b110d237cc3578ded035209e4074805f105e03147ea886311724bc42ad90491bed227e1c5908910c622e42af92f090fb21a4812482f9bca081c18882b509de556c8aa875d105d21a62d881a904f237946fc80e900be11446f784f925d6379c188820710fa032c3ae81cf105f07340e48ddd1bee37ac6ef88690aba0e2c417889f0d6619ec3e8873c90fb16c40d482791bca37e419783231bd637a406f8749070a4a647bc90888b6316c4357c47b1bea37e423c846f1be611446f745b19bf237946fd8681063206a413c90a70b6237d457d82a71bd21e7435789111f9622ecae4825b24fa37ac43e86b320a116c66fc847d08ea37cc2d88deea14f37b46fc8de50d0206a413c80e90e821d0c6f98de9054e378cb13928f10c622e448b84291bea44746fb847309ce37bc208969e88531e7435641a99bca37e407481a91bf610a46f48ceb1f92378c023827f2c4e56543a08ff3204b11cc6f94429885237bc6fc8743050a47cc2378afb9bc6589caca41a99bca37e40d48de9050a10a46f792eb1bce47cc23784731bc6589c17d8df305ae461c3a486790dd22bea214cdf9050a3e446fa84511be611e46f684110d0a0c2c0748fc923e600b46f19627040610a27c8cdf908fa47cc6f984751bc616d46f741a99bf206a423e8df308ea1aa46f741a99bca06a41c18df500be37e4aab8df7064603a41ab8f910eb20b546f986a91bde13e497591fd103e1d746f38deb039237741038ddf0aba40920d4cdf500be37e4aab8df7064603a40d48ddd0aba0d5c7c8875905aa37cc3548def09f24bac8fe881f1bce37ac0e48207071640946ef41fba14e03a47e4832b039a03a402f827905460a946f18de91bf207ec0658def258613bc6f985b58b6a11448c052c380be37ec2d8867f0e8637cc8aa847d09d237dc6fa8df10f3a156c4c594130d5d429e19581cd00be01140238de31bda429c13c82a51bd237e40fd8def082216d46f99131aab637ec3a196a0a14f37e4195801b04de0e4c6ee838304e219ec02f80e9039a032c26980471bda01146f181fb052a37bc2da84111be611548aa88b508fa37dc7ba8df5038a5b5a0fdc05f01d2073419580cb09d637cc27c8dfb0e8213dc6fb84d303f637a414d80df26361e7430d8505119a244c35891310cf63e04237962683f7017c07481cd0656032c27b84f909d60a9496190a70ebe1fdc3f781fb23263f9a381c4711be50cde0e1830d08ea365c06b90b702ae0a646f28fd9114621e41f983ef066e0cf43e883b105aa1cfc7aa8de700fa3fb426987031bf60cb4346873aadaf157c0ad8138a5d713e4074805f24c60ca46f580cb0eba0c5c0d981cf039237746fb838b23b644b441888a310f23edc9758de304165b5c6f4828104be0fcc1f7867b0fa20ec439d82cb0e7e0b5419c56d7854e0bb47c8512da25a4c6e23a8df485ff1a143408def05fe37ea93ec0db1bc20a0406f8df3014a033402f8fd504be379c1c283891bd6377493190c509d637ecb498dee8e1b0c946f3807d063e37a41968dfb00b20c1c06f84db0e8a209440e88a5106e1c3438886b50fa637c46fb85b71bbe476c1dc81728c57070c02c838b0c563ffc80b901d001e0982315c009001618aa417c261105e49f2834c74520d121460db81b904fb37741c98dea844701f43468def00ba37e406680bd017202ec1118d9701da03a440f8df31bc237a426b874906120b5c1489011067606ec43d8df711a6041496a8df48447081410a868d1bde37e433d80cd017a00cc14b806d22b6202c40688131be2219413e885110f237a418482d723a6088c19d86b32c4e1d2420c8df3097e129213ec0f31be609f426b84db1bde1a346fd427d81de37840798df3019a02e441488af006619ec03e827d1bde455c4a2855900224c6c0578313062a37ac6fd96d51bba05442b381331bee0e0c86956d58726052298dc0571f2a23fc6ee81b50372377c6f58393239909f60778de101e637cc0198f5f0cf608544058813102a3f2c48a88d304fa37943468dfb1bf20a5c3a086ab2636589cb69c46d1be909f6102831104fa096a806c0eb1b2e00cc0798df3019a02e405984d509ae136426d8df11bde37dc6fd85752b2e05243468383052640346f256d181d6365c01980ef1bc203cc6f980cd017606dc0a896d11bca5b4c26a84d7042237c46f7827104ee565c13c83830ab201a47de964eada703340758d9701de3784b688de500fa02ecb69827104ee09e47ca8313071a37aab69c0cd01d6365c0778de12da208446f256d1836e) (ReplayFast.packedGroup 6 0xcc6f182a110d2035c6f4481b8392476c13c935d0c991d760e981db1bbe37dc03d88671b2e1c2440d875d1321219e27382a51bf237a4187874301b659dc93d481b83b637dc27381d31bbe01ec8ed81b3018a365c06a87092a56206c6f7470990ce37e213ac38301720314137959b04ea08246f38de300fa0c544cd875d0e12365a4cdc3871bd523066fc806b9b2e0a7c6f58387118237ec6cb80d5036601ac6f1803320d601a46ef880b101a075441488ab1bee593c09985590ace15740088def1bea1a34236959708e237b46f884271be501ae4608dfb1b2e03546f5899b1bde01ac82b8df71016075441489c3a03e377a4d6c1d51bed23066cb80d51182377c0ea8867053e37ac1c38deb1bee1f4c06a81b31fb2228c1f9499b90fa0e0c6cb80d5041237ac0d9868d2ad2487c13c8de91fb228f443c888d20b101ae06a81b3017203142b384e300d6419418d830d062637cc6fd8de91bce1d6415082ed06a523066f58867118237bc2728868932308246f148c181fa37ac433886909b623046f948cf8e860cf2460c1b31b2e21f41c19223110f11ac6f6487d9bd60e1c505486981fa01ec0d983871fad219e06380b9018a02fc6cb80a5062a0c6c1878de71bd637a4107926303ae074c0ed8de11bba377c8ed8df702a221346f18033052e01a4835880b10260e0c414891504ee2534957867b0aba37bc6fa846d2c4e1aac23887411be5213649783f723ed206e03d8dd91036157401a8df5107f11b46f6483d80ca032c8ee832b0642379c6f28de900fa081c17f80d7135a4a5a417c3190516134c27b84eb09e21c446fb8df31be203647dd85eb0a091d760e681db1bc23abc6fb470984ca4af2010c20f1bce08246f180210e121a341118fe11bdd1c261078de70412378c2ac802900421abc6f785670abe37dc6fa84fb1c921f840ed96d1241e5aa407a46af89f211a233ec3151bf60c246f482232da1140e05980a5060e018c20a85030cf655fc7a282770e6a09e46f380251bc60c240198de900da202c45784530ab219f46ee85672da239246fb467d83ae052a281c0a50a0637a449794b31bc5140e20a80b308aa22e440a844f014a0c24ad78de702ae37741e09670897b0a2c3428f32895b13cc6fb448d81d60a947e48df9008a011c33a8047008a589c6f18ddd00ee37841528153052a27aa1dac2931bc505c626b80331ebe20544698813122a202c45d88af01b205c46fd87410cfe474428285030d56455c7fa84110b8e1b6c6f884bd09e623046fb89190bd21c24388831522d105c606384d700663d7c40a88d31016229c41a88af01b20c7c27a84fb1be237dc20a8ff51316159c2b0867b0d0619f42ac8ddd076a140c2568170876b19ec06380331ebe202c4538835063e1d1c0b8cd7b1afa0514afe953501ee0e4c6ef93191bd606fc1da8171210e1232354c0d902ca583a2dac4db01ba188c2da884d11a61414310c7411bf116d606e86231ba9158e6f684112d410fc6152967d1bd104de1df8deb2d9e19ec1f88de5025e04dc6f482a52a22489400d901a826f135c2b180771bc2017c09b88cf1c9215a66fb8df90c3e5a9a2b1c67b07e2379403b8de101ba06dc02e80eb1bd256846f3807524490fc6a96820304ba04dc42f43bf88fa37cc07482bb852a37e2074c05d00ee37840db815309ae03740748de5070e113c09b88b5057620c47ef88a3111a211cb5583af075607bc0f58de706e2187c310820f064a064c03d80b5061a0c6c6f48dfb054a40b4a8892930cf64a6c19ccdf1082a11520c9c193107a3d2444783bf07de0fc418d8ee0857701dc6f081b700ba04e409985670012476c6fb80b503aa0c3418d8de91bf603ac854413780ee378406e84d702a606dc6bd8d7d1eea2124445813902663f340f781eb075615a42b180110c420f4c0c9883f108624943e08df90cfa19743a388e881d30e1c101827b062e096442f901d1eea3ffc004813280ef37e40d480771bde03a415d82a31bc616d46f98137066d07ee1c38ddc826f06a415d82a31bc61abc6f680771bde0ce40748df90b6a37cc0fd8deb00be04dc6ee81cb08a3041c0a14137870e04da19cc6af03520aec13380771bde03a46fc82a31bc616d46f982a51bd2017c6f68411067237740e59130867306a415d82a31bc637b403b8def1bf2017c07485b51be607ec6f58383026e0cde23e8df4857737e40748f911bea1e7403b8def08a237cc23c91f32c4e1e9c33a8b3e826f070c2af96d7026e20cc6f488b9063e266c8aa8df680ef01dc074c2791bf247cc14a8de280ef06a419b81cb00ee37a4152831f258101de0748df903520cdc3548dfb0d5e07ec6f583330e860ce415d8076867337e46fd8743061a0ccc6f684d309ee13ac2788df71be61d8c6f884c91c8e071c03f89c320d10aee0d482a31bc607ec6f5830d039603a402f80cb1322099c6f3914305ae08146ef833910ce0aea354c32d2c1101de0d48df91f2201dc6fa801b08e61e743d395691be61d8c6fd8741168d0cde0d481fb1bd637e46ee83371bee447427b8df50d520e1c41746a98352017c07481cf01960cb46fd907b1bd20c1c88e8df503f637ac4448875110e20a444e81cf03860e1c0ad83f3239e04e43e88df30ab218d430a4337835207ec6f58ddd03861aa46fd831b0fa61d7419b8887070e22741f9475d9bba))))) (q (q (q (ReplayFast.packedGroup 6 0x37dc4a6855d08e237d219bc1b3018a07440ec8ddf1bee137c6f886c105a605061d8817280d720a443280a7004237940d981411bd601ac6fb81d9039e37740acd2f51bc105060e681d703a6076c6f08ddd23b637dc4a684df0ab2565c6f8406b814e02cc0108de50366031c2f284df1be2106c238907303a2377c90392c90d66379c1039650804300840358de100ee072c57d8d9680d700840ac81b303be01ac6cb82a502a637e46f48ddd01b6075c0e881d91bd6377c6fb807b028237cc26c861f0e9245244da89af26a61fdc15dc7c90ed10506010806b1b2e05a419b406b82ca00860ac81b3085220a415d8de9054a0a846fc8d9700423ccc02b81411bd637dc408880f109216d46f080d503de01ac35486170c3a37746f98df503a2377c03d87470eb237ec38484e71ffd1d1e06380b90a4e11c423b84a71bde37b4b138ed68b6b072c0fd818885770aec1dfc0db01ae04de6f080771b2d00862148829026e05640d981d703a617b46ee91db1bde1d7409a8dfb0042478215dc429105206cc2da887510ee203c48988490282365c03b8de103de0efc15d8dee877f01dc6f085ed1bd60efc6fb861d0c3e37d423e8df2877f07640ea8ddd23b6193215dc1591bf20a8c21488bb026e0aec3a3867b0d1a0efc6fd875d1bba075c0ec8deb1bee1f4c273830f0e211d1e062821104ed16d6199813702b20aec2da87471bde0acc10491e11bf2213613a8dfa8e8f16d46cb8141101e015c2148829026e06cc06285ed1bd60c343a387351bf219ec7998df709c63ffc00690908e8f0ccc15981588b6b10a4414813702b20aec0628077054637846fc8de304ea37ec2da8de7041e3d3c6f7805d0bda37ac85e82d5059a1b046f8807f09ba5ab22f6c1b303ae074c0ed8ddd23b64ab46fb4429826e056415d880b10e224440a08d9700ee0a941518de11bd2378c2148f451bce16d618482d7217510a615d81591bf20a946f480771bc2036c13a8dfb0546031433d82650d1a37bc1df895b067e567c6f582d51bce075c0ed82cd253637746fb86b31be2159c90843bf8e9237cc23e84791bea589c2144275861e233a0a0cdf902b20aec0a08de9054244646f1414181ae56ba09bc159026e365c13a82a11bd237e406b8141101656ba0a0c13702b209d46fc8f331bee365c1508de901ae015c1c181b3113a20a409c81891bd63784186806b07e637740a08a3712e617b4b564275826e365c1c182bb1bc600cc037880b105204e409b8df9070620a40c48de100d60e446ee4189839607246ee8fcd1bbd04e60e681d703a637844e18ddc826f0564135838305760a9415183911bba37e40d981370ab204e4418888d075e3fac6fa8a3d0d3a1a6c5208a3b08f62b9a09bcde9026e377c0ea8df7146e159c2ae931b1bdd04de6f18fcd106222347f58df508ea11f423d8def1be637b4b138411026e23020acc2bb017203140ac81d103b2072c6ef81a71bee378413a8d971f7e05047e4801b04e20d6c4f2867b01723f240238ded008a35f40b48df508fa11d46f98def1bf219d426b861f0822589c59a88e916622a4457f85a90e8e061c0c493ff164909d60ac81cb1bc2059415d89e482b30aec6ee89e71bf60efc13a8158877f37e47df838300ee37844f38dfb1bba0aec0d9848d1bd2036c187874302a60efc09c833d10f220c20accddd057606cc6cb8b3310ce03544268df50b6a05647f0cf751022415a4f3cddd057608444f38fe12037055c6cb4fe19bba01dc479c1531bc123063a484d711d121a626c89aa90cf37840e68deb039e37dc0e48ddf05760314108827104de279c33d83831bf63f34273831b106221a447980d710cd21366cb82bb01aa05444268dfb13ce08246f1803300d2202c41488c10366074c01091db026921366cb815101aa0aec0d989ad04ea3f84000800300663f5c6f1830f062a23046f4884d1bcd3f860a882bb04ea03540d98fe100d200249104fe19666015c15d81b301aa09d48358fd11bbe0c6c0e98dea8b6b365c6fa8b3f0aba37dc7998df8877f054c2ac83bf1bea157c6f784732c9a37cc2da8dfa877f0aec06284751bde159c6fb81db1bd60efc6f182091f02279c3474fbf8172031494e42bb84f227ac05c8fc9008a0aea7c8c29b1bd10aee15d8de293d727ac6fc4eaf86a637a24f5c29f1b2d279e06282711bf255a46f7826f070619ec0d980b913ce27ac6cb8f331bee138c7c88ddd0ace3aba7c8c4e30396378406a8dd320ae37b4408847710921aa46f94f3383b2076c0e78ddd00d637824f5cdf91f9211ec02286752c4e27aa4f3d5691bde03141388df91bea09bc1c1867b01723e444f38df703b2073c6ee8de100d6157cb248fc91066011c45c92f11bd9279eab48def018a09bc271855b1e66279c0a08ddc9f2337d40eb81db1bba15fc6fb855d13cd3cce2ae81b3018a09c413795690cf60e0c6f78eaf827220cc45c881a968f072c0b48de0967f37d48f3816703963782599c1651bc2072c57dc1571bb926b627284db0e0637ba433cfbf1bd1206e2b384588ebb09e440d81cd03a6076c6f08ddf1bee1d7403d815110ce365a40dc279036637ac18d881b00ee0a946f08df91bd2054c3a180db070e0cf443a88711fbe22747e683f31bbe1f4c4d64991901620a4326481b9b2e055c6cb8deb063623046f081c9039e377c6fb84e71036) (ReplayFast.packedGroup 6 0x19c46f18de7008a1d2403295152ace08348f08361049e379416a8285040e404a213c0d909fa37c472384d50a010be60ef84fd00ca0ccc213968505f1109e6fc8291042a01942378ded2c4e109c6f596bb1c91109e3a4862301b213f44ad887510ee21ec489884911a61aac6ea85070cf63774b018e4685f3365c147816700e10b3627c800f057b0c8c40f425781b237946f78203251a218c46980771bc2188496a4253864640820c4c0d502ce411a0c3c8631f9622e44058455000e01ba0acc2a50d2904e618a82bc815701f416b901080d7136c0354021801e0c1c187802080d706dc02c80d90c461d04a7f85048043207c6f4400f80d637cc06c80211bca003c26c8df70156365c19b815881b741146f640ab81b637bc98d80211bca01ac6f9800f09b237dc0ed8deb03b237741c581cf1bc207548ed80d90c460554ad1400f80d637cc06c80211bca06cc6be8139031237841298d970156003c6f581d703a6076c6ee8ddf23b637dc30f815304ae37d42ae9031116604d40c383191066234c47588f512be14042cd859924061b5cad987851a55095e1298d9701b616c2007c06b1be6036409c82531b2e02ac0c48de101b637bc0108de500b606cc18b80b51092003c6ee81d91bee187c0f78475168e37d2007c0211bca016c0358df301b202ac0d983171ffe407406d8def0716098400784751fae07460aa8df4815701ac6f980d901b637bc0108de500f602ac6ef81d103a607546ee8deb1bee18ac2ae931a84a706246f0806b1be603640108de504a601ec00080091bbe07440e98ddd1bd60544979913484a701ac6f980d9027200846f281b31bf20a2c83f83171bd6075c0e987471bba377c0d4d057101620a417c418980d637cc06c80211bca06cc0d481cb039a365c6ee93611bd5036606c80dd026d04e633d80db1bde01ac6f980211bca031c06281391b2e01dc6f0846f08ea37e46f68df50d02188c6fd818901b637bc0108de500b606cc12995970ab2095c05a88f10c1617c46fb425781b637bc20d80211bca0c5c1888deb1bce074c0ed92c884a701ac6f980211bca016c0d980c51be2391c2098501119a232c46488ad117a23fc213848f06220c2c6f186b31bce37a410582ed059904e621480211bca0c5c12b82531bd61d1c7f08138885319ec0108de5085237d459f8df905161c2400085b48853036c6f780211bca06cc06380c508da37e46f6828b0d5a00d46fd89ab031301f403f807b1bce37c46ef959725da1b040e996570e79036e0358df30042379426b80db1bba075c0e58deb1bc20c5c06e81891b2e54b494a8337851637e20e4c287252906260358df309ae036c6ee81d11bbe01ec0d980211bca016c0e58de101ba075c6f58317016a23c47ff8ffb03b237dc06380c520ba1cfc19b8df50ab6480c22c920b0fa219ec39d8dfa81b701ac6f984d70042379402d81b301b637d40c48de101ba07242b38df703b607546f58ddf23b60c5c1c5807b1ffe3f5c7fd81511b2e0cde23d8df921ba37b20e4c06b1be606246f080dd09ae07246f581d31bbe0cdc0a98dd8866f0cdc0358df3031237840e48deb03b637dc30f84d701ba41946cb80db1bea00846f281b3018e0c641888dfb1bce11ec22c8ded116a3fec47888cd0be6140428287d11c8e1cfc4be4337804254b46f241c980d637cc0c48de109ae03740108de5062e54b4315418980d637cc26b80211bca06a40e481cf039a365c6ef8df71bd603642b3895681b701ac6f984d7004237942af80db1bc206a40e481cd1b2e377c6f580d912ad036e0358df30366037431181552116036a035c0211bca37e4144806a81b705540108de52c9217b419b406b831237e40358d970042379406d8ddd03ae37ac21595c881b701ac6cb818901b637a46fc80211bca0e246758de3040610ac12e418990c622e46fc806b1b2e00846f2847d08e611e46fa8def1bda1a14978855b0abe06246fb40db9bf201ac6cb80771bc200846f281b3050a0c2c06d847d08e611e46fa8def1bda1a1420895930852138c4318df71172076422b855f1bb910ae3428fb2831307646ee406b9bf200846f2828b00d603546f081cb039207346ee8ddf1bd60e2c599818920763dd40028ed080d701ac0108de5051606cc2158def0d0a564c18b8deb0e8e3f842f6442b966610aa3a3c1cd03ae37840a88ddc885710ac6f8807f0042379414581591bee01ac3848df50e8e411441f474780fe00846f2880b101e20a49028deb03ae074c6ee82f91bbd1c260108de5051605646fb90571016203c41492051bd6075c0e98ddd1bbe15748ed8980885700846f2828b02b201ac0d9847108d62cfc6f69057006a203440988ab122a1ab46fd85b506220c2c6f38de90d8210ac8a245b5967e00846f2805b03663f4403d8ddf03a2074c2da46ad85160c645cb442b88ca19ec2358ded08e237d49da84a70a2613049bc87090416589c35693eb08551c26062817d05a501ae0108de505161c246fd80a702b237dc2718def00d6202c82b8471167d05660108de5036607640ed81cf1bba05646f54709814e02cc0108de50366139c4d68df703b2076c2dad0731bd510a605980211bca1a14271825f1bee07640ed8ddd066f0e2c6f5406b9f9620d441480b300423794035867b1faa096c12f8de70402003c19b8ddd071637ac0e681db1bc2)) (q (ReplayFast.packedGroup 6 0x5902035c027118211a44598df70ade041c0358d9723ce03642ac8ddd01ee04d40618f7510221ab482b81d1866e3792035c027118211a44598df70ade37d42ac81071bba088c07b807708de07446f08df91bda06dc311806b026a37ec41982cd11a637a421584269167036401388c108d2041c6ee85e5038a13640618d9708ea15ea061c027118211a42ac81071bba088c07b88f5026a030c45948f5820e2bea465c3c51bcd230609d8383020e377401280c904ee123e1c48de48277041c6ee8059044603dc09d84d309ee13c427584f91bee37c46f98dfb038a01fc06c8825202e234c2ae8df508da37b46fc87412ae104ee08388cb1eea20442478d9711ea379409d8de90eba479c23688c11bd91d761df95af1bf1036e238846b01b51ab601284db0d5a37ea09dc00f02760c7c1d5875c91eb123c6cb88cb1eea20444188fb7044623cc47a8de9014e04ea247c8cb1066234c03b847308de11d46f08df31bda37d43118427091e37a409d82cd282d23d6111833711d5036e8f380da91d723ac03648f3850607dc475c00504b1232e0838ddd119623a60de88cf8212377a446c88d1bf5232e0838ddd01ee04cc0e8901a8ecf0a2c8568fc683a301dc23a81d11bc104ee0838ddd00b2088c07b802711960c8c18f8321063a37ec6f28deb1bce070c03e813b1ffe03646f984711bf21a043b38fb708e620c46cb91e72269232e0838ddd044603dc00f800f0196207c06680ef1b2e37840a881b702663f5c061cf750002030a3aec75d1bf507ee08381fa82773f7c80e813b21ca1d9a460d1511bf120ee41d88a3225122b642d883702e522aeb4b96931be522963a18df8911b20f46fc41418706050420648779bf220d60078285051637a440f8d96900315d43574747803e003c06680d9019613bc6f945f58ab215d42fa8df6891b1a046fc4261a1ee09821f8c4e504f20fc46cb96cd1001102e43c82748447088c0838ddc84470c1c00f800f0446102c6fd80250e8e0d9c13b872701961c94137848d1bde02bc07b883500ea365c0ab8867801e4abc09a8df70ab2157c30a8df50c6617b241fc00f12fe04cc09d8df70ab2157c30a8df50c6623ca41ac307001e088c2058dfb004a1d1c1b382770e4e09bc13c87250cf612346f780b3014a009c00c88331eea22e44088455103611640038415082237dc2ac855f00da37c46f686151bea365c35f85b72b16576c4d08672905f37cc8f180f301da37846f48d9702a256ba205c31b1bd612341118747060e0094007836704ee57a4205448d8e8e1d746fd831b091a37aa3aec0250d5b0d9c8f0448d860e007c00786ad1be213c40658747004a0c541878de71bd20d9c1378347091a0b2a356c3670916088c3a38307004e006400f802523c21b0c36586e726b60b2a111c747044637ec18a8de70eba40ba189c82f0275088e3a3830701ee009411184f909f613d46f78df71be20c4c13b83830d5a37742b3897f105f3ddc4c546ad804a1d1c183831304ee0e4c6f5956b0d590c4e0138019003e4d6c111872f0cf613d46f884fb1bee13e46f78747060e03dc012800f05a6379c1898deb081a41f41c1880d822a3772111c747060e009c00c801f004a003c065875d05a6379c1848de9101a088c6f19515125d203639b834d04e11d7600f802700324d6a3a3c0270032007c9ad8de5001e0c1c18b8deb06ce100a384c3191bf6003c27790848d57136c27e8df11c8e109c35a84132c8918ae34083190516096c43188d3114a20ba2dac05900b65a2c6ee43ab89b613946f9894f1bdd01c66f080cd1bd205440db8383001e0a647ec88a32d6601c47f0813280e305440db80f70006476cb57903e80230cb4019827901b2003c6fc83ab00da41ec405881101de0d341a3889d115e20a447688491bc205940388ddd036e17b400885b52da21cec6f38f552d663d12038cde102ca0364007862b1bd606e4354807103de37dc6fa86170ae218543e886ab07065acc1f98f550d5b0c4c6f346ab820e443a315c00f0726434c9a78df70fa213640dd861f0be61564b6a45ed9bc2003c0db864d026637ac1c18403091b4d3c1ae8f7d281104be0e1880f00b20364b558de7101622bc097800f0012004400180fd11fe0c5c1868de51bd212346cb85b5244a487c7a282791bc637e41d5838320f6064c0778de0875713e40b88dee832720444458849101622740e18151226e1aa41d783ab03de17241b881928b6b19ec34689451bdd16c60e1805901b205442cc859b1016203c45788292c9e04cc2ac80090022141c6fd964d1bde135c4a296ab0cf648946f3459b81b2411a2ccc1c300b203640008007000600cc0998de310663f7c90f88b90cf625146f7868d1bf6141e26d831b1ffd07de14181f68a0337bcb668def0822135c22a8ffb119a18844af41c99bda37bc20884d700ba036400784f30a0237ec0e48de12ada017c075881f20f642041908de51bce37ac34381b92c465aaa0e4cdef09ae0364007807701de365c83d8de50d0e0c640e4450189e613f40078323103e120a247c8b91bda188c06c842b1bde017426b92d5082243f439f874508aa156c6fd867b1bee4bb48778de71bd601f40dc96ad108a4292215c62305f237dc26c8429ad4e37e217cc41b0c46160c06c84fd1bf212243a496a70a0e136c2538dfb276a0be435986c10d7e) (q (ReplayFast.packedGroup 6 0x32c08a8de501ee37ac09d838300e204dc30b862f2b4607bc6fa8003108e203c0c44137870637846cb80db0162134c0078615026e15648ed8ddf2c9e20ac4188837114621e40b990cb0762379cad682d5053242f209dcd9702a221f209bc4d30b6e37c426e8def0d1a148c39d40f79bc2365c08a8de509a6003c06d80cb0fc204dc07b85b71be213746f7868d0a4643aa07bc00f0fc2036c8ed8ddf01ee0ec41c6840c826f003c7a64115814e02c405990b681ef1f8405884d30c2a156441c894c81b70cb41978de5255237aa06bc16f23cd030e0ab9056816b13ec3f0920e803f007c467406b8d82419a02cd1652b22116a00fc06b1bde041c6ee8059044601ec0de815d1bd2036c1df867b003e200c6fb401f818637ac0ae8de9022a007c00783bf0276032c06b8dfb016a3794083806b1bde37743f080f709ae37048f18d971bc25a244a540f781ae37ec0618deb0fc205746f48115001e0efc0838ddd037a01ec02c822301ee207441b814102ba37a41df8136818705746f480b51bca041c6ee838b0185057606b8dfb016a37940838ddd037a088c00783230e8e04ec40f90b71b2d04ee06b8dfb020e37740de807b00d637bc02c822309a613d427d88251be237dc45c84150ace114a06dc1071bba02d46f283891bd2045405a8de500d637bc0838ddd003e003c0618deb01b6134c26b8dc10196478c6cb894b1bc1036e6f480c31bd60efc06b8dfb020e37740de807b00d637bc11180f7003e003c80b85590ace157c6fb8df509f6392487787e1250a5aa437086150c621da2061c115077e035c6fd80b51bca041c6ee81bd00f601ac6f780590446009409d881d0186036c45e8de707620b4c35986c11be21054248413b80d637bc0838ddd003e003c26984d7019637cc07691e31b2e4aa46f0411581ae37ec05a8de5020e37740de80f7065e0ca46f58de7077220ec0b940d7816a37940838ddd037a01ac6f782230d0e139408a815d1bd20efc455813b1b2e0e2c06b8dea82bb04540358def016a37940838ddd037a03dc18e83211bce37ac1dc838b115a057208ac06b1bde02d46f28687020e37740e88389022907460838ddd016a37941c4813b80d637bc27281071bba06f4111807b00b2209445c88231f6e02d46f2868704c104560358def020e377407b801f001e033406c80cb1be613b42748df7022a37c205ac06b1bde041c6ee80f7003e009400780b50276033406c83bf1be637a418f907b04a6426c13b84e91bf637dc1c18df11bf219fc08a413b816a07440838ddd02760c94195831f1bce37ac6f48387018504ee05a8025027507460358def004a13946fd832d02770d9c13b40b5804a02d4195813b06ce09ba09bc1071bba06f403d822301ee3f5c7f68153026d04ee035868f03a237cc05a832b0276041c6ee81bd00f601ac6f78059044603dc00f800f09de556c6fc80cb1bc220bc076880b1b2e20a447f815109c6219c3f08df683a309ac05a832b027619ec0838ddd037a01ec0358def00b2088c26b83f1104a37ec45c881b21a637da0b7c63303f904ee03587470d1d02d605a8df881b701ac6f781071bba01ec0de80f70446405c2af8df50ace37dc02c881d106e413c0b78de10302414a061c06b1bde041c6ee807b037a03dc11190170abe37d42b38df700b2207441b91050772060482790531bc102d66f5806b1bde041c6ee801f001e1a3c1968747016a134c26b80cb1be6478c41780ed1bc2202c6cb8829203e05441c1887c816b041c035868f065a1d1c33d8ddd037a01ec6f78059044603dc4118825016a228c45c8f7503f625fc6fb84fb08aa10546f880c30fa220fa061d15d07ea379c1d886c1205d01ae09d806b03f637aa035c06b01b63794061826902760e0c0138019003e003c9ad8402826b13ac6f940c38276041c6ee80c3091d035e19083271bd2379c1df82832411030e06b8d97018601ac09d8383020e377402c80250d1a40b4acd826f1bf637e46f48de706561d0c1df829d1bd6070c90a88792b3d035e09d81071bba035c4cd40db820e37741c4813a81af041c6ee80771bc206dc061806b003e003c23184732d7e37cc6fc80cb01b20cbc190832b1bf637a47bd8de4818704ec0838ddd1336030c6cb84d3020e377400f800f2d7e032c1978dfb08e65b12061c1071bba035c0ab80c281af134c09d8383004a003c06b80bb1bf20a741458de920f6379206bc27904de0742061c0c3014e415a061c13b020e37740618df30d5a123a061c4d301ee02c40838ddd101620a409a85590276003c2388df51bf215746fb80c31bd20a7406b85210c2a468c3d28a390b0a162c53040d7902621e44058fcb014e134c03580d71bca1a3442640d780d619ec09d81071bba007c007838b1faa37ac8ee8de68187041c6ee801f001e20ca035c1071bba03dc01388c108d215640358df308e211cc6cb91e7018602c405381351f7a036a061c027118201ac6f984731b2e11ac6f6803508e2041c8f38df908d215646ee80f7003e003c2158df7038a04d40618f75019a035c40880cb1bd201bc18f828b1bc910ae0358df3118204ec0838ddd003e003c2158de91067440c0798deb20f60e2c6f2442b918201ac6f984731b2e37e40838ddd003e003c1df829d018606dc0e18de11bd6478c724883d1bf501ae0838ddd11d201aa213c0351fca) (ReplayFast.packedGroup 6 0x2c6f784d72b7d002e2b482792636002c03b8de1036e0c2c02d8df90e920efc02f905d1bee5af423780ad09b613546fd8df11c920be46f595a511a102b6185805b1c59002e03b8de1036e0c2c02d83bf1bf201fc056800b1be2106c27884751bea0554b5388cd29fe40742ac90e304b515a603b8de10c3e37dc2b4807f00f65a046f8456980ee37843118df5036e0c2c02d8df90e920efc13c8475067a37bc83888708acb0efc0f742bd89ea0af22b0cde101b213f400f800f028a15cc2ba8df51bee191c0b484d912f225dc7e1445b80ee378400f861f0c46116a229c4d721b50c9e03b8de109ae13ec2b441fb9bde379418580d909a65a5c6fd84f509f637c46fb81fb2a5a564a0fdc01f001e06ec0e28de11bba01dc0fd8d97131622dc45c8fb7102a0c9c47540ab9bf613d46f884fb1bee105403f805d01b2134c6bd8d7d04a208241078de31bce0c2431080ab10463ffc3a4886b1ff6474c22984550d6e15942b0915e8c4309f4b65455f9bd21d2427e83bf09f213c46fd87631be2157c104820f1bc6379c148912e8abf13c46f8807f09ee37dc27c8dfb0e92134c13b827104f209f44da8fac84fb07140e3827c88d3019c6fb84d901b2487c6f18033091e13e42788dfb1be237e414b874100da3f9440a8ded11a6141430d96d280cf13dc247855f1bea13dc0318057001e37a431084690aea37748f3875d101e18c406580671bf118c606c832b064a0cb46f58de71bf6070c03e85068c430364014840f082e106c6f68df109aa188413c92252a22379c6fd87452c8d188620b8ded006a106c6f88fe50beb1d246fc455f89ee11b42b78ded2b2e00d46f88df9091e37a414e87491fc9123e007801120f507ae1d891528327379c1b18de9071a37ac0b2885107060efc00f800f032609ac5108a3d0772377c0bf818103d6211c425888910f2123c1d7455d9bd2098c133829902ca0efc1c68deb061a0d8c16582d52176124684f8874891f0efcacf869d1bf1064e6f4829913c900460778de102ca487c6f1803301de37840798df3019a007c0c992ff1e8a09e40088de700d237ecb6888150c423774469895f221e37da0c9cdf901e637cc0778de10706487c6f180cd003e0a5c82b88111092222c0c98ddd1fd61aa422dcdf5208237da0c9c0cd01e637cc90f8de3052e415c405882901de37841c180332da23f346f38ddf032648941078deb068e4722033cde9053a116c408888b00ce02ec0b58db307063faa22dc0cd0312378c90f8de902d656ba0c4c033019a06240368de1051e03bc6f4442b84220e4413b440d803e003c2ac855f1bba0e4c0a543f185060c2c1df801f001e203c80e905711e6479c193c3830285098627e8283077e447c6fc425f9bba070c839425382d6415a111d04d1b2d07ee00f800f03a315640a24187877e37a406c8df3001e019c0b7894f1bde029c0528ddd15f607442b38df72136018c14f8de50d0a0e240c3825e83a32bec6ee83bf1bd203646f9800f00ce05bc4a78def014e028c05281d11bee426c27680631bca20d434296b72d6a11520e8cafb1bba0efc6f480d91be6003c033816f129e37bc05381d102ba206c03186851bc9074645a88b91eea205495780032d3905be6cb83bf1bd203646f980a7003e003c191831f063a37ec6f28de70d020a2c7ea8863117205bc6f791d12416061c20885591bda051423b91e682df365c1df8de9063e379414583231bf61a0418e8de71faa217c47883211bd605bc0b9c01f001e17d40a2416f9bba0efc6f4831f1bca0a2c1918dfb0d020c746f38fd51f96202c42f8f75064237ac0ab864d000601ba0a0cd9701aa37840a08de5077e37a406c8df3014e033413c800f00c2094c6fd86812b923f2c40590151bea05ac0378187006a221c6f7415d801e033406c8df3077e37a41298dfb129e032c6f784e923a210546f84141877e37a406c8df3019a09e40078063063e0a84152907b04a6253c6f18d9709d237ec6f7803301aa37c46f0841523a222e440a806f02d640546fa411580ca003c08a8dfb01b60ac208ac1151be211ac6f6800f0282253c15841419bf23794340841304f205046f3831d056105067ea885b117a255208acde504f2365c2358ded006a11c46fa8df9003e003c08a8dfb0d0204ec05d81411bd20c741908de71bd63f5442f8fcb11e2202c0c4806d00de378405180a723ce41240a281fd1bee156430b87d30be505066fc82791b2e0efc8a8840b102504ee2358ded006a37e4275806509fa003c065894f20de03348f18de9276a01b46f087430d66202c40988bb10f241444ad8dea822b106c032870904f237e42358ded1b2e007c00780db022a37a4a079151101621947e5813b20de4ed435986c11bce081c84482bf07060ec4106836c8277365c6fc846b1bda003c03280db1bd245444058fcb101e0efc13c832f065237ac6f3807d1faa422433d838b1bba20046fb9205026f365c053846b1bda00d413c806d1022222c032801f001e139c26f8dfb1be2036c08a82b1001e37e4032827908e237d4196868d0e6a556c1c18de102d23faa08ac41b00ca036c23582ad00aa084401540f780e237dc2718def08e237846cb81511bea18744f440db81e6094a038cd97014e02c405980db001e01c4191909a81b7018cb6040719bc2365c6f480db02a2029c05884d3001e)))) (q (q (ReplayFast.packedGroup 6 0x37a46f9830905ae0a4426b8f8c814700846fd82cd1bd2028c0768df300ee5aec6f040a7ad8e3772052c02b082e106c0528dec814700846fd82cd1bd213e46fc80771bc2017c00780cb060e0cb4194832f1bca379c6f58285040e028c33d825b203a21d44ad87492049028e03b8de1004237ec1978deb03720ca46f3807d059a37a46fc832d1bca0a1402d8307077e11cc6f9874912b621d4438901d11fe422426a84d9071637c46fb8ddd08362002010c00b1bf2017c00f80210cf61a0433f8de51bde48946f384731be6036426d87410146378c02282090056103c20b841b1bda591c6f840a39bf2008433f8def0d02379433d800b014602ec9388270814737e400580210cf619fc6f784731be61d0426d80d90d0237949128de7062a01dc6f0800f08de11d46f68df50c46141435588d109e221e483d8de905220b5c19d40219bf2028c0108df308f2029c6f280e91bc609fc7f940e9804237cc0518def09ca37e400584791bda104422a88b71f6e029c6f280ed00be003cb498de901d2379c1448fd481d3420418e82ed0a220d4a053c0e91366028c6f784e5001600846f984791bda104422a88b901da017403b8de1001e48946f38315020a214441283bf1bd241ec18f921f0a2209c4053823106a5041600592251bce37e497f92fb1bd20bec6f1829105ae2bda074c0a327c9029e6fc800b004237cc23c96271bc6028c6f784e51bda104422a88b11fee03b40078de7230e081483d831f09d214446f8835305aa04e2010c0211bea028c6f78df9227637a43a080d900ee378423d8ded08a614047fd8df7119a07240524021814e26cc0518def1bf21d0406c84e500ba01dc6f092d5119a234c7fd845508b210542ad8df11bee5a1c27980211049029e0518def1bf244ec6f480eb0e82036427286f700ee3784007869520f6029c6f6847b1bea4b544668ffb08aa116420a855b095a37c2053c0a31bde1bdc34a8df9001e44ec6f480eb20f61d0406c80771bc2114c2808ffb1bee233427980a5aae237c2051c0a308c6028c6fc84eb1be61d0403b8de109ee37dc30f80a51a9211d432340a58dee028c2758df300ee378427b8df70c3e326c9a987f72c29028e6fc80a31f22028c00780eb20f659d46f240a3801e028c6f280a51bd203ac83d40a58016028c6f292d300ee37840528df7014e37ac0dc84731be6136c6fc874306661bdc0058df30ec6261c4c28fac814f37e43a183330dee002c03b8de10656264c1378df30ec621442da84db014d02966fc87430666008437b800b00ee378402f800f09ce06ec0528deb0656032c13780ed0b6a37cc3b180a7930e3eb2052c4e70fa6256c38888bb10e1028e6fc802100ee37840518df70376029c6f580e91bd20efc3a180a512b503a60518df700ee37840dd84e70042017c00780eb2102379c90480d92049029e2738df900ee3784007968d1bd20c8440f40a39bf2008403b8de1001e028c05881b9036a37ac6ef96730b65028e6fc8021014637a41df874302aa029602d805f003e21d4438901d22c6096c9478df10402378c20d80450055028e02f800f01d6420440f8de7064237ac1c28fd510b622f47d88ddf0b6e37c4270969912b1002e07480d91be611cc13c800b1bd20a9c6f182a51bca003c6fc805f01d203646f980db1bf61a04947885f1142028c05280eb00ee007c0ac80a72102207c6f38321068237ac1c28fb107de0fcc6ef83b10fa605fc6578df70bae06c42db87cb0d8d029e6f78279001637a41538de3054a37940078df900be03a406c8df301b637ec340928f10c622e405384e9067103a60058de9054e378c1528de5040603ac13c8df900ee378402f801f001e03a440f84d3020a02bc3848319062e37cc6fd8deb059a0af427d82ff1bde37c46fb84150c3e115445a88b711e23edc12e8383293e17c2082cdf9001e002c6f480e9103e134c1528de504f201dc6f081051bf60b3427d8def1bee1a140dd9592820b37e4007800b1bd203a440f84d3054a379402d82a71bc609e403b8de10d024a3c80e82f91ffe06ec6fb84ed020a13dc6f982571be90be66fc8de50d021bdc03f89b31be213c434a40e9801637a41528de504f237e403b8de1060e0c8c190831d1bf637ac6f386810372482426d84e521e5002e0058df308e603a20f5c1eb02fd03a60058df301da0efc13c80771bc2017c0078def01d20be46fd84ef01960cb4194832f1bca379c6f5807d040e06e494b84dd09c637c46fb85b71fd2377a17ccdef001637cc13c8df90e860be423c856285f3002c6f982a32d263792074c0ed1bf2017c00786850cfe37946fd832d2041002e13c80771bc2002c6f282f91bba06dc0a9833d01d237ba19ecdf90e920efc03b8de1067a07bc423884b1fbe21e4acf895b067e09d46f38deb05aa37ec1078f4f23925a6c6ef433d80ee3784311931a81d3002c6f280771bc20be46ee8153036e0a8c6f183bf04f237e402f913b01d237ec6f5833d0c3e37dc03a8e48867b135c0f794eb2d4d0be603b8de1001637946fc874904f2007c007845b028621441c98deb061a256c2b0887b1bde234c26b96a6801737e43a4827900ee378400f800f0616002c6ee845b015a37bc0aa887b11a6257c6fb8575028905561df833c815b0c2c26b86852d4e23347fd901d21f1002e18583bf04f237e403b8de1036e) (q (ReplayFast.packedGroup 6 0x97c6f580611bde01947244135801a028c6f2830b077e002c6cb82830156036412f8deb00c237bc032800f09b2139c26f8df31bf637c41978fe281b301846f780d91bee136438140d980c237bc2b787030016365c05880611bde00340518de509aa37c41309596815701846f780650016365c00680a31bca0a0c00f800f028605141c185751bee136427384df1be637ec6f88df91fc60ca46f390891f96202c052d151110d018600f800f014a02c405581d100c102960518de52a5a0034185800b1b2e0a0c1df929480c302ac03080d909ba02946f840d9801a028c6f2830b0016365c14183bf00b354b402c40a5814a37cc0078fe3001a028c6f2830b0016365c14183bf261e37ec6fc83290d0a379c7ea88631f9622e44058457000e07da055c00d014637940058222814b00340518de50616002c6cb8283077e135ca9692948147028c1968dfb001a02ac6f9874509b60c946f3807d065637ac1838063077e002c6cb801f001e03646f18209026a59f46f780a51bee019c33d846504da052c6ee81c30e1902960058d9700ae007c0e3886911fe00b446480a4826b002c6cb8299001903a60338df68157028c006800b1b2e0a641968dfb114a0c1c1968dfb064a379c1958deb01d20efc0058d97015604d443896a2826b01f41df800b1b2e015c43288a7117623fc38781c7037e0fb46fb8ddf057e16dc00989551be102ae1968dfb064a379c0058d97077e13946f7846b015637e2074c00b1b2e0efc35986b51be251e46f6803500da204c43c88a52d450366019828f05ae412c03640ab9bda454440988792d45028e006800b1b2e028c6f782990155028e0518df300c6003c84e40ab814637cc0318df9001a0efc0058d97001e032c2778dfb081659e2051c063001a0efc199800b1b2e015c0078df9053a1d2406584d30146157c6f7913b1bf602ac27d84f504ee37dc6f8838304fa01fc06c8ddd072645246f540d98ace0c4c4c5800301d1028e6fc80a308c637ba051c67b09a6002c6cb800d0e92003c89d8dfb09f613d46fb8df11fea3fec46696a712be185c0fe8de0801b37a40068df880ef00d47f24021a19a3782006c00b1b2e003c006867b004201dc6f28063091e487c6f180a31bde19fc6fd80db01b1028e0058d9708d204d203bc00d001e1a043428dfb1bde0c8c849400d801a002c6cb807700c237740ab897a80ef4a94006c00b1b2e0a7c0068dfb0016365c00780a30272379434a831900ee42040658de702de0c847ea8deb10be3f2c478880b20ae05cc6ee91e703860e2c4d687668273028c006800f20f60416231868e81d322e440a8f5e8147002c6cb800f01463794247831f243e378c08280e91bde253c2348df2820b002c6cb800f030e57f41c98deb0282084413840e98016365c019915b1be213a406cc1711be5028e0068dfb0016365c007831900ee42040658de702de0c847ea8deb10be3f2c478880b014637bc27292948147002c6cb905700da00d40b98ded08da479a03bc3190016365c00780c909a601dc94a8def129e13dc2788df31bee37c43a08fbb0c5607040e382071bbe37ac6f383c523ee080c6f140778016365c00f800f030e057445b8fb721ea050a006c00b1b2e003c06d83231be6032c06c84d309f213d427d8def1be237dc7fa807f116e3fec7db800d0042456c0198de3243e37949028fd51bd6379c1e091f68043002c6cb828b052e379490f8de2801b003c06d8df30016365c27a8df109f237bc7fa88b9102a22dc7db8ffb00fe13ec6fb84d301b20c8c397800d1bca0084b52806c8043002c6cb80030066378c497838307222032006c00b1b2e003c90284bd2d1237aa005c00f00be00846fd80e9001600346f48323020a1c74065400d801603a433d80a31bde00846fd8df900be007c007800d1be613bc23c80cb1bda0cb4194832f082237946f38deb08fa0a147ea8df510c6227c45c8ddd03a2115a006c00b01d219ec0518def004237ec6fc805f001e135c3a48155065a032c27a83271be2233420a9622801737e40758de9053603a409c8de51bf203ac6f480ed1be61d240518def09ae19ec03b8de1001e002c6ee845b2d4e23344688ffb10f211644ad85592daa37aa005c0e9027237940768df301d637a4066867b014637bc0058df900ee37840068309061a379c6f5838d2b3500360db84d700ba056445788ff001a11520acc749201d04e60518def1bf203b46f984d701d637a406680bd017603a433d80771bc220d41858159015903a60518def1bf201dc6f080e91bca1a1409c80bb017a033407580ed106a37a46f980ad0616135c0acc45b1e6e564a09cc0a31bde37e40748de50d0a00846fd80771bc2017c007813902aa37a406d8323057a37cc0658df109ae13ec20a8df708aa3d844af41559bca028c0108dfb1bf2017c007828502aa032c27781fb1be505566fc8285014637bc34280211bf601dc6f08329065e379c6f58fd51ef2256a09cc0a31bde37e40748de50d0a002c39f81051bd20a1458b4105804237ec005832306ad03a60518def004237ec0058df900ee378402f800f065a55fc91295111f0221446f38de301d2032c2778df31d96041439f87491d5d041603b8de1004237ec2778df309f637dc06c807d014637bc02e800b20ba0c241a78de881d301f40518def00ba37e406680eb01da) (ReplayFast.packedGroup 6 0x3340058d9700fa01ec0548de71bbe4ac44304059800e377400680cd0016365c0778de1036e42da010c0071bba00340778de1036e004e066800b1b2e015c7d54011800e377400680cd0016365c6f581c3002637a40778de102a200446f283371e7100460038ddd0016365c00680131bd203bc6f08151002237ac066892f1bc600cc0108f9500d200244c840218016365c4978de3006600340038ddd01de37840a880f31be6070c066805704f2566c6f396ab101e166a009c0110016365c009828f050601646f182091bc9004e00680cd0016365c02b80071bba37ac0e180131ffe407447f880b004237941c588f2804300440038ddd1bd6070c0058d9700ae0034066801311fe202c0108ded00fe00b40198de30147082400680bb016e002c6cb801f04ee19ec0158e7f082e37c46f78fa31bf101fe0038ddd1bd6070c0058d9700ae003406680131fdd00860058d97006a0082009c0111bd6001c6ee800d016e002c6cb801f00fa01fc00080091bce37c40098de3041638bc6f680590042202c41481570c99016600680bb0016365c13c828304de3792010c00d019a002c6cb801f001e036403491e30041004e6f5800b1b2e001c6ee81570016365c00480071bba070c00680cd070e0292008cdeb0026379402c80a31bda007c03e8de7041e01fc6f8800d016e38bc6f1807b1bbe00240008383000e37740e180cd0016365c0088de9014a479c053880b105211b46f7897f0b6e37da053c00b1b2e0a3c036c00d019a01b2052c1331f7a56aa008c0071bba00340058d9701de00446f0826b02a20a4c4b540a380b200240008383000e37740e1800d019a002c6cb80a31bd203bc6f081512442411a051c05900f6377c0048383000e37740e1800d0016365c00f800f0146478c6f08151026640cc4188181114607aa051c383000e37740058d97014620a40ab81328147002c6cb880b0532036202cc383000e37740e1800d019a002c6cb805711fe3ffc4228fdf00b2001c6ee81c3001a03340058d9700ae007c0078df323c603cc6f08de9203e413c6ef96b1203101660038ddd0386002c6cb838300b23fb46f44059801a002c6cb80071bba0e0c07780111bc209ac2d84013800e09441ca4007801a002c6cb800701de37840b280a3002609e41b180a6802702946f2800b1b2e0a1c0528de501460e0c02c8fcb113a003400380ef1bc203cc6f980cd0016365c02b801312d642244078de7014e0ec40558deb0372570c18b850707ea19ec47f8dfb0fa2545c26a86c11be102ae0a0800d000e03bc6f083c506ba069c58e85a52c7d029e0528de500b23f2c05183832112379c476800d000e03bc6f080f31be605042ac80cd0016365c8fb8de304064454968900d015e0c646f58dfb1f4a1f843e88df70c3e17ca051c00f003e050a02cc00d000e03bc6f080cd0016365c00f800f101601646f28211014e40b486680a2814f003400380f31be603bc6f08141014e37d42b88df70c3e01646f28845019a002c6cb816510a207ba053c00d0016365c00380591bca202c0c48de3072224ba02cc80b0016365c1438013801a001c0778de1019a002c6cb816520ad001e0a080071bde15d46fb85731bea002c6cb8de9014a37941f88847119a004c6f984d90c3610a2009c141000e37bc2ba8df70ae637d46f4800b1b2e00340788de102ce06ec30e8564800f37a40528de50616002c6cb828302821564003880b115e3f2ca96825b0026115a003c01f001e050c0058d971bd202946f282830282156400680cd0706001c6fb85710155001e185800b1b2e0a0c00684e300b206ec6f091e31ebe23cc003912310c5016600680cd00b1029600f800f0722050a051c27920ad01862c5859118f5003600f800f00c237bc09c800d09ee37dc0e28ddd028a04e40308def001a13dc6fb81c5014a3772006c1390016365c00780a71bba07140db8df71bc2035c0308def0016365c0518de50272029c6ee81c31bd6003c03291dd1bce00344058fcb133d029e0538141803e003c0a2400d8016365c00680a31bca0a0c1df90568157094c6fa40a7814e37ac09c80ab00c237bc032800b1b2e00340518de50506003c0528ddd038a37dc724888c814b02946f980ab00c237bc0518de5001a002c6cb85730aea37d46fb861b07e2233421440a7827201846f781c3038e029a09cc1411bce02ac0308def00ca00340518de50616002c6cb8283077e015c00781391ffe01fc6f884f101960ca46fd81550cf642b20aac0a31bca12344d94141815600340518de50616002c6cb83bf00ae01f47ff81398016365c00680a31bca0a0c0528df3101e03646f680611bde11b41f840d9806a3d7a052c0ab00c237bc032800d01463794185800b1b2e0efc02b800f09d603646fc80cb0652379c03e81391ffe203c052413981b201846f7806509d6003c065832f1bd6071c0df8df72d06377a09ac1b71bc103666fd80611bde00340518de50016365c14183bf08e20fc46fc887504e902ae0308def00ca00340518de50616002c6cb8283077e003c26980ab01b2097c8f38deb23ba379c09a8df3027237ec2358ded006a01a44058df91f961a047ea4135826a37dc00680a31bca0c2c1df800b1b2e0a0c05580d904be37ac0308def00ca136c7248dfa827304d46fb800d0146379418583bf0016365c14180ab01b2))) (q (ReplayFast.packedGroup 6 0x395a099c02905960b4419492c4825f164481541158dce0b241ed830281ef13fc3a540f58dd61fdc7a840e98d9e272a070c6ed046e50b206cc7150fc9035e3f783452bf5033638c90fa8187108c95b40b5888e4aca059c7730ede17348c440af8b9a02ba058c0bd2222100430087f10b4649cc32385dd03e902be08791888157009c00e812481474ae405185950b2e33f2054c063065a4f72053ca6f14b500360068e171c1a0b5c70840a3a572028c69640a58a2607fa051d2b90b2633fa03fc07f14e629842c28a6880ff01fc5328a5680ff1644994407d9afe36048c8407b9b563682038c41f15c901b62ea955c80d31b34a45406785720fa41e683ba80b3161c01a4057842a47aa01ac5290846172c2a0403382ea1852016c49b2219008656e85cd0b92342a00fc6f32a05005e439815b02d6367a009d52f002d004619791fa801f282c52283e9144100360068ee905be3aea006c2e505b63ad2005c7c519b50026191875906a9001e0268e7e80071ccc39d84f50d9100060038ddd0042266c0108383001e379400880071bba002c6cb80031bc20544000800d019a02ec00f8009125e378c019867d00d2379c405820f1052004c8ed85ec801300841c1800f1bca001c6ee800b1b2e000c6f08151000202cc00680cd1bd203d41878309001237ec6f38def1bf23d14281867b1be2374c94d968e8043003c6f280071bba002c6cb80031bc20544000800d019a007c0108de906120c346f38deb1bf2083cad780131016433c6ef4021801e379400080071bba00340108deb005a379c33e8de3071a24ba016c0211bd6003c6f28011000e37740058d97000637840a8800d019a007c10780131bbe41ac01680331bc60a8417689a8804300340798df3001e379400880071bba002c6cb80031bc2054400080b3015e033418d85991bf601a4405812f1dc5004e90091c90bae59ba007c011000e37740058d97000637840a88001015e003406680bb016e007c007830b0e120c6418b83111bd237cc6fd8deb1bce0e247ec8fb70026377c1e2920123ee06042eb8de3099659bcb03861f059e19ec6fb84090e2a43ba009c0071bba0034008800b1b2e000c6f08151019a06a2008c00b13d5000e000800d01de37a4185830d1bca37ac0018001001a03bc6f4830d1bd60c246f3830f1bf60c2c6f280b3015e001c6ee800b1b2e00246f7801110165b242ac840d0ace37d405a8df6802300340058d97000e377406680c2801300041868deb0612379c1878dfb061637941c68f4e8003001c6ee800d019a002c6cb800101620044004805923c500460338de90016365c14180131bc90026000800b00ce003407a80111be2378401a8def000e377405d8d970012379408a8521027603dc6fd4011800e377400584e109be0082004c0071bba002c6cb815100ce37a40088001006a37bc00680cd0012378c10491e11bf237ec24880568013001c6ee800b1b2e05440338de90022003406680bb001e56ac405881310ca21e40368de725de00246f5406d902621e440588bb00ce37a40088001006a37bc00680cd1e8a3d3c33d8dfb1bf21d0c19d895b05aa37ac9a788a90fa21acc385401380ce37a4000800b1b2e004cb3d4067800202c40038ddd001a03340058d9701e637cc02cc0592d81004600080b1000e377400680cd017a02ec0058d97070600446f2806701de37840a8887710c1019e00083830022379403384d91bee13f401a8def0162001c6ee800d019a02dc0058d971bd203d4141838f10c215bc8f34067800e3774006800b1b2e37cc8f180f31bc2252c6f44011870600d46f780b1000e377400680cd0016365c0088de300b237cc8f180f31bc237a40a8828f014a3f640c991db10f2083c6fc80671bf655a403881371bed019e00680591be603cc6f491e31bc21d0c273895b1bee5b0c6f54059806a37bc0058d9709b2136c6fb8dfb0d1a019a008c0351bde00340058d9700260044150826b00b237848f184d901d101660058d970aba064a02bc00d019a09d2008c00d017600d46f78df900260824003800b1b2e09c40088de90d1a37ec26d8743135a37cc8f3852313dd00d60038ddd001a002c26b84e509c637cc8f180219bf601c46fb40138412003405d800b1b2e09e413880111bd20a746fc4011801a02ec00780f3075637cc6fd84d70d1a37ba000c011002637940008003871a09e40058d971f4e0ed2000c0071bba002c6cb8157000e377400181350022004c6f2838d001a478c00180a7102621e40038ddd037a377c0088001004237a40058d972396379c0708df88013081481c40038022004c6f28001004237a40038ddd001a03340058d9700ae3f440168003006a00cc7eb8ded1bc60e0c0514001800e377400680cd0176002c6cb800f00fa01ec05480010012379c6ef8069078a202c41490e90265004e0038ddd2cea004c6f1820300b2202c7e5838904b101660098de30016365c019967500d9004e0058d97000e37740ab80591bd259d400880071bba003405d800b1b2e003c03f8013037a07140db8ddf1bee37848f180a710163f2c0558def2d2237ec86987e10706102484488ca815700340038ddd036e37848f181c51bee06f46ef9675016e002c6cb801f015637b42fa84268157014c20b8f98814f0034066800b2cfd004eb3a8013001901fe0038ddd001a) (q (ReplayFast.packedGroup 6 0x168418382bf07921f1c3e683db07be0f8c00982f1057a2eb45cf8ba30d9e17b4ac58bb08b430afc3e385a12b1617c42f986cf07361e8465c45f38f424cb22f8cbdb0d9e2f7a2d0c307057e49d41f187cd07b60f243e383df00260bc415e85f117b6265c3678bdf232a182c1a185a08be30b542f694ad07363d9a2f6c79102da1f1c1e483e9126e22644b487d70dee4f1a183c3e30f9a0f6c1e487c707be004c17882bd0b6a52b418345b58c12039c97342bf8f8e0f7c00980178f42005a15ec5b50daa1b342f68c6f18fe0af46538c2f17b62eb48d0958b193205b415f89368bdb166c65645b58b6a32fc63a825b0b6116d661a8c7517c216c41f4958b232a05b42f28937206a24a22d9cc150d9e30722d8cca90d9e32da2b2c56514f21b3c54045a18f8e1f2c3b487610a3a0332178d0ff05e115e60e981868acb1b543668a7685e3004c1ef87c70b4259a214cca4b0daa293a00bd57b18ed004e3e685652c661f1c85f80130aca1b5c36884a7053232f42c180168533160c14c801785e2181c3e686090bee36fc305834307c60f6c3e387cb077e46ac3b080cd002e44fc2df94791db5005e17886070c1217dc6df860b06861f2c3e38761077e032c19680cd0f8e46ac3e683e307b6578c76d847928f2056400b8dbb13d90bc61f183db0f9a1f1c2dd85b9227e15fc9da92f71db60bc42bc91aa8533160c6428591053217dc64f429987c60f6c3e685bb01cf44fc2bd40138b62039c14c85650da20f7c00984bd0b662b9a009c56507be1f1c3e58443086216d44ba92f70ad20bc48d5909508ee0e5c00995148b6b159436883df254616ce11c93368533159436b86d1053225d465b42998dae539a073c5650dae1b4425387c70f9608c42d9823912ea19e46b9844327720d2407382990ec116ce36b8cbd0aca08c43e585b3254a3d9433884650d261a3c1228431065a545413745b387920f8c3dd86d10aca16c42da85b3197116d65a18b2d15264bdc25e8113042a107c2a4888506ed16ce11887c725ee12f44e282f104e246ac23c8dba8b63159436883df17621b5c3e387cd07b60f8c2cd83df0b4a17dc303860b17663d9476d82f1138a46ac1df84771b7e032a2d2c7cd07b60f8c3e585bb227e16042bd846d0ce1166e30492e70fce16660e989cc8acb0f7c2b2857d8f8e42fa2bacbad14760e8c58a45718ae244fc2dd456facba32b215fc89710824ccc15f45698e2a43b22b2c6db19562eb436d93d08ac72eb49e88caa8ac3084c81790670d21157ea2485be8abb1e2c3c28c08867345fc3cb8c24864f174c19343258db60ce2188c0f106490afe1e98310850b1e3415f40ad850a02b2282c78f2821140e24b96188a031b34ae942e78da60b9a27bc6d52b9913b60e7904889cf17449ea4455804a1152223c4471f41137626e8e4e8727135c87e406d8de601b20b9c39302e503663f780d883130c7c0c444e385aa597a004c0f300111386375912089bf0c847f344db89ea25f226cc27b2501135637087fc89a71f4496d41ed8fe207b2265c5d30b7112f6371867089771b84ae544b98dba491a258c781248112b67cd945289231b84a8e448f8d9e4d12246c7ab237911a636d935888b71b347da44598efa4cea22ac0191ee50b663d682d888a7172c9c24447a54e452a214c5d52a51109e2e384ba882b1754a46417d8c1e05f218cc1250252014492b42d786320b5a208c7f727f5103693681bf1f41102e51f81e515790fd62e384230b2257aa1f9c5c70c590fc619984fd0e9d04ee328813b0d324dfc06143ed889e15da1e2c5e92ac90f06376912a833b178c2df819d25550efe37495f6876b1e1c34d86dd20550ec610590668757183488b43918dfa0a0a1c7d02b0f3e1dd4937438d8a460e2e24490e7090d0d4e1f191ac81ef1b5c07b434f8f02462219fc5db218d0cf627d8738867708e4b0f43398b96507a057c781015d0cde08788088657214c40c4327a4ae51e42dc432589de004213ec27d23710c6e3fb85db27f90c562118529021e3e4a189c6cd28cd0c4608985cd03210c2e333888304d90c261848d6d0e0a35ca184c6fb0dfa35aa183d3c919810bfe6b88d770df235d217cc363021226c2176c2a328fd0b5e272868720150b363679424857f1954382868a857b2aec36a8abe854351f425080cb053b182ca924299860a0bec1ed9066852f1f143d14291893657b2147cd010b2a29aa145c6c90d860ca439d428392561d2a13fd5f90ed109f632290c30c9109d62be80ff294d09b61e5837684c304c46c3425f8a6a3d5a12ec7af1269096e304919484b3087443f837684af1bdc8c542538f06171408888808277161401a4139827604e2111c3a90d4a0e7c50a420f89ae4192103c7570ea61f3a0fdc5712b4d07de1b3836524aa3b6a0f7c10d02222ad20f6c6030e5e1f8a0f5c57b0aee04fc8f641d1952a0f3455541c980ca54820e2c781234d034e6e884af1b9d02167008e78805f034c01780851fe9070e00d8025024d06fe1959106837b02eca0341b7836e07b20dac4b709623c4a0d4c7af1db9064e37d940483130a941384187a1be1f9a0b9c1d70656100a0b8c04f009606ba0b7c2b900d1059e49987750cc9057635d922b0775056696785be82ab1fdc8d9414197c22f6425c8bd282770a246db41399b6e0a1c13d8db8826f17f4a9241358dca) (ReplayFast.packedGroup 6 0x7fa01cc5670071206e02f811d2a3503be077831d06ad20663fb93e6902f041c0a240d381a6366240acdaf02ca3962316c62d1cba397a409c15702a636d2404c76f0eee2022408c529069d203e294825c8adb14a42b6480d8ba20552401c705091d20062e985548fff02740d347d1847a4bda32dc41f24ad0fd61f180970de60c1212ac6db07e9030632d9226816f1b6c328957880c70484ae7405f900609543e880c1016e018c02f962d1001095612a8893131909563ff825490071f4406080b700c6017c4c183571b752006031805f055e04e44c147e18dda55723e8c7e1132e0d6c3e887ffab0625c23fec92324691f863e883a112e11f468db89b88f4b1b3437c874a8f43194434c86648f2f0f6407a47758bb258e23b3c05129691d863bf936a8ebb172481547578f921d1a3a4c69325061a3a3a3c6c30d920ca4ad64743887e16ac3d087c50a9d12d637c84b50e951cfe7958f170d6a3bc239ac4012cad1c661fc80d88e23076c3f184048e1f1e243c28c968e1b1dfc3c08d148abb1e242ae4453948a322463c8cad19762b0c087845281471bb484a407f814601fa272c05d09ca3ff2337c7f12ac10bb65ed8cab073e2c52151ca8915420e7c56040859c0202143868e0284930bb4151866f04120d6c124470d896e39f2385c6f301491c265818b0707d22c7a337c2ed05460114104805f2a7a19bc00b47038c9e073c32246d184da0a2a363c51f08fd0c463f892e30c920c4432246c194820e9c5d946b78f561ebc63346ad8d5a371c3a28dd68d5b1d043a18dc48d571b9c16386c48d533d14362468782ae053c6d146819c5605846d4467d80ea0aca33cc3df046a0e02326cd4d1a9d00e61c9881700710f0e0e983c3139912d625a84a90d7118c69bd916f00d118b61c4924e8c573cc477a86b51e59188e02f80432bdd18860bd860b0b75011e023844c8c3b0d741ad84048c374f7c2e685cb159d17d65c88b9b173a401c5ca45f38be617d450e8587142117d62c48595180d17ce5078bf70b1e300a2f8cd711aee1a646b445ed9a52164c6ac44298ba217e42de40bf939a02fc2ea85032a150c26216842885ff0c2417f44dd89ba420c4c544cd8fee176c28c8769099a039426345a58fde25b22d0c5cb08464f3406144c7899a418c263459b91ee18922bec5fb25c514ae36a8e048a0f1dfc36a81a887b71dfca6c43af89fe1d3a1cbc7250d850d0e0e68186821b2824b2c8adf021a2f1a138cbe5073e2c7a136c7290d8505060a08aaa842f475c87041e7845208dc015414195860fa45504065ab6a07d432440138026168c3e387cd00260f8c75c85f72266191432491e5037a26f2009c0130afa0f6c1f1830707be5402009c7cd00ca16ec2df857d07b60f8c00983df0282079c3d585e5079232845608bb50b921e0c49188f9042e160c7ce8a42842f2ed43c187ab07922b042e4892312c226e42f287cd2346153c20c8051042e24a4a8a8be2842f5454a8641e78f9a16ec2f2857d07c6004c1ef82d503ce328464385931485079e1e48f67178a1eac010893311b23e2c491896111f232845608bb5137626dc5c58c87249218947ce81e7231209b4059854903c214b42958fd30faa00fc1f483eb0a0e56343ff8889042e0eba0a0c7ab0f9a01942dd860b0c0e17941f1801307be1f1c3e583c90efa1e141a1814105ee248c49988f912c23e2c46c8ee10dee0e5c22c862504e2389427e875f190a2ecc55f81130a9209b420f82150cc619e4654439782820d0c2cb8591146909c63be83c90f560f8c1ed8aab0b92248c4b08ee10dee26943c284591c4a09c461a4141868601941f183df0b36160c2cb89fd028243fca1b4141a3461f342a780510b7e106420f83db07c60c1c2dd8dbf0a661df43d5860b0c0e179424580130792248c49c839b12c2231477086f72a2a0e5c13881408b370d0c3c2877d0f561f3403285bb0c16181c2f283e300260f7c1e4859b153626342e4892308b225847128ee117661bdc138459b86861f3403285bb07c60e9c4e987850efa1eac2f280130f8e1f2c1e485c91246116447c89611c4a189477084fd0dee1d7c520434387be0bd69d68baa80cb0f6c1f180650c162732032c3e307b644fc1ef87cd0b7215ec2c0806508360d0c2cf846d08ea04a42be83df163a545411b82b305ea01521cbc57d07be43fc9ec43438afa0f7ca0442718f8e1f2c13842f7958e1734a0140138f8e42fc009401786ce4ef2009c01700260f7cb34401787b60f8c00b860b06861f343e582f7139a16fcac584bf0ce24c7a17bc3db07c6005c3058343072e1f343e387cb0876587c17b84d0872f0e5c98f4343802e182c30387c70f9614541a18515002e181c1ed83e3060e1f1c3e5876920860bd424d92aa881735542c98d2486871da49528342857b07e415e840b0d9e166c51d440b82522ec42058ad91c69166e09489d91c6a079455d4599a77e2a6a1cbc9cd2b150be617886d50ae90bc658d8bb307462902138c3430ec1005e2d283970f9a16e400b83e307b616ec89f8581083601942bd82f100260f7ca8a83950036273417c80c508e2119423a8271025226749dc8599232a15922cccc6f0daa31d21cbc3e307b61f342cc85ba860f1f343e3859a802f0f7c00b85a728110af69aa8c9c802f1f1c1ef8013057a005c3d0833b072d0afe2fb8410857b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfda28ecc430b163112030c06129dd105620a86148a1b147428680ca8803100430287e692d7118c375896b0999296e51e83a7175d293e38b80cd0bfa22d2525c6eb0fee3d62508d2530082027c0508483259a00743574a09a7ae22ac3224a05a4a601042444a018a52508a4f7c5cb159527b621181c493d72da41e68c2e93d3108c25849e78b8a171c66349d996d60f3461849afab2e51124b5c6f71409044e1e98113069d036637087ef0e2a03644d7875e87ef0fdc4b548a1885e22821fbc69b07ee28f41d3835b175d272e2e887ce83a307441e783d516b92716a9a83948ffb173c66245ff90321f2428f85a30c8a1c0c2ff87fc938734bc69e91bf1a1d13ce1d284f3137126f62e58d029373174c0ac49b58d9e2be24d9c0b9299526c637087130ebd0fde1ad83f6935f10041ff8990934311dc8d1499b951e1a9457149978882122402185569323144429180ca930b55bc4b0497187fe032a4b6c7cb1c1d239e36e80ae91072c7c3528cac90ff1bac26647fd8fee21fc06590750ec518de09189908ad71fdc3e486370ebd0fde1fb93d288c71fdc37593f888a7575c2a842bb8fee4b6429282bb2b690fde4af899712da239c1358e650a3e0d6ca4a846301460fdc5d88bcb169a114c5d489fd0ad64f8c4c58a9b015e2e9a2b5c96d176e2ea428f949504d6118c22987f7116a22042f28775174e14a42b544538b06114c4c587fd13fe163c5df47fd8b0e165450040a38692028a147c28f0b0e163c53144538bba220441643f7932e09ac231896d11ce147c9f987f71cca1e643be898507ce25c4b1582af0692220c45b82150eea0fdc0ed94e51d66595418d935324ca114c5bd87c90b861ff24c2c99712da239c1ad851f27e61fdc1358e650f320d8c1b38395112e051403981cb03b20abc3ba831b26a6499410a85c326464f441d393892cd211a451a44638e3a118c34a4977a59a032a473c9a112ee266c1ad8bab27e627f45d48f1d174e17a44738a9b1f3a23dc7a489849337266c4d0c9a1074e28da4d0d38d12ee4eb49f9836f132e09ac73287990efa145c1d39389146a1b3c47389d313420d8c85849ad8916132a4c2c26b1309266e1ad8bb692ef265c4cd896d92da25dc7d08401116e58aa4cdc35b04d626b41358799074e540451c899b146d26b65d48bab13362eda4d5c69b196103062e680c0935354eca6849a5ab2e120a4d0c5c9035225844c2c9850a09267e3d786531d0d24de3d78936933714a42f4858b0ad5239e2f088970882460a2b5c7850d261a4422786f70ad6239c77040c18a5203024cbc35b12d61a84360499384d625dc15745778bee15da4c8c11b005502be29480ae930f19bc0f688350bf6261c9718883002201d4b15498d8ba20c424c5c5a90633468c0818318930f17ecaaa92e3080221da4c2c6f70d21260ea1990229303171c2e28cc492ff1b5c171497d8f5638224bdc7ab0f5a358a4bccca7236a32b24bbd3f312e301cc44b496d88c61cbc9c1496b86b6145a4afc26b2931256e0f382aa92b304040934957a3aa1d2a19bc595066d2536375907884fb176413e494b8b3a46e213ed2330b3a09f24a2c5f70af524de1e694289257128c361492982424b7248ac0970bc606b2489c6eb1eb1244615c848e91ff0fa47a4888f125217941de816d074923d615c819281cf3ae42fb80e691e71bec42448f183ba032a476c7270e52032a278c727250e13c4361421384260b4203ec08300f923ae1f0917091d30ae49a648d392022464a02417d8fe205f42fd806491a317643f891a32b1217ec9cf48cfa62a157a466c341068e032a3f4c7e9039a4b1a465c7250fd5034e05e80c703e90216042815701a6367425484b71b35232624d94d687e30fc4729466f87fe19ba425c3e3109506aea9a81aa918b02e442c48c1aa6206aa40fc2ab103e0aba45dc6f310912186294886087f749b430283fa9173039404f405f80be4cfa0f3c05f03cd005e02f80168543017c150427f80be09fa45bc05f27ed07de02f81f6916b017c54e41eb80be07aa066c05f0199001e02f80069167017c71740db80be036a008c05f002122c602f95ba915b017c8be48ab80be555a453c05f2abd229602f947c9147017c73f424780be091a450c05f2a090fee02f83fa8a37017c28d489f80be542a44ec05f2a31142e02f850a912f017ca8a489380be41ba446c05f281d222e02f935a9113017c92a488780be4202442c05f23f1220e02f91fc9103017c8bd487f80be45aa43ec05f22a921ee02f8e4890f3017c7b5423380be08ca065c05f019521de02f8f4c8057017c01548758dda111a439c5dd07ba45640aa91a490e30fe4888486b812a0c0a434c6f32ab9219e2fd919490cb1c5409a486380be4b8c200851a90c319443c98ba08617087418546618ca60ae40ae465983a6100a060c0c10cb21984258485f8d421efc21188510ee21dcc91f92f890a7172c21182550ee21dcc91f92b690a30c9499a44d586be03647c384d4909b1654057484b8de6025c1814849900e1b54740874c908f09acaee4845812e06ba420c6f714b120fe0eb8186907b1c94a3d83969077017ca6b84a326b520e602f9055005520de1b5835d02490c4602f85fb062220d62fd91d89067175486a45a58dc21692418c1311b1120be37387ce905718242bd48238e4a4c44362481d8dd6) (ReplayFast.packedGroup 6 0x3c1d08bd717a601645ea41058e3a0412173c5a3154d088e1fb82232a0d09c615183f7004609c44e482e6954f11943cd479d8476227a3cdc361294d0b9e3ce82a304e20b9c3cd86e91db6229c218845493db2cdc4b58aa72cb5220e1f08381023a227a3cdc2a300460fdc3cd886f14d91e6e151802307ee2a944f682a300463acc1738b7b0efa254446e893b111e3d243cd8b3f04e20fdc441823b113e118434786f70fae596c2b78abda3e22a9c5eb850517b12a9e1f48bcf00b230aa441c3f7110527b6151802307ee27b4552c86f17c927b61518b3f08ca1a3c37b877d05ce2dec0118eb31272241c49d8f490f360fdc44182150fae15bc151802307ee47c44378bd31d122f7a441cb7b00463acc1f0838110de042c5ed8bd313da2f52138c2a300460fdc60182a300462c941388edb1eca10c4123427187ee220c13849918d2a1d8c134899085cf0a8c3759379088e0b9a54ac465152a2a66216843d113d2a5628a86eb2ca6120c245944726410b9e01183f710de0b9c536cbcd079a2d42437c3a1147228fc5228a2113e639ec51a42e780463acc28a83f70efa2d4c49c886f05cd265e216846109050b9e5a986eb17b62f345ef8b51057203a499286f709161d8c91c833328c109c61738271073e2a645878b19162639ec57942e78efa2c145788e0716010a8e59f82e70b860a8c54a8a6d0a3e1fdc2d48775132e1c0c0fa8075160d29b61738b3f0b862a545369438953b2a9c2e485cf17d12a5e54b8adf0b962b4254bc5cd0b9e333a54ac2e707ee2a2e4cd83a113a6173451a499b954217345ea46a596562fe42e48aa485470b9c2e18b3f054651a45368b45286a1a944cd85c90b8e2a2a4cdd4350d4a266c2e78b2294db1bac28a843909a22014241846110020bb6091889e85470b9c1fb82a326f229b2151c2e707ee1e6415182ed0b9a1a945874a8d8b9a172c5644a6d953a0e7c54642e785ce3b6c2218b3f136b10c444f42e787ee26d4173926d1f42076c38d92cd139229b41d580ca939349b47d081db0e361034201869506424cf4a4a42e987422a82173cb3f05d20b9c54b8b3f07ee1df455e8a9515422b0c3d6893b111e019c1ae8aaa85cf2cfc1748b3f06ba0b9a4b5cbf716c50b9e75982e70a3e0fdc3be896b074229141d0877d059a24ec4478c1c92d70b3449c886f127624645e68bdb17be2d4432982b912d60d2c5e986f7010648dc3b142e986ba0742173cb3f06ba074475982e70f3a0fdc3be82cd1276223c48c82e9074228fc4f98c0914890ba61668bcd17b22f6c5ef8b510ca60ae435d86f70ec613f44e48a0a85cf2cfc1ae81d107ee2cfc1ae8eb306661df416682e7127624e4447886f180e301417483a1183b28fc4f98c0980ce2882174c2cd17b60ba45a84c078efa3acc166893910de15bcb2d800f07420ba65e68bdf0ca60ae48cc82e90916020c85a8bd296a7301c5a986cf16a9301e36986dd18250b9e1fb835d0efa0b9c6028c07074228d451c8a3f13e639ec5104c07979a2f7c7038b50980b30e45b98e0719750b9e3be83f706ba3acc166893910de0ccc3ce856f2cb6003c1d08bcd17aa2f7c08782e70cc607125fbcc2900ce320a5e7cc2700ce31ca060c0c118550b36166941b194d220e5e78882936b2cfc1fb89b50e363e8493681db2be21a424dacb3f06ba07444da4b458a3e16a43ba85d92346265c82f8b07890e072424449b591062c1c5a283f70f321df417686a5136a24ec4478bf71605300e38d840d0d212fdeaea8af305722c624dac6dd13692f3e1fb95130d4a15ba583cb0115330e7c5834a97952e2a62580c3f716021a945e74aa79546171c5534bcb9f4249b40ed851f07f64e7257acf6f23d52a7654e8be70b9e2a9254ec5cd0b962a8a546ca8d0b9a2a724dac9b515e92bc61fb8b530d4a2bc2502d08f14092d163d587ad168a25ea582c3f718261a945824bc7acca08d41a48f34977f1e243c58c04966b020c59a4ba1874228f213ec5f704f92e5e38e80ca935b17944d64b6b9372468a5a6cb4d17c12d1e2fd8b46969b0e845204b4787864b8a5a1c3a116052cfe1fb927e9677075430a4b3796d2329c0338c2e966b043c0004b3382ea17ec0c34b3196de0f3461a4b2d847a587a089c5cd02252b362e685cb159915063bb854096571734a064b278fee2532592c3f7265d2c865d585c717492c6e069864695ff02f41aa4afba7820ab255ac7f10802112c49e8ab501952be619182b0886b10d4a47422d86ce4fcc1164af787962c1a025c04b009e06c2573c9e50d3e28f2571c7af0f5a30ca56ec0a70d3a2b2a058c7f12222418420083ff10ee02c439b4ab5916e14948d5444b87fe1c8caba4437886e112a302c6090b710fde1ad8ab50c0a1a741fb8bae8c0b0d6c3024ad9aa9616ea302c60517662ad61d38ad907ee1a7451e43f7956a51941fb4a71958e168c2bb813f8dde229c09f89448aef44cc9da857694bf29c42e28a5e93cf279c66a85cb1a092b66302938a959f2b3c68485c719952b3e2e28cd8959757fc684859714bd2b1e37192f7097a0d9caf1944111660d8c3a3422d847e08b40154ab586b64f4a546cb210b9e2a3254ec5cb15152a4e3e6855495232cdc2e28b26951f2cec2e28b2a950302ec06485268897112c44b4a77a7222e9a537c5a329390336066876294cb009c22a460583ee)) (q (ReplayFast.packedGroup 6 0x21342f98aa32cb62d549a48b5a954704145ef855d0f3217cc3cf894112362f945e688f517b521364268a0d874228fa426c55d020a1df4a25879f128224fc4488f49159a25e42808c970ca6203c61c4607915221342328ad10c0e521a454c35d109a0f841768a0d1546170c60688a9180a2c02454c7990b5e041403f82cf1dee22a42e2924291532d8c64182b918510b3e4548bbf059d2a8e5c6810515461774606d0c70dea2fb6289834295471e6403f85af1b2a2a8a556c3a1146928362eb89ee92af2fb451a45018f161e7c4a388071282246ca13865326921beca33850107d2255a426c35d109927be23289ee909b0bb4545884c86871fc42fd955506864b8a4bcc56f12f121365568eb3109a0bb45c681050f3228342898bfb17be30342ae85f320553036082877d1aae107ca6c8bda97f71df4759893b111e0e845838a44941b2e345568eb305da04143cc8a0d0b062a9ca724aad909a0bb45c681050f322ab45fd85130bb6449ca4194e520552ab608287af0ede1ddc3d68aad18920cdc5154bfb820a1e6450682e729c921361768b8d05ee2134552c77d1d66248c4a0810510de283c92f8aa49553520c815484d85da2e34082877d15c6248c4a0884d15462aa42c192e895531df44918941020a1e7c8ef87730f1608545ea918902160c1c1c04aa38efa248c4a0879900fe520c3cf484dacc621343cf4a0d8efa24cc482892312821e7c3b887730f1621345ea80c3231228340878aa2909b1e2c3b98bfb142a213455442ed84e20bb254ec23324ad0bb61ae82ed143308cc98042ed86b604145718a19171a2a34a41902b0b8650e421c88010a060bb250cc35b171a160c32d85831f3e2864546836894331df46088a9d2b6230342cb8a1898231df41d094392b6228fa604c3cb1861301e0119666975b4d7c60a4b85a5162eb25a1c5a327e90ff61fe8c2e967f4e645d949e3aa920cf4a2a46a780462cc21fec3cf1575041659f83f7020a1a9c5c283fd1686278a1fec9b507ee04143508b8517b50da61b483fc95af178456b4c058f3a2ff6230842d2b812e160828b8517f92ffe3f885fb232656240ba818697fb1a849af4bf78d3a1a846524bed8b22530a5c2cb3f136a041435394c480cf347c6938b8500ce312a34dcd670d3635ba5f4c5a912512f9e0d794f900bd2c6e3048ad08e6310b43ce43598bf607b43f891d90e6222d2179c2f306b1143e2d1860115b6143c58d4b6b887e52fa4d5c9ab19510c9e2fb9133064e2c6c2524105820a0fdc5f083a1020a2902546c59f154d139e2d492571f3e139c5b5842f094929f653e8a78936b2a344da94be9783107c0e24bbf8e621a42566c96b19112a3611f94b0942742cc2d18465294d283e50985910b2e283a4f7c60921e216ea287c50f151a2b6a4d7c9af2c7627ba39ccacd0e712d4e23290f10b812b6e888917920c12a3629084652222180483085a3218a15fa39ccccb0b9e2b6a291c4ef0e71144628885231519155e220804f0aad2c96092802b085e1552111c349164904160828b3f2bca088c0828b53167e2eee1a482352cca40bc15548b188ca22c25dcc5612cc92d4e1ae8b3e968b075c3f34b3788e6092434a4b2b890e1224230844c964b1bb49e149978a2a265a546c59f0c262a32591cdb30561184e06591130c2615ea151c6552459041608286e907ee0a8c54a927e877f0d341df4a8d8fde577c45695748ffb536c64c4647853a18240c342bb951a1ff2008c51f0c02184483085a322220aec008864696331dcc3c5878717fa2fb4a118c10960b1e1c5df4a13942616545fc4ae794ca229a56bc12128392b563758515061126f64c089bd19a52b2634d95b8952b08f43394a4b9902165451e47fd8ffa2b524d7d63b15ad0416082899187ee264434d937293230fdc5d08bdc8d3f545c96644558dd6145487f85df087226bc85a42a3820a0fdc151869f16862b9a151cb17073e2f72082c2a3020a09c459f42ad879a30b2138c06304671104217889e820b0fdc082962f04662f2c1114233820a49b422386eb04e20eac1fb8b010546008c7d081db0e3608cc45b840d0ec62644230847308aa0ab44468a4a84670414b178222820b0a8c1fb81050dd208cc564919a846704147b28edb08620a8c9bc827107ee2c0422a823314970e6c5dc8bc10b962eea082c27105460fdc54a8b3f149604142ffcb051489041659f835d05462a541118b3f1496147ca4a83f7054609c42e185ff0aba1fdc28f8105116a1794582800f1eda25844488b07983a282a582c3a115bf2f542e58bd2957b172c63745ff8fee4f5c2ff871d11012a5615183f700462a9454a83f704e22c04151802310dd2a5655e822315be0a8c28a8785004609c41fb879910de2f6c5828a950b5e1e74216846108fd1e763ce8882952b526c37b87d712c2246c54a4b05981a17145ff4adf85460fdc011827110de2f642e291f0957b0fdc138879915bd27b666e965b0ade2af43e989ed16032f642e385c517cd2bc665185c519112b7e9ec85c528d52b4614e953b28a9254e34a93b50b7109c613889530e3620d24a9c2a304e217743fb83f712a61ba43e78ac987c249fa4f6c9ed1f35254e1fb82a304e22cfc1118a4b05ce147ca4a87f706ba041445a85e512a629b41d08a21079a27ca4a9ceb316f61df449988d900b2254c60240598ade) (q (ReplayFast.packedGroup 6 0x4dcc38e865f03020b9c1ae835b046a0b54044855900b20dbc0828465293653c437b828f17721f6c1db89410f3e1e2c5a68bd510be2f4a1dbc2790cf6240c48d92671e864c84a02803f0826081410f884f10aa22bc7e583d708ae3f541db83b31db23a3c78782690cb11f6e0828c9d1906214c639471d8fb6197e1ae805910b60d6c43642e781120d6c173408980b20414044835d03a21f741ad880f0b064264a25455d87420ff64e983d513e5080655083d516a102262ae805907921e6411a835d011201fc8b8871c81130d6caf1937307fa15743cc8059046a0d6c1ae886f0b5e0414a41879f127e1ed43be80890ee6197ca714089820a0d6ca41879f1282240c11a836f04f2324463d8f43064a31ac14782010111197e32987fa87fb0164af1823506b60d74437810529060ff4195865e90df0f248b8885b10db0e84435cbcd079e2a8242dc9d3079e288240fcab9079e30b240ed2df18551e5e64e8c83237e32422aec059020a15741ae87dd06b61e5c407c7bf29061e7c4a088d7101e27aca5f841f113a20741e68c291c5230aa40ecb631c522d92407d4830f3e24fc4a081d10f6a1df45728653083e018c40783cd18521fec615480f8efa2d8c5b2880f16b91fee29487fa8fbb2db41e68c328f2f1e642c1871d1252539238ec71d079e4b7c2c789d28e3b28842c78c2a8cbf197c42892e08abb0d74051855d06b615e232fcc27079e2aca2aec35d06b6578c38e944b0656157402c8279020a1e7c49f8f490f2e1f7432f8c8510a231d232fc7bd103a214432f481d8f7a32242808bd48f2f04142ae879727c221449af8c128fbb25e45d6471d8e3a1f6e11a88ea8f2f29341d08bee8e3b0d6c2ae835d2bc6016413c810507fa1dcc50c92e101463d1ca25832b10a21c723b9ca3f07422f7a38ec7bd0cbf31e42808bd289e709a41a082a880b30d7402c408f8de6023caf9446b8baa27ba195c6f3046a0f7c33c835f051e440404a812d860a04b4181428f90960fd4096c34105a502fe8f4879e815326e425280c7025a13ca02cc0a9051e016411a80be8113129c16a8181012e389c01b832b01110166054828f06b608d4af181050efa19e4571810b06c22ee4678841100b2119413a868f0b06278c235902b0ee61e2c8c48bd488d7170c4f74059851e578c5dc8cf106b62b8c054810500b211ac437898d16020e842ffca390b8a28d2235c059051e0d6c33c95872bc62ee4678856115c602a40828799080a22f42e18a8b08d601fc5808e83070e3c8a235c235082219e41ad95e30f3a0474230868f0d26148c19e8b2b0c8a4a7c3e1961680b30a3c5dc8ae3015201642c1828f2bc633c41ad810515521e642d7835b15160d6c5ff4059851e578c5dc8cf106b62b8c054805911791046134840d86820aaa02cc10506b615742c1879f127e3d244a088d72bc617fc54580590f3a1f5c1fdc46127c90bb65a3958885d7014422640bf8cf2158405f884b03bb007488040bf8de60f7c2b0886b113d02a61478799015202fcb1481dd17721fe20eec5df10d102fe147823507be0bb43769665069240bc8b88afa81530a3c11a836106b60bac0a3887505da177c43484390aaa1fc4031812303f2158444f80bf218211841a3868f0d26107405487db0fba0772176c28f0466018caf18cf106b60d84175810515c62a74980858328722aa2175c4650b3e529a147c9b506b60a3a167c56f0dba596a147c2ed059e216c175879707f610345bd855d051e22f4a25841110e64f6a208cabd18fd0a3e08287ab0f5a52e44bd828f10a233d2206c2cf05da216c20842eb90b60bb416787f7020a10445e5846b0a32118c4a6949528961bdc38e8333081a0bac7a585e5116a2a2a175c1050a32512c656855d0f3e250448d886d0f761df440f8c8916e6107c29b881d09c2020424582eb2642197c12e8c6088d73acc5bd88bd0aba0414a25879f128222442ff846b15bd22f6082886fa8962aa2235c96b0b9611aa208c7f708ca168c28f847f090e284c03a86eb0bb61044381887890b70d74167836905d9207e082855d195a2b9465d446b979e2d821b4cbe906d11036759810513910da63fb84e6859f0da4167840d00462a2a206c2cf06d20bb4082879905ee103403f85af18061574202879f1e46250449f889111ae3d2460289ec881b3004206846a8e2347c4644446b98020414232846b0dd61454184879c88d7337456885e50d1e1bdc7a5440d90de283a167c2ed06d20d7413c867b020a1e6440f8c110e361fbc7d0926d1802103416787110d2a100c30685af1dbe3bdc23094951e8258c47ea84a508d6216c79d8f2f117a104c4aa481f8f3201fcb3189f918021b74552436986ba0bb41b485c304e250e428186eb0872145485a880109a25254249811b0c6e3ea4132881e93930b34554436986ba303417689c9020a1df47598c110b060da45df893917f6241c5ef865b24cd27261ae89c8981b0bb45ad8c0d06ba3046166810517f611645f24c0d86ba300638d840d29c12efe2c18f9f16f52d6e2c18aa685db0d6c176406780ce3002176c2ed16992d5664f85c519092b361f083809547354c2e28d22903f223440f48a98f3a10cc03145798fe217ecac4857925c5213631b888d0701181e1af80b58c6e02d444f45f38b06193c03f42ed86b60d7445482ed171a09e408287990c0e) (ReplayFast.packedGroup 6 0x463b9801114160044038859517aa016403885970b1e00442c18bd717b2252c87f842f064d016603885950022160c5ea909924fd00461b483a101120edc03889f3146a255c4e983fd0da617343cc807129ca49fc12a835d00b22fec008850e86d3022403885830f32539493f82550f3a007444e4089811249fc5b5825481130e841db80710b06041451d83d70112252c8a795d92466107c522926712020e6c44789fd160e426441b408987ae0edc1d089f300e2160c93f8255213202244e98a3d06d2173c7cf8a3286d349fc16c8b4d06ba0da21ebc3b7074227cc0388583020a28e42c58a3721fe28cc2e38cc313fa42641fe865b07b50ede93f83b7136a09521dbc071076e0e841f8895724fe1e643be89d329ca28d451d85cd0d9e09541eb80a306ba292c5a6850f14421be4afa8a4488af17242e68a5687e30fc493f80710b0608cc8dc43f1874249fc0388a390b1628dc45e8254876f1e64038858324fe4264a7282550cf2047444e4071876e282c1db807107522c0a1dbc07104a90c4e8e280ef87ea03bc42541efa6ae07bc51a430f9ca6228c00f4255873e5312038c07104aa2f7a13ec3f107e90956038831304aa49fc02c835d0ab909561db8255061e0c4c13e845700e2041493f80590efa2a841008bd317ba586c4a0926a88af1ba4a2087f70a32176c22484cd164e118c21a8827069a13d40158621019509f60388313061e1fdc12a87ad076e49fc02c8b5117b608045ee83b504fa266a189c10500e221cc93f8059076e004c11a83130de22f745f0937b0d9a1be43188947056a201c92882fc862701c4439927f00b20edc082845700262f6c5ee8be10ca61e1c9bd86f915ca25044a388491236201c37984b517a50c3e12a8071020a0c3c93f80590f5a2d445ec8aa104022f7436985c928ad0c3e93f95e510e649fc02c83b7002601c412a8279020a115c16a8be117b22f745ed8aa10df24dec2e489471292201c42488fd0de60c3a12ac071076e49fc02c825510420c4c98b855d96a22f845ee880317990c4e41083b724fe095402c807104f2041416a855d29fa251c49f88071e9226544cc8be106262f92410c2550bba49fc1f087f7247601c41db927f04aa1fdc8b38bd500b22f743c38bdb020a21444898bd284ab49fc02c87ad00e20414410894d04aa008c5ab8a6d17b22f545ee8787025d09564a6882100e249fc02c8105046a26d45f08bdd0f0e18c412a82b510950c3e505899513322f845ec830f17a5253693f875d00e221cc0118a6d104249fc02c87ad16a22f645ea8bdd17b617141da4873a4fe01645e3425597b22f545ed825517a5208693f8ad7076d0c4e36686fb06264d24a3b88210e9501c60388a0c8e9f33242e38d06861f4c2427f80f707e606ec3a7958d061e21ca3aec23d1ec915763f8860115b6031c2ae407180e226d493f455d86ba061a280c9f3074e2d22038d35f020a1e2c3ae879f128225ec4a68b8d00e21eb41db827924fe01642ae89552b66140455f49558f5a25524bdd35f129a46943ae927f00b20e845d08b4d13e62884401c2b90c611d769af8803129a01c41db81050eb924a63fb869f0b46147c9eb880f8e0607d23aec6cf0a661d741d08a8b07fa1164522475d8d9e1eb43c583a1101e0ff4008875c90074d7c038894d24fe0164494878b234a0e845d089f31442291400782b9100524a64bc935f0f1604141d0892892f31fbc489496b96c20f34613494da6be01c4082927f129a1b3c299878b0efa1e7c4a083a11516203c1ae81a9144114062808ac292ab0414ad9812f0a1e2ae24a6d27f00e208d43c5810507420d741af828f1253214451947e18fde1f82038c071155923be2ee902880e349fc47787ad0f160edc08282cd07424d7c494880f07fa1d74038894a8ebb1d7451c492980e2018a477c3b7117b19e4091859f113b1e6c43ac45f113d12ae90984ab0f4921ce0f48fae876f0edc5ef83b7141921be18f827690db1ba47ae43b7a9060edc082879f1282520c3d6877d24fe02244368bd517ae2f742948655126921b63d6877d17420e8432a8a35146e14a449a47ff82924734ac380b903961ffa42ac107028d214e8478a10876f0edc58281050f3e25044a1885324fe2dac5ef927f04e2203c3be87ad04e2240c5ed86cf24ce107c1ae886b126617249808bd890a70edc58281050f3e250c4a0877d24fe0e8451f885316d64d7a429c7ad04e2274c48186cf24ce107c1ae885b126617249808a388e0f1954383958487831fbc1e0480f85d2274a3fdd3a519311f6e60393e28f431e0cabb476b8b22214a19cc789067109661e88258841f0354107471d913a018a386c6d50f4115a63f785688cbf1eb45d845038baa140a276c0f109d910063f884008cb31df438645b38daa4b2a1a5c7ad0695059e3bf81668523175414840b38ed602ca097c5c5025d07060e088ee833b1f2c0ce40e98f5a03a2017c4af005d026e373809a875b09ec1d644698b9611a2123c2471105115e2d986d50d9a304a1dbc05924fd0b9e55081e517b10b76028910080b301643cc83d705ce0b742c1835d03a242644fc8413079a164461642dd86b601641eb82e70cbe008c3ee8089020a119416e89b513d50b76536878b0f3e25040c0855906de509c9f2891b076e0b74a02441396c60f3461443d781120d6c5ad835b2bc6)))) (q (q (ReplayFast.packedGroup 6 0x52fc024807311fe038415982af068209dc27594af0f4e1e8c16995870b061f0c3e284f106060ad42af829109b62b1490680c10532003c42d895d0fa60eec44c87c1103b1dfc3fd8d8a8fa7289c5188a2512c6288a060c40503f2204c5a381410ade20c406092e1103a21ac1e788df026230e440f87d31cb503065be81410182287a418c1f90f561ebcac78c9710622f42060c77f02822b14491893b11f2223c54e80c11593325c0578c8881831dfcaea8791018230a254ec141153a563c60783f317e92a765eb80af28b62fe250fcc93143e1eac3d78c64943f02bc64244eb85660d1c3fc8a9d090a12242758a1e953b1fe42d784650d1e120c2778a1f80da149a50bc6a1169925760fc87ab2b1e363247fc073297e0d7420281f905660abc18f827710d2561c47f807b0f4e003c03f8ec11e063a7479186630ff523fe03982b30b5e1e8c8db87c5143d21a6232868f0012120a431c95d148902ce40480b28eb715bc56496608d7f1014561965b0ade56e436e86511655153611988008a9710140fc801116ce59845a3434589461072079c23301e60df440042fb880a003c5bc40f3953a0d7c1ae83810b5216ac2cf854d0a96561ca5f80f305f60d24376966505564f0c31b902f093242d217dd4bf03f2160c1ae84050ff2557443486e700225984a1d8339168e2b0c8a38475068a40bc94f82fa868b00443498b8886732a145398a69150e583419c83c481e70e042a5834508fa1d6c15980f3142d0d161ae81d10702167c2d485ab0a9615342c1840506be042c1a2880508ea1afc9c78b8f1eaa4a7c3b186f7065a09dc70a80111d662dec431943b0c6e10742458bad0efe296449d8d7518be23fc60f4bad83f21fec6a18d691a66362c9db4b8f8702561c1af810b06ba1a4c1559537040e2e3c37086c4971f07e4202801116f62d9c4318ac3171332ccace8caa8d7f0d1423a83810b3e16a42a5854d0b561fe43e78b8914360d7c06280c70c6e09dc20e869d0d7e521a5c4c3810a9616a42cf82ab143f2bdc50dd13914310d161c0854d06be0d1405d863709060abc2308276868b0e042a6835f06c2285c24182af05660d1413b84611099285e15782b3063e0d5250aca1b142e28548038a1e9707477c5a64a799a42381c626429985321b5c36d8a7896fb1b5436d8bf119f20fa461e49578396255a5bcd0770306274a042c08518ed05ae0b58e7102ae37220b5c15b02d636a25bbc6c904da0b2a169c35d06be08d427987a305a61f0c1814b739b92059474e4b6d9f820df457b82b296cf0044a1d8b5d8022003c4fd8a2f14f62a0c3bf8e0696b73a640a98e6a96af39bc0a98e9a8eb71d6c1594863a87607e4b2d950d10c52d2605d8276968f2d1c0b281531b512d1e72881571b612cde1ae889f02662aca595c77f275d06160c289d296330d74248841b0f352c1e53d935f1429124637084910d852bf61c48a0a95f7009c2e984a30abd2bde06280b906a90ba61748ac095c310140fc800f1d42563c52087fb200e28f256fc3552c011d1674a8ea30e8a3a6a561ce7502a63a8255fca6914e6298453d8a7f14a204ec5424abd894626e218acb9b062a2a1255cc72b1f1d2ace526889e955b248c4b091b5135e35442f48d369553140c0154a978dfa351a34ec4610d1d1a6e34d869d0d423572001c2cb00050c5667b8d2515da359418a8d38935f45fc7e947399a7633ec6b48d29062a2bba15dc2bb0e7226bc8038a96954b168c44e4a57854e0e2a151cb910546316a1c8c78d0721293624c910c949711ec1584a19a91216ea509c07511da2cda508ca7f1a36164c6a5440b88162a12507c4a12281218e577886319f60f5403e4a0d8f8a1f0c402847d08f613424f7c9ef0db21b5c36a8b7893df27bc5c786df19c527be36d86dd16f927b636c86dd1ac9127eacb8419093e149c23f49e1973635cc6318d551842349473d8d7693bb13bc90649d185f60c1437393509393220c120889e933730ec5f58ce116f239ec6734995971e26546a049999816314c69f8b89248a35124cacc151ace344c6af8e7b18b125ee233836106be21320e4c9130391255e1b0814292ab1b843b4494d9226106444f44cf8bbe133a152c2a50d25205647682690d86127c065400380061b12194c3290595130626093ba871320541c483851ce120567318ece9027204c40a4949a2020e024a1c9d113c252ac4ee491380a2014c1c042838df60a0a45ec9df143a57d4517434b85720d2a439cc4705722e0a431ca871ab20794577483794d234b40f28ae08cef0ae45c342438cee090c16ec2dd0701208608788038d3219442d045778b4615da3b9c51f0fee20b4381912487f31804431417f880217441fc85fb106a16e427a84a52b12009c0bf43f987f215f23a7c9031236499ca5e932080b3016420c85be863b0fd4425831d26a1191e3c38789191d181630292e70b1f125c0bb802a816702cc815458b98da108c63e455d8f12162c815454792ae165c2ca8c7c8a1f2bdc57e44cda926191a12fc77d04be40aa25ac5c517b10fc658c902a87b71d3c2e585c519ad0f5e4a089431206059a1dbc6650ef2151a1cdc58710a1022620f8088871b1bc445343698fb640aa193d02b064e31a42e38c7c864f1df4491812f0b9631b2156c5cb16ed095605e838c8113085413e4071855a2d9a02cd5270749) (q (ReplayFast.packedGroup 6 0x539420283890c422f8a18ac0f300ce033410a823d07fa182c32c81d10b060c54310824908ea1adc49189610c7e1a9437b86950d364d0c69a8ae9015e346a34dcd391a4a02bc576463f9a7634a40578aee862b07440338215047a0334079805d045608ec1fe84050c16160c31086b70cb220cc0ef81bd12ae190431f86330c723d8c86a83150d361a9439c8b9c8d4b45fc704469b8d5a05840ab88392ba238aa310c3a111be2d32305c23b047a2cdc4f745f19e463be47678f1b015a3c322bdc8330c8205aa1fec1d10282596c2b796610dba539418f87b30b9a47c4564431fa3be287a066c0f300ce08f411d822b042a101402e85a3020e2a9c066831f07ab004439982ff1e4a056c73b431f9d7217442fb91390c4220e20ffc69b0be1033632c81d10282596c2b796612b721d6c36e87872382241c1d08a8b12722f543bb833680cf101402e80f307020d7c16e894900e6019c00780cd05660abca9b8af7063e09dc43b84830d1a4f6c148801103672a0c5178a8513f6471c54340cd819a019c00780f305ba52fc32c894900e60e04024835f03a201745ae80c113de0acc157953715ee0c7c89c827710ee120c34686c50f9216ec2f289af14890336079894900e60e0402e85a316da2512033c0f3129201cc068838105ba52fc202805d00ce561c0668b4681a306f47b182b2819b07440a0965b0ade598436e82b3055e2bdc18f88771ec6122440985830d42287a060c5130dca07fa033c94900e60d7c1c085a316da2a9c03d81bd1ec6580202ec35d00ba0334060823b046a08ac0798067052e0d843d191b70f86182c0688aa91589034611e8235171a08ac1b08405001e11444ae83fd047607e449187c112c22264554855f113e41dc9da849d290e28ec068816d077a28b451589f105b228a2068c5bb030617944a189da80cf030411d80f3220101761ae86a507aa0334a5780c1047608f411a822b042a07e40798279080a0b441be829706c21e9c8db81470e66019c4ce880500ea0a9c124847508fa2d6c5ab855f0662135c44f849d019606cc02e814f02be394202ec05d000238dc7218e392d2a0342260c5bb0b821f24260937d240d11460fc881c80cf0bdc2b7877f08a22e3475981d10af61f0464988990b12019a352c35d019a030411d82350f461f0c305c89f09461d1a2bdc1d12cb615bcadc88310dba194434c8b2a88a30744b2d856f0dba0bdc0a0856f2b7220c43288b2b0d32287a1eac0cd295e03040fc87a706fa0d840a3881f133903361ae80cc85f70f545604255932224c2107c423190d033610780c1047a03cc11d823503f210140e886a508a2003c58387d311ce28442f2825500ea0a9c12482fb019a2bf403f85470afe29cc2398e9e819b11f406642fb880a182c44e807f15f9095607980c1046a08f4107840503a21a94228800f160e28442f2823b11ce07e417d8759227215ec03f825501320612508c65910c627e436e854700422874a6f8a868eb30bec07980c1046a08f411d8451041e1f4c37086a50456031406382cb164622741c587590d890bee07980c1046a08f411d845111ce182c89c82fa90c7290c4c888628c1716bc305889f08be1602305c60b0b5d239ea9882fa88a31a940608235080a08f4079823b03f22894419824908a2239c173889d00fd239e20281f901e6030411a823d0d4a289411d883308a220142d7847508f6289a419cb4708a354c4228837d0172026427546a5841e030411e8235045603cc35287d31c2a0b2c7aa91f7018a53a450982b08d4b030411a81d1080a08ec11e81f901e61a940838aa700f601fc12482e707122f545508b5117ae15bc41888e68d4b030407985af08ca1a9412486928d4b11940608235080a083c11d81f906fa2674347889f2a621c4c4cb801120ee5984275420f86ba083a053c595014e598c2cb8acb200e3432169c1e51941083e060823d042a0b4c583820f06732b8419c8a7f0d322a1219cc6a114f90bee3e981f906fa2cdc17d420f81e6030411a823d05a61f4c583800f080a1fe41078aa700fe3c8c4198a41158a1a8419c420f8d4a03cc06082d3041e16ba352c0c104761a9408347d3802200845ae420f88ca08ec11a81f906c20df481386930d1e09a44f18b372b520bea06acf0f1d42372c73a80d520ae083c4058f1f115e11dc9788f048d4b03cc2d7846505a6030411d823503f254c4228837d0d261a3c7aa954915660bea169c0c1046a0744202823d01e6196411d81f90fa6092435282d3020e2894561895d05ce27e456e85ed93da008450885ed2012102a173c38905ce3a72512d6610e22165451242d3900a10140fc85830b5e11d423d82d3144a289a2fac1d1153a00842fa85f12852258425685e50b012a7635089aa944f0df444f8581083a16dc2754a2583a20504b2d856f2cc21d6c38886dd0b9a223e08780b285a7160c40281d1080a08540fc95311ed20b4a352c0c1049208d40e88405047608f410a80f3111e041c553807f07121a9447fcbe117c6237e8ef8bda911f030440fc24908ea1a4a3e9c0c1047607e43e9881e90d7031457b8b22903f01ec083c107113a051a3e9c0c1046a0744202823b047a08540fc80f30b060df44ce83612a62050c05c809905a70b4c275c18305d10b4e2b7966105ee2e0a060c1f901e60e041ae835f05ba25240858361080a) (ReplayFast.packedGroup 6 0x10743ce44ef80ba022c17e8751090d0bf602e808b213201ac17e8073008201d40d3841f08f212bc25d8215047a0924859844d040e1316a53807e840f27bc20284c5040e136e78a8f1b1e46428470f42078eb6081a262c05d2132101490c87ff07122c0453688fe8977017484c8381022e529c03f83bd05563d5470544af86460d521dec4052cb63c5478d8e1f095e2d820d3c1a708fd0bf6035805d090a121c26284ef00122a042938523056647d407886c90f920df40d842078ade59843368f5329f9069e277852c811701ac02e879d0052022c11a88eb083a16bc23d863f09e60acc1a388a482cb372c0b28ea0811701ac045847b0839022e02e82710b5e1014035808b034e009c014863f047a107424880112a2e5984666820716ba1604b1e8b46840f0df410341a78116009c202806b00ba12ec008966104e2333420e89b508f62d740d3837d0d0e1a04103c9570286231494841a78566175c103408b80d6022c20e847b01ab03541968af881ab1cec57f8b228117009c2c1840500d61bdc02e867b04e216bc4da92190ab21074134841f08f6278c35987470f92022c10a837d118216042f280d5034e0bf43438a390cba0c0c6668a5f0d422602181c57b14850bf673692111cd5069e78792111e2d0356b3080d519ba15ac7a540d5acc215bcb2d89ef0ad63d2ca9183bc811727bc02e82710b5e15640138583080a09e41c082b302162bdc7b1814301162d1c06a865d01821adc66681c514c1022e007856b102501ae26d87a709b6069c33c823500ba1e74014806b0832018c27a84050b4e561c40787a30f860c0c17e808b033e066c1a088f089b7069c02e879d005201acb328679046a13d426d87f90c821b9ca4387328c830c0c0d2955c89db1dfc32040398072325a0d3c05d0f3a106427a81a709da14b43a8c7510eaa470a296c52700ea1212276c05d0f3a106423f41a780ba1e7420c8063003a14b42db880f101a11f48d484ed00120acc1be81a6901f13d42d78615236e128caa4480d8a5a16dc02e879d0832120c03a80410bae0a749d9465d966227ac3508a428ad715bc50b96608a5b01743ce841900c613d429685af236e15ac25187328ad701743ce84a3290d00e65eb83e918550036202800d2cb639d478f8f0f1e0a3c9c01c8e208a5b2b4402e42cd9a4e3474691421f8f5652a2102c1c50d4a34a2079c6d50db631d203cc0112cc20b3201bc933275215aa00ac0112a3e01e4b308eb3080a0dbc75e865d006e0b7c10280f313122d6410f8791109e3d5c29680148eb31b8438988188eaf05042e687108e7332b46549343194918e675980110efe0bfcb308933127624147a4863923fe35d469481ff2c2633ea29ac77f126624147b88b2b23821dc4676902b0a6a320238bd5b90eb6194459587ab0f5e30e2356c35f0c7d14d629a84230d2a3814638469599de33b43ca8bf28c831e046c888731a2118fe159886f055d18ee8bf8aac8c730044659456b9a4233cc5008d36859b0b346b0442b804e128c2af87c916ed0ff63d587af1b062ac4620808316bd0ca6372910d06521b0a1ded1df184638c21c5ce7b1ac10b763ab855e859b316c7038b9081e729e45c340878c3e3a82042c5510aa61f244a6874680cf2bec426405d86ba01743fa80f300ce08d433c95e501460b744a4865900921c2c043800f10b60a6404286b7145e2874543861b0f821e447e988990bca0ef42e893ec810b1c2c04294e5020f0a6442d93db01cf291422c80c1942e2c1a043c05d01e61fd403382350cf22524039840501825984073958702d62d1c3198639010e16ea073c5a30f3605ac2328fc1018a10ac15740c180ba03cc3fa8067046a0b7433c894900e6004437380852b0e030403d863b0911030602e87f500ce19e40798235129201cc00886e7010a561c20280e701822d1a073c6410c725572060c05d0fea019c00886e70b0619e405180f3046a0b744a4807300921c2c04295872bca05042b78b7d1396190440986a11e8e287a042c5a301cd019e033875d010a019c02e80f3018229844ef85cd101a2d72060c05d00ce2034008408580ce01740798085047a03cc02e8067010a147c3fb84050182215408380112cc20b340b58075054e4254b5c87c9101d0b3600894a503a20b342c18ac1190e02bc64a410781e6017403380850182215411d851f0fee10140aa86e11362255440c82a70e2e0e2c31c88330eb6204a060c0f300ba019c042823b080a168c0838aa70182004449496610f9205ac15390948183168c11d822b0a3e1fdc58c895501ea11341538488810b147c3fb838106be0b744a4804900e603d424182af091247842d1856b10aa46cc00893b50109019e02e80f300ce085411e80c107fa182e2f88a8b14c217344ef45f183a2290ca72857b9482477c58343fd801e08542d18aa7019b033418aca8514fe571c53d40cd942a2d345838ba1200e2912060c067047a085420280f3019a0ff418a80c100220ba42e68c868183215402e861701e615ec0b58805054e0924545861b0a26030423794e50be115ee2e1885504760174079860b0c364354506857a8c1703cc545431581e6019c10a823d019a0ff432c81d1062a0044a2e94a512462584a7294a50c7e1a6c8bf91b51a6e2bac0578d20862b019c11e80cd10aa03cc10a83fd03a2101418a816b0492))) (q (ReplayFast.packedGroup 6 0x6943418e0905c22dc200ac05d00d600140d8801104e206d401482d10d3a4b34207801d04f22b5420284ed02660e2c7598ccd013a081c031812d031219440198939120e31dc21192b71dd619ac70c82150029081e7598f071de633b4a8f805f0f1a108c4b58e08836b01ac00281b1002246dcb3041b18dc224aa0d2cc5d03132e546b58d711a9639ec60c412d9a42346c3828d2880c7542463340338fba1c14a918b9c800b0014216806b000a0174019812d00c6125c8b095c129da05d422e861480c74b14008840508be52bc031403380ba01ac00292c500225984a5785e32b8213bc22e9161006616e2064d4f9241d01de01c85c50c9a353454b8aa280c74b1417f8f11094e156424b84dd1e31017e6908677189900e61668d191a2d002e11a828e800b00a4035840500ba0014277841700c652fc064845f08ba002c008803900be08d433c863f0362561c55f847507a9017e0148005082e52fc064845f00ba01ac277845d001600e4031840505a2017c4ca899918fe266c27f8077034a11cc0208f01036a387202fc405000a105ca5f80290192117c02e806b09de1174005803900c60b442768cf10022017c0c480770f4d0696244886b1502253c591407788ea21ac30a94ec80bf0b44759801100c613bc2028f051e2e3cac39f82ff00be0f6c49c89070f4e09e423a84710c7e372c78f8215095233a403b403980ba004403184ef00d659843888039040e069411a81b18c7e11d43d341a5ab7200e43c980630e2214a42b78cf11d660b440d28699159e1a9c70241a58e2215bc6788eb303620692103c589001d06c61ed85c50b1618aa0d2d5b900721e4c38885290ade1944296810b070208543dc8b2a81931184002405f96621f7437c89d88017007401380290d861b2c3e486e70596031430a8838800b00a4035805d0192017c09681b1000a08d431f847b0f4d001602e806b0192017c09681b10f4e00a402f80c900ba01ac09681b1295e001423d863f06fa1e8c14b81a5001616e44d988588363009c014888904e2004400e84052cc20bfc7958189046a18fc23d889d00fe3c920c4cccd19e227841c5869913b218e2096c06b0d39017e002841c801b02ec591400580ba0324008840f004e00a4035840506de09e420c8063040e4f1434794af062a01d40a3805f08fa003416a82350cf2042c3d187c30f8a0624096819b1432031413b81b10662089416b840b04420014113440b909e215c457891723a21ac43a08f0a844b3c447838f211d8a3b5426b803f04490cc619882d70cc63bfcac08ecc86633c1c3318ec483633cac7878ec32b023b4a0c4ceb30ade1c44adc80390af61dfc32885290f26337456783db11361bf434c884880bf106423f849d0a4d003620c806b0d1e0c5402080c900520b4403a805d003a10142eb849d001a0924153837d066206c402f80e2801b101410393c500520324168805d0832018c245806b0d1e33c4a578583062a11f420584ed093a01041c0810b031200347838eff1c323c047828eeb1d7a1d0433f82df172506266788eb3080a27ac4ca89991302254449c88dd123e31fc4e19213102234c2006c04100520b440138147080a09e40c482ab04ee031430a800d0cc63b1475f8eb10cfe32ba0c4c041081e00a40c48af72b3213a43318ec505af3ab475f862d05ad13a65618ef1064a48c44fa440b9d6615bc38895b900721dfc32885290f2624943bd891d11ba00d44b5893319ba4fa41ed4315890613a49068a811645081e02e841900c6122c064801100d61014b309551297e1a7417f82071e0e3cac11a964b03fe3b14a1786631ac1081e3fc86f52385032600e8027005201ac25186c30d961f0c3e486e70596031406488390c2a42fc00e806b09461b0c37386cb1eaa00a416580c500ba02ec04e8697083a107c5409537262610141388a4b05560ac410a9599040e39542a3840b062a05a43a2457b8ade1c44adc8039001e1dfc32885290f2648f42a1452d93de15bc38895b900721944408852d0d322cc2296c8110b4225aa192ce211e3e12dc78240d59322306ca7e902b128227ac209832512d501ae02e879d00d60174277845f01a913be20d879c8717316c6b48c17172234541c58d42898b34846268661170d12ee49c81c5244e241c92e41338f764afc03c408b8f3a04cc526406b811612ec02e873100d512ee279805c8117017403584970f3901ae04591b700d503562eb94ed0b7e13ec59d406b81164f14035805d04e213cc489844d005212ec11a84c50e66035423d87a90f860ef2262c2350f461a4c3e1832d0e8e045a25dc08b278a0174138806b09e6244c226802907021e9c3d1847b0f861f1431f82af05660cb425d8347022e23b436482ef098a065c2df44c582ea06b225dc7472a9e0d521dec28b0192000a1c4c0bb017a1cea0d2d4f9241e53b208bc33d29d9022e08b823506be022c1a496652a8e3cd2045c05d0116045c33c823500d60bf41c482ab065a27440d2964287130a9432194ec85fb121c4ee82b2822f0174045909900d60bf427780410a5a11e408b822b047a0a9c859849100220b44b3084c505b710141de8ef91c3e0b6c777411789de017404582fd080a01ac2968479008201cc84c83810976045c1af8753054a06243a394a700221ffc03f838917c514b602e806b09e5148e342964a89e7) (q (ReplayFast.packedGroup 6 0x1014a0082af056609a457b8f6306aa052c5a3805e8183539404ece3f029e0ba47389531031500c600283df07c200c403983d906be0622018c0050f9a1f2c001837b0aaa3d741ef83e107b2500401882150f9a1f1c1e4809d01aa569c0a480c10396192206ac215080a045c30540c18f9a54c40fd85ba813b53940cf4031855e0acc1348f5515ee21dc362868d0905000e00287cb1eba0f6420283df07c21f341e480c1000600443998b8d05fe59846c9800b260615541ec80112cc210141ef83e10236051c0fc8e771d46563c0a9917f0061002e00896611d66008404e8923034a25848ff81b48007030400287cb1eba0f641ef83e10f9a06042aa80d50006201407e80f503f2101410a8249030a44fc005824d02d2056c728400b83f2002a0c2c1f90306089c1748184849b0ce4583422785d2275a112cb730199000e00280c106f2000a06ac0050f9a06042aa80d50b5d08862b782cf0eae1c5a06ac583000a1f2c7ae87cd018206042aa83d9080a0f7c1f083c903f203f44ae8207100a11d423e84d113de2b1406a8cab01ea085406685710bea1afa103c00507b20f841ef80fd080a1f340018215019a15c408b4003800a0f7c1ec87cb0005081600d863e8383070c31f41b782821c4416787570eb602ccb3040d5958a10144ae80d481fb289400740c1800a1f2c7ae83df07c20f643e683c9030203040088eb3171a59842aa89e10cb200840da863b08ca1e6c002837901f906d60088cc081fb030407e807308ea227c0d3d487093a107207ec0050f9a0f7c1f082b315ee21a450d40c1800a1f2c1ef80c106f203f20c6c18d13a5067e0a0856f059e1d5cb30831f001d03f607e8073113e2cdc23081a70d3903060028379000a06041ec83df07c21f342aa835f018201cc0c4c42b113d06061bd800481fb1224159848515ee54e44a740c1856621a42d7400386be000ca9c80c10d520aa207ac00507be0f643e5835f000602eca9c80e50d520aaa071d53109d5017eaa781b280bb54c40fd83a4806709b48fa86c8805f316c15c8b90801b3acc57a807880170b9c57e400586ba001400580f5005e08f411a800500ba002c01988550bba0554a99823b080a00443fb87f50a3e09c4b308181001a03f4071879d02da290c08b8249054e1d8c37b81890c8a16dc02f4189880a598408b865916f611ec23a841d091606240da964b033e0a8c6b0419facc23acc0cf8539084619446798c3f16fe1a5447441b5829e39a20cfc4130989062671d8e371c7a148c720418180ba00142ee800b02aa00443fa9661005e00cc42a840501fa1e7423086930492055e08b8a4281fb0df4017409d9a42104c6948d1b24362e1a017c05d000a1774005815507020d7c8ac919b01ea00bc34f863f013a03f40cb96250b76106c20c86330d8d03f628f87f70bba20b49a9925b049a11d42db841c813b1e7402e402f8a3e1774a4a802f26a617e42fe8041819622dc33e402f8a3e52540f881f30f3a2e5c34e400b86ba002a00ac0151d51002e02e879d00520104005867905a2004400287f52cc21014017873305fe390c01381570366051c0a78e76801701740208011000a1fd4b308029080a00bc0ab958701fa57940058a4300220bfc3998e7707aa02740a9847d08f63a8c7958f211e0e067c66f84b71c4503f600887f52cc2101417f87332b0e39dc30b818105a206cc1ea809d02a611f423a8ea31e423c440cb863309ae3a3479480fd0ace07020abc005003a2a9208bc6870d01027673b81571b99010600287f500ba00bc3ce80050bba007408b84a306be0d8441c8235166e08f4019840504e20624a72802f00ba1e7400e8235166e0df411e8005001a4534319863509b50036179809d008200320c4d6610eb61c442b7800f29ca306c428812d87422f4a08bc38100ba00bc3ce801d06c20d7c00285dd0c7e20e425196250bf2065c14587c3049a13cc23a84730c9d0396257950f055503061c484af15be0cb4154402f86ba00ba031d6611d66018c03c406b879a30da031c6a514b235d2018ca83145e29ec543891113f500be02e879d08c200bc1c0823d0cf200143fa803300ba09e43478693065a00c419e936f29d900c61c0869304921a3c1968215003a0d840a384050bba185c0c08727166e22048a6899d2352003c25187470f86193c2c185a90062197418180c114c2172c52840319b963a8473a8e41006206da017c4610d1e1a4c196802f26de045c02e405fa9ca0b6a017c05d000a1a3c3938693065a00bc03a8137019500be349805d000a1a3c196802f090e04dc43b402f86fa0acc01983610d26017409080050fea1a3c19687271102042c33d858300be00bc3738347026e2052017d2f70cb21bdc0a3840503020d5400489ef01ca120c20f841900c6003c017865d01821adc5308a510b960812017cdcb1e2e3c3c78f802f1c41018e20288130ad62d1a019c0050066017202fc01d166e1b9424c863d003d00ce89985f70f3a106c568400586ba001200ac1531d09001602e879d00d600140d88bbb000a00cc8db8014806710c4436401580ba10140358005036200a416881b50d3a3acc0088271259a13b41c58133002a107c20c8417085a2164666805f00c604b40c48651006624e448386650cd619fc7848eed1c361ad416f8b9880bf3acc2028f2b1de6388c788951f00be) (ReplayFast.packedGroup 6 0x124437b8b7b00150196002800700c70de4356405f846600ca01ec7d1002100ce0038003000a0f7c1f087cd0f8e00f48db8032807b145486b938f069a20148018205013100ce02f800310da0604003800507be0f841ec87cd0f8e1f2c1e4809f006600f43b99094807b101403281f9007a264452181f901c600c201ecf231c8238847508163031900ce00283e107b20f7c1e480070302000c436805f0f961f1c04f87cd04f200cc40c851f0b4600f42418073113e107427a84a3208500f6acb86af09f200a4248904280670194202836f03f2018c01e847508fa209c3b494d3253e56b401989912c9601bcace8031160d00ce7208ea1064a00cc0af89f4807b16bc2ac80650b0600f44c8809c813f41dcb36809e813b07e4202806f168e290a037c5710b5d00f60fc84051e0a39047508dcb02ca00f407d806f10c63a2c40581bb227e20a407c8e7480cb05043889661001e165408781b680c7386471d8e9702be063202fc18115260012019d2311de1003631f80732201001e001800507b210141ef83e10f9a1f1c3e587a3000e003484a875910321dcc00886f70b46598442a8181006601e408b8a8313f6277c5438a610da61e042e688bc80670604001800d0a3e00141f087cd0f9642543b985a310aa1f1c3d183d90eb20044b308819080a00cc153815680670d7c0198475054900ce15791e10905003600380050f8e1e8c00183df07c20f641e4805f083e00cc0088eb30042018c10a823d0cb21f4c1c58133001a354469085930975018e00283e107b210140018181006600443e387a32cc2001c02f81f907be1f2c33987d3006254c454c925309d5017e00283e103f20f6420287c70f46000c02f80330022598443683df000e1f4c01895310f9a0d8488785ba80670f7c1ec835f0065017e00380050f8e1e8c001886d07be0f841ec87cd06fe070c01987d300c6201403981272762077402f4063802259840fc840505662d1c434958680671c4c70a953712d9001e00287c70f46000c1ec840507be0f843e687cb079251a4546803300223accb30806308a2001c099842f087250ec66086a50dee1d7c05489a080c742542d48772800f00143e68555000a1f1c3e683d907be000c546803328d21e8c1f087cb06fe046c09195872cda001c04c93b100221014b30845102660f24a1d89b924ae122c23e825700c500ce3898e151eaa1a42003d469055e09947aa802b1c2a265c2a54003800600141ec840507c21f343e380330fea01e4003806500221ccc17f96611b9a02741bf8a4302c2390a04ec35f00f218fa032c065000e00143e387cd07c2000c01980790fea0f7c1ec87cb07921f4404e821506fe08ac1108185014a42cc28986452342569c06a40a591660ef204ec0f5000f00143e387cd07c2000c019807907be0f6400383790fea0044b308405055e0acc1348f5515ee0d547b188772a9e192c53781b32b4e2d1a003c00506f2001a03cc07508f611e40a540078fa200143e5803300ca1fd400183d9080a0f7c1f087cd0f8e01e41af836109e21d1c0038a990832011c15782b301a22bdc7ed864f2272050c2c1899d001e041c0c189de80f31f440604033800a1f1c3d1800507b210141ef83e1079200cc032807900221ccca2e82ff2cc2364c005407980ca00cc00283d9080a0f7c1f083c90fa203f403c80a501ea0854066895d03f2029c04e880516e5029e32c89f9014e17b2052c0790fa20194019800308f6081c2d74079800a0f641f080650fa20294001405188f618fa019c0050f962a54032800507c200cc008802107b20f7c4f0945d080a000c20f807912ba07e43e683c90cb21f4c660863b08ca014401885710f350146028812704ea03fc23d8b4680670014001806507b20f7c3e587d101ce08ec019841909361132073c0050006019420f80790fa203043e583e103f20f6420283df07920d7c1b087471532106400389ef158a011c15782b31eaa2bdc362913902861a3417e81830062160c07389de81830f641f080a580a20774148844c80f30f7c1f083d90792050438887572cc2003c72a810f0a92004446d88d90fa2241c2b782cf142e059a032c233000700143e387a30005017eae894a302b100c6018815f02a638aa018ce33029e3942001c0050f963d741ec840507be0f843e383c9000600c403280110e662e3417f96611b26017c40280a509ce186c31c807880bf00c40328733000a0f6420280112cc20bfc1ef8dcd00be0dfca998e4302c206ca02fc03100ca004417f800507b2598420287331b9a0f7c02f8e4302c2084c0d940658062000c00287cb1eba0f6420283df07c21f343e383c902b608541bf8555044201944028075014a27bc1fe82bb0316052c2398189018217c20c4c6590576248c4b0819f0afe179425681ff0311067ea988eb88317196449c89070442160c2d180cd0c4232ac533869a80cb00141e483d907c20f7c3e58f5d0062056c10a87cd06fe15541108003080a061403280d529ca05240e5822480cb00143e387cd07b20f841ef87cb1eba000c018815b06fe15541e482150442061443585f700c9062632c82bb1246258429a8738830b168c06a886b0291056e01880f482971c0c0fa864e80bf001401883e103824c040014031800a0de400283d907be00c400183610ac2017c039889f08c2069a02fc0112cc2))))) (q (q (q (ReplayFast.packedGroup 6 0xf600c803d0fde15a430487e7078617049da858106b620fa01ecf7d00ca00f4005943b013a00641ad823d0d5a19d41b0847b08de529a032c35b003201f43e88f7d007a2b140e8800b0242160c0df87af00c901f600c859f00fa048c43a827480fb167ca0e87cd010900f600c803d06b6063201ec35b00324444830832f0fe2085c05c8184805f19640cf8b7b127624e448c8907005e06ecb2591ef1ae633dc7448d24805f35846b28d5b005e01a201bc037041e31da017c02f1ac100ce65e8cab196631dc64a8ca10276321a00cc35b1efa006401e800b05da00cc050807d046a0f7c111407da8e601f2050c07f0016554465e807d024e02fc655407d8216579c03e403380320bb400595870ba600cc3f088530362290a019c03d0016006417685d3015200a408d81231372228c2a78b6b19560304ac3812d0b06067c0e58cbc80333df433c803d0016067c17681f92876153403f80e1195606dc053880501420064019405187020d7c3e6855100a21552093c3df0485038611e92a3070100f601e837d06c207d4093804903f60dec07081c083f700f41be81f509aa070697b81c0807b07d41b0835b028e0d7c005867909aa0bb416e84a3111a00ac97b8f7d00e600f20fac36106be019c2e9837b046615520e5cac118ee30dc0528ca1079e0b8a0e0c10b00163df4083418d8fe206320dfca2f18ba30fc6268c5b155e208463140658cb2019465e40d786921bb4b3285a501ae4d420ddc66b23d619446b541b7943a294453f8a6914c206d63ca86510a5227a20d8c1f916e22b045f181b118ed06ce0fc8b7115822f8c0d8cc95014a020c6fe4107820e32f2053cb71158231dc59a8c8680fb07e4a1d80a700f9069e20f9300834b1a64659419f8f5e1eb462f409d997a32ac04e8cb28067051c03f8032831b2b6c8888601018e438203ec07d16e105463f88b332b1104b60fc877f1a661fec53d8261182d01966558065190d041e65594e5196631dc4018c8680fb2b0463b80a500f902fe5608a43196631dc4108c86807b07e403f8abf006716bc6d2400b8f3200cc16a835b046a0f7c00180110dce002c3398725088e1aac33c803d094e0cfc96286071392227c311809503f2526c2d7807f2b0e01ec05f9611147500f601983df046a0d6c00886e70006002c1cb87252bba57a427884ef27860d1c83d860f11961f8c1e193ee801700cc11a835f0cf200f41ad80110dce041c005863f0086188c5599101093210cc17784ce820f00cc1ad80110dce000c1ef833f019f08d4047809707ea212c1a082c7019e206c24c842d2279033e2f18be7256902fe7538ddb1d06389c0a880ce807b00cc1ad8011000608d40c68883007a1c540d8403d80660d6c0088235031a220c33c811d06be00f422f889d00a20d12005c03306b6004411a82ab1e8a002a01ec03306b6000c00886e707be0634b1a8799046a220c475835f007a2c142d7807f0c7e01d424f86c30d921bdc7a282ab0666041c5a680bf025a2d320c6c03306b6004411a867906c20d7c1ae863f0086188c55e8126825b0a6436b812c8317183ca9241898136012408a41878f8a577a0c2c7f12222168c55c8612807b00cc1ad8975002100ce1ad803d06b600ca0c1cfcf15b10606495802a806700cc001801106ba1352019c35b006505f613382ae82cf199c48389470c8e1e7a0b2c6472055056e3d2840727550566328868a82af13ec145413391da1a4206ac4fd0e9d00ce1ae80030066004406a80fd8bba17eca9d879d0052007441c40d5806603542c1898d00050356001803301c600cc0018011028203340e880d481f3176c81440d581aa041c001801110ce4f6c1f840d5820e1ecc3bb876f0f5e0352019c01106ba03e407e808b13de00cc07f8547020e04cc1f88b0113ce1e2c935814b864e250207fc0030e4a03fc3ce86970052106c3658f87107903f6008835d000603f40a0c7250d2203fe3928f5510461b140df947a81fb0d7407c800301fe050407e80610006096c00840fd819a074408382f701f905060e880110f621ebc3b787b318ae096c0a08c2f0f3e126c1eb841f1f0a4964846801b0651050628e85870b22313a07fc35d03a203e400189ef01fe2b140908583026626441f841338f5e1dbc62b8c29184e214461741218c1216d441587c5168a061a07fc1d113de2c14562877d01fe1ebc491894100c21e7c083cbf7135503fe6188c35185230ac6138c2f027630b207ed02b0f0e1e2c5ee40fb8ba604840ac40f984e200441ae8afb06be18dc2a640f58bb205f446840e78ba6167c2da40e38b52234206acaab14420cdc6144071985a17146144033806601c44f584130ed625aa068c6e5067d033606686d90dba32a2066cb6f0daa2da2016c2b50059030ea1087052ae62582060cce5138d029e17d8b70814b290c1698ac0813f1bac28a843920d9027665c82d916e101e613e841f0e1901be37b813480d7108c9c080c280cb32cc63b842326d5018e2e5942280bf194c22d4047887a59aa019cb310d4227aa005c6e72c2d001e4f68b9b0daa2e42002c06b16e1000e001800507be0f843e687c70f96001c3ae800b0a2a435c8c5834d098e13d424d90428017000c8db8033000e00141f087cd0f8e002c03c80628017017c32c80330006001c00283df07c20f641e4806508f2011c8c580290832) (ReplayFast.packedGroup 6 0x11642c185d906ce0d942298b2482831e6458e812727b604b63d586db0efa0fdc22c944b14ee00744af8a5a824f049caa0411d97662eac5d38a9b24ae160c4fe81e50239049e3cc80032811048e0b481630329048610e911a823b1df44bf83f30ede3dfa08dc4230149041e9b2855b249504163288903230901662e9805881ff1e5438340fd8f662022069c7f701a503ee29982bc81cf1b5c84b40e58efe3ee2057c589015d01ee03d902281c31e3c1e240d786ca005a040c6e7075e03dc19986f7060a0204213848b0d85013602681891001034e28f85d12c1502fe7b295b704d651c415780eb095d022e045867481334e245d8408b887e19d4af0841f013a4bdc7b2808b0fb6151c04e8099017d022e04592f70f3215dca72408b9eca107c04e80990116599c05fc799017d03460a5879e817f29dcb3480bf0b960292067c5fb0a3503062fc84a1099502fe3cc9669014e1b5c9c540b786c6039a045c363011502963be80a512821e7c3b79496814b235c05240b586c64cc2055c09b100102a622184311115029e0538b4f0dbe2ef2053c6d70db22d2a04dc0ab0151013604d804d022902962a0892281430c841ab409d8f32001a04cd2f70209022e97b8010810b17442dd407d961e0e7c5ea407b8006092a033c62f0a160ffc971400786b6001a02ec5d120510126aa094fa808f234c7a1403d8e5a1cac06540378b8e17145ba4035842a11a2003c00329f63b9c0034033857203a2013c00306be09ca010c5310849007621180b68017565c23f4007aa0e000e1ae8002800b02940c8400386b6000c00380050c12007409083070016008423581dd136a11945a982eb0b023da424195e9277500860018609000e25ec02e8580803b03f4001400b800a000c304800702420c1c1c08361047622342338581116215c40a18173030d001600287a30fda01f2002c07d06b6001c01b803d00421e740148027003a300c0c58005046a00d418e85af0d3a1184208872f05fa01d406540058016001c01080370f3a300c07f945d033e001401e807f190e00cc085837d008e32ac65085c5038a20442118bfd19a1011e0058b2d0cea33345e040338016001c01080ff19720f843ce803d190e00140708381195608542348bfd18ed008601e8037001600840198678806b1c943738180806716bc0fc91012b0e010c03d8a428043001c601800b006e00f4643878116e207e403f85af0042011c65e80490db2067c65c893311b200d408581c30066204416882b9106e3a4a01ac00b006e00f4643878100422dc465e86d9008e01240cf8939123e24cc46c8cb901c232ac32980350baa30dc15c86bd0916028201acc8700fe16bc63b8a05006a029c534403d84e2002c5b580371956001c023803d07be19e41b0835f01f6019c426848b1972140ca1d83fb14b100f601b803d001600dc0919587113e140c63b95e70366290a01ec1f90016468c400805d08f600f2024c141000d00de1ad8036808f2b041e78c36806f15e4001400780fa3df41ae8006801b142c722400780fa003400380370bc60124023811d06be1812024c00d000e00dc2f1822b04761812023cacd000d00de03e8037001a011c195835b0016011c006800712f200dc0248c87021600145f68cbd00fe2dc405f806d8b8a3282024c00b001a001c4bc8047033e00dc1f08b2d0cb20e0410a8151190e32ac65e80490b8a0272024cd4b10c234b2023c00707c20034068808b07c2033a01bc00d1152001e03e800d000e1fbc036835b000e1d7401b8047001a02140e8800b16e258c437b871519561b7432c80211972267c61b4047801a001c37587ef001602d45b880370b5e01fc43285d50a061f3c04c81c306fe01241688e0b069a58c428a88ad008e183c4ac84c0813302d401b85af000e1fbc00690d72c62145404c872114ad02d6003800d0a320d0a01bc00708aa0032003c0070cf20d7c006803705220caa01bc00d0a0618da019cc4d18a246fc62a400786b60034003823b0a06227a003c007001a1754973860922720f0c1af80b901ca1faa003c00b0182001c0e88033006e01fc5608a43192a30dc64387af015d026600685030baa0d8444f855f00e610f402a95970986120201bc00d006e08ac28180b480a319446594037801a002c01980c100a203ec24d8036806700343f885130bf6219c0194049900a513402482a916920262060cb2d001902fe0cf86d90f0224ec48c88111a6a31440b78d3681430d842af4085a0c2444430087230806073418d4033aaaa034c0194037a87a0272019c1bd0e6e1fa2006c35d001a01f2017c32f030500367be800d005e19e411a88eb01ae0d6c042800b2bc600dc3ce80c1006500de085818d020d00be7be835b017e002c11e80a1023633340028215010a00bc01b800d0fde133208dc03715ae003201bc0bf047a0854050800b010a067c0029473001a32ac3bf8271199a01fc01b40bf8142003405f80fd8f3a030622f8b1a817f002c00688eb199a02140cf807f136a32ac5f18cb318ee32540da8c8681430d6c0a8800c810b01f400680851b4e128c3ce408580fa00341f080850fde1b848e140858fa20284042800b1efa00ca050c07d01fa0032042c271001b0d74006807d86b6000a032c5bb03b2286201ec99d148500663bf90d0801b006401e835b046a19e41af80e70019)) (q (ReplayFast.packedGroup 6 0x171428086dd2236085408e41598016140436e8799163a0d9410382f507ee195c1b1898302b259a48cf81c32742046404c802b0ca6125c85a89930d82296c0b38631043a0ae45d141598016599c36e83f70b8e446c08ec21d023a1ebc5d140c38186599a0a0c41f1f0902263cf89411206235c04441158dca126c7c28509051503ce64185c519390226044866c8187067ca2140958f3e25044818ae51b5a2ec2044c6650ef208741ba854516c502065e48bb0801702740054079a1fe013201dc2c70381002e3cc8b1d0016257c52d803b001615643cc8b1d07ee028c2d186c10daa01e453b80810de6176c28983112a0206dc2ca80890b32025c0d992bb013102263d586d503b9020652d807914ee00ec3cc8b1d01461b0436a800b0b461e1c1fb966901e621442cc8595131a54043d581dc80f300ec00580559296576407a403b80161e6458e895f05ea0fdc3cc8a5b007629dc3b585910b8a59a49358941128e243c03c86c10112015203cc6f30f0e002c3cc8b1d07ee0d24b0285150f8a1d8c37b874f02b2026412881bf06ce256a02ac7990b320fdc935894114ee1b5408a403b94b60bd40058799163a167c87f803b010201541a481d304c6400201dc799001643fcb3485c70db6167c3c3865100262c7413c82d507ee16640268215045208dc8e081eb1202242448389030bca3d2446388fd128e24b43cf859700761b04376834900f254043d580c31dc22cac04c86f722e64cc203cc44b0fde14443b4403b8b8e13fc8b683af01ee18a437f870103c225bc7ee400b8f322c7401d800b07ee028c9f986c100f229dca2580950daa172c0de4095acd2025444b40798f322c741b2800b0b5201e402a81d280f3262c005403b94b6002c3cc8b1d07ee028c36086d5007629dca25807924d616644a085cd022b141c059810786c62e8a01dc00b0f322c7405186c10daa296c32883f7020e58a401d804d042a059a083c00b0f322c74980805501eb10bc44b403b801616a43cc8b1d01461b0436a865107ee1664b149669009a173c10a91c1120603d4a8087ab020e0504595400b80161e6458e93f313260d9c0f3400b85ea296c1fb820724d6251c487894111ae240c32886470f322c7416a8657022a16bc53b876b0b8a59a40c783492c0a145477e87c50fde1d8c79e80df0016540437b841f04aa05643348549061a080c01d418f85ea29dc2e282070f3216bc6ca86470d8201e436a81f90b3204a48158ea7031e392a08aca5b040e1e6458e8115069206a4b0290b50fde122ca80933902c602620d4ca5b07ee081c9358947121e250448186510c8e1e6458e96690db64adc0b3841f042a0aac159804d04a24a24345847d2831045617a8a5b07ee49ac4a388071282240c3288799163a1dfc36086d523de4be410a841f041e1bcc2ef827d02b6166404c85c903520454857420f81020132103d48105e9002e00590b880cf1004033420584ce103204ac095087a1c2a0ffc14f0ad907ee12d8ae281a31efc3dd87b301a107d606280c70e7904b632b86d50b61022636a85c50b2249ac4a08947120646744038089238103ce00183f70f3203cc2ee8a7714b659a481485cb08461944a8093cf025a16541b192e481e7000c1fb879901e507c62e58c7c80f31e643238a770d82296ca2588510daa1e7c32881672cd225044a382151206201c03c4107921a258408340d180c203420eec9fd0f0e19442e683d304be1d82059c1ef07a602ca079ca772cd21dac17a408187c6000c1fb879901e61b0452d96690ca21e1c17a84ff03ba160c2cf879f02ce25044a382151186201c04087a50131077602a81d586ca074a02ac091046e01cc220811f00a9074e4509288839b2694b2940938bc6024c9a341b38006394c00f8495035a07c40e641ad812e0f8c2f191c5036606b20e8c5e301264c9a0e6c881119a0b0c18041cb8dca126c2fc85fd1c8a023436880ca82af055c3614101812e0f8c37285e301de212c1fa91c5035a0b0c163936302020d5c91c927909a1070e37288c909361d1a0e0c5d72a7620e20dfc499085a53020dec85f023506ee37d91b50506035606a8960836f497c4a38807121e250448187850ca2470479f946d26ea1bf4345868909b23fe41c941b58c1a55620d9c1012a89036eaa480db26de007a0d8c1db03a626a20cfc49b29a90656014939283231ebc1e58922831b17840bc883b023e1d9c40041898b063e7a0c3c53f04b106162f2942a82c73e7c2d48162822b0b2408a8095149a222a0b9d3e30dee45ca0b1c49b0dca43fc21c84cb2b16075420a4127938226fc412404d811601340938003162a0ea451d41278116013428b40b580260f92026c12706b6049c05a804c82a31e241cd414197520f4c55b404d809a050400194c71619050602687992cd101360a09439009904761fb902b1326191a05bcbab0aba2ea2026c12706b6050417a80b729021e640a89501024e2c741fb814105ea264c52d87870ed629dc36d911b20560e3c3d787ad083e026408e83a7043a288402689f2823b0fdc08e8719174502de3cc81512a02049c1fb814105ea1dac05b8a7682a31b6c09383f708b205442c1831882a31e640968b1c828305043cc809d02970bb4a80403d880200f43f187e50c0625c20a1c6e10ec90506093835b0f3205042e785988283050436d812707ee) (q (ReplayFast.packedGroup 6 0x30dc010806d001203643d78c8719661dfc083801d04b659a200cc00b186e1ebc010806d001232cc00c8cb90d9e002c6438c950f2619443bf80b68033002c0048021000a01fc64a8c37190e01b4294800319661ebc32880632cd2219465e81070daa02545da40058016000c61b87af0042321c0368009196632843bf95010f1a006465c86cf0e0a1f0452c80e91c12087c421848b077217945218bb529da094c1ba80050b3100660058009004201040018c37190e01b403386e1003214540df8f83087a225a00cc00b00060024010806d190e30dc0338cb300821ebc3288ca12cd21b6c2118019042a026c14e85d7141e22dc15982ab00ea099c150409b842a000c643966908461b6c61b87af016a2e2c11181c516e208745034067996654043d7877f197a041c36a80598ec200fc00e841f09fa3e14b344041800632cca80878d186e1ebc643806d0ca232843bf8657192a01fc2d785e90a52018cb348041197a145402c841f08fe113cacb957d11c60504375965301f6248a02cc7af016501063bf86d5023500861b180210b3e174c0619256804300840058009021632cc04f8041216a2194b18848b108232e2020c10b0042112c32b80d900060104055809b00b2019c0bd89cc80830eac00183c10316260c020410b8016000c0048cb30042027ca8084d302161b3c36d8cb902c659a2085c0032a02002c6508c950bd21adc328877f1246087c37b8705176a32e43708a430b1a416c9f884fd0f8a1d8c25c834916e1027e0058003194217242cc85c72cd2170c8cf8119013e112c88481b503160d9428681a30196067493c938e813f000c0058ca10b8e59a48cf85c90b32170c3dd9501216a027c0b1848b033632e40c285ba80430d8c010800b001232f4085859f186e32cc3d7865b0ec1042e005800302ce3282010c3630016000c0048107197a1b542998ca104f21dfc0858a43136e26ec5da8c95186e32cc2c6930703221ebc3288761100e23e45958021043a0fcc98483af01ee07a40f185e728b1046e6509501192a01e4659410b8016000c65086570b86171c2e496690b3210e48cf8f9f023e0464085818b06ca00ac24b913d0b7e260c93b84c908fa05f4449410b9942171cb34919f021617242cc8107197a1fe40b18f5b00e632e2083c1a5197901ce32986d5176a30dc1858b708013257c1b2810727e616bc00483670055014e64393ff19290026135807305620abc348823700a600242444107a7e6225c2e9826b00e61104a1882ae80db01b4643405180a20392057c0af121103f63bf8f7112660dd448288d9076d03e63d5954281eb2614282403f8f561bf491740218d3219443c986d5165600fc10c852b0a5e008203cc7930dfa01e205bc5291ead02ce2948793096102be46e8544813b19443bf8665245224243bb936c812b2cac1ba834e81134e6c5d340798bd2087a01bc037055a2e02033c5d30756233a02ac9ff0b8a280a027c26b0265002e04e879900160fdc32b804f00aa4f8c033808900f229dc28086dd015e02542ed8583062202dca8040af8dba29dc3cc859927c6195c0269669042a42ac83b8083084636147b840958f32116408d950101f259a203cd5d924660494012824f00f102263cc85990b9e173403dd66921fe29da033c79900aa166400593e3009e0fdc28086dd00ce01ec53b94e5016627f45d4810f01fa02ba03dc0890b0601ea044c00b0a021b743cc93e307ee11640a540678f3201542cc804f00160fdc2e785cd2cd229dc17681890e1e019c280407b8bb201ec7cf804c80f7002c32b855706ca093a033c163034e025202ac04f00160fdc3cc877f0bba140436e805514ee019c03d85830b2a0c444fe950107a208743d589331ee23e2c29e837680f7019c02a8a770112002c28086dd009e0fdc3cc807b2cce21c48d295010f0a2144b3486e5037e144c0e8888a80cf015453b8089009e0fdc3cc85cb2cd2468489985f70132122c033950101ea160c29d82bf23621b02033d275234217741fc831115b6019c1ac40f5a6722d0c52d40558112015402740898016140436e804f07ee1e6404480f514ee539409089fd1752558c0a889412cd224dc8ce8ba3083e465c8d240f58112013c07a8583260211040ea40f5801614041fb812113fa2ea4ab18941126e041a044c04f0bba1e6407a8a770b9659a404487f1131a15f42fd806707fe06d445a408994ee1e642e5966929ca002c28083f72a021c3c9e5894101120d8c48d879929ca002c28086dd07ee2e8c0ac8099012a194c15c841f0d7a064c24584e10d810566005849b023b0d9419440898dba061c04440f5809e047498040c388a603d205bd1a101a6026424686c080f71e6422c88ef2a01013e00583f70f320bd405b80c327c616642e485010dba013c53b85470166223c4fe404f80160bd432b81590b0643fc026807b0882013c2a941598016140436e87990b3217249f183f72236085403c40c3816e0bd43cc800b07ee056453b85470ed61714b3480c30016140436e8799163a0fdc22c911b2a0208544c98a5b076a524c0fd41218dba0f44090415982b202da0c7c3632ccd059e2e390ff2cd10566a3a811d885e110444b40b785ea002c1fb8799040e04749f181f90b32172428086dd223608744fe80b703ca363a08ec20705ea1e6458e800b07ee0d8cb33815914ee) (ReplayFast.packedGroup 6 0x9e461c802f181200ce13587a7001a0e542b99620805f1ef434c91c10dfa401c802890112060c5c7a4892d26ca1d2c3a685eb1d4900760028003031d004e2eb8301012e0fd489e820b035e08dc2c7400986ce1f7a002c005295e00147be80050fea00148db800900061dfc00e80330f4e1e8c2c187c30f8a1f1c0098021025a00e43d5895111ba00fc0178c8b18fa4ffc5d5402f825a1dfc3d5892312c224e4020802e807f00fc5d840418df61414647869905b221245b2403f990604443cb403999122edc65d8c970f5a4ffa010c0212a6a0192009c36500061eec17b80350e6600e403b8ca3193e326c32886990f1a2eac6458c7d0a52172c088801318da393420f939706c6188c03881cd0f4213f4a5d40398b8a171c6448c85190200e434c8c7b190631a42f494b701aa13da01ac0212a6a000c0d5836722ea5342019d46f000900be3bf8cbf192632c43c785e9025a32dc382821e803b00148db80090cae15943d385ab148200743bf8a35147e291451b87ad0ca61e3c05b402184d60d8c1ca802f0d21007600180551472115c2e285c714c6295452e89d5148e17a437d878f0ca61f5493089610916240c48d86bb056a00748f5841f227a008c4fb88f51445007610a821d109627da00cc6fb043d00260028f7d000a52bc00287f50011004e057870c8013004c00291b7000600343d38583003a008432880330daa1a6401f87ab0f1a00640048c8b18da14a408a841f01c9002634c87ab00321b542e28009006a0454635403f8b0600cc34c86d51946171401a8c970276045463c40358efe107c23d9229013a05846bc4033997e1e3464f85c519262ecc29485e92542235446b88e111f2273a010c77f196a326c3d585c519621b5449988d9191e4c145d7401d947a290400e8a390d321eac00c86d50efe171401f80790ec213f40a08a48803b1a6436a86510a661dfc53a8a6b0b8a1e4c09d80b714a61ebc5188115033e107c086809c802700143fa8005236e00343d385ab190231f46448013190a002463d401399121eec2e38c8518f631a434c94b7022a04144b0400da36e09ac3d3869306ce0d8c9f984752c560abc0f38af700410016002800d00ba00340058033190e001406980032a021eac005877f197a007465c865312be32cc08380130f1a44cc24592132362502c48e401d8016000c3d5895f1966041c00c91a12cd100663bf85cb0039003600280190fee0034200844b127a22dc0658525028610043fb80cf21ae05fa006c00b000600d400c8033000a0104051869f16e2321c64a8cb32a0232e428f87050f2600342e886cf0efe03a452c821f0572122c2f28c37261a4d4c9a085bc801b174428f87f70b961734b3485990dd6118c0e88827208607d427a85f9085200340cc93528083002c0028033190e006401a804106c6000c61b95010f56325465987930ca214a43bf80a316e21b7449d87a11769010637087f70006172c2e696690b32146424d9239011a20644138a4e806b00640028035080207b4337871b12ed00d600c800504d6174402086910e3e0d8c0c140198066001401a8019001632f408383630016000c6438c950daa32cc65c87ad0f2614a47028cb30f5a32543c986d5190e14a42e585cd2cd216642898a43176a0144088841f1ca601ca00cc00b192a00d46598651020e00cc6438529000a013c3f88401007a02ec43b87f1007a02f405d800b0006321c2fd88b50b322e2c8ca85cd0031013e0058003006a041c6598cbd0daa00cc64380050efe54043d580590006172c2e696690b32144c0e59194806b00cc0028035130e002c0018cb904d632f436a95010df60d8c0058003186e3254a80878f19721eb41b28c870efe174402083e71fe2123c15c8b711c12172c2e696690b320c041f18fc509be06c201ac00b000632f41b18035108e540201ac00b192a1e3c36a8033190e00143bf826b0d221bdc3d580351c120f9c02040358006172c2e696690b32126c28981b3023900ce002800b006a018c65c804f00ea00cc033c363186d00ce001914f2a02002c65987050ca617640518b7100ce00ca03ad5d900d709ac1b388b080c7001403f804f800a00d44a5841f0006453ca80859d001632f40278cb3020e194438689011e92242c9b2924b0bca0fb2027c95f006b0d8c005800500c600d40718c951966013c0018cb900ea54043828c37006601aa03fc6e10fee147c3ba827f22ed013e61b87af0bb2030402786e102aa42540018349116e04dc1f2404f996632f40d38760806b002c61b8005006a211c65c86cf0ca620d42fd857d010a1bdc26583e702da122c35c903d124100d6031800b0006325400280351972013c03ac6cf2a021e3c3bf8cbd0df629644d6821e806b00d4002406b81462dc2033c7bb05721aec48e943f1769018e001800500c658a4b344063800a000c1b285d90b9e16642d4845303a5013e13585d90082060c190871f282901061b383952a6a5714042403584d6176401080c50bfa060c4e28084804309ac40b83951f4a013a002c36300090066035966880131dfc36a8078800b002c0018041197200640028c370f5e0084643806d0012004c3f7844b0e6a184445b80cb21ae01d4b3480350565004e367877f124624b449d8919127232cc65e81070ec20b6437c80e716e259a400988ba80830064002800b0006)))) (q (q (ReplayFast.packedGroup 6 0x32b42f480e100a20f9c0068ca4807b1fb47ad4033800200cc37880d68067001428b8c99191a1fec0278021002e3df42b140218b0616343d38a7a802f00146468cad0f1e32642f48ca90a2e46bc31383e711ee3d24a5b8ca5195600360068032800300843cc8017000a000458e8517156a00f40298ac7016100f60108501002e000400285170f322c7455a86c10db20fdc032963728ca4de453b96690b960d8c27180a502ca107c25e8ae28003008400b80050a2e00042ee804d007a1fdc37490950b46147c5048818807b00843cc8b1d000a145c026805314b6005c360803d158e15da01ec0210f3254041fb803d24be24fc7a48947121e250448d8017009a140458e827907064dd49b281c700ba468404c404d804214043cc804d2cd21b7ca8083f7002e001428b80652c6e29dc2e5818f08b10136010800526f2145a000c0170042001428b85010f32018cb3486df2a024f8c1fb85990b9e116404187ab0efa1f044218123009a41dc4fe9637025207bc0004065ac6e512a031c0210f3254040028517163a0fdc00b86ef007a018c36087f70a320194593887f08c6209c1a686f709ea032c498813d07ce5532031c03d0042001428b80170f3216649f185012a021e143d583f70db240ac2e6963714ed00f601080050a2e1e6458e80170b06111401e944a8043008402a801680c32c445d483a3146d01065868041174901563fa8b1c803b007458b405380c602fa010c021002e29c402a403d8b4604fa010c055007a1ba400b87f700c21fd445390950a3e0efc40c802100a6499443c887b03b25532029c8ab2a7500869bc8020807b015401e822d017d00f601e80170fea2ed201ec01700aa1fd464a8061190e32cc5b88cbd0db22f14a2780530fe24de4b3485cb004217741b18c370f5e01ac01e86e30a4207cc2f99552804359a45b8859902522e2c0104053802e01543fa8b71197a1b640308c87289e54043d593792cd2172c0298a4280c30154b1b801680ab005c00287f5195500860418001100a22e483b82b2802f005c0108b1c802f005c02a82f480bb0a14034805d10ba422202ac05503ee01d202ac01707ee0084030807500e6519456383630fb62b8c3be86c114b6015404c878712461be4097892d01ee01ea039c061010e01d2030c07528ca008400b807507ee191c04085c50b8e01cc03080d108761bbc2e183f716aa3204563807f1905020600b80750c8e0fdc3be8081010a0224030879f12822b1c1b187db15c6248a044c0850c8e10fc10384bd0cbe0da2040c075002e0fdc323808100c22b1c02a83630fb62b8c815408187ee10fc04084bd06c62b8a043c0170b861714b198a76810b029c21d84bd00a902061d3938b0a0228dc1e886d90ab901fe3cf8947100e056a03ac01700cf001428b4017802e0084650405d82de01a415b83ee802f005c0fb805c802f00845da805d28ca008402e944f0f0632f45b88cb3002e01ac2e3806680e7518cb34401786ca1b8c00b406b8db232e41b186f90caa0d2c61b4067acd2518c03640658dd2510422484350055018e11f806a80bb008402dc005195501662f480518c4a46ec9b240219efa001401080510ae9011e0238b0e804301440104055a992517a010c021295e00148db8ca9195a32640668b8528de00d43fe8c8d00f23292028c7a30f86035a027c5c9157500d63c08783178500161ad8035000a2c7201fc5c50a521e3c2f4803e806b1fd401a4047974e0e8c51a403586b600d40028014806b00d43d34041874628ca01ac0350b8a00142d58b0f174e0e8c2ff400b80162a2201ac35b28de001432b91b7002a0be401a8ba700823df401740418efe1e9ca578583175214a43c785e913fa00e401fc03f02be054c92691be807f14a43138f9711f6053ca4840398f564edc0af8810806b00d41d18a351efa0e8c00291b705e21a8c00a865705f200bc01c867b0f4e52bc2c18a3706c617a43c787ab12e61dfc9728a21127603f49db80b7043e3f4c82d83eb11c210840dc80dd09ca487201cc7ab0746086c3518a3d0ca20d8c9728b2a806b00148db865705f22c3c3d187ed005e1eaca578b1113ca4ffc1b1850e805f2c7ca7a8bb6803b28f41d18bae802b2c4c5d583a31471002e4e983a3153500160058003000a00548db801c802b0014001800b002a007603383cb176900563fa8005003a00541b1802e80431e8c3e294af004100be7be8003167e4cc41e49395005e0f9c01c8bb1008200fc3d187c528de52bc01a404187921a649a189650f461f0c479403980060f2c1b98c2d28de52bc0448963185500be0019395167e0b5413c80330e6600bc5d88bab007e020434c946f295e3cac0448041008e0ecc5d1402f86e20f2c60489a7134600bc616403384d61e9c1ca83672c421a442b99549028900561b18f7d00660f9c0018005167e00740278039000600149ca83e725ca2cfc01f86990dfa401c10a820508123f9c06381d721d60052027c003000a4e541b89007181200e64af800c80673df40018005003a0b5459f8039175600cc0018005167e007416a8039007e4e5413c946f295e0224020900500b6263c017404180062cfc9ca803f0dfa1e3434c86510f7a002c3bf8215040a010479583910e7613eca7c80871e4d01063da83ad26562ea201fc003175d00e600283711efa0f2c4d189a7185a) (q (ReplayFast.packedGroup 6 0x45e98bd515422f943c0810f03ca1eac01295e5173e578ca424025954208040278b50804700bc00980070b8e00049348bd2803f00045ed40178002282a009c7f5005d002e000800a80230d74202400ba90a27f2003c00b000e00ac1c18011236e01b2005c2f700160b54003802300560e0c008807116aa01b47be802b05ee002c16a800700462bc4079801f0049001e17b80130dca005c003802b00a60e642ff40079eb21fb400340178026002c16a82f7002e00ac009807115e201bc016402b800200ca012c2b90df61eec3df83bb02ba22643b889692369002e012800b00d9009601285c5001600049ec800300f900960058001000e51aa005c00b2a7d005e0cf8022801700dc17b85c30016004c01d803d006e00ec2e182f700261bcc00b800b07c600940ca92fd008600ac0b88093009605d407881fc8087002c01d82f700260834012c0970de60f8c0808313206e006c012812a807b005c1f18179122a03bc0ca8171111500ee17b8013002e1ff401d82f7002600f41ad835d002e002c3dd87b70f7e0144547870900aa17145858b3d0f22010c59c86530df646d40248961056a240c12e884b0a6e015a02ac2f7002600f42e1835b06ba002c0288709151e00ec37980170f761efc5978b090f22010c02a8b290df606ec0248699056a2a444258301125e1a42028cb5500760bdc009803d06ba002c35186f305ee170c3dd8af100e2007c3c881bb01e6010e04b94dd0de604040168241045e1bdc0c0403b86b600ce25a8bd4802752840f88c6c8017004c567803b00260f6c00589e70caa00045808f7d19ba0bdc53280770f760e344de805b0d3217940198907121e247c403870d249603fc35c85b30f4a1d3425584d709ba22fc30c80df0bde049a019c79105ee25948da9193003f0fa403840138b863df400182f707c61bcc04b80130612394c00f8493006623341fa805103cd00ce17b809707c6170c0ba829d122a06bca7b953b2a89004e17b85c307c614240098175053a2454a7b85ba8027142446683f5002600cc216817703cd004e1fa83e3227a004c24b810303cd002e7be95e3007600040058043205e1a4434984f92639010e17b9193056a0bdc2e185e500860f6c4de8acf1602017c66e404385820b140bc83e30de624540e7887d00b20dac049830e8017170c01d800105ee0f8c005817923260f1c9d181db290e23342df83012769002e2e1803b0002000c17b800b2a7658741b694ed03ce084442580428017000c1f1800b06da05dc081884514c9002e10894f10d22002caa484650c2900ee000800305ee0f8c2e186e712ea20bc3f6805d09e200ec03186c50d921ca486985b7078e0184012822921b22214a68406380060f8c16482c700c30db4084810329e500ee17b806500c200ea02ec2f700ba018c01d8065846e08a40e0403b8dce0f8c18290d9012200ea031c2f700c353b4a9284a11199017637385e500b6126c0ab405b8f661eec3db89bd159e2c0466e89e70f22194434c84f726ca258448189351e7e14dc2598c6880b30f8c1fa808f110e124c2df405580aa0c8c06d405587ea0ec418040378fe6015401b82f70b860d4a01bc2f7006e1bac8e1405585ee0f8ca9f402d8f221efc1f487d712c2224401695d480a72e9c2e28baa805f001c0174017886a005c04b85e307c601460bb8103035d013e36f8ad2809b17a49d38504806b1dfc01a40498776225444c891f12d20574a0287710fae2d02023d34f0141010e25284f512a500c6144829f1b7900260048001009100260ef800102d2057c0048fc9008600c40268e3e8013054c00080092192077c05c80eb01da014423d804d16ae397c6ff8e671cd20b9414684b70b5a58fc57983f5161900260ef8ceb008a09247e480b901da013c7be94af0fea00244d9804716ae014423a815316b6399c7398e610c3e02b2027c0451f9202e40ef804f00a300040a9816902be39c47e08e3e809f01147e480b90492169c5618009009b169c023c149028e02e488540418d461bec795402f8002502200ec5850bd217142948505261625844b388d711fa05342a1401593e60cd4520400d960604c4588400b89f6428a002cf7d000d00061ad8001001a0152000c00d163a52bc00080050de2003458e801500c2002c33887a7083e3df42c1802f086e011c23685c50099002e0068015163a46dc1788061000a002c000801d1efa1e9c01785830bd252dc4b388fd26120104a318047270e171427e80588017003400591b7163900ce2ea84bf0b7d002e00080050de2003458e8015001617240198671083e3df43d3802f0b0610dc02394af08da0184026c68f0dee03d2019c00d002a002c2e482f1163a000400286f1003a52bc3a18061008e3df42c2802f0dfa4ddc07a4017846200ac122961e800b00340028574801b0004006801700ce003600095e3000a32aca57800d000200cc00bc239002d00ce033800d801a578c000400d801a46dc02d4017ac3e022a006c001001a1fd400b82390de258dc19d936912ea022c453841f192a321c2948a652cd2321c2e58cb90f5a55445e28b8b26e24d9a00bc00d0fea00142b1400d80020034378803312ea0cec573400d800a158c0198001000a1e8ca3787a7193232a43f687fd0b06005c00681df09fa13fc6378021835a394a006c0050f32326464680211952) (ReplayFast.packedGroup 5 0xa600a8708804f0e1ca66401f803e007451a401f80060054587401b9efa00ba00ac01b002a00ba00dc03f003e09e4000835f04dd0056000801f007e005401382792b3600c4008835d0086005c1ce832d00922914007874903921e8c3e186c50ce228fc0208a3a802b00fc1ef87c70f9609e4000801f2b3600c4008835d0086005c1cf801504de0cb436287a3197a3304b308c3716e2471c65c4015807e0f7c00f820904f2000400f959b007e00c4008835d0036010c00b839d001e27cc00a8eb71dca0a4c70990c91b85006e01f801f04f20004816801b0052227a018c017073a00f400289fc803f005c00f838504f60a24021827900623aac09c8ec306424b5a018c017073a00f44fe80050c3a005c00f838505020a240188ceb1df5007e00b839d007a27f4002801f002e0e74000835d080a003c769401f806600bc00b839d007a27f47be82950086005c13c8001003e0d74755840501d60d4431683df124e0e0200fc29b008a3df400b82790002004c00f8fc923e633ac05c80bd269e03b474894af0c2a3b240a4861f153d00ce13c8047006600c400b839d007a27f4000835d001d011e00b839f007a0004023804b1769011e6dd804304f200047be8046809700140084043a36e00ba01fc03d003a27f201ec279007900ce002800b8016007601791b7002e0e640178bb300663df45db801d0dee1bec09a8bb0803b008c00b8399005e3df45db94af175200cc00e9269174d00ce00b8399005e00cca578ba88067005c1cc802f00663df45db40338046163400b839917662e9436b84ff0c2e2c843d585e9009a00cc070930900862ec41f488f90eda14a45d18923174e00fc0b9404994820e745f040438b1a3e2201fc3dd031900f6000948480771e9c017403980062c42018c0311b960a1c76940338df60132016c5ab005d00ae27f8023802600049a5801f00262eaa00fc0131472000c00b801328a1005e009800117b2009400f8033005e46dc01787a70056005c2c6877f004600045f086d5007216ac5ea402b805e3df401640258046005c000802f1efa0094016802b086a518c1238bd5173e164c01b8bd70bd21e3c982803d11ae054c90b402d80022f92015c02d004a000401587810f062f5438e8b9e805b00045e9402b805e008c00b80010056054c0b4803b005a00045cf802f0bd21e3c01e874317a900f6a6793048077000400b802b02d2009401195e50e3a2d445ea86df006e2f5c01cc03f007100dea57802e805700ac019c02f000200b6a578bd6805700bc0118017000216342f4878f0c4e23e447d88d711ca1d0c5ea81ff0a850096017874326f200bc7be8023002e))) (q (ReplayFast.packedGroup 4 0x160c00b8033003e14a4002400b802600ec0168007006e008c00d80430b06000c004801d003e29140198a3b1466108c8c78e288013007401e802b1465001600485e90b35000601791b7005e1e9c00085ab003d00060178003000a27f40008a3b002e00f47be8a4500161e9c2c18373004652bc0068032801700bc7be80130046000c522800b0daa27f43c187a70b0603e400a400b8b8e001c0188a32800300bc001803d000a27f43c1800b00023df40128013004629143c8800f147a004401480270b8e001ca318a3280531b6436689f312ea28fa008c02f000600f40058f7d000a291400089fd002600943c8800f147a1bf41b883d1002208e44f94027805e01e400ad4af0065003e01787a70f461f0c338800f0dee11b4347400f805e578c4f986d9000627f41e887a30f8619c47be8a450f06003c4be843f000d003e01787a30f8619c47be80a9001d004697b87331d8d00368df852911aa00264708f490bd2009a002c01d0007000401794af000a004401f80150006279400a8003001a00a4009800300820024728905f23e62b340fc40418052004c002816b022e2d1c0fc94f90342065c90785ba80530004002800306ba00a201fc361028d009e01387d8804b0094011403d803a290201cc7a3005d00ce51b801500720072018c02d1f3d) (q (ReplayFast.packedGroup 2 0x10c001803926f21f0c338847700120002002c003003a002c001803b005a00d40098007006e008c01c87c50086006c2c189fd000a13f400687ab0066007c5208a3b0f1e17a429486d50226274c00792e507a227cc01080c92319003e3d58019244e050451f400d80362912002c03b005a00dc00d8a450076) (ReplayFast.packedGroup 0 0x50076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38123 : (runProg 6 (evenMask 217) (s38123,get4 s38123 0) p38123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h89 h96 h100 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38123 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3322,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R Z4790 u76 76),Z811,Z811⟩,⟨Z1598,Z5470,Z1598,Z1598⟩,⟨Z2433,Z6909,Z2433,Z2433⟩⟩,⟨⟨Z247,Z3566,Z247,Z247⟩,⟨(R u28 Z975 28),(R Z4898 u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u100 Z1866 100),(R (R Z5612 u32 32) u96 96),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2620,Z7287,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z418 65),Z3775,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1126,Z5088,Z1126,Z1126⟩,⟨(R Z2052 u36 36),Z5760,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2832,Z7771,Z2832,Z2832⟩⟩,⟨⟨Z652,Z4114,Z652,Z652⟩,⟨(R (R Z1340 u92 92) u122 122),Z5270,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R (R Z2241 u105 105) u123 123),Z6043,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,(R (R (R Z4813 u32 32) u76 76) u96 96),Z886,Z886⟩,⟨Z1720,Z5506,Z1720,Z1720⟩,⟨Z2469,(R Z7007 u116 116),Z2469,Z2469⟩⟩,⟨⟨(R Z298 u69 69),Z3610,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z997,(R (R Z4953 u32 32) u96 96),Z997,Z997⟩,⟨(R u109 Z1911 109),(R (R Z5636 u32 32) u96 96),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2677,(R Z7459 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z485,Z3809,Z485,Z485⟩,⟨(R u71 Z1163 71),Z5138,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2074 100),Z5784,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2859,Z7790,Z2859,Z2859⟩⟩,⟨⟨Z691,Z4366,Z691,Z691⟩,⟨(R u28 Z1404 28),Z5318,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2271,Z6733,Z2271,Z2271⟩,(R (R (R Z3118 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,(R (R (R Z4835 u32 32) u76 76) u96 96),Z907,Z907⟩,⟨(R u100 Z1753 100),Z5541,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2499,(R Z7143 u116 116),Z2499,Z2499⟩⟩,⟨⟨(R u71 Z328 71),Z3671,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1051,(R (R Z4989 u32 32) u96 96),Z1051,Z1051⟩,⟨Z1952,(R (R Z5652 u32 32) u96 96),Z1952,Z1952⟩,⟨Z2761,Z7535,Z2761,Z2761⟩⟩,⟨⟨Z538,Z3859,Z538,Z538⟩,⟨Z1209,Z5182,Z1209,Z1209⟩,⟨Z2157,Z5840,Z2157,Z2157⟩,⟨Z2884,(R Z7851 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z720 7),Z4527,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u89 Z1484 89),Z5375,(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z6816 u116 116),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3505,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R Z4866 u76 76),Z943,Z943⟩,⟨(R u100 Z1794 100),Z5583,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2572,Z7218,Z2572,Z2572⟩⟩,⟨⟨(R u71 Z361 71),Z3716,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1084,Z5027,Z1084,Z1084⟩,⟨(R u7 Z1993 7),Z5739,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2800 126),(R Z7630 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u28 Z560 28),Z3882,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 (R u89 Z1271 89) 121),(R (R Z5236 u32 32) u96 96),(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨Z2200,Z5858,Z2200,Z2200⟩,(R Z2926 u116 116)⟩,⟨⟨Z762,(R Z4750 u76 76),Z762,Z762⟩,⟨(R u126 Z1545 126),(R (R Z5440 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2393 126),Z6886,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3337,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z4798 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1603 u96 96),Z5480,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u109 Z2439 109),Z6937,(R u109 Z2439 109),(R u109 Z2439 109)⟩⟩,⟨⟨Z272,Z3583,Z272,Z272⟩,⟨(R u28 Z979 28),(R (R Z4908 u32 32) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R u100 Z1870 100) u116 116),(R (R Z5616 u32 32) u96 96),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2634,Z7366,Z2634,Z2634⟩⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z3782,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨(R u7 Z1132 7),Z5105,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2057 100),Z5771,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2846,Z7776,Z2846,Z2846⟩⟩,⟨⟨Z656,Z4245,Z656,Z656⟩,⟨(R u28 Z1349 28),Z5292,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2246,Z6175,Z2246,Z2246⟩,(R u57 Z3021 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3422,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z891,(R Z4821 u76 76),Z891,Z891⟩,⟨(R Z1736 u36 36),(R (R Z5511 u32 32) u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2478 u64 64),Z7038,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z3632,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1017 u92 92),Z4960,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1925,(R (R Z5640 u32 32) u96 96),Z1925,Z1925⟩,⟨(R Z2687 u36 36),(R Z7488 u116 116),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R Z489 u76 76),Z3825,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u71 Z1171 71),Z5153,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z5788,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2864,Z7795,Z2864,Z2864⟩⟩,⟨⟨Z700,Z4418,Z700,Z700⟩,⟨(R u28 Z1414 28),(R (R Z5343 u32 32) u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u100 Z2279 100),Z6755,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R (R (R Z3123 u92 92) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3472,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z911,(R Z4850 u76 76),Z911,Z911⟩,⟨Z1757,Z5547,Z1757,Z1757⟩,⟨Z2503,Z7167,Z2503,Z2503⟩⟩,⟨⟨(R u71 Z332 71),Z3689,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1058,Z5006,Z1058,Z1058⟩,⟨Z1972,Z5713,Z1972,Z1972⟩,⟨(R (R Z2770 u113 113) u125 125),Z7583,(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩⟩,⟨⟨(R Z544 u76 76),Z3863,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1221,(R (R Z5195 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2162,Z5844,Z2162,Z2162⟩,Z2897⟩,⟨⟨(R u71 Z733 71),Z4602,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1500,Z5409,Z1500,Z1500⟩,⟨(R u62 Z2364 62),Z6852,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨Z162,Z3521,Z162,Z162⟩,⟨Z950,(R Z4874 u76 76),Z950,Z950⟩,⟨Z1817,(R (R Z5598 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2584,Z7257,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z365 71),Z3729,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1100,Z5049,Z1100,Z1100⟩,⟨(R u71 Z2007 71),Z5743,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2809 126),(R Z7641 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u28 Z565 28),Z3886,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 (R u89 Z1279 89) 121),(R (R Z5241 u32 32) u96 96),(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨Z2209,Z5862,Z2209,Z2209⟩,(R Z2930 u116 116)⟩,⟨⟨Z776,(R Z4761 u76 76),Z776,Z776⟩,⟨Z1566,Z5457,Z1566,Z1566⟩,⟨Z2407,Z6890,Z2407,Z2407⟩,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3355,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u89 (R u65 Z851 65) 89),(R Z4804 u76 76),(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨(R u1 Z1663 1),Z5494,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,(R Z6980 u116 116),Z2444,Z2444⟩⟩,⟨⟨Z290,Z3591,Z290,Z290⟩,⟨Z983,Z4915,Z983,Z983⟩,⟨(R Z1897 u45 45),(R (R Z5621 u32 32) u96 96),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R (R Z2661 u113 113) u116 116) u123 123),Z7412,(R (R (R Z2661 u113 113) u116 116) u123 123),(R (R (R Z2661 u113 113) u116 116) u123 123)⟩⟩,⟨⟨Z456,Z3793,Z456,Z456⟩,⟨(R u7 Z1141 7),(R (R Z5118 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2062 100),Z5775,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2850,Z7781,Z2850,Z2850⟩⟩,⟨⟨Z675,Z4306,Z675,Z675⟩,⟨(R u89 Z1381 89),Z5301,(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨Z2254,Z6457,Z2254,Z2254⟩,(R u57 Z3031 57)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3428,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R Z4825 u76 76),Z897,Z897⟩,⟨(R u100 Z1741 100),(R (R Z5516 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2486,Z7059,Z2486,Z2486⟩⟩,⟨⟨(R u7 Z315 7),Z3644,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z4978,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1931,(R (R Z5644 u32 32) u96 96),Z1931,Z1931⟩,⟨(R Z2692 u36 36),Z7503,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨Z503,Z3830,Z503,Z503⟩,⟨Z1177,Z5159,Z1177,Z1177⟩,⟨(R u57 Z2099 57),Z5803,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2869,(R Z7817 u116 116),Z2869,Z2869⟩⟩,⟨⟨Z704,(R (R Z4442 u32 32) u96 96),Z704,Z704⟩,⟨Z1447,(R (R Z5348 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u109 Z2323 109),Z6784,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u62 Z3181 62)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R Z4857 u76 76),Z917,Z917⟩,⟨Z1779,Z5557,Z1779,Z1779⟩,⟨(R u57 Z2509 57),Z7193,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3694,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1074 u69 69),Z5011,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1976,Z5723,Z1976,Z1976⟩,⟨(R u62 Z2780 62),Z7602,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z551,Z3874,Z551,Z551⟩,⟨(R Z1230 u96 96),(R (R Z5209 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2185 u105 105) u122 122),Z5848,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z2907⟩,⟨⟨(R u71 Z742 71),(R Z4736 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 Z1518 62),Z5430,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6858,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3211⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3545,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z966,(R Z4886 u76 76),Z966,Z966⟩,⟨(R u100 Z1849 100),(R (R Z5603 u32 32) u96 96),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R (R Z2607 u113 113) u116 116) u122 122),Z7261,(R (R (R Z2607 u113 113) u116 116) u122 122),(R (R (R Z2607 u113 113) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),Z3754,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1113,Z5058,Z1113,Z1113⟩,⟨(R u71 Z2016 71),Z5747,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2816 126),(R Z7658 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R Z3998 u32 32) u76 76) u96 96),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 Z1299 28),(R (R Z5245 u32 32) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2222,Z5868,Z2222,Z2222⟩,(R u57 Z2939 57)⟩,⟨⟨Z788,(R Z4770 u76 76),Z788,Z788⟩,⟨(R Z1576 u32 32),Z5461,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R Z2423 u45 45),Z6895,(R Z2423 u45 45),(R Z2423 u45 45)⟩,(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R Z4809 u76 76),Z873,Z873⟩,⟨(R u65 Z1692 65),Z5501,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2456,Z7001,Z2456,Z2456⟩⟩,⟨⟨(R Z294 u69 69),Z3596,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z987 28),Z4933,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1903,(R (R Z5632 u32 32) u96 96),Z1903,Z1903⟩,⟨Z2667,Z7454,Z2667,Z2667⟩⟩,⟨⟨Z473,Z3801,Z473,Z473⟩,⟨(R u7 Z1148 7),(R (R Z5123 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,Z5780,Z2070,Z2070⟩,⟨Z2855,Z7786,Z2855,Z2855⟩⟩,⟨⟨Z680,(R (R Z4319 u32 32) u96 96),Z680,Z680⟩,⟨(R u28 Z1397 28),Z5308,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2264 u36 36),Z6723,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3071⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3445,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z903,(R (R (R Z4831 u32 32) u76 76) u96 96),Z903,Z903⟩,⟨(R u100 Z1749 100),(R (R Z5520 u32 32) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2493,Z7119,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z320 71),Z3651,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1032,(R (R Z4984 u32 32) u96 96),Z1032,Z1032⟩,⟨Z1945,(R (R Z5648 u32 32) u96 96),Z1945,Z1945⟩,⟨Z2740,Z7518,Z2740,Z2740⟩⟩,⟨⟨Z518,Z3839,Z518,Z518⟩,⟨(R Z1204 u32 32),Z5174,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2145,Z5814,Z2145,Z2145⟩,⟨Z2875,Z7831,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4462 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1461,Z5363,Z1461,Z1461⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R Z6804 u116 116),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,(R u62 Z3190 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3498,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,(R Z4862 u76 76),Z938,Z938⟩,⟨(R Z1790 u36 36),Z5574,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2561,(R Z7200 u116 116),Z2561,Z2561⟩⟩,⟨⟨(R u7 Z341 7),Z3710,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1078,Z5017,Z1078,Z1078⟩,⟨(R u7 Z1986 7),Z5735,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2787 62),(R Z7616 u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z555,Z3878,Z555,Z555⟩,⟨(R Z1234 u96 96),Z5220,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2189,Z5852,Z2189,Z2189⟩,Z2914⟩,⟨⟨(R u71 Z749 71),(R Z4745 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1533 126),(R (R Z5436 u32 32) u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2386 126),Z6878,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3550,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z970,(R Z4891 u76 76),Z970,Z970⟩,⟨(R u100 Z1857 100),(R (R Z5607 u32 32) u96 96),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7266,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z3759,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1121,Z5069,Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z5751,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2826,Z7701,Z2826,Z2826⟩⟩,⟨⟨(R u109 Z635 109),(R Z4023 u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u89 Z1319 89),Z5262,(R u89 Z1319 89),(R u89 Z1319 89)⟩,⟨(R Z2237 u105 105),(R Z6023 u116 116),(R Z2237 u105 105),(R Z2237 u105 105)⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4777 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1592,Z5466,Z1592,Z1592⟩,⟨(R u109 Z2429 109),(R Z6899 u116 116),(R u109 Z2429 109),(R u109 Z2429 109)⟩,(R Z3315 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z4792 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1600 u96 96),Z5471,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2435,Z6911,Z2435,Z2435⟩⟩,⟨⟨Z267,Z3568,Z267,Z267⟩,⟨Z976,(R Z4899 u76 76),Z976,Z976⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z5613 u32 32) u96 96),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2621,(R Z7288 u116 116),Z2621,Z2621⟩⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z3776,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨Z1127,(R (R Z5089 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z2053 u36 36),Z5768,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2833,Z7772,Z2833,Z2833⟩⟩,⟨⟨Z653,(R (R Z4138 u32 32) u96 96),Z653,Z653⟩,⟨Z1341,Z5271,Z1341,Z1341⟩,⟨Z2242,Z6067,Z2242,Z2242⟩,(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z887,(R Z4816 u76 76),Z887,Z887⟩,⟨Z1729,Z5507,Z1729,Z1729⟩,⟨Z2472,Z7008,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z304 7),Z3611,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z999,Z4955,Z999,Z999⟩,⟨(R u109 Z1914 109),(R (R Z5637 u32 32) u96 96),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2679,Z7460,Z2679,Z2679⟩⟩,⟨⟨Z486,Z3818,Z486,Z486⟩,⟨(R u71 Z1165 71),Z5141,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2075 100),Z5785,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2860,(R Z7792 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z695,(R (R Z4369 u32 32) u96 96),Z695,Z695⟩,⟨(R u28 Z1408 28),(R (R Z5327 u32 32) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u100 Z2273 100),Z6739,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R (R (R Z4836 u32 32) u76 76) u96 96),Z908,Z908⟩,⟨(R u100 Z1754 100),Z5542,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2500,Z7144,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z329 71),Z3672,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1053,(R (R Z4990 u32 32) u96 96),Z1053,Z1053⟩,⟨Z1954,Z5710,Z1954,Z1954⟩,⟨(R (R Z2766 u113 113) u125 125),(R Z7537 u116 116),(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩⟩,⟨⟨(R Z540 u76 76),Z3860,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1212,Z5188,Z1212,Z1212⟩,⟨Z2159,Z5841,Z2159,Z2159⟩,⟨Z2885,(R Z7852 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z722 7),Z4541,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u89 Z1485 89),Z5376,(R u89 Z1485 89),(R u89 Z1485 89)⟩,⟨Z2348,Z6830,Z2348,Z2348⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3506,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,(R Z4867 u76 76),Z945,Z945⟩,⟨(R u100 Z1797 100),Z5584,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2576,Z7223,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z362 71),Z3718,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1087,Z5036,Z1087,Z1087⟩,⟨(R u7 Z1995 7),Z5740,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2803 126),Z7631,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u28 Z562 28),Z3883,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 (R u89 Z1274 89) 121),(R (R Z5237 u32 32) u96 96),(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨Z2204,Z5859,Z2204,Z2204⟩,(R Z2927 u116 116)⟩,⟨⟨Z765,(R Z4753 u76 76),Z765,Z765⟩,⟨(R u126 Z1546 126),(R (R Z5441 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2394 126),Z6887,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3351,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1604 u96 96),Z5488,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u109 Z2440 109),Z6955,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨Z287,Z3585,Z287,Z287⟩,⟨Z980,Z4910,Z980,Z980⟩,⟨Z1871,(R (R Z5618 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2635,(R Z7368 u116 116),Z2635,Z2635⟩⟩,⟨⟨Z440,Z3784,Z440,Z440⟩,⟨(R u7 Z1135 7),Z5108,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,Z5772,Z2058,Z2058⟩,⟨Z2847,Z7777,Z2847,Z2847⟩⟩,⟨⟨Z657,Z4254,Z657,Z657⟩,⟨Z1358,Z5296,Z1358,Z1358⟩,⟨Z2248,Z6313,Z2248,Z2248⟩,(R u57 Z3022 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3424,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,(R Z4822 u76 76),Z892,Z892⟩,⟨(R Z1738 u36 36),(R (R Z5512 u32 32) u96 96),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2479 u64 64),Z7044,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z3633,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z4966 u32 32) u96 96),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1926,(R (R Z5641 u32 32) u96 96),Z1926,Z1926⟩,⟨(R Z2689 u36 36),Z7490,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R Z490 u76 76),Z3826,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u71 Z1172 71),Z5154,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),Z5796,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2865,(R Z7796 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z701,(R (R Z4430 u32 32) u96 96),Z701,Z701⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5345 u32 32) u96 96),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u100 Z2282 100),Z6760,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3473,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z913,(R Z4853 u76 76),Z913,Z913⟩,⟨Z1758,Z5548,Z1758,Z1758⟩,⟨Z2504,(R Z7168 u116 116),Z2504,Z2504⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3690,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1070 u69 69),Z5007,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1973,Z5714,Z1973,Z1973⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z7586 u116 116),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩⟩,⟨⟨Z545,Z3866,Z545,Z545⟩,⟨Z1224,Z5197,Z1224,Z1224⟩,⟨Z2175,Z5845,Z2175,Z2175⟩,(R Z2899 u64 64)⟩,⟨⟨(R u71 Z736 71),Z4614,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 Z1507 62),Z5414,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2365 62),(R Z6854 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u126 Z3208 126)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3524,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z952,(R Z4875 u76 76),Z952,Z952⟩,⟨(R u100 Z1845 100),(R (R Z5599 u32 32) u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2585,Z7258,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z366 71),Z3732,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1102,Z5052,Z1102,Z1102⟩,⟨(R u71 Z2010 71),Z5744,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2812 126),Z7652,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u28 Z566 28),(R Z3979 u76 76),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 (R u89 Z1280 89) 121),(R (R Z5242 u32 32) u96 96),(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨Z2210,Z5864,Z2210,Z2210⟩,(R u57 Z2933 57)⟩,⟨⟨(R Z779 u32 32),(R Z4762 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1568,Z5458,Z1568,Z1568⟩,⟨Z2411,Z6892,Z2411,Z2411⟩,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3357,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u89 (R u65 Z854 65) 89),(R Z4806 u76 76),(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨(R u1 Z1666 1),Z5495,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2446,Z6983,Z2446,Z2446⟩⟩,⟨⟨Z291,Z3593,Z291,Z291⟩,⟨(R u28 Z984 28),Z4919,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u109 Z1899 109),(R (R Z5622 u32 32) u96 96),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R (R Z2663 u113 113) u116 116) u123 123),Z7430,(R (R (R Z2663 u113 113) u116 116) u123 123),(R (R (R Z2663 u113 113) u116 116) u123 123)⟩⟩,⟨⟨Z459,Z3795,Z459,Z459⟩,⟨(R u7 Z1143 7),(R (R Z5120 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2067 100),Z5776,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2852,Z7782,Z2852,Z2852⟩⟩,⟨⟨Z677,Z4310,Z677,Z677⟩,⟨Z1384,Z5304,Z1384,Z1384⟩,⟨Z2255,Z6597,Z2255,Z2255⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3430,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,(R (R (R Z4827 u32 32) u76 76) u96 96),Z899,Z899⟩,⟨Z1743,(R (R Z5517 u32 32) u96 96),Z1743,Z1743⟩,⟨Z2487,Z7073,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z316 7),Z3645,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z4980 u32 32) u96 96),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1935,(R (R Z5645 u32 32) u96 96),Z1935,Z1935⟩,⟨Z2719,Z7508,Z2719,Z2719⟩⟩,⟨⟨Z514,Z3833,Z514,Z514⟩,⟨Z1182,Z5164,Z1182,Z1182⟩,⟨Z2136,Z5805,Z2136,Z2136⟩,⟨Z2872,Z7824,Z2872,Z2872⟩⟩,⟨⟨Z705,(R (R Z4451 u32 32) u96 96),Z705,Z705⟩,⟨Z1449,(R (R Z5349 u32 32) u96 96),Z1449,Z1449⟩,⟨(R u109 Z2325 109),Z6789,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u62 Z3182 62)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,(R Z4858 u76 76),Z924,Z924⟩,⟨(R Z1787 u36 36),Z5566,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2512 57),Z7195,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3696,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1075 u69 69),Z5014,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1977,Z5732,Z1977,Z1977⟩,⟨(R u62 Z2781 62),(R Z7603 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u28 Z552 28),Z3875,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1231,Z5216,Z1231,Z1231⟩,⟨(R (R Z2186 u105 105) u122 122),Z5849,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z2908⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 Z1519 62),(R (R Z5432 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6866,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3231⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3546,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z967,(R Z4887 u76 76),Z967,Z967⟩,⟨(R u100 Z1851 100),(R (R Z5604 u32 32) u96 96),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R (R Z2608 u113 113) u116 116) u122 122),Z7262,(R (R (R Z2608 u113 113) u116 116) u122 122),(R (R (R Z2608 u113 113) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),Z3756,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1114,(R (R Z5060 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z5748,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2818 126),Z7659,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z625 u45 45),(R (R (R Z3999 u32 32) u76 76) u96 96),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 Z1300 28),(R (R Z5246 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2224,Z5869,Z2224,Z2224⟩,(R u57 Z2940 57)⟩,⟨⟨Z799,(R (R (R Z4771 u32 32) u76 76) u96 96),Z799,Z799⟩,⟨(R Z1578 u32 32),Z5462,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2426,Z6896,Z2426,Z2426⟩,(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z879,(R Z4810 u76 76),Z879,Z879⟩,⟨(R u65 Z1698 65),Z5502,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,Z7002,Z2459,Z2459⟩⟩,⟨⟨(R Z295 u69 69),Z3602,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z988 28),(R (R Z4939 u32 32) u96 96),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u109 Z1905 109),(R (R Z5633 u32 32) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2668,Z7456,Z2668,Z2668⟩⟩,⟨⟨Z476,Z3803,Z476,Z476⟩,⟨(R u7 Z1149 7),(R (R Z5124 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z5781,Z2071,Z2071⟩,⟨Z2856,Z7787,Z2856,Z2856⟩⟩,⟨⟨Z683,Z4334,Z683,Z683⟩,⟨(R u28 Z1398 28),Z5310,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2267 u36 36),Z6725,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u28 Z3080 28)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3447,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z904,(R (R (R Z4832 u32 32) u76 76) u96 96),Z904,Z904⟩,⟨(R u100 Z1750 100),Z5536,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2495,Z7137,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z321 71),Z3661,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1044,(R (R Z4985 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1948,(R (R Z5649 u32 32) u96 96),Z1948,Z1948⟩,⟨Z2741,(R Z7520 u116 116),Z2741,Z2741⟩⟩,⟨⟨Z519,Z3840,Z519,Z519⟩,⟨Z1205,Z5175,Z1205,Z1205⟩,⟨Z2147,Z5816,Z2147,Z2147⟩,⟨Z2876,(R Z7838 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4463 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1469 u25 25),Z5366,(R Z1469 u25 25),(R Z1469 u25 25)⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z6807,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,(R u62 Z3191 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3500,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,(R Z4863 u76 76),Z940,Z940⟩,⟨Z1791,Z5575,Z1791,Z1791⟩,⟨Z2563,Z7201,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z342 7),Z3712,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1079,Z5018,Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z5736,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2789 62),Z7624,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u28 Z556 28),Z3879,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 (R u89 Z1265 89) 121),Z5221,(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨Z2194,Z5855,Z2194,Z2194⟩,Z2920⟩,⟨⟨(R u71 Z751 71),(R Z4747 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1535 126),(R (R Z5437 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2388 126),(R Z6879 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3551,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z972 28),(R Z4892 u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u100 Z1859 100),(R (R Z5608 u32 32) u96 96),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2613,Z7267,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z392 1),Z3760,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1123,Z5070,Z1123,Z1123⟩,⟨(R u71 Z2023 71),Z5752,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2827,(R Z7703 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u109 Z638 109),(R Z4030 u76 76),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u89 Z1320 89),Z5264,(R u89 Z1320 89),(R u89 Z1320 89)⟩,⟨(R (R Z2238 u105 105) u123 123),Z6029,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,(R u57 (R Z2948 u25 25) 57)⟩,⟨⟨(R Z808 u96 96),(R Z4782 u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1594,Z5467,Z1594,Z1594⟩,⟨(R u109 Z2430 109),Z6900,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3328,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z4793 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1601 u96 96),Z5476,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2437,Z6912,Z2437,Z2437⟩⟩,⟨⟨Z269,Z3570,Z269,Z269⟩,⟨Z977,(R Z4901 u76 76),Z977,Z977⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5614 u32 32) u96 96),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2623,(R Z7292 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z424 65),Z3778,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1128,Z5098,Z1128,Z1128⟩,⟨(R Z2055 u36 36),Z5769,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2836,(R Z7774 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z654,Z4177,Z654,Z654⟩,⟨(R u28 Z1346 28),Z5274,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2243,Z6071,Z2243,Z2243⟩,(R u57 Z3019 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z888,(R Z4817 u76 76),Z888,Z888⟩,⟨(R Z1734 u36 36),Z5508,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2475 u64 64),Z7031,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z3613,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1002,Z4956,Z1002,Z1002⟩,⟨(R Z1920 u69 69),(R (R Z5638 u32 32) u96 96),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2681,Z7483,Z2681,Z2681⟩⟩,⟨⟨(R Z487 u76 76),Z3823,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u71 Z1167 71),Z5151,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2076,Z5786,Z2076,Z2076⟩,⟨Z2862,Z7793,Z2862,Z2862⟩⟩,⟨⟨Z696,(R (R Z4370 u32 32) u96 96),Z696,Z696⟩,⟨(R u28 Z1409 28),(R (R Z5341 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2274,Z6744,Z2274,Z2274⟩,(R (R (R Z3120 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,(R (R (R Z4837 u32 32) u76 76) u96 96),Z909,Z909⟩,⟨Z1755,Z5544,Z1755,Z1755⟩,⟨Z2501,Z7155,Z2501,Z2501⟩⟩,⟨⟨(R u71 Z330 71),Z3675,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1054,Z5002,Z1054,Z1054⟩,⟨Z1963,Z5711,Z1963,Z1963⟩,⟨(R (R Z2767 u113 113) u125 125),Z7538,(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩⟩,⟨⟨(R Z541 u76 76),Z3861,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1215,Z5189,Z1215,Z1215⟩,⟨Z2160,Z5842,Z2160,Z2160⟩,Z2888⟩,⟨⟨(R u7 Z723 7),Z4570,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1487,Z5380,Z1487,Z1487⟩,⟨(R u62 Z2360 62),Z6834,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3517,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,(R Z4869 u76 76),Z947,Z947⟩,⟨(R u100 Z1799 100),Z5585,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2581,Z7224,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z363 71),Z3719,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1088,Z5040,Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z5741,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2806 126),Z7634,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u28 Z563 28),Z3884,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 (R u89 Z1276 89) 121),(R (R Z5238 u32 32) u96 96),(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨Z2206,Z5860,Z2206,Z2206⟩,Z2928⟩,⟨⟨Z771,(R (R (R Z4755 u32 32) u76 76) u96 96),Z771,Z771⟩,⟨(R Z1547 u96 96),(R (R Z5442 u32 32) u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2401,Z6888,Z2401,Z2401⟩,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u89 (R u65 Z845 65) 89),(R Z4802 u76 76),(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨Z1605,Z5490,Z1605,Z1605⟩,⟨(R u109 Z2441 109),(R Z6957 u116 116),(R u109 Z2441 109),(R u109 Z2441 109)⟩⟩,⟨⟨Z288,Z3586,Z288,Z288⟩,⟨(R u28 Z981 28),Z4911,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1893 u45 45),(R (R Z5619 u32 32) u96 96),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2658,Z7369,Z2658,Z2658⟩⟩,⟨⟨Z452,Z3786,Z452,Z452⟩,⟨(R u7 Z1137 7),(R (R Z5116 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2059,Z5773,Z2059,Z2059⟩,⟨Z2848,Z7778,Z2848,Z2848⟩⟩,⟨⟨Z663,(R (R Z4262 u32 32) u96 96),Z663,Z663⟩,⟨(R u89 Z1378 89),Z5299,(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨Z2249,Z6315,Z2249,Z2249⟩,(R u57 Z3029 57)⟩⟩,⟨⟨⟨Z35,Z3425,Z35,Z35⟩,⟨Z894,(R Z4823 u76 76),Z894,Z894⟩,⟨(R u100 Z1739 100),(R (R Z5514 u32 32) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2480 u64 64),Z7049,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z3635,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1019 u116 116),Z4975,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1927,(R (R Z5642 u32 32) u96 96),Z1927,Z1927⟩,⟨(R Z2690 u36 36),Z7492,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R Z492 u76 76),Z3827,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u71 Z1174 71),Z5155,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),Z5800,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2866,(R Z7806 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z702,(R (R Z4434 u32 32) u96 96),Z702,Z702⟩,⟨(R (R u28 Z1416 28) u32 32),(R (R Z5346 u32 32) u96 96),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u100 Z2285 100),Z6761,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3475,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z914,(R Z4855 u76 76),Z914,Z914⟩,⟨Z1763,Z5549,Z1763,Z1763⟩,⟨Z2505,(R Z7172 u116 116),Z2505,Z2505⟩⟩,⟨⟨Z334,Z3691,Z334,Z334⟩,⟨(R Z1072 u69 69),Z5009,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1974,Z5715,Z1974,Z1974⟩,⟨(R u62 Z2774 62),Z7597,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z547,Z3868,Z547,Z547⟩,⟨Z1227,Z5202,Z1227,Z1227⟩,⟨Z2177,Z5846,Z2177,Z2177⟩,(R Z2900 u64 64)⟩,⟨⟨(R u71 Z739 71),Z4654,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 Z1509 62),(R (R Z5418 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2367 62),Z6855,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u126 Z3209 126)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3528,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z961,(R Z4883 u76 76),Z961,Z961⟩,⟨(R u100 Z1846 100),(R (R Z5601 u32 32) u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2586,Z7259,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z367 71),Z3750,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1103,Z5054,Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z5745,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2813 126),Z7653,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z599,(R Z3986 u76 76),Z599,Z599⟩,⟨(R u89 Z1282 89),(R (R Z5243 u32 32) u96 96),(R u89 Z1282 89),(R u89 Z1282 89)⟩,⟨Z2212,Z5866,Z2212,Z2212⟩,(R u57 Z2936 57)⟩,⟨⟨Z780,(R Z4764 u76 76),Z780,Z780⟩,⟨Z1569,Z5459,Z1569,Z1569⟩,⟨Z2418,Z6893,Z2418,Z2418⟩,(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R Z4807 u76 76),Z864,Z864⟩,⟨(R u1 Z1672 1),Z5496,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2452,Z6988,Z2452,Z2452⟩⟩,⟨⟨Z292,Z3594,Z292,Z292⟩,⟨(R u28 Z985 28),(R (R Z4924 u32 32) u96 96),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1900,(R (R Z5623 u32 32) u96 96),Z1900,Z1900⟩,⟨(R (R Z2664 u116 116) u123 123),Z7435,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z461,Z3799,Z461,Z461⟩,⟨(R u7 Z1145 7),(R (R Z5121 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2068 100),Z5777,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2853,Z7783,Z2853,Z2853⟩⟩,⟨⟨Z678,(R (R Z4317 u32 32) u96 96),Z678,Z678⟩,⟨(R (R Z1392 u92 92) u123 123),Z5305,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2258,(R Z6695 u116 116),Z2258,Z2258⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3441,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z901,(R (R (R Z4828 u32 32) u76 76) u96 96),Z901,Z901⟩,⟨Z1744,(R (R Z5518 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2489,Z7078,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z317 7),Z3647,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1023,(R (R Z4981 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1936,(R (R Z5646 u32 32) u96 96),Z1936,Z1936⟩,⟨Z2735,(R Z7510 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z515,Z3835,Z515,Z515⟩,⟨Z1195,Z5172,Z1195,Z1195⟩,⟨Z2138,Z5809,Z2138,Z2138⟩,⟨Z2873,Z7827,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4457 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1450,(R (R Z5350 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u109 Z2330 109),(R Z6791 u116 116),(R u109 Z2330 109),(R u109 Z2330 109)⟩,(R u62 Z3183 62)⟩⟩,⟨⟨⟨Z87,Z3493,Z87,Z87⟩,⟨Z926,(R Z4859 u76 76),Z926,Z926⟩,⟨(R Z1788 u36 36),Z5570,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2518 57),Z7198,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3707,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1076,Z5015,Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z5733,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2783 62),Z7604,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z553,Z3876,Z553,Z553⟩,⟨(R Z1232 u96 96),Z5218,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2187 u105 105) u122 122),Z5850,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z2912⟩,⟨⟨(R u71 Z746 71),(R Z4741 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 Z1520 62),(R (R Z5433 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6869,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3547,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z968,(R Z4888 u76 76),Z968,Z968⟩,⟨(R u100 Z1853 100),(R (R Z5605 u32 32) u96 96),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R (R Z2610 u113 113) u116 116) u122 122),(R Z7263 u116 116),(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R (R Z2610 u113 113) u116 116) u122 122)⟩⟩,⟨⟨Z386,Z3757,Z386,Z386⟩,⟨Z1116,Z5067,Z1116,Z1116⟩,⟨(R u71 Z2019 71),Z5749,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2821,(R Z7665 u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u109 Z629 109),(R Z4014 u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u28 Z1302 28),Z5258,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2233,Z5871,Z2233,Z2233⟩,(R u57 Z2942 57)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4773 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1579,Z5463,Z1579,Z1579⟩,⟨(R Z2427 u45 45),Z6897,(R Z2427 u45 45),(R Z2427 u45 45)⟩,(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R Z4811 u76 76),Z882,Z882⟩,⟨(R (R Z1706 u105 105) u113 113),Z5503,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2461,Z7004,Z2461,Z2461⟩⟩,⟨⟨(R Z296 u69 69),Z3606,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z989,Z4946,Z989,Z989⟩,⟨(R u109 Z1908 109),(R (R Z5634 u32 32) u96 96),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2671,Z7457,Z2671,Z2671⟩⟩,⟨⟨Z483,Z3805,Z483,Z483⟩,⟨(R u71 Z1158 71),(R (R Z5125 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,Z5782,Z2072,Z2072⟩,⟨Z2857,Z7788,Z2857,Z2857⟩⟩,⟨⟨Z686,Z4350,Z686,Z686⟩,⟨(R u28 Z1402 28),Z5312,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2269,Z6726,Z2269,Z2269⟩,(R u28 Z3091 28)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z905,(R (R (R Z4833 u32 32) u76 76) u96 96),Z905,Z905⟩,⟨(R u100 Z1751 100),Z5539,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2497,Z7138,Z2497,Z2497⟩⟩,⟨⟨(R u71 Z322 71),Z3663,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1046,(R (R Z4987 u32 32) u96 96),Z1046,Z1046⟩,⟨Z1949,(R (R Z5650 u32 32) u96 96),Z1949,Z1949⟩,⟨Z2744,Z7531,Z2744,Z2744⟩⟩,⟨⟨Z531,Z3854,Z531,Z531⟩,⟨(R Z1207 u32 32),Z5177,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2151,Z5838,Z2151,Z2151⟩,⟨Z2877,(R Z7844 u116 116),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4466 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1470 u25 25),Z5370,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6809,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,(R u62 Z3192 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3501,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z941,(R Z4864 u76 76),Z941,Z941⟩,⟨(R u100 Z1792 100),Z5579,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2564,Z7202,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z343 7),Z3713,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1081,Z5019,Z1081,Z1081⟩,⟨(R u7 Z1990 7),Z5737,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2790 62),Z7627,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z557,Z3880,Z557,Z557⟩,⟨(R u121 (R u89 Z1268 89) 121),(R (R Z5222 u32 32) u96 96),(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨Z2196,Z5856,Z2196,Z2196⟩,Z2924⟩,⟨⟨Z754,(R Z4748 u76 76),Z754,Z754⟩,⟨(R u126 Z1536 126),(R (R Z5438 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2390 126),Z6884,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3563,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R Z4895 u76 76),Z973,Z973⟩,⟨(R u100 Z1862 100),(R (R Z5610 u32 32) u96 96),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2616,Z7278,Z2616,Z2616⟩⟩,⟨⟨(R u1 Z398 1),Z3762,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1124,(R (R Z5075 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2030,Z5754,Z2030,Z2030⟩,⟨Z2830,(R Z7728 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u109 Z641 109),(R Z4042 u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u89 Z1322 89),Z5265,(R u89 Z1322 89),(R u89 Z1322 89)⟩,⟨(R (R Z2239 u105 105) u123 123),Z6031,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R (R Z4786 u32 32) u76 76) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1595,Z5468,Z1595,Z1595⟩,⟨(R u109 Z2431 109),Z6902,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3335,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z4797 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1602 u96 96),Z5479,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u109 Z2438 109),Z6923,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨Z270,Z3581,Z270,Z270⟩,⟨(R u28 Z978 28),(R Z4903 u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R Z5615 u32 32) u96 96),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2632,Z7298,Z2632,Z2632⟩⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z3780,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨Z1129,(R (R Z5102 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z2056 u36 36),Z5770,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2838,Z7775,Z2838,Z2838⟩⟩,⟨⟨Z655,Z4179,Z655,Z655⟩,⟨(R u28 Z1347 28),Z5275,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2245,Z6173,Z2245,Z2245⟩,(R u57 Z3020 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z890,(R Z4819 u76 76),Z890,Z890⟩,⟨(R Z1735 u36 36),(R (R Z5510 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2477 u64 64),(R Z7032 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z3620,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1008,Z4959,Z1008,Z1008⟩,⟨Z1924,(R (R Z5639 u32 32) u96 96),Z1924,Z1924⟩,⟨Z2684,(R Z7484 u116 116),Z2684,Z2684⟩⟩,⟨⟨(R Z488 u76 76),Z3824,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u71 Z1169 71),Z5152,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2080,Z5787,Z2080,Z2080⟩,⟨Z2863,(R Z7794 u116 116),Z2863,Z2863⟩⟩,⟨⟨Z699,(R (R Z4371 u32 32) u96 96),Z699,Z699⟩,⟨(R u28 Z1410 28),(R (R Z5342 u32 32) u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2276 100),Z6749,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3471,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z910,(R Z4849 u76 76),Z910,Z910⟩,⟨Z1756,Z5545,Z1756,Z1756⟩,⟨Z2502,Z7158,Z2502,Z2502⟩⟩,⟨⟨(R u71 Z331 71),Z3677,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1056,Z5005,Z1056,Z1056⟩,⟨Z1971,Z5712,Z1971,Z1971⟩,⟨(R Z2769 u125 125),Z7560,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z543 u76 76),Z3862,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1220,Z5190,Z1220,Z1220⟩,⟨Z2161,Z5843,Z2161,Z2161⟩,Z2890⟩,⟨⟨(R u7 Z725 7),Z4586,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1497 u125 125),Z5381,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2362 62),(R Z6837 u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u126 Z3203 126)⟩⟩,⟨⟨⟨Z141,Z3519,Z141,Z141⟩,⟨Z948,(R Z4870 u76 76),Z948,Z948⟩,⟨Z1805,Z5586,Z1805,Z1805⟩,⟨Z2582,Z7239,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z364 71),Z3722,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1098,Z5043,Z1098,Z1098⟩,⟨(R u7 Z1997 7),Z5742,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2807 126),Z7639,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z564,Z3885,Z564,Z564⟩,⟨(R u121 (R u89 Z1277 89) 121),(R (R Z5240 u32 32) u96 96),(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨Z2207,Z5861,Z2207,Z2207⟩,(R Z2929 u116 116)⟩,⟨⟨Z773,(R Z4759 u76 76),Z773,Z773⟩,⟨Z1553,Z5454,Z1553,Z1553⟩,⟨Z2406,Z6889,Z2406,Z2406⟩,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z4803 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z5493,Z1659,Z1659⟩,⟨(R u109 Z2443 109),Z6978,(R u109 Z2443 109),(R u109 Z2443 109)⟩⟩,⟨⟨Z289,Z3589,Z289,Z289⟩,⟨Z982,Z4914,Z982,Z982⟩,⟨Z1894,(R (R Z5620 u32 32) u96 96),Z1894,Z1894⟩,⟨(R (R (R Z2660 u113 113) u116 116) u123 123),(R Z7381 u116 116),(R (R (R Z2660 u113 113) u116 116) u123 123),(R (R (R Z2660 u113 113) u116 116) u123 123)⟩⟩,⟨⟨Z453,Z3789,Z453,Z453⟩,⟨(R u7 Z1139 7),(R (R Z5117 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2061 100),Z5774,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2849,(R Z7780 u116 116),Z2849,Z2849⟩⟩,⟨⟨Z664,(R (R Z4263 u32 32) u96 96),Z664,Z664⟩,⟨(R u89 Z1379 89),Z5300,(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨Z2252,(R Z6343 u116 116),Z2252,Z2252⟩,(R u57 Z3030 57)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3427,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z895,(R Z4824 u76 76),Z895,Z895⟩,⟨(R u100 Z1740 100),(R (R Z5515 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2485,Z7050,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z314 7),Z3642,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z4977,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1928,(R (R Z5643 u32 32) u96 96),Z1928,Z1928⟩,⟨(R Z2691 u36 36),(R Z7499 u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z493,Z3829,Z493,Z493⟩,⟨(R u71 Z1175 71),Z5156,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),Z5802,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2868,(R Z7813 u116 116),Z2868,Z2868⟩⟩,⟨⟨Z703,(R (R Z4441 u32 32) u96 96),Z703,Z703⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5347 u32 32) u96 96),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R Z2291 u76 76),(R Z6762 u116 116),(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,(R Z4856 u76 76),Z915,Z915⟩,⟨Z1765,Z5552,Z1765,Z1765⟩,⟨Z2506,Z7189,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z335 7),Z3692,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1073 u69 69),Z5010,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1975,Z5716,Z1975,Z1975⟩,⟨(R u62 Z2777 62),Z7601,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u28 Z549 28),Z3873,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1229 u96 96),Z5205,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2183 u105 105) u122 122),Z5847,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,(R Z2904 u64 64)⟩,⟨⟨(R u71 Z740 71),Z4730,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 Z1510 62),Z5425,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2368 62),Z6857,(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3531,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z964,(R Z4884 u76 76),Z964,Z964⟩,⟨(R u100 Z1848 100),(R (R Z5602 u32 32) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2605,Z7260,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z368 71),Z3752,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1105,Z5056,Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z5746,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2815 126),Z7656,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z620,(R (R (R Z3997 u32 32) u76 76) u96 96),Z620,Z620⟩,⟨Z1288,(R (R Z5244 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2220,Z5867,Z2220,Z2220⟩,(R u57 Z2938 57)⟩,⟨⟨(R Z783 u32 32),(R Z4765 u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1574 u32 32),Z5460,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2420,Z6894,Z2420,Z2420⟩,(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z866,(R Z4808 u76 76),Z866,Z866⟩,⟨(R u65 Z1689 65),Z5497,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R Z6990 u116 116),Z2454,Z2454⟩⟩,⟨⟨Z293,Z3595,Z293,Z293⟩,⟨Z986,Z4931,Z986,Z986⟩,⟨(R u109 Z1902 109),(R (R Z5624 u32 32) u96 96),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7453,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨Z472,Z3800,Z472,Z472⟩,⟨(R u7 Z1146 7),(R (R Z5122 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2069 100),Z5779,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2854,(R Z7785 u116 116),Z2854,Z2854⟩⟩,⟨⟨Z679,(R (R Z4318 u32 32) u96 96),Z679,Z679⟩,⟨(R u28 Z1396 28),Z5307,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2261,Z6713,Z2261,Z2261⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3443,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z902,(R (R (R Z4829 u32 32) u76 76) u96 96),Z902,Z902⟩,⟨Z1746,(R (R Z5519 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2491,Z7098,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z319 71),Z3649,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1027,(R (R Z4982 u32 32) u96 96),Z1027,Z1027⟩,⟨Z1937,(R (R Z5647 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2738,Z7513,Z2738,Z2738⟩⟩,⟨⟨Z517,Z3837,Z517,Z517⟩,⟨(R Z1203 u32 32),Z5173,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2141,Z5812,Z2141,Z2141⟩,⟨Z2874,(R Z7830 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4461 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1455,(R (R Z5351 u32 32) u96 96),Z1455,Z1455⟩,⟨(R u109 Z2336 109),Z6793,(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R u62 Z3189 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3496,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R Z4861 u76 76),Z935,Z935⟩,⟨(R Z1789 u36 36),Z5572,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2560,Z7199,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z340 7),Z3708,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1077,Z5016,Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z5734,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2786 62),Z7615,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u28 Z554 28),Z3877,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1233 u96 96),Z5219,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2188 u122 122),Z5851,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z2913⟩,⟨⟨(R u71 Z748 71),(R Z4744 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1521 u32 32),(R (R Z5434 u32 32) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z6876 u116 116),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3548,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z969,(R Z4890 u76 76),Z969,Z969⟩,⟨(R u100 Z1855 100),(R (R Z5606 u32 32) u96 96),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2611 u113 113) u122 122),Z7264,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩⟩,⟨⟨Z387,Z3758,Z387,Z387⟩,⟨Z1119,Z5068,Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z5750,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2825,(R Z7683 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u109 Z632 109),(R Z4021 u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1313 u25 25),Z5261,(R Z1313 u25 25),(R Z1313 u25 25)⟩,⟨(R (R Z2236 u105 105) u123 123),Z5872,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,(R u57 Z2943 57)⟩,⟨⟨(R Z806 u76 76),(R Z4774 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1591,Z5464,Z1591,Z1591⟩,⟨(R u109 Z2428 109),Z6898,(R u109 Z2428 109),(R u109 Z2428 109)⟩,(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,(R Z4812 u76 76),Z885,Z885⟩,⟨Z1712,Z5504,Z1712,Z1712⟩,⟨Z2463,Z7005,Z2463,Z2463⟩⟩,⟨⟨(R Z297 u69 69),Z3609,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u28 Z990 28),Z4951,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1909,(R (R Z5635 u32 32) u96 96),Z1909,Z1909⟩,⟨Z2675,Z7458,Z2675,Z2675⟩⟩,⟨⟨Z484,Z3806,Z484,Z484⟩,⟨(R u71 Z1161 71),(R (R Z5126 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2073 100),Z5783,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2858,(R Z7789 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z689,Z4362,Z689,Z689⟩,⟨(R u28 Z1403 28),(R (R Z5314 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u100 Z2270 100),Z6731,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R Z3092 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,(R (R (R Z4834 u32 32) u76 76) u96 96),Z906,Z906⟩,⟨(R u100 Z1752 100),Z5540,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2498,Z7141,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z327 71),Z3670,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1049,(R (R Z4988 u32 32) u96 96),Z1049,Z1049⟩,⟨Z1951,(R (R Z5651 u32 32) u96 96),Z1951,Z1951⟩,⟨Z2748,Z7532,Z2748,Z2748⟩⟩,⟨⟨Z535,Z3858,Z535,Z535⟩,⟨(R Z1208 u32 32),Z5181,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2154,Z5839,Z2154,Z2154⟩,⟨Z2878,(R Z7846 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z719 7),Z4525,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1472 u25 25),Z5373,(R Z1472 u25 25),(R Z1472 u25 25)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6815,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,(R u62 Z3193 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3503,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,(R Z4865 u76 76),Z942,Z942⟩,⟨(R u100 Z1793 100),Z5582,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2570,Z7206,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z344 7),Z3715,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,Z5020,Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z5738,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2792 62),(R Z7628 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u28 Z558 28),Z3881,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 (R u89 Z1270 89) 121),Z5234,(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨Z2198,Z5857,Z2198,Z2198⟩,(R Z2925 u116 116)⟩,⟨⟨Z758,(R Z4749 u76 76),Z758,Z758⟩,⟨(R u126 Z1544 126),(R (R Z5439 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2391 126),Z6885,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3247⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3564,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z974,(R Z4896 u76 76),Z974,Z974⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R Z5611 u32 32) u96 96),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2619,Z7286,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z415 65),Z3763,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1125,Z5082,Z1125,Z1125⟩,⟨Z2044,Z5759,Z2044,Z2044⟩,⟨Z2831,Z7769,Z2831,Z2831⟩⟩,⟨⟨(R Z646 u69 69),(R Z4046 u76 76),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1331,Z5266,Z1331,Z1331⟩,⟨(R Z2240 u123 123),Z6041,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4789 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1597,Z5469,Z1597,Z1597⟩,⟨Z2432,Z6908,Z2432,Z2432⟩,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38123 ok38123)
