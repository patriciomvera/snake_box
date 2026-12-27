import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s24764 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963856091493089308) (lf 57349) (lf 57349)) (node (lf 90067113590792198824411146) (lf 100063074762792) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166964805) (lf 6125057699778824273932) (lf 48933166964805) (lf 48933166964805)) (lf 1630363545429098570)) (node (node (lf 112710479126669) (lf 98967589650476) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959857203) (lf 8634031084182186917932) (lf 3959857203) (lf 3959857203)) (node (lf 16040730831) (lf 7969732112650693017622) (lf 16040730831) (lf 16040730831)) (lf 16577781975)) (node (node (lf 117110136283269) (lf 112163608428616) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524816023593) (lf 864793390553235514) (lf 66524816023593) (lf 66524816023593)) (lf 47834326425623) (lf 3211553)) (node (node (lf 123708011454621) (lf 1053928081825529884) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575601) (lf 1035944470044786772) (lf 12953575601) (lf 12953575601)) (lf 1144034166482518174) (lf 3440973))) (node (node (node (lf 1204363) (lf 1035933474257109003) (lf 1204363) (lf 1204363)) (node (lf 1351106279510458404) (lf 918844280247222312) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14564270277) (lf 8781478918390379118604) (lf 14564270277) (lf 14564270277)) (lf 69826438324327)) (node (node (lf 1433745) (lf 116560312827956) (lf 1433745) (lf 1433745)) (node (lf 1387139475112869908) (lf 1144008871808729132) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 101553901350691461298454544) (lf 6493992592248802672672) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1040481)) (node (node (lf 1269787) (lf 136353133035596) (lf 1269787) (lf 1269787)) (node (lf 12550758555) (lf 1116994970223247418) (lf 12550758555) (lf 12550758555)) (lf 48934106603593) (lf 3195179)) (node (node (lf 15235063971) (lf 8264961085922410414108) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 9150593986731289870426) (lf 15235326147) (lf 15235326147)) (lf 15772475619) (lf 3359067))) (node (node (node (lf 1351813) (lf 98966515908636) (lf 1351813) (lf 1351813)) (node (lf 7449468967) (lf 117655261069352) (lf 7449468967) (lf 7449468967)) (node (lf 8634004080183119200394) (lf 7969714097152671875092) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9372022478413690945710)) (node (node (lf 1187981) (lf 119858981978166) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123407855654) (lf 918833287546896436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107619411) (lf 8781478931584518651940) (lf 6107619411) (lf 6107619411)) (lf 3178765)) (node (node (lf 1279038238836817932) (lf 136353804124246) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 1008911877164236864) (lf 1564735) (lf 1564735)) (lf 136904298930389) (lf 3522869)) (node (node (lf 125905692565667) (lf 8634031075386093895708) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 9372063007504822370404) (lf 125907840311491) (lf 125907840311491)) (lf 1892455) (lf 3457383))) (node (node (node (lf 13422952580) (lf 12080021544) (lf 13422952580) (lf 13422952580)) (node (lf 62126769446957) (lf 9371756731943835041836) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724033677) (lf 6494019607249497178132) (lf 114912724033677) (lf 114912724033677)) (lf 1728691)) (node (node (lf 12013707411) (lf 126456320278586) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 8265006136212335362102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 46734814781461) (lf 7674737338654227218470) (lf 46734814781461) (lf 46734814781461)) (lf 3326229)) (node (node (lf 10805829783) (lf 139653278580836) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309471) (lf 1008916275210747976) (lf 105015911309471) (lf 105015911309471)) (lf 120410684874907) (lf 3260741)) (node (node (lf 88859811120685952352403462) (lf 963864884028997672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 7969660049559096819724) (lf 1630279) (lf 1630279)) (lf 127008828350631) (lf 3408249)))) (node (node (node (node (lf 155655) (lf 1053936880133685292) (lf 155655) (lf 155655)) (node (lf 129205167055019) (lf 102262098051112) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455614661) (lf 7453223273088327909388) (lf 114912455614661) (lf 114912455614661)) (lf 131407411962027)) (node (node (lf 7526974222789667537028) (lf 109962706092076) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550840499) (lf 8412679162496524402732) (lf 12550840499) (lf 12550840499)) (node (lf 1695943) (lf 7969849206241004863510) (lf 1695943) (lf 1695943)) (lf 8120901689)) (node (node (lf 7822230220957683957892) (lf 123158724870216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136902151184565) (lf 7822338323837052616762) (lf 136902151184565) (lf 136902151184565)) (lf 14564384967) (lf 3195173)) (node (node (lf 1008911880453079196) (lf 7527046286976412385308) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691323553) (lf 1144030862041284692) (lf 106115691323553) (lf 106115691323553)) (lf 15101272273) (lf 3211601))) (node (node (node (lf 1597587) (lf 116557561593940) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 1026930672914726952) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712329) (lf 6125012668180596998164) (lf 1712329) (lf 1712329)) (lf 110621361574202983892762670)) (node (node (lf 1695883) (lf 125356405981236) (lf 1695883) (lf 1695883)) (node (lf 12416622757) (lf 819754095744565300) (lf 12416622757) (lf 12416622757)) (node (lf 123709085556937) (lf 6789167521225479897124) (lf 123709085556937) (lf 123709085556937)) (lf 991297)) (node (node (lf 85232590957989897410068490) (lf 125358553464916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 7896107289032050409536) (lf 855786745484361882) (lf 855786745484361882)) (lf 66526426882121) (lf 3375405)) (node (node (lf 12013887651) (lf 9371783744745506291740) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 9150612004428334268512) (lf 14161633475) (lf 14161633475)) (lf 15772442787) (lf 3490139))) (node (node (node (lf 13221601413) (lf 109961632350236) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 1053965465221333032) (lf 12819243183) (lf 12819243183)) (node (lf 1679437) (lf 6789140490831622602772) (lf 1679437) (lf 1679437)) (lf 974947)) (node (node (lf 1319057) (lf 128655075131446) (lf 1319057) (lf 1319057)) (node (lf 105015777091751) (lf 981883682330198068) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698586323) (lf 7969885242734605287460) (lf 14698586323) (lf 14698586323)) (lf 3293453)) (node (node (lf 88521223348365) (lf 126458467762266) (lf 88521223348365) (lf 88521223348365)) (node (lf 96111964126363120197550110) (lf 1053947873438023744) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1117015867454570708) (lf 3391803)) (node (node (lf 810742502000967812) (lf 963856089681149980) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713432342661) (lf 5682263784414951669772) (lf 112713432342661) (lf 112713432342661)) (lf 13208400238163494748198) (lf 3506539))) (node (node (node (lf 614411) (lf 13422362664) (lf 614411) (lf 614411)) (node (lf 91882494582086001678942224) (lf 8412553061706957799468) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 112713499443340) (lf 7453277320681902964756) (lf 112713499443340) (lf 112713499443340)) (lf 8121147495)) (node (node (lf 14161207443) (lf 109964048269376) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 8265096208204882935862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1531270608053633044) (lf 7010555475006696325162) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277079)) (node (node (lf 1302683) (lf 15704391786) (lf 1302683) (lf 1302683)) (node (lf 140200551833759) (lf 954875278705459276) (lf 140200551833759) (lf 140200551833759)) (lf 17114603735) (lf 3227975)) (node (node (lf 126455515504802) (lf 94565516541992) (lf 126455515504802) (lf 126455515504802)) (node (lf 98531217821735768226848774) (lf 6789095450437302304780) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 9076870067985174806694) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 98963563118599) (lf 286739) (lf 286739)) (node (lf 8633913991695816810634) (lf 963875879145439272) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 119311039013063) (lf 6789167508031340363788) (lf 119311039013063) (lf 119311039013063)) (lf 130857656139946)) (node (node (lf 253969) (lf 125355869110316) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 8486511174787770613804) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192783) (lf 7231844337501482516506) (lf 62128917192783) (lf 62128917192783)) (lf 2089087)) (node (node (lf 10256777044238822162438) (lf 13422690376) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136352328261812) (lf 954865383100809274) (lf 136352328261812) (lf 136352328261812)) (lf 14430134471) (lf 3260711)) (node (node (lf 1335331) (lf 8633850931400998748188) (lf 1335331) (lf 1335331)) (node (lf 869299194036617376) (lf 8412724221582542372950) (lf 869299194036617376) (lf 869299194036617376)) (lf 1859683) (lf 3375445))) (node (node (node (lf 1409392645) (lf 1035951066443415563) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 1026932871938015272) (lf 3288719403) (lf 3288719403)) (node (lf 99739700883462732043010058) (lf 7674539170375017906196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140203773485231)) (node (node (lf 927837191354318986) (lf 136351522422836) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1499191) (lf 9150422829054728552500) (lf 1499191) (lf 1499191)) (node (lf 1008921229322191048) (lf 6789194542823244169252) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3162371)) (node (node (lf 8043618172539944263818) (lf 136353669906516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1532061) (lf 8265096213702441074752) (lf 1532061) (lf 1532061)) (lf 66526963769417) (lf 3178801)) (node (node (lf 55528357404707) (lf 7527172387765978988572) (lf 55528357404707) (lf 55528357404707)) (node (lf 55530505183301) (lf 1053965465624068192) (lf 55530505183301) (lf 55530505183301)) (lf 1603336999258325028) (lf 3375461))) (node (node (node (lf 188423) (lf 123155772080156) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 1117021358502264872) (lf 16040452267) (lf 16040452267)) (node (lf 44535388872717) (lf 7674584206371291693076) (lf 44535388872717) (lf 44535388872717)) (lf 811059)) (node (node (lf 14027071633) (lf 105565599039546) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669463) (lf 1026919678603984948) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134467) (lf 7010591501604692099110) (lf 14430134467) (lf 14430134467)) (lf 3244303)) (node (node (lf 1302559) (lf 125359358771296) (lf 1302559) (lf 1302559)) (node (lf 106115691405495) (lf 7822338331533634011208) (lf 106115691405495) (lf 106115691405495)) (lf 50033349713947) (lf 3522875)) (node (node (lf 8412526040113556504708) (lf 1008892085954936860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 6272559594774731063308) (lf 125907840311429) (lf 125907840311429)) (lf 15504007335) (lf 3441009))) (node (node (node (lf 1663115) (lf 14630469672) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 864785693971841068) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465223) (lf 7674674278363839266836) (lf 5436465223) (lf 5436465223)) (lf 7986798647)) (node (node (lf 1220629) (lf 119859653066816) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 8634085132875273601078) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311307415701) (lf 8781478938181588418608) (lf 119311307415701) (lf 119311307415701)) (lf 3195163)) (node (node (lf 1318945) (lf 17046683760) (lf 1318945) (lf 1318945)) (node (lf 9371806279240076607646) (lf 1026932872743518284) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 17114554583) (lf 3408201)) (node (node (lf 26940786663461) (lf 864790088797028392) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023109831) (lf 7969687071156861091852) (lf 127008023109831) (lf 127008023109831)) (lf 16711983305) (lf 85771235328007)))) (node (node (node (node (lf 1138821) (lf 900825483422728203) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 1053947873035026472) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646791) (lf 7010555458514021908492) (lf 1646791) (lf 1646791)) (lf 1957999)) (node (node (lf 647215) (lf 102266661453876) (lf 647215) (lf 647215)) (node (lf 6863008549520194945170) (lf 8634103141776224976940) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62128917192777) (lf 6493992588950267789338) (lf 62128917192777) (lf 62128917192777)) (lf 17114718399)) (node (node (lf 100066162565266) (lf 117661435084876) (lf 100066162565266) (lf 100066162565266)) (node (lf 1414164371814629402) (lf 1008908578629353530) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 16577650839) (lf 3408169)) (node (node (lf 2886000675) (lf 7822230220953321111580) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 1035945569556414550) (lf 5033746499) (lf 5033746499)) (lf 15504023779) (lf 3490133))) (node (node (node (lf 4630683653) (lf 126451354222603) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 116555749425192) (lf 3154468903) (lf 3154468903)) (node (lf 120410282221763) (lf 6789122476433113088020) (lf 120410282221763) (lf 120410282221763)) (lf 1144045712696983726)) (node (node (lf 5435957261) (lf 109963377180726) (lf 5435957261) (lf 5435957261)) (node (lf 34638307680295) (lf 864790092018352180) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229187940496) (lf 7969786163542802956324) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3260675)) (node (node (lf 18143888236557) (lf 125358687682646) (lf 18143888236557) (lf 18143888236557)) (node (lf 1482925) (lf 963875880890449984) (lf 1482925) (lf 1482925)) (lf 136903762043093) (lf 3391797)) (node (node (lf 55528894308389) (lf 7822338307344378200092) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 9372063005305799114848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15369789605) (lf 3539301))) (node (node (node (lf 13422952580) (lf 10469900316) (lf 13422952580) (lf 13422952580)) (node (lf 1450033) (lf 7084360466799689891884) (lf 1450033) (lf 1450033)) (node (lf 1495239061920055308) (lf 7231871355800711905300) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2023635)) (node (node (lf 1812111379) (lf 117660227125306) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 9372062981116543303732) (lf 105015642742935) (lf 105015642742935)) (node (lf 8043744303020015894674) (lf 7674674288259443916838) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178773)) (node (node (lf 2080595991) (lf 136354475212896) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117047) (lf 8486466154184659615816) (lf 140200686117047) (lf 140200686117047)) (lf 1558295504352788506) (lf 3350935)) (node (node (lf 56628540153895) (lf 1144000075715706908) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412634141899923931268) (lf 7231790286609372577804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781959) (lf 3424627))) (node (node (node (lf 81000833945388945089052676) (lf 15704342568) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105564995960976) (lf 7896107278036934131756) (lf 105564995960976) (lf 105564995960976)) (node (lf 7449731143) (lf 7674755343157132083220) (lf 7449731143) (lf 7449731143)) (lf 16712130743)) (node (node (lf 117108525670547) (lf 128655746220096) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136297) (lf 1144014369366868022) (lf 66524279136297) (lf 66524279136297)) (node (lf 117112082825364) (lf 7969930296323065118788) (lf 117112082825364) (lf 117112082825364)) (lf 3326235)) (node (node (lf 87046201075363972919820304) (lf 864776894657396764) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356162593) (lf 9150593983432754987092) (lf 35738356162593) (lf 35738356162593)) (lf 1008926177661403294) (lf 3195211)) (node (node (lf 10920724719606218145828) (lf 954863182198259752) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1035945575865450695) (lf 7231844329804901122060) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16644882632) (lf 12885426183))))) (node (node (node (node (node (lf 155653) (lf 94567328481320) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 1116992771199516712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852103) (lf 6789140486433576091660) (lf 48933703852103) (lf 48933703852103)) (lf 1630363545429098538)) (node (node (lf 112711552868493) (lf 100067101294636) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557187619) (lf 954857686519414828) (lf 3557187619) (lf 3557187619)) (node (lf 13893198023) (lf 6789149499130388987926) (lf 13893198023) (lf 13893198023)) (lf 16577781943)) (node (node (lf 810733704834072708) (lf 116561655005256) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 7822320309438543102010) (lf 106115288719541) (lf 106115288719541)) (lf 12618104419557713788998) (lf 3244321)) (node (node (lf 123708011454609) (lf 85769423487004) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575585) (lf 1053958868554301524) (lf 12953575585) (lf 12953575585)) (lf 1843297) (lf 3457357))) (node (node (node (lf 1335435) (lf 1116998270033264704) (lf 1335435) (lf 1335435)) (node (lf 1351106279510458380) (lf 954873077803057192) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1646789) (lf 7674737324360576057356) (lf 1646789) (lf 1646789)) (lf 61030076833839)) (node (node (lf 1695889) (lf 117659824472116) (lf 1695889) (lf 1695889)) (node (lf 1387137825643986964) (lf 7896026217641687826484) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 114912858317001) (lf 6789149504627947126816) (lf 114912858317001) (lf 114912858317001)) (lf 1040449)) (node (node (lf 50031738724379) (lf 117661971955796) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 1144016568390123578) (lf 105015911276699) (lf 105015911276699)) (lf 66526426882133) (lf 3260715)) (node (node (lf 11476983971) (lf 819740901605031964) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 1026940569324912730) (lf 13624729795) (lf 13624729795)) (lf 15504007363) (lf 3391835))) (node (node (node (lf 1613957) (lf 100066027552796) (lf 1613957) (lf 1613957)) (node (lf 7449600047) (lf 1144031961552699432) (lf 7449600047) (lf 7449600047)) (node (lf 8634058124478226456714) (lf 6125057704176870785044) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7584210993)) (node (node (lf 10805715085) (lf 123157516910646) (lf 10805715085) (lf 10805715085)) (node (lf 93696104703966975552176150) (lf 954862084565925940) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839151171) (lf 7969849213937586257956) (lf 5839151171) (lf 5839151171)) (lf 3195149)) (node (node (lf 1279039888305586188) (lf 139652339056726) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356244535) (lf 9150593972437638709312) (lf 35738356244535) (lf 35738356244535)) (lf 136903762026697) (lf 3359031)) (node (node (lf 125906229436579) (lf 954848890426392604) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 1144040757645934694) (lf 125908377182403) (lf 125908377182403)) (lf 65428391780423) (lf 3359083))) (node (node (node (lf 106507) (lf 12214255656) (lf 106507) (lf 106507)) (node (lf 62126769446953) (lf 8412535047308448284716) (lf 62126769446953) (lf 62126769446953)) (node (lf 114362968260804) (lf 6789167512429386874900) (lf 114362968260804) (lf 114362968260804)) (lf 135255098540210)) (node (node (lf 14161191059) (lf 12483166266) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 864791191529979958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972254741) (lf 7969885243834116915238) (lf 48933972254741) (lf 48933972254741)) (lf 3162391)) (node (node (lf 1319071) (lf 15435956326) (lf 1319071) (lf 1319071)) (node (lf 140200551866551) (lf 9150639012831959007304) (lf 140200551866551) (lf 140200551866551)) (lf 120410617757850) (lf 3342661)) (node (node (lf 127005875298467) (lf 981879282806915112) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687899719) (lf 8781316788803793485836) (lf 56630687899719) (lf 56630687899719)) (lf 135805726941383) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 837768496066019380) (lf 155659) (lf 155659)) (node (lf 129205167022243) (lf 1144016568389681192) (lf 129205167022243) (lf 129205167022243)) (node (lf 119310502125765) (lf 7674584201973245181964) (lf 119310502125765) (lf 119310502125765)) (lf 131407411765419)) (node (node (lf 7527046280383705464964) (lf 116559775957036) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170915) (lf 963864885774172204) (lf 12148170915) (lf 12148170915)) (node (lf 16040714439) (lf 6051252716781923729434) (lf 16040714439) (lf 16040714439)) (lf 1693419988264353848)) (node (node (lf 954862087519248516) (lf 125357748158536) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105565532897460) (lf 918836586081779770) (lf 105565532897460) (lf 105565532897460)) (lf 14564384919) (lf 3162407)) (node (node (lf 8265006124671624773776) (lf 7822194192156302082076) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953526449) (lf 9372062998708729348180) (lf 12953526449) (lf 12953526449)) (lf 15101272225) (lf 3244369))) (node (node (node (lf 1597603) (lf 117657073221718) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 109958679560232) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777865) (lf 6789095454835348815892) (lf 1777865) (lf 1777865)) (lf 140203773485287)) (node (node (lf 1433759) (lf 126455917625396) (lf 1433759) (lf 1433759)) (node (lf 12416622741) (lf 7084387492795500675124) (lf 12416622741) (lf 12416622741)) (node (lf 114912724066449) (lf 7010528450110397169700) (lf 114912724066449) (lf 114912724066449)) (lf 925793)) (node (node (lf 120409073868947) (lf 126458065109076) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581243) (lf 9371846814931498893376) (lf 1581243) (lf 1581243)) (lf 53332287332425) (lf 3440941)) (node (node (lf 15235113123) (lf 7379562406379015110684) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 9371972933313251541088) (lf 15235375299) (lf 15235375299)) (lf 1876069) (lf 3539291))) (node (node (node (lf 11074183301) (lf 116558702215196) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 123152819290152) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921925) (lf 7231862348601457147924) (lf 44535388921925) (lf 44535388921925)) (lf 974931)) (node (node (lf 1450129) (lf 12214730806) (lf 1450129) (lf 1450129)) (node (lf 105015777091735) (lf 9150566944242804670516) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916739) (lf 7969930278730879074340) (lf 14295916739) (lf 14295916739)) (lf 3326221)) (node (node (lf 10805813397) (lf 14630649946) (lf 10805813397) (lf 10805813397)) (node (lf 96114251527134608856825886) (lf 1116998268758130752) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1117015867454570696) (lf 3440955)) (node (node (lf 1026919682631049378) (lf 8412724189696705167388) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377215173) (lf 5903624713299868942348) (lf 125908377215173) (lf 125908377215173)) (lf 13208400242012120989734) (lf 3285391))) (node (node (node (lf 1155211) (lf 13690830888) (lf 1155211) (lf 1155211)) (node (lf 91882494649641645491191824) (lf 7896071249239915102252) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 114362968211596) (lf 7969786154746709934100) (lf 114362968211596) (lf 114362968211596)) (lf 8121147479)) (node (node (lf 12013756563) (lf 112163071557696) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 954863184077553718) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1531272257522401300) (lf 7969786166841337839658) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293463)) (node (node (lf 12819095703) (lf 136355146301546) (lf 12819095703) (lf 12819095703)) (node (lf 7084410014100092207262) (lf 963882477960216652) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15101255839) (lf 3260743)) (node (node (lf 126456052375714) (lf 1116987273641295912) (lf 126456052375714) (lf 126456052375714)) (node (lf 98531217821735768159698950) (lf 7231817308207136849932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16711999717) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 98963563118603) (lf 548883) (lf 548883)) (node (lf 8633913990596238000266) (lf 981890277923356712) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027399367) (lf 7010528436916257636364) (lf 14027399367) (lf 14027399367)) (lf 130857655943338)) (node (node (lf 385041) (lf 11543642156) (lf 385041) (lf 385041)) (node (lf 12282388627) (lf 8634085127377715462188) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 7305631313796454940698) (lf 53331750395977) (lf 53331750395977)) (lf 17114783983)) (node (node (lf 10256777044239291965446) (lf 136352864600136) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1531963) (lf 9371900854828492554298) (lf 1531963) (lf 1531963)) (lf 14430134423) (lf 3309863)) (node (node (lf 2617548835) (lf 774704905331245084) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 8634085150467459645526) (lf 1597507) (lf 1597507)) (lf 6913040483) (lf 3391829))) (node (node (node (lf 2483134469) (lf 123154631360608) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 963886874261880872) (lf 3288719399) (lf 3288719399)) (node (lf 99740291179273090748661770) (lf 7969687075554907602964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203773452495)) (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (node (lf 34638441930791) (lf 9371783757939645825076) (lf 34638441930791) (lf 34638441930791)) (node (lf 8265082710607389065360) (lf 7010555471708161441828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3187075)) (node (node (lf 8043618172539877081226) (lf 139652204838996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581237) (lf 954868681635692608) (lf 1581237) (lf 1581237)) (lf 12691792317210438565960) (lf 3244337)) (node (node (lf 55528894275619) (lf 7822320292945868685340) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 9150639026026098540640) (lf 55531042054213) (lf 55531042054213)) (lf 1603336999258325028) (lf 3391845))) (node (node (node (lf 319495) (lf 125354795368476) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 136347495825448) (lf 12819226791) (lf 12819226791)) (node (lf 1495239061920104516) (lf 7969732111551181389844) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 679987)) (node (node (lf 14027202705) (lf 109963645616186) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841255) (lf 9371972909123995729972) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430134419) (lf 7231952430489609371686) (lf 14430134419) (lf 14430134419)) (lf 3260687)) (node (node (lf 2214846491) (lf 126458870415456) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117051) (lf 918844282663174216) (lf 140200686117051) (lf 140200686117051)) (lf 190221619183690) (lf 3244351)) (node (node (lf 1026919682631049348) (lf 1026906484464451612) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377182341) (lf 6493920523659648335884) (lf 125908377182341) (lf 125908377182341)) (lf 16577847527) (lf 3482023))) (node (node (node (lf 1155085) (lf 15033172008) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 9150449846254446313516) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449747535) (lf 7969822183543728963604) (lf 7449747535) (lf 7449747535)) (lf 17114800375)) (node (node (lf 46732801187861) (lf 123158187999296) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 1008906379606097974) (lf 66524279136309) (lf 66524279136309)) (node (lf 118761551708356) (lf 7969885249331675054128) (lf 118761551708356) (lf 118761551708356)) (lf 3244315)) (node (node (lf 53330676293661) (lf 139654620758136) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 963886876006727764) (lf 1581121) (lf 1581121)) (lf 17114554575) (lf 3424585)) (node (node (lf 31338833174565) (lf 981883680853491752) (lf 31338833174565) (lf 31338833174565)) (node (lf 963883583378350274) (lf 6051252709085342334988) (lf 963883583378350274) (lf 963883583378350274)) (lf 16644882660) (lf 12080734260)))) (node (node (node (node (lf 1204357) (lf 918839882200645639) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 105560632983592) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399365) (lf 7969786150348663422988) (lf 14027399365) (lf 14027399365)) (lf 62129856929895)) (node (node (lf 81605370723245044590002182) (lf 105565196386356) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1482805) (lf 1026915280557473836) (lf 1482805) (lf 1482805)) (node (lf 101553310987325458780586000) (lf 6789149501329412243482) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140204243271870)) (node (node (lf 117658348609682) (lf 123158993305676) (lf 117658348609682) (lf 117658348609682)) (node (lf 1414162721943142426) (lf 9150593969139103825978) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9076770979996205891734) (lf 3457321)) (node (node (lf 11208532131) (lf 8412526031313100505116) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1053959968065929302) (lf 13356277955) (lf 13356277955)) (lf 15772459235) (lf 3539285))) (node (node (node (lf 4630814725) (lf 1144040757645852683) (lf 4630814725) (lf 4630814725)) (node (lf 4228243499) (lf 1144030862041055272) (lf 4228243499) (lf 4228243499)) (node (lf 129206375243971) (lf 7231844334202947633172) (lf 129206375243971) (lf 129206375243971)) (lf 1076488969238724782)) (node (node (lf 3288604689) (lf 112162400469046) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680279) (lf 7896107282434980642868) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728595) (lf 7010591500505180471332) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 15944730714125) (lf 126458199326806) (lf 15944730714125) (lf 15944730714125)) (node (lf 1482909) (lf 9371909865326282195008) (lf 1482909) (lf 1482909)) (lf 136904298930391) (lf 3424565)) (node (node (lf 55528894341157) (lf 8265060165114212745244) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853827) (lf 1053967664647323748) (lf 117111478853827) (lf 117111478853827)) (lf 125909316706469) (lf 3359079))) (node (node (node (lf 13422952580) (lf 136349911810076) (lf 13422952580) (lf 13422952580)) (node (lf 62126769446959) (lf 8043591158634331406380) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082885) (lf 7305658332095684329492) (lf 114912724082885) (lf 114912724082885)) (lf 2023603)) (node (node (lf 1812127763) (lf 119859250413626) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322663) (lf 8264979114614571089974) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 7969822193439333613606) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 4228112411) (lf 139653010145376) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117039) (lf 963880278936961096) (lf 140200686117039) (lf 140200686117039)) (lf 14698569931) (lf 3547567)) (node (node (lf 88858040197222780681601030) (lf 837764092583575592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 7305577262904345001996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959) (lf 3473779))) (node (node (node (lf 81000834017446539126980612) (lf 917544) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995944592) (lf 918828889500385324) (lf 105564995944592) (lf 105564995944592)) (node (lf 14027448523) (lf 6125012669280108625942) (lf 14027448523) (lf 14027448523)) (lf 17114783975)) (node (node (lf 117110136283283) (lf 12885819456) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953542185) (lf 7822284280641524072506) (lf 35737953542185) (lf 35737953542185)) (node (lf 118761551593620) (lf 7969930297422576746566) (lf 118761551593620) (lf 118761551593620)) (lf 3440925)) (node (node (lf 10625756967207516225552) (lf 954848888546983964) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362592289) (lf 9371954912317672259668) (lf 4362592289) (lf 4362592289)) (lf 1144037465285902494) (lf 3244363)) (node (node (lf 1333096279248805924) (lf 1008906378532012072) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1035945575865442498) (lf 7305631306099873546252) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16644866248) (lf 12886040640))))) (node (node (node (node (node (lf 286725) (lf 810742500255236140) (lf 286725) (lf 286725)) (node (lf 90068884532267569981440010) (lf 864793387331960872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933703852101) (lf 7010501415318493364236) (lf 48933703852101) (lf 48933703852101)) (lf 1630361895557480490)) (node (node (lf 112711552966797) (lf 102266124582956) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 9371900847131911159852) (lf 3959873587) (lf 3959873587)) (node (lf 1695947) (lf 7969741119849947774998) (lf 1695947) (lf 1695947)) (lf 16577650871)) (node (node (lf 954848892909928580) (lf 117661166649416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136901614297269) (lf 7896107285733515526202) (lf 136901614297269) (lf 136901614297269)) (lf 14564384979) (lf 3277089)) (node (node (lf 864779649745649808) (lf 6641602571436743295004) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691389105) (lf 9371999948313946046548) (lf 106115691389105) (lf 106115691389105)) (lf 53332287299617) (lf 3490125))) (node (node (node (lf 1597579) (lf 918844280247222279) (lf 1597579) (lf 1597579)) (node (lf 1351104630041640972) (lf 963880277192015912) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14564335817) (lf 6051207677487115059220) (lf 14564335817) (lf 14564335817)) (lf 110620845065368920025317422)) (node (node (lf 1302667) (lf 119858847760436) (lf 1302667) (lf 1302667)) (node (lf 1387139475112755220) (lf 8264961099116549947444) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 123709085573325) (lf 6789149506826970382372) (lf 123709085573325) (lf 123709085573325)) (lf 991345)) (node (node (lf 85231410240267290920763402) (lf 119860995244116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 7527172407557188288576) (lf 105015911211163) (lf 105015911211163)) (lf 53332287348809) (lf 3309867)) (node (node (lf 12013854883) (lf 8412553052910864777244) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 8634103170363527299168) (lf 14161600707) (lf 14161600707)) (lf 15504007331) (lf 3440987))) (node (node (node (lf 10000375941) (lf 102265050841116) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 1026943867054456872) (lf 11879702699) (lf 11879702699)) (node (lf 8634058123378647646346) (lf 6272631656766815633428) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 62129856716849)) (node (node (lf 11879456909) (lf 125356540198966) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957927) (lf 963869283820683316) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151123) (lf 7305793448880598712356) (lf 5839151123) (lf 5839151123)) (lf 3244301)) (node (node (lf 88521223397517) (lf 123159932829786) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956091) (lf 9371954901322555981888) (lf 69823350956091) (lf 69823350956091)) (lf 136904298930377) (lf 3408183)) (node (node (lf 125905692565637) (lf 8043744272225569259548) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747322053) (lf 1144050653250650224) (lf 117111747322053) (lf 117111747322053)) (lf 61029808136231) (lf 3391851))) (node (node (node (lf 221195) (lf 12482723880) (lf 221195) (lf 221195)) (node (lf 62125695639569) (lf 819749697698054188) (lf 62125695639569) (lf 62125695639569)) (node (lf 936861435992506508) (lf 7453250299084138692628) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023543)) (node (node (lf 10403111059) (lf 136351925076026) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 7896107283534492270646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531272257522516036) (lf 7969930279830390702118) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211543)) (node (node (lf 10671579287) (lf 136354877866086) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866543) (lf 1144024264971518024) (lf 140200551866543) (lf 140200551866543)) (lf 15101288663) (lf 3162439)) (node (node (lf 127005875364007) (lf 1008900880973791272) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 6051225687487578062860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 135805726941351) (lf 3473785)))) (node (node (node (node (lf 286731) (lf 864790093830291508) (lf 286731) (lf 286731)) (node (lf 6862972516324592599178) (lf 900825483422728232) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512069) (lf 7969732107153134878732) (lf 13490512069) (lf 13490512069)) (lf 129207851638955)) (node (node (lf 7527046286980976582794) (lf 119858310889516) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170899) (lf 981879284283686956) (lf 12148170899) (lf 12148170899)) (node (lf 1958095) (lf 6125039693076896153626) (lf 1958095) (lf 1958095)) (lf 16711884985)) (node (node (lf 10256632915856606773254) (lf 126457259802696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136351858475188) (lf 7896161328929044070458) (lf 136351858475188) (lf 136351858475188)) (lf 119311441649815) (lf 3211559)) (node (node (lf 1008911880453079184) (lf 8264916049926136627228) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953526433) (lf 981902374027870294) (lf 12953526433) (lf 12953526433)) (lf 15101206689) (lf 3293521))) (node (node (node (lf 873787397950750852) (lf 1035947767908483083) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 792728653582860428) (lf 1144024264971190312) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1663051) (lf 7231817312605183361044) (lf 1663051) (lf 1663051)) (lf 131407411994831)) (node (node (lf 1695903) (lf 128654940913716) (lf 1695903) (lf 1695903)) (node (lf 101716973625493) (lf 8633913994989921583156) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556881) (lf 7674611236765148987428) (lf 123709085556881) (lf 123709085556881)) (lf 925761)) (node (node (lf 6862900449933387776138) (lf 128657088397396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1532085) (lf 7896161332227578953792) (lf 1532085) (lf 1532085)) (lf 66526963769429) (lf 3457325)) (node (node (lf 1351717) (lf 8043645193033766928412) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1035951067114553440) (lf 1613893) (lf 1613893)) (lf 195719848542276) (lf 3318163))) (node (node (node (lf 13221666949) (lf 117658213859356) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 1117015860944044072) (lf 11745452199) (lf 11745452199)) (node (lf 44535388921869) (lf 7305649324896429572116) (lf 44535388921869) (lf 44535388921869)) (lf 974899)) (node (node (lf 1712273) (lf 136351656640566) (lf 1712273) (lf 1712273)) (node (lf 101717107859607) (lf 1008905280094470196) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 6789167522324991524902) (lf 14295916691) (lf 14295916691)) (lf 3162383)) (node (node (lf 10805813389) (lf 136354072559706) (lf 10805813389) (lf 10805813389)) (node (lf 96114251527134608588390430) (lf 1144019866925006912) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1117015867454554312) (lf 3473723)) (node (node (lf 1026915284114751620) (lf 8486511165991677591580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907571875973) (lf 6051198665889813790732) (lf 125907571875973) (lf 125907571875973)) (lf 16040911075) (lf 3309935))) (node (node (node (lf 1269899) (lf 14227767336) (lf 1269899) (lf 1269899)) (node (lf 91882494649641645491159056) (lf 8043645201829859950636) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1695823) (lf 7231952420594004721684) (lf 1695823) (lf 1695823)) (lf 8121147447)) (node (node (lf 14161240211) (lf 116561118134336) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 8634040096878999814198) (lf 1515577) (lf 1515577)) (node (lf 119311307530437) (lf 8781478934883053535274) (lf 119311307530437) (lf 119311307530437)) (lf 3326231)) (node (node (lf 1302679) (lf 139653681234026) (lf 1302679) (lf 1302679)) (node (lf 9371810785588751483038) (lf 8412724216084984234060) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 17114603727) (lf 3293511)) (node (node (lf 126456052433063) (lf 1144008871808172072) (lf 126456052433063) (lf 126456052433063)) (node (lf 127008023060679) (lf 7305604284502109274124) (lf 127008023060679) (lf 127008023060679)) (lf 15504023753) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 1144013270727770164) (lf 548899) (lf 548899)) (node (lf 8633913991695749628042) (lf 1008911876090232872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14564270279) (lf 7969759128750899150860) (lf 14564270279) (lf 14564270279)) (lf 129207784521898)) (node (node (lf 385055) (lf 136350985551916) (lf 385055) (lf 385055)) (node (lf 12550824099) (lf 1008900882047959084) (lf 12550824099) (lf 12550824099)) (node (lf 62127843418185) (lf 7674566195271317061658) (lf 62127843418185) (lf 62127843418185)) (lf 140204310388927)) (node (node (lf 84023517546408279781031942) (lf 139651399532616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 8412679170193105797178) (lf 34638576050203) (lf 34638576050203)) (lf 16577650887) (lf 3326247)) (node (node (lf 2885984291) (lf 6862999529118679597084) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 1008923971792142422) (lf 4765294659) (lf 4765294659)) (lf 7181475939) (lf 3424597))) (node (node (node (lf 4630618117) (lf 1117015862219309152) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 1008922871206674472) (lf 4228259887) (lf 4228259887)) (node (lf 99740291233317385788735498) (lf 6051252713483388846100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140203773452463)) (node (node (lf 2214731789) (lf 102266795671606) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930775) (lf 8043645206227906461748) (lf 34638441930775) (lf 34638441930775)) (node (lf 941365585509941392) (lf 7231916400593078714404) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195139)) (node (node (lf 1286173) (lf 119861129461846) (lf 1286173) (lf 1286173)) (node (lf 1581229) (lf 8043744292016778559552) (lf 1581229) (lf 1581229)) (lf 123709622509781) (lf 3309873)) (node (node (lf 29140078370853) (lf 8412616103305648078876) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042086981) (lf 1117015860944175200) (lf 55531042086981) (lf 55531042086981)) (lf 195719848296484) (lf 3457381))) (node (node (node (lf 581639) (lf 126454307012636) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 6715425585324827770924) (lf 16040452263) (lf 16040452263)) (node (lf 1495239061920104460) (lf 6494001592850987663380) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1666396739890462770)) (node (node (lf 1204243) (lf 112162668904506) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 1116991671688364084) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569923) (lf 7305739406784581795878) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 2214846487) (lf 128657893703776) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 954873079682203720) (lf 106115691372719) (lf 106115691372719)) (lf 190221619183642) (lf 3277119)) (node (node (lf 1368103) (lf 9371972895929856196636) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 6789068428839538032652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911047) (lf 3359091))) (node (node (node (lf 42334217805837) (lf 15301640232) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995961004) (lf 9371810775139363586092) (lf 105564995961004) (lf 105564995961004)) (node (lf 5302214727) (lf 7969849205141493235732) (lf 5302214727) (lf 5302214727)) (lf 16712130791)) (node (node (lf 10182836931262867980292) (lf 125357211287616) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558569) (lf 9150593966940080570422) (lf 35737953558569) (lf 35737953558569)) (node (lf 118761551708308) (lf 7969849224932702535736) (lf 118761551708308) (lf 118761551708308)) (lf 3277083)) (node (node (lf 10625612834976808796176) (lf 774704900767809564) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356228145) (lf 9371909876321398472788) (lf 35738356228145) (lf 35738356228145)) (lf 17114521807) (lf 3490121)) (node (node (lf 31339370061863) (lf 98963563118632) (lf 31339370061863) (lf 31339370061863)) (node (lf 1035941177416278210) (lf 6125039685380314759180) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 15436906696) (lf 12214951990)))) (node (node (node (node (lf 1335429) (lf 1008911878976176192) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 1116998268757737512) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399365) (lf 7010591487311040937996) (lf 14027399365) (lf 14027399365)) (lf 69826572574823)) (node (node (lf 1187979) (lf 109963242962996) (lf 1187979) (lf 1187979)) (node (lf 31339638579237) (lf 1053936878321745964) (lf 31339638579237) (lf 31339638579237)) (node (lf 101553901283135817486237712) (lf 7969741122048971030554) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1040505)) (node (node (lf 117659959279767) (lf 125358016593996) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819325099) (lf 1026922977138868282) (lf 12819325099) (lf 12819325099)) (lf 1777753) (lf 3522857)) (node (node (lf 11476967587) (lf 810733702350274588) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1144031961552912470) (lf 13624713411) (lf 13624713411)) (lf 15369789635) (lf 3359063))) (node (node (node (lf 1155205) (lf 10469310492) (lf 1155205) (lf 1155205)) (node (lf 7449468971) (lf 981902372551442472) (lf 7449468971) (lf 7449468971)) (node (lf 129207314784459) (lf 7305631310497920057364) (lf 129207314784459) (lf 129207314784459)) (lf 1144045712696787118)) (node (node (lf 5436088337) (lf 116560447045686) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 900818889037381684) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 7231952429390097743908) (lf 5839167571) (lf 5839167571)) (lf 3350935)) (node (node (lf 18143888187405) (lf 128657222615126) (lf 18143888187405) (lf 18143888187405)) (node (lf 1417373) (lf 8412724209487914467392) (lf 1417373) (lf 1417373)) (lf 136903762043081) (lf 3473717)) (node (node (lf 55528357404677) (lf 7896161312436369653788) (lf 55528357404677) (lf 55528357404677)) (node (lf 125907571876035) (lf 9150639028225121796196) (lf 125907571876035) (lf 125907571876035)) (lf 15369543845) (lf 3408231))) (node (node (node (lf 1638532) (lf 139648446742556) (lf 1638532) (lf 1638532)) (node (lf 35737416605737) (lf 810742498443296812) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724082829) (lf 7674593213570546450452) (lf 114912724082829) (lf 114912724082829)) (lf 1859795)) (node (node (lf 10134659219) (lf 123157785346106) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322647) (lf 837769593765707830) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972369477) (lf 8781478932684030279718) (lf 48933972369477) (lf 48933972369477)) (lf 3227925)) (node (node (lf 4228112407) (lf 15301738596) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117023) (lf 9150548940839411433544) (lf 140200686117023) (lf 140200686117023)) (lf 14698569883) (lf 3178821)) (node (node (lf 88859811084653856798556166) (lf 864785690750451752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 7453151215494289850380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407143526599) (lf 3252619))) (node (node (node (lf 81000834017453136196747268) (lf 16643981352) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 7896161321232462676012) (lf 1466419) (lf 1466419)) (node (lf 14027448519) (lf 6125039690877872898070) (lf 14027448519) (lf 14027448519)) (lf 17114783959)) (node (node (lf 117108525670533) (lf 136352327729216) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023605) (lf 8043645209526441345082) (lf 66524816023605) (lf 66524816023605)) (lf 1761367) (lf 3490077)) (node (node (lf 10625756967207516209168) (lf 1008892084880736284) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 35737953509409) (lf 1026937270790029396) (lf 35737953509409) (lf 35737953509409)) (lf 1144037465285836958) (lf 3342667)) (node (node (lf 1400875) (lf 1026920777309929512) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 7674566187574735667212) (lf 1646665) (lf 1646665)) (lf 1925227) (lf 13422911560))))) (node (node (node (node (node (lf 548869) (lf 1035922479140667403) (lf 548869) (lf 548869)) (node (lf 129205167038635) (lf 954865381221548072) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101460473106039095364) (lf 7231862344203410636812) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 131407411962059)) (node (node (lf 6346382602072256233604) (lf 105564659515436) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282405043) (lf 8265105209906579554348) (lf 12282405043) (lf 12282405043)) (node (lf 16040714443) (lf 7969822184643240591382) (lf 16040714443) (lf 16040714443)) (lf 2039929)) (node (node (lf 954862087519248530) (lf 119860189937736) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136902151184567) (lf 9371846811632964010042) (lf 136902151184567) (lf 136902151184567)) (lf 119311441748119) (lf 3326241)) (node (node (lf 1008894837821505680) (lf 7379472334386467536924) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691389089) (lf 1117009263874408532) (lf 106115691389089) (lf 106115691389089)) (lf 6510288929) (lf 3178833))) (node (node (node (lf 1335443) (lf 954873077803057159) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 1008916274136809512) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564335817) (lf 6051225691885624573972) (lf 14564335817) (lf 14564335817)) (lf 110621361578709332299202606)) (node (node (lf 1433739) (lf 123157382692916) (lf 1433739) (lf 1433739)) (node (lf 101716973740181) (lf 8412535051706494795828) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085573321) (lf 7969741127546529169444) (lf 123709085573321) (lf 123709085573321)) (lf 991329)) (node (node (lf 85232590831888008332066826) (lf 123159530176596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 7822320312737077985344) (lf 102816351084699) (lf 102816351084699)) (lf 66526963769431) (lf 3326251)) (node (node (lf 15235080355) (lf 837755300114546716) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 1026943867859796064) (lf 15235342531) (lf 15235342531)) (lf 15772442819) (lf 3473755))) (node (node (node (lf 11074117765) (lf 105563585773596) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 1035951066443415592) (lf 11879702695) (lf 11879702695)) (node (lf 8634058124478159274122) (lf 6493992585651732906004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1657386792661942320)) (node (node (lf 14026940557) (lf 126456051843126) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957911) (lf 8412697181293080428596) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430150867) (lf 7969876235535350530084) (lf 14430150867) (lf 14430150867)) (lf 3260685)) (node (node (lf 10537361549) (lf 125358956118106) (lf 10537361549) (lf 10537361549)) (node (lf 69823216705591) (lf 1026926275673751616) (lf 69823216705591) (lf 69823216705591)) (lf 1008925627905638600) (lf 3359035)) (node (node (lf 125906229436549) (lf 8634040082585348653084) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 5534689831825006821388) (lf 125907840344261) (lf 125907840344261)) (lf 13208400242012121219110) (lf 3457387))) (node (node (node (lf 352267) (lf 12885426216) (lf 352267) (lf 352267)) (node (lf 91880723694654925561987088) (lf 7822257251347178405932) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114362968260748) (lf 7969759133148945661972) (lf 114362968260748) (lf 114362968260748)) (lf 8523817079)) (node (node (lf 12013723795) (lf 139650460008506) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 918834387058524214) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1531272257522515988) (lf 6789194546121779052586) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227927)) (node (node (lf 12819095707) (lf 139653412798566) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833775) (lf 8043735291414593568844) (lf 140200551833775) (lf 140200551833775)) (lf 17114603739) (lf 3211591)) (node (node (lf 100067236438178) (lf 1053936877918584872) (lf 100067236438178) (lf 100067236438178)) (node (lf 98531217785703672605851654) (lf 6125012663782550487052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407143297191) (lf 3539321)))) (node (node (node (node (lf 548875) (lf 1035926877187244043) (lf 548875) (lf 548875)) (node (lf 8633859947400709554314) (lf 954868679756480552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512069) (lf 6789149493632830849036) (lf 13490512069) (lf 13490512069)) (lf 130857656139978)) (node (node (lf 7527046286980775231620) (lf 123156845821996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550856883) (lf 8412724198492798189612) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 6789122479731647971354) (lf 1712209) (lf 1712209)) (lf 136905708208312)) (node (node (lf 10256777031044682629126) (lf 128656283091016) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136352328261814) (lf 8412670162993851039802) (lf 136352328261814) (lf 136352328261814)) (lf 135804250415255) (lf 3227943)) (node (node (lf 1008911880453062800) (lf 8412490002516081475612) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115288670369) (lf 9371927891819419615318) (lf 106115288670369) (lf 106115288670369)) (lf 123709555343520) (lf 3342673))) (node (node (node (lf 1089541) (lf 1026943869671735392) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 954875276826345512) (lf 1433647) (lf 1433647)) (node (lf 58829979623499) (lf 7305604288900155785236) (lf 58829979623499) (lf 58829979623499)) (lf 140203773485263)) (node (node (lf 1695919) (lf 12080513076) (lf 1695919) (lf 1695919)) (node (lf 828761849185206420) (lf 837768494254080052) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085524113) (lf 7969759141945038684196) (lf 123709085524113) (lf 123709085524113)) (lf 794689)) (node (node (lf 8043492070650799079562) (lf 14227996756) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1532077) (lf 8043735284817523802176) (lf 1532077) (lf 1532077)) (lf 66526426865737) (lf 3522861)) (node (node (lf 29140078338083) (lf 864776897878818844) (lf 29140078338083) (lf 29140078338083)) (node (lf 46734412161093) (lf 9371981940512506298464) (lf 46734412161093) (lf 46734412161093)) (lf 195719848542244) (lf 3514795))) (node (node (node (lf 13221798021) (lf 119857237147676) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 1144039658134208552) (lf 12819226795) (lf 12819226795)) (node (lf 42336231399437) (lf 7453223277486374420500) (lf 42336231399437) (lf 42336231399437)) (lf 811091)) (node (node (lf 11879587985) (lf 139650191573046) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669479) (lf 9150593965840568942644) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698602707) (lf 6789194543922755797030) (lf 14698602707) (lf 14698602707)) (lf 3211535)) (node (node (lf 720662262378037388) (lf 139652607492186) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96114251522628260181950494) (lf 9372062987713613070400) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1794139) (lf 3506491)) (node (node (lf 1026919682161262724) (lf 8634085118581622439964) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377247941) (lf 6124985642184786214924) (lf 125908377247941) (lf 125908377247941)) (lf 15504007367) (lf 3342703))) (node (node (node (lf 1400971) (lf 14362001448) (lf 1400971) (lf 1400971)) (node (lf 106114751783085) (lf 8633941012189639344172) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465227) (lf 7305739396888977145876) (lf 5436465227) (lf 5436465227)) (lf 7986798679)) (node (node (lf 7748434236364146507923) (lf 117660629778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 963870383332311094) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311307530389) (lf 7010591507102250238000) (lf 119311307530389) (lf 119311307530389)) (lf 3162395)) (node (node (lf 1564831) (lf 16643981424) (lf 1564831) (lf 1564831)) (node (lf 9371810785588483047582) (lf 1008918474234003532) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 17114603679) (lf 3342663)) (node (node (lf 1035927981531652258) (lf 819754091852234792) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127008023044291) (lf 7674539165976971395084) (lf 127008023044291) (lf 127008023044291)) (lf 16711999689) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035930175722176523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 1026926274868150312) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 6789194529629104635916) (lf 14564270279) (lf 14564270279)) (lf 1071985919098699946)) (node (node (lf 647199) (lf 100067638165556) (lf 647199) (lf 647199)) (node (lf 12550824083) (lf 9150593961442522431532) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 7969714100451206758426) (lf 62128917192781) (lf 62128917192781)) (lf 17114783935)) (node (node (lf 118209782145171) (lf 116561923440716) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629418) (lf 963872582355566650) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 14430036119) (lf 3375401)) (node (node (lf 3422855203) (lf 7084360458003596869660) (lf 3422855203) (lf 3422855203)) (node (lf 5033730115) (lf 1026938370301657174) (lf 5033730115) (lf 5033730115)) (lf 7181492323) (lf 3473749))) (node (node (node (lf 2483200005) (lf 1144039659006836836) (lf 2483200005) (lf 2483200005)) (node (lf 7449485359) (lf 1026937269984591912) (lf 7449485359) (lf 7449485359)) (node (lf 129206509478091) (lf 6125039689778361270292) (lf 129206509478091) (lf 129206509478091)) (lf 1144045712696983758)) (node (node (lf 3288473613) (lf 105565330604086) (lf 3288473613) (lf 3288473613)) (node (lf 31339772698647) (lf 8265006135112823734324) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229322158224) (lf 7674638258362913259556) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3227907)) (node (node (lf 18143888236565) (lf 123159664394326) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581213) (lf 8634040102376557953088) (lf 1581213) (lf 1581213)) (lf 119311441764553) (lf 3375413)) (node (node (lf 55528357437477) (lf 9371846795140289593372) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926090784102505085681668) (lf 1144037459111051360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15369789637) (lf 3506533))) (node (node (node (lf 1179780) (lf 128653330300956) (lf 1179780) (lf 1179780)) (node (lf 16040583343) (lf 6862999537914772619308) (lf 16040583343) (lf 16040583343)) (node (lf 1495237412451287052) (lf 6789149498030877360148) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023651)) (node (node (lf 1543675923) (lf 116560715481146) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 1144013269855240244) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569875) (lf 7453313359374526644262) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 4228128799) (lf 15033303136) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372703) (lf 8265105225299742343240) (lf 106115691372703) (lf 106115691372703)) (lf 190221619118106) (lf 3309887)) (node (node (lf 30239321546787) (lf 9150638988642703196188) (lf 30239321546787) (lf 30239321546787)) (node (lf 7822338331541218279556) (lf 7010429357724455305228) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911015) (lf 3391859))) (node (node (node (lf 80999653353768227677749252) (lf 15435874344) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318457409680) (lf 7822320301741961707564) (lf 97318457409680) (lf 97318457409680)) (node (lf 7449731147) (lf 7969876226739257507860) (lf 7449731147) (lf 7449731147)) (lf 16712130775)) (node (node (lf 10182981046450943836164) (lf 126456722931776) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 9150639002936354357302) (lf 66524816023607) (lf 66524816023607)) (node (lf 972894631594852500) (lf 8781505964177399201848) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293467)) (node (node (lf 10625756950164884652048) (lf 810733698323644444) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356228129) (lf 1008922872280514644) (lf 35738356228129) (lf 35738356228129)) (lf 1144037465285902542) (lf 3162443)) (node (node (lf 31339370061861) (lf 1144013269854748712) (lf 31339370061861) (lf 31339370061861)) (node (lf 1035945575462789314) (lf 6789122472035066576908) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 136354878750920) (lf 12483387450)))) (node (node (node (node (lf 1597573) (lf 1026926277485690944) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 1144019866924613672) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270277) (lf 7969822179145682452492) (lf 14564270277) (lf 14564270277)) (lf 62129856897103)) (node (node (lf 1302673) (lf 112162266251316) (lf 1302673) (lf 1302673)) (node (lf 1387139475112869924) (lf 1116987273641852972) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 101553901350691461298487312) (lf 7969822186842263846938) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1040497)) (node (node (lf 963870386419851410) (lf 13691125836) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819325083) (lf 1035930176393625658) (lf 12819325083) (lf 12819325083)) (lf 53332287348821) (lf 3162411)) (node (node (lf 12013838499) (lf 9150395794262824747036) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1008926170815397978) (lf 14161584323) (lf 14161584323)) (lf 15369789603) (lf 3227993))) (node (node (node (lf 1220741) (lf 94568469331996) (lf 1220741) (lf 1220741)) (node (lf 4228243495) (lf 1008923970718318632) (lf 4228243495) (lf 4228243495)) (node (lf 8043708269824413548682) (lf 7674566191972782178324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1144045712428351662)) (node (node (lf 5436219409) (lf 117659958689846) (lf 5436219409) (lf 5436219409)) (node (lf 65425170161703) (lf 9371846808334429126708) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107603027) (lf 7674674287159932289060) (lf 6107603027) (lf 6107603027)) (lf 3383707)) (node (node (lf 1279039888305635348) (lf 14362214486) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864793395117523100) (lf 8634085138372831739968) (lf 864793395117523100) (lf 864793395117523100)) (lf 123709622493385) (lf 3506485)) (node (node (lf 88253503491431971867082756) (lf 8043735265026314502172) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289283) (lf 1144039658134306916) (lf 117111747289283) (lf 117111747289283)) (lf 125909249589412) (lf 3424615))) (node (node (node (lf 1638544) (lf 11543085096) (lf 1638544) (lf 1638544)) (node (lf 62125695672361) (lf 9150395803058917769260) (lf 62125695672361) (lf 62125695672361)) (node (lf 112713566560397) (lf 7969741118750436147220) (lf 112713566560397) (lf 112713566560397)) (lf 1859763)) (node (node (lf 10403094675) (lf 125356808634426) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 8043645207327418089526) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972369429) (lf 7969849215037097885734) (lf 48933972369429) (lf 48933972369429)) (lf 3277077)) (node (node (lf 10805829787) (lf 136354743648356) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309487) (lf 9371909869724328706120) (lf 105015911309487) (lf 105015911309487)) (lf 14698504347) (lf 3227973)) (node (node (lf 88859811120685952419553286) (lf 954857684640038952) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172896167501956) (lf 7674512144379207122956) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407143526567) (lf 3375481))) (node (node (node (lf 112709673787525) (lf 17046683688) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691421747) (lf 8412670155297269645356) (lf 3691421747) (lf 3691421747)) (node (lf 1712335) (lf 7231862349700968775702) (lf 1712335) (lf 1712335)) (lf 17114783927)) (node (node (lf 117110136348821) (lf 139650862661696) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524279119913) (lf 8265006138411358617658) (lf 66524279119913) (lf 66524279119913)) (lf 48934106488855) (lf 3178785)) (node (node (lf 123708011454623) (lf 1026906483658653724) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575609) (lf 9371972926716181774420) (lf 12953575609) (lf 12953575609)) (lf 1144037465017401502) (lf 3375437)) (node (node (lf 58827831877675) (lf 1053942375476805672) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453701) (lf 7969714092754625363980) (lf 44535120453701) (lf 44535120453701)) (lf 61030076604459) (lf 16644137080))))))
set_option maxRecDepth 524288 in
private def p24764 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35fe33b8d7e9acf01bc6b34d6980de35a2689c0cd1a2534b60688d2c887f01c421f408f80d6023a045c06b011511060388440888b01c4222421580de0852106c06f0419083e037820e842301bc1084d0d80de3432109c06f042502260358088810f01ac043408d80d60232683c06d1a0d04be036812e825b01b40964d438746350a721c0411a4d34c60668d309a67010c6994e4180ca036409b81249c7f169c0164e3d8e7a1cb63e9872c9c7705b408c4e39866a0612556cddf155938760b08e1c9b8b058c2c581868efb162c0c447578afa15fc3a9c4cf0ac51cc63d687568e1f08fc0ad83150e620d3c38787dd0ea51bbe3ac877c8d9b1fa437746b3817601a46e285850d661b3271bc2551c2d38d612382768e431c841024d0f80de343a719c58302f51b4e020805a81371b4c04d4dc588de3712718c03d1a69368601e8da09c5f010469a4e2d8082357a715c0d308fa02c2714c0d31c4f11fc0584e25803a015a711cdb900f5388620c805a9c3b387408c4e1f8236387600d8d3480c3010c03046df8f961b7a70dc645093938661bc81749c2f175c0f44e1580ce371a709c449096938463eb87bc9bd737ac0bd4df7873237da6d5cdab0135383e3b387798fd61de2706c06f048a02c2221c0710885382e28582e69b5b026c6d6810e9c130314703444780e2111a703c2470161380e0ad80651c05381605180af04ed26ae1bc89aa9c07036c700c2bd1b8d37fe3c3849c9bfb095c31e46d78dae026a6fdc09f1bf302ac13b4df78bfe10d26dacdb507d13666366809a8fdb36640ee47d78fda1f5c32a4df586f209b26d5cdab03bd1d563e587549b2b026c6ca817a9be71b9c3794da5802e026c6d286b48e4b1eb43924df182da142c08d475f8fba1d7a3b7c7590edd35e66bc8dd69b7336e404d4def833a0722367c6cf0135369e18a809b1b4e0492100c315040137b6033820092db1a744b647498fda1d226f5c6e70e0537a601f8d349bcf033c13c4de58f1e1d643654de3848e09e26dfc06b018a08ac6df46bd8d7a1e3a6f0c8ad1bbf24b407988569bbb1cf438dc7d30e351e8e3f687a28dab1b5404d47938fda1e4a6edc2810541376614083189baf0a0414f4dd582ce0dc20a4c0c30291374e246857c9b6f03046db42cb82d60b2a6e1c2811b851c8604d8da50e411c7e3f4871e9abb01046ae4dd1819a373e214805e9b9b162428d4dcb833217140f04dc98fba1c3a6e3c051013636b408a4dc5817e026a6e1c29f1ae60c623a3c7ef0e8d1b0e3f586c29b8316bc6cec6551b3a1ec26dfc047010d36f63f587209b5736ac3874db380a636ca6ddc1530272026c03c8db98d9a1fa43604db780d600f40434db58ede1af604d86bd0dad1b46368809a8ed31f743b447138e261eb43b64db3833207726c9c0511b2534c60208d308e6b1cd404d4db1807e015a086c051021936be038847b0161364e6c9809a8dcf1f743734dad8dce36ae3ee86d09b271b4c6a6810c8e6b1b5413586bb8d761cd20a4c06b0292364a371c7e90dc51bd63e586f49b53094c17346f18fd61bc23b2c7e90ec9369e3788da58fd61b3a359c6b31b471bfc0bb4d959b2a1bfa098c06d0261368606080568dd31ba43e587109b3f1c0436dc7eb0db536763f787d483a701bc0e94d4180e235026cdc6bb0e251f163f687c485970b2c08c4d998e26026c35d86d483a7093c10841cb839600740e94d9788420172099c06d02651cc60cc81da82670394099426784ce026c3988d958fd21b326c9c045010d364604f80a106e1363e0cd81e69b1b094c6c5c19b03d1362600f802b039134660218d189b0f01b40994d858d3a1a945504d8389120fd26c0c3c509e535ce6b987469aff14e434741a7834a069c3314d7d810211aa6bdc123027d35e63f087398fda1ce26bbc679060e1a3a6bac1a100591d0e3f787429ae71fbc39b4d71897e139a3ecc7d90ca91e563f187949adf19cc34d47a181d6198a35fc6bf0f42154a6b6c7a90f5e1d3a6b5c7ef0f411e760c0858e8a07140c3c887ef0f391cee3f1873a9ad3093c1064d67849a083a25cc3cf08c512c625880a3097135962908d63897a13926b0c5170a2203ba6afc0cb00ad3576215805c9a2f0e8c68b4d5b80e2120c1d184469ab303740814d578b9e198a6aac103004e073a385c70b0fd21cc26a9c48902da145c2bc4059819201626a8c00700060004238840309fe0f940878d4f8ed635363e586e89a970fd46a4c5cf0bb2198a6a3c1631a7219f42be4d45815200b20d0c19f0342198a6a1c48307e5350624284469a7f034421380589a7b12340584d3b81c6136269cc1630af134de0648161030d34d606480569a6703242108058831f03740824189831e027c0c44d318852016a697c6730d1d34b62c68d2b88fe12da694c6750d1d349e065805a9a4b108c02d4d23819e0e3c13c4d218936347e3b287e90f0d3476125863e9a2f01c4241843e8af701c41ce8d168aef15ec05685769a2711f46894d1b88fa104c1fa4d19819a107402c4d1788b611ec21f4d1588fa104c1f94d13882612da688c1c7038600b2687c251042134360d1820c8f671fb43d94d0b885e1562684c4a7095e02c2683c0ed025d34166828b770a462e52682c5270a5a2dca681c4cb099a00b2680c1a3049a07ba67ec525092633f267fc2f70602280267ec3e3080d) (q (ReplayFast.packedGroup 6 0x16d279cc1d91c213cde2fa8f358a7a327a799c53b193d20a635288289e6312a42c74c398f321392615cc39185604e45ea4f2f8a7e13ca796c5af1e571ed439e4f2984fe0a82793c535104132ce61a81391799306610e821918313016602821b19653c960db88349e4716540ff86029e4310bc2a94f1f8a72208278ac07100da3c5278ec019013a015a302c42f0c093c6e2738f1985423c5e3a0879a9e2b13242b145cd8b9a198a3a6c7c70e993c4e0db8ed6906b16542d748338d4e1a94419481d8d4e2072411c8230d5e20d264fc6770d1d2fbe09e813717dd2ffe09d8bfe983f31cc64f813b183d3c4612681a303d128de1238d8a945f012404541ab946e28bc1d88a22835306a40d586629e1f019c11886d49e1b0cf40444f0b88ea0e641f58e0f08693c2623b83990b8a0faa783c5c507d13c1606d8dac9e070314114808a9e03059c192812c9dff033c77ec16301613bee24583f8844f09141138ef9833a083277bc0291dc6340c0824ef58d4a1a745b24b4f9de62d3c34f86a316952d3e5e286ad169d3bce352869d0d522d32778c44d08962f62777c5e703dd3bb62ff84329dd71bd436380789c0700e47014ee980de093c0584ee78c22356a772c0d701b62f226d6c0511b5937ce0ac81251be6043a771c5a31dc31a0c331463d8146028434c863c9dbf08c40ca8219040509b6322826c9dbb142476dc48907f10f7e24183de9db3059c192824f06d532161928d6884f719e4182868e84eb09ec0508274856b336c15a8c849daf164c2d74ed5897a147c2734ed38f761ec26e0c5931b81042e06f812c820f042c00d81069da30f1427d4ecf8992360241dc4c909e50f7e1d183f487ab0f5400f83de90731d0414f4223844620ec34f88389d9b132427a4ecb8ca216b2764c4c909f13b1634282e49ae7131c27b482d879613ea410c4c709e9205e14382ae901f0f3c2df48079ae6376a3d5c24f06d91d462cf859d0059088e41c882d0f561d443d3872d00ca018c033880f100e088c13088171041203e0328067065e0ce4407483184ae18ea416cec510623b242b3882c9d93019403485568f071e0c3d3481786560ccc407c817101e3b1e140831a9d8b1aac41c4ec3833a083a760c48d0c753afe2ca86049d7b12fc2ac4dd5849e0c946ea4ebb80a61db43b48d9b0da200340ee4eb980d211dc3bb4eb780d6030c0584eb585323ace00d81c888170e6c20583f29c2338442e34e7b809202221a7c315069d03460688e7a9d631b0c3b34eaf82c603447134ead827a01da755c23506f20d22754c5a10c1d3a9e11a83790daa1cc41a44ea5807a0222751c55d1a0d3a8633e869a9cd701dc73581769d3f03ac144812c9d3b032c692c0431a493a6e0b2811887bb16f41ec83dd083e13d274cc39b0a2e398274bc0b9006a114403d4e95808210ac02d4e3f8196373a213c42700bd178e2d48e3e8bbb17742f186629d271a442c043a7874e0e943314da780ce08ec6d3472180ce08ec18a87209d2311f41fa4e8f898e13ca746c4bf0aa53a2e27189169d13034c13c4e8789120fea742c02702053a0e1658e818036015a6d1c6e31b4539fe198836c9cfb092c1394e77819e39da73dc58d031539e618a815b024939de12482789c5309240b78e289ceb05bc69e4e738a6e131c6c04e718b0a126a737c39507c939b62e083f49cd71b0c3804e69873e0f6a711c48d1c450b7616e82d50cc534f612b8d3c9ccf122428b83f89ccb166c30a4e638dba1b12730c48907e5388e34c8e229cbf0a0418b4e5d88a201e272dc6af02e9396606680569caf1a341874e558a2e0fca0e7c02b039d394e23e83f29ca316140bb4e4f821e1ba40f04017821e353400b4e4d8d3218fa725c02b07b139263bb8da29bff1ddc6ff4e2384ae18fa701c4e301ed37de27e85789beb1ae439b4dcb8d320db26ddc39507cd36ae3c3849a9b330534043436f8d32095c1b74d5581b6054c36286c10d8e1b9c3668705021a04940ba82b106260dcc1b547ef8d7e1cda3f6c0c708c2022a1cfc3a1073e198a3f5c7430e6d1fa606884b285d3046c34282e285c30b8432d82e88e271c4c1f347e380c6388a3eec0530fd91f6e0298daa8fb302d46dd470f80a61c3a100c06704011f5611a8df48fa701a46fb47cf847e380a3e6c0551b951f2e0258d54824b019409241db80a6076a03dc06300f501f6031807c8407019c101412780ca049a094c06502510f9e02a83e680ef018c03b443380d210ca1f2c05507c90fae02a83ea87d301541f441e180a607820eec05303b9077e02981de822b014408a410f80a2043a088c0510221044e0288112886301a4218407980c601e2102c067040910d603484348f7f1f8c3ec47af8fc61efa3b9c7e30ee51ade3ee86b68f3f1f743cf46dd8fba1b723bbc7e91b311ac63f486b08eb71fa43bb47518eb61d423a0c75b0e811cbe3ad872e8e3b1d6c38e47a98f5e1ea23ccc7af0f311e163d787848eeb1ebc3ba46fd8f5e1bf23e3c7d30f8d1f063e987c08f071f4c3c147b58fa61ed235cc7ef0d711f0e3f787c28f771fbc3dd47598eb21f3a3c7c7590f1d1d8e3ac87628f5b1eb43e647058f961c1235ac7eb0d691c263f587088cab1f6c32a46b98faa195200bc6b9002d1ade35b80168d6b1ad400b46b18d62005a723c31502b608ec1a44e458096040a720c1531c81) (ReplayFast.packedGroup 6 0x40ee3db87b90e821e6415190398ca613a281bc79909d5404e39c9012a06b06e476b5033876a358a771c28f1dc5409e33e86629fe7028405190269d8f1a042f44bc5888e11ec2354bb980e200b40818ff2976f35b418d4b8782463b1a5bccb870d561a945bc4b8796ee1a9c5c34b8b97161a7c34e8b8697172e243528b8a96f72dec34f86a116ed2dee5c486ab16f52ed65e28bb70d3e1a745da4bb7978a2edc3528bb8978b1a8435586a717892d065a086ad0d521abc5da4b41a0661a9c3528b40a0672d2c3558b42a0630bec14f502f804e361a816c4ab01610eae1d58446a0571e643db50298cf617a2813c2150056111a812c16501ca04ba811c7e10e721e4c150865309cd40862ca8feca03f03cc42e501d9cc61f8280dc02d052e40662698662a01b03cc4234b4d817e37fa5a2cb450d5a1abc8064b45968a1a8434f8b40968b2d343558b44a02f0ecc6b24ab995722d2635686af15992ae655b86ab15712cfe59f86af0d5a2ec259fcb3f0d562d2280ac3c70b7d0f2625583c908d5404e1798f28a02307142df500182be02c256cd0010d3e1a9456c500f97561a7c5d3500d976e1a8c5a0500b81e621425b1c52b0a5a2d8a804c2f305fe218a7d5cfab09d5401e0b9813ea00b068c1268214a0071aac3578ab8a0032b5c34e8ad49fff028404f8215004e04b27fec0df02113fee295851f12093fe63558b829f631a7445943dd809e0f72735c0b51cd5369e0ad8da68e43056c3904f7981763ec260cc0c900bd301660c8c0484db02fc136434f84760d3a69ec06b1a791af601986bc9e0f091c7bc4ead88f23c1a72ec0b91cb937ce06d8df28fab00c47564201847608023e9c0bb0fa91f3623a87d2858b08f43e641a5834a0b127e6c46f1f9926160b489849fef05a47db4faf80623eba691c24b1a453fd60b0811a9ee703947b94e35819638d2777c2551ddd0dbe0b7836e9d37039474d40d182c60342741c0cb1d0538860658e208abb05a42ae4fc98ba23f22751c1691d4534361268d0c9fe70e7427c4ff1891a0944058440b891214242054fef837608927f6c1b90b5d3fae3398fe98a821a3a7f3c53709e53f961a9869a9fc70d647ac4fe1848e07b238cc7b30e3136660618d98858b0b140f54fdf833607aa7eec43f1cc93f6e33082e69fb3121c128860b0c753f5e0c981f303b5325e246816f0d3215f23e3c1990f8d2ffe025810897e32fc45ff8c969fab257448f83b5125d3f4e065827894430ed41d98a208abb03b42ae4d3d818234f27e8c099012e076c7e7c6e902251ea601e84290f513a960608ea4831f00fc0c7498f9312263c1da898a821705a4085439f8cc60e7c2d2c5a500593f361cb844b08613d962ea8f649acf068c6b34f7b847e0acc3ed456181da15846c3499b81923dea4c2c4850abe15f24bfc5a70876183a4bbc97712fe26140dc898e92ff06d40db899a92ef25d44bf81bb12ed3f2e03882df05ae069c33183ab005918e606e82c7023118de31b80af0c713f2632b865d034e3f1e12381e89f8b01240434da580ca036c0ac8da49f87032c7bd4fc180be0174051801f07e53dae2e28f6a9f6304f47d84fbf828a02227dec4bf09c93e8e0c98fa29f7716247dcc54f0af13ede2af812e9d1337b43928f0e97e304f409b8bf084ef3a2419a82769f6b0cac0964fb388b615ec76683d69f63087c03b4faf827a02d403c4bfb806202d45fd4fad8cba13e235ec21f00f5127e35e849e9f571e6c3a082a49f5306643ee4fa783760a947d2cf2b0b6936ce11c8db29f4707c47bb4fa18c561a6a7cfc3fd0bf13e76198812e9f371a2c35c87de9f331dac3b48d4d0da2002c0874f978cba195c28d4f958bf617e42cc85be8fb301943ec4f938ef21c32731c7390549324e0aa8c8c97f704f47314bed97da324c09d8bfa97db04f409b8bec9f2310f43074f8f810a11aa7c6c39908613c160ac8f049f170cc46c34f89837616d2731c0791cc603da7c3c5930b5937d66fa829e9f0b06e47c1c8391dad3e0613f81b90b263b5c3388d9c9eff063419b81869efb3c5c6ed4f7b8856017a7bcc057003a079a755c1571d553dde11987dc9eeb0854197820e9ee705947b8c50d02353dbe1ca840107c93db60c98f6b848207727b4c03d0f51365e0218d969ecf007c012802b1a0613da6a2cd4507e93d9624583f49ec7168430b4f6188be3d7e1ce843e9ebb15c41b84f598cfe1a6a2aec55d1b0d3d5e0d381e69733056406d8114962f0eac331482b81c2007414581028f93157c68b47c7847207823d4c0c100b51e9e1e9804b0b7d19a63e387a68c971f0c39b40818cd219ac33686650c96192435386a50d523d5c3e487a91eb215a45778b3910562e641ac85670ade15b434d8b8d0c6a18ac2aa855301622e6c216842f16d602044e48123162d3d665ca8b410ae22e7c2aa833713a2048c7ac4f579eae2eb45798b4106b21a6c30c862b1762180c19a8a951eb707fc7acc32b16313d5e2b48aef16722e641ac869b0c3218ac5cd8603066a2a2c0ff8b1786562c5a7aac7410fce1a2a7a9c8a910a603cc4944f51898e3d3e34286629e9b00fc02e4f4b8a8636027a4c3b31e8f16542d64f1b8c96193478d4f45876216b23c2c7850f6d0206256808108cd3d0e024808e9e83333466b85ff19b93cfe2ca85af107320e43dc4f3d80e201ac2334f3b836e))) (q (ReplayFast.packedGroup 6 0x45662cd86108ee31e4c3b84cf5857a33d28abced51bb545567948ed59e2e3b528a9cd4d021d401e39f86fd200d454632f865705cd453e14086b886870a141a182c0a29b3eb42df4f7980623de2136c23704d90d3e0ad834e9a7b05bc69e46bd816e1af23eac0b50fa93bde0158ef69d4f055c7534f9980a23e628a5c5c50e263daa8a4c155225d3c160328f049aeb01046ba51478cf618d434d5145824615528a1c0f31bb545060c1835c9dff092c77f435d86ba0d6c058513f8c2234342f4513d80d601c4234513b80da01c42b15129822e44a289cc11705cd448e886910ea1ff196432d80ee8117030404542f795c20bda849c65f0cae0b922f2c5e50cc5421e25f84e8a05f057c6c350198d0a424a675d08705fb448c17e90fe99d321fc3508872844307fc1104a7594ea148c2978b288c97192c3014ce7862232c2657c3cf08d532ae1e184cb09f1306e34090189823339c654821f1821304e817820c980b30146748c13043e32aa60acc1519d6306c10e8cb8982b32bc10c821f182932be606821b195d3d3e8868f4e84e7027405382729e9f133c7a75137848a0832677c04300b932ee0b2811a983b33bc60e821f1975397601a8e5ca26b0674109512d8d3a44b2899c1671b0d3ace0138eb2a25b44b4459506da0da229a898c10f00161dda897c0d7021d44b617f887ea257093c10a42038bfe080a894cd830a35449e1d4843ea2430b9c171816b02353446890910f1a21431604f90c4a24b094c0f4512385fa226a57acaf50ac544861438f4e85d30ba4170511f8d0644768868662a2371f0c301511982aa36b2146c39b0519445e0da81f8a22b06d46eb511385ce44460748662a21f1a1480c428d85160a34016510d852244323f6c0490fd9143e28785070cc54436149802ca21711fc259510984aa07a2883c9030a5a2422882c68509a60a4c33151039a0600b407c84f49ff719841714b058a5e2c12292cffb0a49440614c8662a10f22c484388fca1ff0c0443050fd91fa233417a887ca1f70bbc43050f98cf243d287bc0e101c6198a87ac29305c543ce17d88fe95b70a0413f8adaa1e30bec439472183321c8267cc493075e14ac67c50ef8d0e2d02876c6a51a092e76492852312692d96499869f125d2c9e34f8972957b2b142948abc95432e742948b6494fb29f435686a312e129f647d869f11fd24b64968523127929de53b852f0a4629e253bca7d0a5229da53acb270a522cb2538ca750d461a7c5384a7595421ab453a50eb8a42228a874c9110d3e2452873cb5b0d3e2d7a872c9fd11f9438e7d2829ea1c30bc443e50df8f1e127286ece3b0a35436e040868a8ccf199c3358b9ca1b3199c3368af8a1af1a1c2fd50d58a7e17ea4b4c6a512d1434e352869d12e12e3625f84bd171928f625e8a3ca1a309fc85850cf8d521a9453850cd8d4a1aa447d4b35897e12f459a49df8372277a84ec3b3213941ce2a29072a1971ab448850c992e6431e34f896e9e63151479850c581461602861c3b31e7527f6356896e8cd312b425280b08c0327f445445578c0219a42ab4839907216ba2d2c6810cc6168e2d185a4a1830efc27c50bf9b3a3b5a85ecde5093542ee8158fbca11735ac8454e8984623a226fac27f05e637d2807c6ab12b92efe80786a10d562efa85ccf1709d142468488736916f06ec45b4b53876a0ecc5a95077876624423c1cbc520ed114e3c18452a16f1afc3d849e38372278a823c6b708ee1dec21847758eea1eda45bd04714c10bbe45b82ef05f6218a85ac5950c0542ce0db8860a16306ec79f50af8b2e19c430d90ad83b2171a855c48d1add42a62428578a05b128c81650a78cd21802852c02b09b1428e3399072a1430e9c1fd509f876a42767de909ba05616d25bbc6ad16ed42663568b9ea0d700ac83545258a4a240a49bc9371211425e051857e9a2313446885095815e09447508578a127134433150919ad6155249bc521126d14962928922a09b09fc0da904ca11f12142204ad595aa2b3a83fc6a720fd423683c8958a11712fc2aa5089803a00ac1eb4ee18a26198a55bc5991dc12a96296852f12110bde55b82f715490bf617e82ff10cd421e17d887c95eb12142bf4ae195c22bd2835c02709b241aa842c9150d3a244a841c11b05c14206242844295ab1aac56a507f8d4a2b3283ec66d0cd62a8a83dc0a30af10a5614a8297005922de45b82f110cd41e6355896e978b1abc35588fa96872f1423444b788d2031c25b4af595ea0bbc5a1507792ae41d635688f2a0e70c2c34750718d4a255a837c0f71b3e05da836c2f3118541ae14a859f0cc541a634f86a112ad419e0da829ea0cb167c2cc8d44a0c7131c29c84f295c30bcc17e8ae0a0c306840e448398c9a20e281ec1bb2079417e014801f020527f617982ff13f9278e0dd89e2a0bb1a04331505b9e5a0a9282cc4c920af013c02584f88e331c640fc5055851e0ca2829c7b51e253d261d98f49187330e43db5051837606e44ee504f8d4e1aa459e4bab8d4e2eaa826c2f1053d412e06180869e0f032c7834f199e3213aa824cfa3179d40de81b87b6a08f06e44f650458cf20c1c1715043876a16b2820c73d0f6a3b5a81fc27f0ce21ae23c2c27f053d16ce34182e688af115c3c285b2962f0ea458b503d837227925e0c07508ad2ea65e086a117511fae16087eb1e51) (q (ReplayFast.packedGroup 6 0x2f42611c44907322f741c985fd211d1c4e0b5811d0232142c00d8be1080639645ef417da27a0ff474e8bd9083210a45ed8c230b8a0e543898e9d17b2032c033824100a617141628479072a0ac470e8bcb02fa2f547418bd700be0ff421483e723c62f7a0bec2b11c3a2f2c74e8bd9072a032c02981f305ea2f347218d311d2a0ff45ef8be107ce161405e876b0ed21c143c586d102fa39c40a9813518f2457c5e44807803e39622e9c5c5072a11e41f541bf832a08640df8ded100e37622e6c5d30b9930ae2068f64954b441c5528531124d2a9e5538c2a8b93164c2e451fba03e24ca762d10d1d8947e6445883f01e6220263cd1f918f2113c5ef51f988a2112c5ee51f788e2161420184a0a3eb007c1fa516f889645bc2ff87890ef210ca084c04d021145be225916e9b5b36b47cc801307c9407e80f88b2a3e703ac09651f189c610044814a1793e2414450b51ef86660cdc08351ed85e221a289ec0cb00bd446e43386a310fd4456263905c9beb19b46fa4c05868a3012617c4bd0a46139a40ec6a910392fc65f88c2ea14f0f3c89e4833895220ca7b1c3cb1fcd20b629f882c8aa710bc85385529e2b087410d8c46996701c40378f628e5308840ff911b0e51116603a84589917165c260903e986b32cc6134bf397e6322c09d8c349c7b02a40528f150a8214e42bc4c29a22a38f41104bf582762fd25f6cbed18513016035806f180947ae037806d06c641528f4c13902ed479e27883daa3cb1da41f351e38ede30f28c4c5431da10a66015802905313eb61e78fad101d135601484d52312158a8f0ce7316c1477e03780711cc940461e99010a3bb167c0e0880ea3b73c447e48610a3b31a9c3528af2a3af225c8eac8bd01e6210a8e9c2ff10e947463538872a39f157c69c51cd81ae04420e7c04f039e0f6a81ed03d151e06d452251cb8ca20a7a8e4c30312a5471e457869f116536766ce85aca38b1a9445751c38d863eba690c4711a424582230c4611cf547060ae912ea37f22c40dd895ea37714b44ab51b581e625f28aec03922b9155e2178556a35b0a040ff831a9d8f3b1c1f685fa841716843084207840e082c0e651ab9dfe3f8a856c6712159445e6ee9116a2d31eec39b50758b4218ac3084e5f82de15e2181d0750c5625548d58303118646b44a888731cbe46d481888a6a0eb46ac33d869b06820c0c4618957235a25444398e5f05da1ab4479830906a6229c46e81b92062375c4aa87370b421d1c8b44303a35a25444398e5f20ea06e418150759cbe41d4181c8a7060a0c0c5a0507592ae46ec4aa862b1fc641d28ddd1ad12a2397c17688350f721d046eb88dd12ae0cac83a4e5fa35a254433d907112b21a3c43991bb114e06e472f8955106a1ee43a09031118646fc17d88f31fc60d642eb82e121ea37c28dfc95110e6229c0dc89571bae2374197832b111e072c13a88f304c232c2818c1b905e209fc79f4f579eae17a272fd07112b246b44a888732376229c0dc85ef0cf61a3c2d0862b0c2235bc75481fd237a0d0418e88dd227e0a0472f83350e9623cc39d90309eaf3d5c1698662a37b14246a14f5784a63d5a8ddc957066641d28dcc3a90ab6111a8dbc10b0ac546d64ab830920e9392e00e8e4aa35746ac4ab51b3808a023a8d8c62b1fc546be0648186a35b255c2f591ab8d4a25628d4c3cf09e5448e891802c9dff123477f506f891a12147544a6983b20a141604a5781ae0554837408b807a022a4edca6914ae06e44ed4d59898e2084279804d1ab142de25f8595076a16b421790b6a34f3c9c29a91a5809a13ca281cd63097a140a647c4c11e412a9e8d28aa70276323a7f3c4c71fcd469609e8aa697cf04f409b8be683bf08fc0ef4ffb8cb23fea648c19b05b2094c0f34c4189fe452261ec157017a1b5a5fcc25104292fae5f5813b026e2fe25f5cbeb027a3242614cc2917b530ee5fb8bce986f007c02d4c2f97c230cc09c8c40985b30b409c8c3a985330f409c8c2e97ef30a409c8c3697d32f645e78bdb08f2064c1ca840122952a9e5fb813717d1298e8d28aa7036a298a8d2c1b9036e29528d1c04120c146867598102a33f036c087441b8836163a8ced0f70205466e0d4820ca33312147af41a38346385a8cbc1a91ad146562e88662a3270f640148102a323244c8c7c6a51221463603a8894a3170a1418c518982d204b28c3c16d02390746027802d078607428c1c1710086460c066858f0a7e0172611c47308f2308a6f5c1551bd604328c2c06704620864133518382e2010c68c805b0842163a8c0c7630d95109e06684269ca302f472849cd934225f40ec89cca2ff068c12681e69007200c0f680e9015604626f1c0cb1bc532ee0728cbaa2fb006c02d517b89060e8c1fd51799d760f9c47fc00f002a1f7242ec8ff12b605cc42e4a379f9228dc2df4e71880639c28bbc39d211d45d621e8562a2e709540f6517181e63ca241cc649107145be237849c83a3013c0e8516d890a10fa8b5cd0309e545a630881fd1cbd42861ab83909adb134c28d45559ada155270dc0bf1c35200e0d381ea859f01bc035822d100506960d283fb214200ac16781eaa2cf11c427f8f6e9c4f03340b78e26a2cb03242c7516380de0934058516188ea0e641f2440988123a628afc0e51fed45761ca840109c60eda8adc0c708f61174044801f087d) (ReplayFast.packedGroup 6 0x389c0178bcb04620ffc5ee83e70ed635342b08de285af0cd471a402f8e222f6c16b8be3005e2f4c69a80191dfd00be4cd8be1005e11c45ef84291a5900be0648d2517b20e245e782d717c6068c9048f6f005e1db45e38d9b1c3a0ac425a47118832306225ac4b50326076c7eb81f117aa348c5e944b59c5e2f321f4c5c10e122f7c1268bd100ce091c5e9825517c6014411780af01423c3c73b87770f5a1da437f870b0c5217fc5ee85db17b60fa41f583fd072a478c25a470b815e02ac348857f0b0616345e5837902f51c261268bd100ce091c5e9825517c6014411780af015602fc23986450dae1b3c3ac86f10c4a189c2ff869117ba16042a7855f17923b94006c3150251002e0ae8051057a002c3688dc71b9200440f0400b8016003472743ef8c8a02fc1178253049e2f3c5e883dd24022f346d9870b24090e4e5f1864503fa1c2405f84fd0b82019c11780af0f420fbc5ed80550e221b5c224876f0eb20fac3128393073217f42208bdc87df0fbc72a4711845e028402a871107fe34945ec47a189fa17041fe83ed17b601546da46e9845e091c1248bcf17ae066415e81e10dd22e62388c64516991c265f180a108e611e423b8bdf17b62f7410583ed1ab6159469546b382aa055c5e382d917ad1456073911088fb388c5f1445b84a6009c075845b0cc6443c34081ee88b7009c12985df03d107760b786990c16158c2c041bf82de122477481bf01962f4a0dfc3250aba12240b78ee9037e2f746a1855f1fe614546c3860d0f4106fe0df83250aba12240b78ee90166093c028806908de1b5c37781dd17c2102c2848bd91de20fcc1cb8433005617f410a41dd81660144237806901361c14192806f0b0a1acc0bd813506e63c047ff8ed9003600a42d0911e837f01441ef8d831dba2f740148be11e0204d4359411389fa0904066914b03ba2f6c23e811308b617044038d1a82271c343888dbd0e123534089810f056e0af400180db1dca2f5c03686d302ce3ba45e680b117a209240df8bd288b73db43698bcc83bb13f48a580cd0482171423c81dd1e12174c1f58bdd17b20e4c23d845b00860f5c79384b283bb1dac3b68d4d1b36043c00881dca2970ff4209841d17b62f641ca84790ba6452c3b5801122a5458e21480cd00b644c60208bcd03e244f45e9508f8f161e1c3739130a093106402f4fd1803201c404e8bdd00b610a45ef841904622f6a7bfc0cb01613c1e0ab82350eed3b865e48313025939de033823b0da134561d18d14846312741184e2582a205540a98bc71792142c072811a846302f41cc805508de01a47128bd3034608c43bd878b0da205440ab815502a62f5c5e38bc901ca39dc8fb8df117c139de036846f0c8a2f8c73a863d0bfa10d42a79025066204ca712ce9d1de22f6406580bd08de3f0c02b8be1003639c43c5876922c2459c27e8bc71c3f05b408d42318ed2458427e823102aa054c5e38cbb179108c60d1805500d211bc05e86cf0ef21ddc3c38769046202f42378be11ce23bc46fbc42319dd08c62378069085635745e68da517b608c42c18d9700be2f6404f80a307fe3f348b0854f1bed369676e85c10bb64122118c46f0f0e365c5ec8ef107fe126a0d1c22f046208cc11b8bd1179e068c5f1449d87fe0e3e5ec804323f9044671280a3083200ac2ed83f4805f0e245e78233019201544cd8d2517c22f641ca811117aa38bc69a805f179a00bc214819303e22f7c23880bf22ce36943b3876d179236f43848d9b03b60ac415e8bd7037e0e1c76c8bd0822308cc0fa82b7071e2f346988bdf22ce1dac3b68d4d1b36044400881da871f0adc0c98fd71fa21c543b78f6e87130b5c5f180c904aa175c71281e885af186416b8bc7071212745e943899d3a2f6423c920b13362f847b7876d1b361dac6a680c91c5a2f341c782471e0e0ac413c838917ae0574089438f87c22f3c5f482410b8a064c0f981e117aa0af41c78e7717ad12760648057019234945ec920b08f2007c0208bcd1c3e2f3c4cd805f17c20ff42148f6f17be1d9c3b48645017e36f43c5849d089231e40b18485211e458c2fe8edf17a1387e0f885d30b8a1db46cd8f6c85af032416b8dcf9b9e2f7a16bcbe3019234945ec83951c3e0584905847907c2481c1f2876d1b363dfc5e98fc31c5a34d470e8be1179a0064158868502fa02bc6f38389071e2f5c5ea82431fae2f3c16b8fc91dc105f67038e0d179e2fa40be8bd09eff2f8c23c920b019234945ec8395240e0f943b4878b02c2191405f84a10b063dfa905c4fd13362f8427f920aa41313f4246920924172f1c70fc1611c3d482627e84ff17c234cc215858b1a723b242a3520788060ffc5f08d3317b1481610c81f104d146e624291b88ac30ac41ab838906a22f2c2b081551dca0432901c40f00c13ea60338fa8a40307c48ffcbcd07ba34c45ef43dd8b8a11e405f86451aba38bc5f08bcb23ee100c3c5876907ce0e641ee8c2398462f727b5c5c508f21da46e483e7002a3daa8fec3fd00b9389e23a847117ba2f7c0388e26a3c7116c5ec51078abe356a7c5c625089217f42204e958f5a1e32741c55f1f163fda611c15102aa054c5e38bc901ca157c7c5915e87bb0e645ee839517b2003c1c982370c8a02fc23880550dae1b546ff87590e4a112461186250b8217145e791990ab60f745e68edf1e22)))) (q (q (ReplayFast.packedGroup 6 0x4345e780e901ce035401480270482050c5ee82d71eea35045e8854f0019050e01481dd05a22f6c11c80e517920194049815b021a2f3c02980e701d2090436b86ef059a1d5437a80d5004e0e641698f750c822f443488693062a369c1a7866302520d2c15f82b90b2215443df86fb06f6050a169c053015a17f421a854f05b6198c30482d285b71a4c28c858085af014c2fe860b05a71c845e8424185a22f6c120847517b90b4628b83e0859b077411c80e51792056c0868bcf00a6019407480e70126026c166847108de2f6c5ee85170bba45ea166c1dd01ca2f240ad8065012604345e780530472026c01080ad08da09c605880cd17bd090631d863f0c0e1a4c3314239804202b40598c37016212045ef41dd804202b40ee8233816630dc058820788fe2f7a0eecbe301ca2f240ad810d179e014c032809303ba08cc3688769040e13f428b8bdb0ba60e3c7564207821a2f3c02980e517920194049815b04661b443b486d51b3600a47438bdb0b8a081c5ea82b31ef607847eb9201002a2f345e983e707fa390a103d187021a2f3c2e2805301ca2f24032809302b61b546cd80e901ce006c01382b105a21f1c0f087db0cc62f440c992011eea2f345e9859b040e089a119c0e701ca11e423b8bdb17ba35848bd41dd815a07743408683023907765f180e51792056c0868bcf00a6019407480e70126035401480270cc616847ba8bd103320c540ee82050bfe2f74119809b0dea04a42a78d408467039c0728029004202b4236847308f211045ef8bdb205a358472941dd80ca024c06a87231b7a1bd4367812908f211dc2a78bdb1ab62f72086c0e51792019407480e70126177c15882df05b20b343318bd717aa056c0868bdb00aa025411c85a117c608cc802847917a2077436a87311c8e0dcc1ba837717a6379c5e541dd803602cc02b410d8bbe039c07482df0cc6009c2f081e881331a048ca4093812609045f14095804e07a2049c1dd045e009c0f3823717a6090c5eb809317b60774117802705b22f1c0f485c11c7e0b4c5ef409384e2077422d8bdd012a2f8c121809317ad025601480271dde179c30382930c79024e11781dd004e079c010822f015a08dc5e98e2b17be116c5ee848304e208f45e8860d03ba026404a809301aa00a400d82b105260b6416d910f0cc62f1c1f984d7021a0ff468b86ed05ae112486f445b84e207741178027085a179414987ab17ae0b6422d8ea903d1116e01485e707c2134c22d80ee8f570a4c13881dd0052090c11d8be317a2179c304863da21e0f822f2c1dd045e177e01381e684e307741208be3047a2f448028243063a2f5a119c29301ca0b64119424183ba08bc0138e168473177c2f24233865e359c19441dd845e00840568bcf048208fc5f18bd7169a02c431e8bcf04722f4411f8bd704660c94014802100360a545a6824117c6009c056860903ba134c80d851901dd077634c81dd09ae1602119cbcf04662f4c0568021045e2d3411f8bd7016208e45e8824117c6009c6b482710d321eaa5a6cbcf048220962468be28f0f3f645e84561815a046a25acbd917b60e54238805500e20ff461b80ad090a12d45f1802f1796032c7bf8e071c1a09245e78bd117ae17140ab91e51ced12d624280ad074b092c7bf4203847a080a13ccf9907c9077e066805e8223044400f8e59003e38845e981a3005e2f2c05d83a317ba01a41cd8bd9074a00a40568bdf08ca31e423781df17c21614202849b104a1e243c387790eee3c1c7e6815502a62f5c2a78bc71792399c28b811f1dc644ca0efc02f179602ec7128da5037f35745e641119b0604442ed8bce822312241f98517178e144427e8d830b8200bc5e580ad02222f7c13c8c370b9e17546a58be304823c1400581bf17922f5c898806d064603ac02d911f1b0e02847ae41bf9b06170424483f309fa145c5e3815503be2f5c61b8fa91e0a2f440df8bc884f304445ef847304f1077e15e8fcf03bd044624483f30a2e044413ccf6517c5044e6cd87c6822300bc5e58bc702aa458c08940ad9a462f7c056846f17ba15845ed811117c2054620b91bc822304445e78d2317be05bc5eb816d178e0af40b18bcb02d23b9461b858504f237aa056cb4d015a05445f44279813e02ac1b9837904f22f4a0a8c111179e014c6918bdf186e12d40a8823f0da2372415e81e10022364a25ac065096930de05e8710815b17042b08bdb083215845ed80ad013e30dc1fa45618ac22fa26dac3ff1cdd15866918bdf08e204445e7815102c62f2c05e816f02d22f5c5e48ee5047e0af42b04277813e02ac13b4d238852027c02f4d1b835208525ccc0bb0e2300bc5e5411182da348c5cc8be3178e1c4405581110bb607a25cccd1b1731348e05581e71a37007404f80568e232f6c04f82b1005e2f2c6e780bd0e222d325f4c16d178d2e660558e16969b05bc5eb4807866a09e2388c151048611e40b48bc91dca15860328d92896b05a45e4448b8562079a1f0c48b07f50e260b5811e85af0e8c03886190c8a2f4c2ed8fc91e223f848bd8f4f1dcd00ee0178bcb017a0f841fe842b08462f845ec8be9007647dc3228bd305ae378a01dc03b072a02f423880550f161e3c3b491671ede0f9c5e384fd0b823c440b68bd100ce065411e86b70dae0354359811e85a73f2416d82d30cc63a745ec839504a6) (q (ReplayFast.packedGroup 6 0x1b3c6de812b0326075c0df8bd3070a3b641b58bd1062637b410b8274837f3e8c0df419381322f3c0298bc9001a2f1c0288093004e3ea43ee8bd103260c946428ed9179a089c10b837304ce2f4a095c5c10b8a11f2086c4fd021a04ac5f180ef03b507760068bc709fa02645e7809301aa0af4086812b17c603bc6c941db801a09045e3412b821a02645e7823917b600345e380510126171409486d10fb6372490081e117a6064c7168bcc825308e45ed8099179e171430c8053179200a401080ad00ce01a41118bd117ba12142af8447016243143069028813308e45ed800d178e014404980ad025202bc1268253048e09545e88bd717a62f8c033815d17321b5c377815b03b62f2c04c84fd09fe15e42c58be0813304ac0068bc70252091c5e98b9904a62f5c0ae8053179203b4075809907d1076e094812b049a2f4412a8be300ce024c1238bd3173200345e3805104a62f5c0ae86d70dde056c3bb86ff015e006c056837903b60fa43d0805c825704a41268bd104aa2f8c0338093048e2f4c5cc800d178e01441298bd702ba1b5c377815b0eee1bfc05780d5004e02b40958bcb06f207740edc15d09fa38cc2bc415b80a62f2411c8bdb0a9e157c3e68bdc825704a41268bd100ce024c1238bd3173200345e3805104a62f5c0ae86d70dde09545f180af00a62f2411c8bdb025613f427f8be10b16049469c8bdd0a9e1f32095c129048e2f4c5cc800d178e094c5eb815d049a2f44033809301aa009c0ee412980a62f2407680290036008401381e703d2174488f4125890a473a090c583093503be0298bc90052009c033806917a22f74243860b042a04ac22340959d7623fc1f54053824a2f5c1388bd302b608e45ed8e2700a62f8c0928bd70d3200841388bd302b602b45cc8201016200345e3815900ca0484028809301aa00a400d86cf0de20254158837106260a5409480ef0a9e134c862409580ca02545e7800d178e05641388bd31732076c2e08fa3179a08e45ed809301aa371c27f8d5d17c104961388bd3012a2f3c0068bc7057a0492138c05317c60084056824b1efe0806029882483b700345e38095179e076c15b8bd5057a2f5c158805317c60dfc1b741db97a604945eb805308f904960ad8b9900a62f8c04a8bcf001a2f1c0ac806504722f6c02880930042009c05681db0d9e1b543e782b9024a1de439884fd09fe2f441898be1091a085405885fd0c162f741cc84350a9e43142bc86910b160d341bc8bca83b708e45ed8021015a11b4238827082b72e640298be3012a2f3c006812121fe2f1c0ac823917b6024c06a8029015a02bc12b825117ae2f4415e831502b60ae4094847508e2153c5ee8bdf088e18c42c08dd309a63732029c095179e00345e3815900ca08e45ed847900a60804057823917b602545e785c5001a2f1c0ac80d5015a09141248bd117ae1ba418a82bd09fa13fc16281db17c21c3461b86f117be3eec0944201846608e45ed8479012a2f3c0068bc702b20194100805380a62f4a100c00d178e02545e781db056e2f5415e8bd7070a3f4a0edc23917b611e415f4095804e080404a8b991f8e2f4a04ac20105a2009c04a824d04a6091c5e88bd717a6076c15c409584020252169c47f0b1215e2168c23917b60084056846d08f211c45f18bdf04aa03340584201824208e45ed800d0042009c056820104a608cc0f382b1052603bc26b84d3057e11b423c80b117c60b3634c90c4857f00345e3815900ca090604980d51b2508ce01080ad046508061008c3717322f7c71f8bd2840317045eb85d10bae080411c8bdb17c611e40068bc702b2019404980d51b8e13fc5f082411f862f4a120c00d178e17045eb85d717c61744100805104722f6c23c81590126019436a87310eee1bfc06a8dc709fa090427f8be10f5a009c15c8bd1024a0c4c1069005042e17f4837862904722f6c23c800d178e05640328051012602b434883450e6a19142bf858917bd049611c8bdb001a2f1c032815901aa024c6e384ff17c2014436a87310d9e1bc47538349024a2f2c1b981350ef90ae611c8bdb001a2f1c032815901aa024c6e384ff17c2014436a87310d9e1bc473c83151c8e04d475383730efa2f2a120c159049a091c3848bd117a62f7c385834e840308e45ed8be308f200345e3815900ca014404980d50052009c05682b104022f4c5cc81e722fe1b3c36a86d7015e2f4437887ad0ede0c54094854f0c22111c5ee83990bfe0fac31484fd1d2508e620c801b00b9044620c8110840f00345e38021015a38a40698bd71c0e0af45e74201848e009c24541dd9b8e076e15881ea82b71bdc39887250de637240cc82bd0402076c12e8e468287028402b400d801a04360508e8080a72e642e28fa323fd003607480e70052014c0068bdb0a2e35241fd400d82862f8c0ad8021015a014c05880b3001a2f5c0868bcf01ca2f2404985c508f200bc5e5815300ca1f6c8bc82b10e25056e02980e901ce00a40ad8bdb0832352a0adc021015a014c0868bcf02862f8c9008f7f17a5050e07380e900a617340068e4d17ad014e0298c37040d014e0728bc900a6054c3884053890a03945e48065012611b40868bcf00a612345f186d10ed2028c00d8bdd09122f6c2e2839907ce0ff402d400d83ba12340ee80e901ce173416686f503ba08e40728bc902b6) (ReplayFast.packedGroup 6 0x118a129c25303d912763ba8cfc863b164c18e902b2085122e29c836f1afd121e3388a688903150c767447d9d46146a236c54109e9116e2c990ac88a703cc275443583763b5a1fdcced1842086c67843ef8d02146a1f4c62b1d510f9e2928937124d0f8602691e687bb3acc5ff43a98b3241721d3c299074d0e9628d80dd21b90e863158d6e87270a04151438f9be234ba1bed04105490dee17282e704a600ea18acccd062a33421bbc25303dd0dd632c84ef05561a3a1b8c59320850dbe263882109e601341ec802907420e6c28d816d023218e47a8436b850e34421a7cea10c22081e1a08206869b00d41db918100f10d260dd87b30e72472c2d7431d8a3e40ca18bc2f511350bde5a98b5507622da216fc68717690b6e21284b085af432c47442d182aa05da165c69902de095c19b8e7e85930a0487142698bae45ca076c47701d906ae13481ab14610b16039821b18210afe45c82f511d10ae61d383f284e300740138104835706ac13483af145109b60268e6884d328840d5426790aa24ac07988aa849b03cc7d542479ca2367c70142458c061d3418b412f81be04ba120c1b920b508e617b8ae1159d08ce015820d042609444bf4201837208041524231806a02d409c8eeb024d088e192855c839b009c00d81cc840f07f418b42019e5616c20fac1b91e7d07862358467073a111a0eec071090a3bf20edc4a908d5075e0af91ae837f43b44ac89310a3e25020d1c1692151066632c866105c9064e1f185ca82fb02ac0f4415b866e3ed2095c42f08a6323a08ac50909120452094c281037646b40ff8fef02760a8a092c4c72351047e0798f7d09d504560b7857e8227031c04341118cbe195c171410d8c36165c394402f817600ba076c3971dd902b631b863f090e185204ac58b0249024e2ea8efa8123162469540678b5617d2020c0b1004a0fd201dc1a703d100be11b86d0801702445f1800b17b610647b2801f00b9002e6e88bdf005e2f2c1188bdd001602b401d80651d062f2201dc02f179600ec5e38dd117be30dc0208bd30346019c5f0842b08e2055402886d10ed2025443480931aba2f3c0f88bcc812b374424e8bde80cf11c40aa840309fe019c0078dac812301045e981a31ba22f7c61b802f179600ec5e3815500a211cc322811117b602445f091f709fe423a048cbdb1ba22f7c04a8bcf24020242033c40302190106065805f1d3a37445ef802f179610645ed8231096a2f7201dc03b1ba22f7a01dc067005e2f2c01d851717b608c4611403b80ce00bc5e580ad00762f4c74e80cb1fa201040768be30a16121428b8be1096a05f47218bcc808300bc5e58bdd046201045ed40ed890e0e92033c00b0ac1010601d8bd30196412201dc03b17b6002c0568517023500ee01d8df717b100ee0058df1072a0ffc0178bcb04622f742388055034630dc5f0858500822f541be803b02f62f3c38186ff03ea3dac3bb917917c6019c2e08786808301540178bcb001602b408d8119059613f41588bd707ca0de43b587690e0a1d5436881791d56019409a8ee08077068c0178bcb17c216141188bdd072a0ffc2388055186e123c1be80ed021a2f1c0208bcd03ee00ec5f185d722e63c44359918517a104360aa84ff04f1010600580710082066c01683a9005e2f2c0568c911f962f5c7ef8d8f22fe047c0ab85d707262f42076c02f01da07dc5e680ef80820172076c58f144d026623883ff1b750256215802f179608c45ee84711f86017c6cb805d01262f4c05080a317b2007400f876d0ed208dc32283ff03d21eb43c58e1b0b823e2a048cbdb0c8a08dc0178bcb08e230dc0488bcf07ba17145e68f6d0e2a37243ac87330c4a09a43e992050bfa085c5eb8bd1063a074a048c42b01221ccc3b4809388e2017c6cb805d01422f6400e83ff072a07a42e083e6812319140178bcb04da1f4c1b9837d17ae2f541648e5680a7166c2df400d873630aa005c02904722f6c0298bc901d603b4005846d08f211d42388be317ba2f7c2af8447087e181c3318693130a12a40ef400b8e22002c0488be301de08cc086800d178e024c06a91188123006c0488d5f17a5024611c8bdb01322f3c2e2800b046604340068bc70126480409480948017043404c8bcf04722f6c0068bc7012604ac048815b17c617140058bd70492093c5e98bd124020fbc6d98bdf0e2a1dbc78485d317ba15ec5ec4091815e043404c8bcf04722f6c0068bc701aa024461b8b9917be2f4c103824b048a04545f18bd10dd61714089415b821a02645e7800d178e024c06a825704a22f5c5e8815d057a3852095c10d01322f3c0298bc9001a2f1c04980d50abe2f74034812b02b62f8c12b8bd702ba38020adc12b00a62f242af8bdd0a9e043404c8bcf04722f6c0068bc7012617140058f0b17ae17fc1278bd0825702bc086800d178e03540488c3717322f7c5e982070496091408a8be317a21b943bc815a821b02645e7823917b600345e380ad09fa13fc5f0810d186e2e641198bdf17a602bc2c48207049609142bc8be317a217143e38f9302b504360068bc7021a04a60aa8710821b02645e7823917b607745eb810d0492093c12b8bd317a22f8c03381990b8a48047bb410d89fa0434077812917c504360068bc701322f3c08682b717aa0ac40ee8bd704722f6c27f8be100a62f240288093015a))) (q (q (ReplayFast.packedGroup 6 0x14d4747413fa30604fa2aac123098215525dbc1b714052dde16b8ef4920b2f24754484983fe21222d7c2fb113904a62ca81290b5d234e13f8f82909310bc2608123176e15621c9cf5505490b5e4888b7717ca0e4c16b85fb17b615042b485671a5e0bb448588490656234c44e8905120e21a40dc84c1024642446eb4be587260b5c2fd83091a5e15045bb4be3824642425f0cec10d352f7e3d887c321692f76788861497b70cdc16b4bd9a28e02c25ebcf1d06b92f562b78d868dd3197433086e897a72f34424439387260cac16b4bd18306163a5e7c61906823a825e6c0f3113926c61da89b097971e646174bc99a8617a25e3c5930cde42fa1c9c39312121aac4884b578d562d5a1c9c56707252eae14382b8973308545fc824f0d352cc62d0913e87270e4c481458786822d4a1c9c9070bf60b5c5ca88d317322eac697851d066e222444e8849166203cc2c38392975717ec16b8b9511a62e64485833717560dfc6b7862b0be92eae444889d1092243c434812920412e6619982d6972b0cd416b4b778d562422501c83514061ee218cc34106312d8601390a496a719ec7d04b4d811e3d0c0238052966322740dd890a852f178c3314289852e0a24081436586ca18c434d4b2181ba046a28ac51502352c4e1ca83b695c315146bb4acf81b6153c0934ab3a0720a82397c5a10c5640a2094c7b10f721d1c3978741025129a62648d0694c3198c193919a94a71a9c5b04a318d562c82514c69d1755287650e8c34944f289c09d8139187d289e005813717f928860369000943b2fcc09e813717c9285604e805a94071cbc11049fb80ea002a4fcc219180509e622980f30bcd003e6d6800f04f127de33189eb8ab6121489349af8d4e2e9a313c4a11d2a11cc11b86450c4d26a612e8263153d01ee237844d0936379403d47e5906a1ed43f290da934f14fc27d49979a0613e249bd019224523fe2608b2e916f1a6c2c0485d94a627ac1308a1c894311cc32284a09057058c2c7410997fe04242df48258a5224fa3fdc4f1020d1f763ee815302b231f23eecc9318f51f6e291892e8fa7174c7588e96864701bc7f8416782ce0c8c8f947cf995a302c10d8cb68f9b35e434547c79c3e0baa2d1c5a313ee06dc0dc8a608f7f1a7c4d147ab90b203cc45747a19e2a002a3c3cd4f09dd1df64fd8a030a5a27e23bac1bb1f051dc62ee8e0f22c107ee6ee81fa8edf0ed481b90428eb3119c7e284628e6b14846b28771080d1ca62c98f448def0d9c8a346e9857217a22d4c4cd020515968d4865d101d0d161e385f8847f1bdc2d4823f12b21abc374423f8dd21abc2b286f7067a0cbc19c83450dd21cd484c823f11ba1ca44938123097e43c484891428dd31bdc19a88f30dd21594399c33511e11ba619a85a90dd21aac5a546e98d560cd419c833d068a1ba411f8b328dd31cd419e832f066a1ccc37488468e671aac39a833d065e0cd428e8733193e0bb44d78b010eab048c8a1908b0e6d1cce2d48725866a23f22c3cf171ae114ae44e88a70a56228211fc4c70a723c7c831823f20be10346c143ef956a265c0918aaa824b14e409243a182d204c21a2c335068a1bdc5a043458e4a1bdc19e83350e661cd43aa83ef0a3a327c17683a1068a03c40798f1f16ee0cd437b87250e661cd43aa83ef0d5e0e821a2c123068a401c6ed43a18a3a17ac64f82ed02461d646ed873d0e6e1cfc3da87470dfa37646bd83410b0e285459e9021168a0e8459f475981e203cc78f876f16610fbe3aa87350e4a1ccc37b833d06720cd43ac83ef01e203cc78f88ec87df0fbc479476f8d562cca1f7c76d0dda23b43fd85391e3e418c6ac83ef20be0134070882b00591db635586388eb31ccc39287550e6a1bdc19e83350eb21abc1a2c34521e2376a1a2c1230e6e1cfc3a386fd068a35ec181885c8eb31c9439a86f701e203cc78f86af124d1d5637b832f066a1d54357874c8eab2bfc3558b008e9b1ab458c4735866a0ce437b8ab88e67159419a88f10dee159435789448e4b1bdc19e872510a11ca635689d08e4b0cd419e86af108d1c8e0fe90748e430c2c6bf45a98dee0cd4877420ba21a00b42d48f50840f18ac7ac820704151c561e380528043008408147139b063e5a388c1b9059115562aa918a8e1b345c893851a8e13029c88687088e172acc4d480f316251c263428da91d890fbe26391150b9e0fba37dc92501e6229231bc63711311bde19a856914f91bb67be8d708dd303cc25f8d710f2235ac8a288d08daf24c442d80f3116115962b28571066a2d1236ac65f06f51ace1408f3e858f0b1c28d46419ed233bc31ec42708d517962f288f48c7323ec43d82fb115d18de42280f311ad18a658889a701e62aba306c40d0b7d08fe33b8d590a3508ee11f823b199905ce4ab88fb02e62162304c7410725181e2758f170725179e78b82a28bcb21d417d88a8868b0d146ec45e18d4e1a945ca438981ce0e22292c1530a49135605e91f6887310e426a45df88e6386a2b0c0ab0ac1177623a8f8c8ba711c46da45cd81a639f22e5c06b1c11059626391a6826705940994461818e11822e2c0251ded16c614991128b470a6c45b456186b642522aec2f321c10f262ce906480ff01fc1e440c381863efa0d1c55f0345149605a91e889df05648cf44d78cb23f6a07ec0fd01f2168a25ac4a9078e) (ReplayFast.packedGroup 6 0x2de256bc69d0d162be41798ad69cab47cc57a4e4f8352465c89b83909c9b1a94412c8251221390e353906c9c7f2fc425749f39f7a114c4f948f58d0e17e2180c875060223d24d4c67f17c121764d4885c9c6b44245b081a6904716843158ec6903b20744114e339b42374423245138cfe0bae28982ea8c7b365c31e4a9f9a76465248dc91b04250846687821103a602ac54f43698cfe02ac1b48be09c5b18ac8ac4e2ba3be18ba713c36906c118f66d0863c9c4b027c83d49dd8d5a2772711cc191c4337442c7442f929a10bc4904b4b88a2112c60449bf8d4a21f2482c5a1120926a64d48b4b135226fa5efc59b0cf618ac2f68904906b2f7c41a4e1d87823e52317c6310c5e02c25e7c67b0c561a6c70e8e5e97331a946564487890e2f3c22d4a7383522e621adc35b228d27161428f38937f097c53941fd86363af40fe842d1cc926f64e289bd098226fa70ec48507d1386e19990cc947b12fc51e4e178d4a28e2684c6a517592c6e684858e95d31a9c5744a3194622c6a4e2c4bf097a271270ac6a50d4e2c626d3c6a512b92c763528b1c818f369c0634e0f868a16fa704c34500a5381e6f2908c8ac3158477c4c2d866643348724b47a2ca10ea095c495025527de33d85a113ee0fa2256c4ad03b52cf600e8086923b0ebc48e49bb967a1ab43578ba68933126424a89ba967b2cf43558b468c2b185430786311df12fae33f8e1f05c92a0635686ab11e50dde5f58c2d001507be0f783771501380668781d30d35246e1068d69015602bc31888b6892f246c24b411396860114089808708c6028c1d54df98f423112349c69322da183a2acc4c10ab137c621184f2966b2cd4291852f16b51aa635286a88ab3048c2ac4ded809a01140ed49b58d4a149a4d8c0af03dd169e4d989b1136910ee41581850b1d0c7645f88bd118e22ec462831d118508ce2d38233087534e63308d3909e537ae2eb86109bcf0834056443b887618526f2c6a720e1378e34f88ca9bbb1264573490b91861aac4654901920624041da890a9b6b3ccc2fc4d9592ba0ecc4974d578d02355c1d24cfd8d4e21f2268c5a109a1306e0ec885489a3306c268802c8a0b14143314cf59b6a257248fc87b0d5621ca0b5c59902d5125e4888901092e242248dc91f12ae125448d4cdfa2fe09a48ac4c898d3e21fa643cdc907212b8e3528ae2923f124c24c891e96e71a7c5b940ad815a1842309cdcf10f9178e308861300e2178a1edc04d19f90ade02683da856b02d46ca42b3856a0acc67a8c8685670adc1598c88856b0ad466f4dd992d6255635389549ba700a400f81049517358c5454dcf8d4a21ea6e6c5d90571372605080ab030d2a7e05788b6819f033c6fc8186952f2a7c3558a969b8f0b5c87442ad8386071c1564dbb89120ae26dac69f12c136ce34f88ce976f097c5db4dad8d3e24ca5ecc56d06ba163c415838717b136a6125863a99570ecc84d901696ab125439ac3af0e692c361d783e30e691d463a8910d1ea1031e7d690a7079e32ac5a18047132e477404380a3018e111c25c45a59d9a16947644abf85ae2afa4add1c912b512b60a48087095a163a540c2550d3526464c880f3150113a632784e896072c0c2948b0c966b2dcc2948b5491ff2cd447f4da7879e3b2267fc3c519fd369642585231099137626e8f469b3f06e43c2464d853e19343454d9b8b3244526c9c25d151529ae12f8a6a9b1f40344764a5983d6007402e4a17a0a2285c0db8a588f571eac4974d87817a295a67fc4a91e5e46e423147138b321c4a250c0bf09412ea605e8cfe945328a45d4438985aa0e226bdc4cb2181122e237916e858b19dc245424185fe090212cc259058935e605d8f06987f30fc4b24cff88e239c261ac8d70a462362374c6590dd130ae6158c35088130be35287da965b0ecc1d8891694371a9450d45a5878a152a156c2ad132d0a3614685a491ff23fc5964ae391960be443d4a1b99fe286c17c8ae297b3060c5ec4be98d5a283a3edc7db127d12be3528be8894f03cc617435d894e12bc1ae856f228e34226b3c6a71599323613f8adc987714dc6b94bf5878a11aa5f3cc3b17ce2fd46464d65897e3c826b0d00910c1189e05f862693431a9c4d04d5f820e31226acc0f31e31353e04090d88a6314c44ab4d3987860a2c5f24bd58ace2f52695c1070015348e14085e69797450c0798bcb0e7d31e606e8e1e8b7716ec63c4b018ada02c2354c6a9160134468ac8e650c5e10fa67ed0f70209284e33f87c681d303a4172497992f228140918a1299db19fc5f0869b04aa0baa65bc4d318f532461e18c90995b46ec4974c939bd2163c2578db098fb1a7c43d416b8cae197c32e837b01ba046c055816b18f932462cc83d317f9323e0b7857c990b1a9c4be4c7d8b3e07a40884c7b8d0a44a263cc4ed0cc51c4e2ce8712987f24ac291893a986f0eec8814199833200ea61ac48518551fa625987e901a60e42615c4c9236d308e4f189f29817027c84b4c03a3a622a25ffc4c90cc52ff6681911e86c30d9c058435f86be0d8405845c5803e17125f2c10117c92fe68d284f497a334245e880b08ccf02043334bf3891a3f8a5f4c6a713a1149e4ab8527127d2f8e5f18dda97cb03ec0164bdb8c6a18cc05849af8d4a26ba5e4c0dd05cd16c62d891208bcf12f407985e709cd134626885a48a6b)) (q (ReplayFast.packedGroup 6 0x2c143c286890e6e168431587471f220d3c5e74435a0fe0b2658188230b564714164896d0ad233fc5bb84350d4a2a7221ac3490d4a1f845cd852921b50b2634e832b1e3a0b242b484350d4a224a21ac34903761a943f08b0521b60a7c28e873d15861ed421a42c9960636141a481bb10721a943f08b230d160b2428e83ad0a6a13ec5508ded09592b0e315867b06b60fa42b6856f16622f446a14839837620e2411cac3162a1a1c2d589550d4a1a9c2578bb516f2268c3448d0520ea45fc4114b15a0fe2b0e5618b171b0a2c543528a831346264a58bc3490d4a1f846a7868b162a434a561cfb10ace2b0c58ac569185d2b0e35290db15862b243f084bf0f261eac2734b0f8eb636aa581c5ab0d0e30b45814b0585023232581d0cd159a2bbe19a81ca86c315bc3178f590ada0d82566cacd21992b7613f8d9c8d131a2435291d9152a234c5d64ad78d4a2c640408e430f992b460dd8075180d2b36199883b1583471417f8dce886b258c21a889292032cb448041ab83e606aa54dc4f517f2464c2794a7585e2367a532c029196d122e1cb848a94a70d645094a4b826a18da118c1530461280634389b9985a0c3241dc337066a20ea4c1c1b920622b7479f48498a5e268a41dc68721a630b4424883b1fc6260c195907f23a206e435286a7152a2c6414090b11f0625543158bac9077212486989831372474434381b914020d041a986a50d4e12bc8ec8b6f16322a5473782c91b8614741d683b502462de441d8b9e940306e435286a723b240c413f89551f062d4c5d649b98d0e30b483f49839e3a260c4dc90d30ada0d6c137868710921a9444983490fc2436c28e856f17a217ea4dcc687185a47124d2c30d0721234e0dd88d2909309bc4d7826f21a626944dc85690ace0cac58e82810d4a2a6c5dd8b7113a62e5c4248ba2937b148c25e8f9a934b09bc86989b9065626943438f1d13060d6c2b68b530ade45041b485fa934b15a44d286a513a62e5c5e58b7c93731a1c61686a515a126964d28b0f162a148c4d149a98372297214cc299162d260e137892d8d0e17ca3d1c6a50f551c3e581852316091bee3568a7486f7045c1bd407b817201ea137c26f21991b5625e914e8c1f13ac7de86fb109d154e4f5860e86d314fc58d426f866e09ba17cc65d0da909be17c826f06b2154a137cac10e1e0f2c2f6826f14960be470d855317e60da41958ad71ec615e2387c70f04de2e62387cac10bda09bc52582f91c36154c7f18bf30d0e36a431d8dc907220bb42abc6a50d4e12bc5bc89a31599154e16f826f9582399413785ed158109be1378a4b05f21a1c8698fe30ad2159c1958619125a2e7461f8a65186a165c2a98557024626f2137cac11cca0be470d826f06b2294a137cac10f4617b4387826f14960be44d48aee8f471c3c5608a4b05f2386c2f68e051b523f8c529470f866a386c560870f020e292c17c8aef06b219fc2b3858b07220cac17685ed21b62f843f080a10e921e4c3d186a5011a1eac72c8a011cbe21643d0898300ea26e2387cac114960be470d8aef066a17b41ac81070ace3f8c33f869105620cac5f08e010742028412a808d182a47e46338c6b18a631d46198c5f03e21c3a584c4c91caa2ffa579c50b05c1042687b810895df386c529d12d14a528de2df8a3702212b8e0b082e095af30ac7644ac191ea166467785be951b131c4108bf920be31ec081435186a244aa53dd0f51c3e0b82525c0530846292a532c9170a462462529c6870d4a2b645c587ab1305106e20f841a949733bc0294a338d4a232a511c6a514a5280654e8a7b1506359454649c9866e433217cc2f921991f9e3528ac285f30cdc3f38e1b1ac20be43f38e1b1ccd0be63f382f31c360be443049c3944614a451949a381e6260e78d90230d151f9e35288cb15c61a944c190cd1c361f9c51c8ac316d20cd44e18b831506413403a81b50e7a1cb411281ff06562c423f3ce1b0d4a22bc57186a51346216434e866d22e21d043f389c90d1527662cb8df4939325c42b487da93471a944c190cd1c3612bc6b391710d4e1cf45258b6f17621cb419a8a9500ea06d47ad82249307386c73490cd066a1a944c1805315c6386c5548aeb0d3a2be44d186a715e603cc50083ad14ca06d47d585230ad22bba4c1c053075a2b8c70d86870d4e1a944c18b79176a12bc5668e571392341425f8571173d260e86683351305272607990b922e1260e56b8ac10d4a1a7402985ed075a337c5718b4d16122e044c1899313b239bc291856913912e0613f8d590a4624fc5b3c56912e12c265c08a3916d22a0c4e181d9036a01d46004ac18d4a2b8c8668e1b066a2b044ce8b4d14ba01d472c49b996ce2c245c389b895af014c34385f915ae1a7435291d91bca2be256bc6870bf2014c5718cdf1c3619b456b8bdf07d215c48cc4ad78d4a1a1c5c5908515b214bc56b4de58ada0fa42b38f5e95c72b8c6f24e718d4e1a9454a4e6f8cda3d548264ae395c639961e58f2f0cba16fa571d0cd066a2b8c7324e699ac20be4733c2ff112d39963528e1b11ea16646a7887b1cca1d043f3868b104a059479386812339399644988af209a232a56ec28115b930ae82f8c2a9cbf2b0c6b88ac894a714c45294ad78d3a2b5c4ec8af90fc203cc8094e59820e1eac0054e57a3b20bcc86d87e1095e1ce4179868722e2) (ReplayFast.packedGroup 6 0x2cec3a984a5836e32aa1bac333125e1ab447642db85da19e434785410a8a147479985ab05b60cdc25286390fce06dc18c84bf0d3e17a416b8cab0766228c61c8f888633228417d88ec85b716ac0e582ed0cf21a3c2a085451e66041c16d84a50c7209d41ba81b704be311c18c88a1114632ac5e6431985f6363a16dc2ed0cf21a3c2a285ab0bea150428e8f3306560bdc16d83030f5624bc5c684e70f2e1ed483b85b485b716ac6d6869f129e407c2d18d7105b61e6c5838609157d0a7606782ed053a19e434785450b5617d443d86790d1e150414385ab1e660cec2a283330a3a2fa451e831905ae0ecc27287970f6a16d42d681ad0b22205c33190f70b8a136218cc69f0d5a287a14ec0cf0a5e0cf4067852f05da19e434785450b5617d42a0851d0b4e18e43be87e710da21a425f83b31e9227cc3cb87910f6a1d1c35685b513e2286414e869f0bd20cbc5a98a0512f20c622d3c0cf066a14be17686790d1e15042a28f330a5e0cdc31c88690d5a1ae42e5452f85da19e434785410a8a3ccc2d5852f0c7221b434f86ad0ea61ae42d3452f8cf21a3c2a285ab0bea150428e8f3306560bdc297830313ea28e4504866d0f56181a17bcf330ade0bda297c69f0b4614ba3f3c871114a0bec47847a185f623aa3bec37510791d4e16b8b2a819f033c19c87528edb24fc4718d2310b11d4e067862d866a12722f4c87f21e622ca2e5ca0f0b4f32ac5084199915a06e40cc4303860626a44f44303836e06ec4fa42e19846278c0db8a5a819f033c17083030bde0bb433c849d0b563cd42bfc2870676110415781cd839a10d68908d8d1b160b94055811a860719e417685430d1d0a46330829105262fe427a843502050b8606785ab05c217d45e28302894b221c17d8880893b1db443988f305f6229a1bac84705f621020d3c2870cf21a3c2a3817d82fa03ec1ba81a722411106138817d82fa44945e4912082fb0b94171817d16410b860678b4485b70ecc65585b521762e3a067c333019d06ae439886f10ee21a424e886a819f0cdc0674199915a06ec4f341158cf2066417040cf85da0b6c0d586791c0a37ec06785ef1e6a204c2bf40cf888235dc2d582ed0bea151c0678fe306b2175c57940cf9aee11042a382db1c0a16ac2fa81cb05da033c17381071bf606ac19586790932133c28584a51bfa04547ab8fc922a1129617082e50b9647cc50e88590d56214224ccdfb1c0a15f2220c2db1bf638142d58d7705da35fc2a185f50afe0bde7f183590bae1d6216dc4d703560cac6bb84a508560b9c08385ab05da0e441ac81d32142072c28e85470c7a368402e805f084e006c00f80a3025a110450e875305b60bdc2d3898f09321f3a252c5ab06560bb426b839106b242846bb86791afe150c2fa8577094a174458445d580161e8410f8c6089af266c6bb44ad8cf212b40f48ae30eb112b601382910fcd06ae19b81aa86af21ac1da886c85cf1df450a41ab936e46c46bb8fc303550b6e2da87b716f61e6430741ab936e16846bb867905da12b40d5829103c6143c17341ab85da12b46bf810709fa35dc4db85a10bde27bc19585ab039619e451583571ad204b450b85e90c5a175416e84d7191e45d416d83d51b42266c0d58a2d23f2125c3e74a2d801631146268c5118961e843e941ab87aa25dc1bb81ab17cd0b7628382dc8bd3168428485e894570bb44cd8390942b217c0dc8880895b35dc4db85a105da17bc4f78679142a0a442564a159aee0bb44db85ef0a8e16844f7832b0cf228541ab8b090aed285e2d08dea942b16841c88dc91fea08346f582e093df009c00d8029220a2ff42a349c3a1f20e3c17049bd804e0a445f549b79aee16ac4d0c42b0be904461c0861123b604424c1caf50aed25b600c8a1492ab0a4c89c48398d4225f2252c4a51611208e82f8d7a90273f8c1ac8bf317c236a46434759a1f2420a252c65d22a232ec57a4437814610dc2528758902315046bb47e79fea0b923f2c6ab12c51ca632e86610b6112761d8849d0e5104a60dd81288f8b12f42908f488efb06ec85945b399562c1c69189b68a5f28b451d8cab148503762d980dd2241148e4e185230a5e289235cc5ab142d1a268fd869f0f5519b651583b31471180e066846a8b530a44173452982fe428226ec33519d5131634384c3985a2b02256c1e3224110d661b916a869f36042d48ed0859343bc0d8c337036109060e5883a8363386c73481b1219906f614288968363386c0d8414989520f1429f8f2f134e163c8dc814908c906c619a81b1059206f435286a723b2434454a41bda0fe06c619a832b0d4a0b240d88b05130642c44f441b186562c0c34e82c904823ec42b485ab0bfa33fc55f86a5069e41f42ca8449102629745628abd10222abc86d87e503fe0a143f081bd03621f5c3e284c3098a130430190471d7d0d3e83e8a55154614a421a424186560b241a784ad04821a243539031146a09fc336859522e2268c39e87370f6a137435c4689a0623212120c4ad069e0b244d08ae90b2a1a1c07989a304821df2256d07f069f0b241a78a332062434c70b827f0cda16544de86a50ad224fa1a7c2c90b2a12b47d885690fce19b43528aaf069e2b12256c6a5155110d634587e113de1ecc792434f850a26f2164c335059210d44aa82df16060cac73881bb0d4a1a9c8ec8ad71632))))) (q (q (q (ReplayFast.packedGroup 6 0x69e8df889482fb1964394415b98e231b41ff8c6e81d31eac8fd861d04cd033e40f86af105d02b678e81c101d21a14056828705da033c2cc8d9b06d6205c2f685eb034e3e52067c2710382033c0ad817d0bde03ba138c0ad0382033c0ad817d05da205c0e6c5ef1e9907060568c2d015a0bb40748685050e1a3c70580ad05da03a40e081cd067635fc1388f33066607a61ae8b44839b0a1c15781c3038e0bdc49b41c182b603a406782ed1e6e05f20d3c33b07b503a60d380e9015a17ac61641a7815a0cec06780ad02b605f40748683050e0bb40e08d2f0bde073406e81a70b8a17442a386630ace34ea0e6c1c1019e02b40ad817d05da0a1c6978d5d055d07060ad8a7c834f03a417680ad050e03740f1829081d302b419d80ad185a070405680e905da19e40d38287088103a633c81c1015a0a1c17682af0b7210d42d88d8d01d1069e0f485f1034e19e414382af0386071c4cb85bb0d1d0706056815b019e0bb40b5817d8602257a0b5c2870cf20b6c0be8287055e0ce40e6415b866602b6056838f019e17942f88cea815b056c05684dd015a17ac19a82dc82b70e041768db50bf20bb433c83810d1e17d40f480ad071e0bec18d863902b605ac1f183550ade0b640e0835d0eb20d9c1ba856f0b1211ac2318083090a02c216cc31b05f60f8c33782ed070207a40b586790d1e147416c435586aa0e3e19a80ac870318b4056437b8a8635da1bbc37717da0ffc5138c95144e2fbc618435da24a44246b7431986ee2fc42008bec85ef19742ce8685221a0dec01641c18b3e07042df42e38d0a2552074c0e90cc502b6171868719d602b417b82ed06310bde89682e2829312a429f8149105610dc2c042e3815a0d7433f82f705c60bb46758f330d1e3fac17d85450bd605ac31c815b06360f8c1c0837596aa0dd21c0c2ed06ba19fc17b8ceb0c7a1a3a1bac86b0f42227a17dc86f11460bec477435d85ee0d561f785e8863721dc47b82fb11550bde05682ed05ee0c662b48fe306b219fc4de8e3714f50bde17b90c885f3204479986790ade159c7f183591c6a1d6217bc0ad15c20b8c17b80ef10222b841768f3305f237ec1c0831885f32b842f58d7705da14a479986791b2e01742df801b02360be218cc5eb146e1d648448fc685ef02b457086411aed045628a811485c70b8c16e80cf12be02b406782ed05ee33d2172c69f149d0b8e05685f505ba033c570895e85bb033c2f242d9875a140a0f4c6791fd102360468894815b07a416c80ac83d31a9c056408d9242041c36b808d13f6216a056c0ad12b21aac0f442d9914e07de17f887283e736fc1c841e9815a25ba0e9c047209502b6056849c82d70c64436415b863621a2056c0ad05da056c7f183590bae270a0adc0ad0bd60b8a056c0ad1aba35da088c9d506ba2b4a056c2ed015a0d647f183370cf2204c3188115071e009c0f490f4815b0bb405682e30222056c1c08d770a7247bc171832b066e19e4176816b05f2365c2df416b83a613f416c850d05ba16dc6d08dd119d205ac0d4d06923f505ae51681f303ee31520adcd7705da02b4171811109ae0e4451b8dfb0b6e44140ad81a90cc205ac24c91770ac506a633c850f05c905ae1e083d1221904462f88d770a8e04448a6816b0b7d04466bb85b706e902b61958d770cf20bb417185f100a6166c0d483750a8e04441aa82dd015a379c68685a882230cac33c83911c0a34748ed81111ff6393a1bac67907a613b41e1911c83530cac19b8d770cf237241c18375022a02b46f3850703510dd619b8dc9070612b21aec0f316fd0b8e0678bbe852317145f240cf819e30b414840dd8d060372148c0cf098a1ffc148429da07616d2148c0cf098a22c40678ceb066a129406784c506ea33ac14e833712de06e42d581cb112a097c14881070dae311c2fd85f30d3e25cc8d5835d0b1d0a4606784c519d60a744b783750b560bb42fd82910d3e25cc33f856f17e63f8c1ac8bd104aa0b8a1bac0cf19d60cd42978375094a033c675829d098a16ac0e58a5f036e15fc2b3832b15960cdc8f78ab1133e1b5c1d08123184d15fe0678ad90a5f0dd425284c5019e33ac14e851d037224c429785690656250419b88e51a46216a297c4c5019e4322252c0cf098a21f21bac0cf053a16ac86a429d819e131484640cf9e3a033c14e83750ace0ccc53e43ef8d3e18e21bac0cf053a0dd419a82ed019e19e434785450b5617d417b832b07de1504799833716ca147417384a5114632ac44e44a58a5e1a7c2d9894287df0a7406783ef0ace0ccc88d43ef819e0a742d383758c721a7c2b385e8863716bc47442db867215fa14ec0cf053a0b6c19c80cf053a0b6c17686790d1e150428e8f3306ea0c6c31c832b066e12943d584e70f2235ac29783ef159114be0dc876c87df2abc8a2899c8637033c1768f33053a0b6c1ba86790d1e15142d585f50a821474297833d094a16ac34f85e905ae0cbc1d98f490c1e1e5c3c886ad0f6a1d1c2d685b50ca206e41f788ad15561c8c18d452f819e0a7419a82da894b12fc25e893486eb033c17686790d1e150419a831885b70bb433c868f0a8a16ac2fa85410a3a3ccc16d8375094a24445c683b309ca1e5c3da8f3b112512962d5832d066614bc16b856d1756168c35688ff1e9229bc2528b368b4718ac598452f866616ac34f86ad14e2) (q (ReplayFast.packedGroup 6 0x4f4003404f8006028404e8217043e086c6528ccd033e013c14a820c81ab000c32f865b0cc2028410b821b01a9026e04d8cd309fa000c02c80cd19b202cc04f80cb0182032406d8ccf181e328c66a85090a2e336c641858502aa174462b803f01be1b1436386e70f3e1c14277853305a2326c26d81351d3e3ff206fc0cd19b2397474b81350272086c64d8ccd0642042a06dc09b19a603046078035019a336422884fd0ba61d9c3bc86c3031d026e0668cd9013611cc23885c519b903565308ccc8137035404d851d0006196c3308059019a336404e80cb0192010c6678ca30b0a036c28d839b081e0a548868d831b22170434886990c4e337206dc0030cb6198416a80e70a2e437204dc09b0192328a04dccd102e2032c1c8809b01ab365c66d409b8196333c1bc823502ae030460780cd19b2161403187f90569025e2378cd6800f037c62b40038006336c02c80cd19b202cc04f80c10192303c6518585000e334c2288097026a04f409c8c571936037c0978cd70a9e11bc5878fcc812f030460780cd19b2001c66984510006336c0648ca30b0a01640598e5d0d8e1b2c382878f0936025c7284007800e3354051839b081e1262003c0c1181e018c0648ca30196333c0018cdb019a3364059809d020a334c02180070892113466b839d13d645dc8cc852f0a9e326c09c81530136049c06a80db052e320c28c8e1e813711c402a85850df21bd4366878f01361bfc26a825b02f1001e0668cd908e2032465180c1181e000c66d8059013e2ea43c587890ed21de43618faf18ae063c00383e509fa13fc2d7418f8182303c0648ca31f5e315c059809f00f20f6409a81390a9e04bc64d41058192328c0608c0f00b2033466c80b308a200d45d4878b0f121da43af86c322ce2c4c8ae80791906136c62b8135031d000e20a8cd50182303c6cb8cd30856033466c84510196333c02c800319ba177c3c486c30b95000e02a80cd19b211c4228810519a201640598003192e0b342c184fd0936347c2e941058192328c0658ccf00c635e436085ca800700d40668cd908a20e54238805500b2153c0828c9b0abe335c7e687710ef613f43af80030b760ee2082c035019a336422880c91946032c6678059016604e43ec8231069a08d406a80d909b6334462b82cb007e0412001c0c91946033466c847100b202cc04f8c0b218a160c2a7849b0f121bc43bc86c307b217747d7800319ae315c2af80df18f2326c3ee81268b6713f42e943d98166027c7d780790bba0f6224fc34106f235e41c88818882b028c28484151b9a3b6a1f9c051190501660668cd900b2336c0658ccf080633542028cd3001a337411b847307fa028c1cd83f309fa032465185850182303c03186450166027c74c8c8300a2055424f85d11c9211341eccc5701be335a02cc3d907fa16cc02c8cdc8ba304f46d1914880b3033466c847307b20ff405980a3013e102c8de850919a6335c1f98069089600a400f8059019603047b88ca3199e303c64185cb046e01440aa8db887b30ff40668cd919aa0ffc6778cd287af010c2e58449089a335c1ce83d907ae13c462b45cb8d7a357465243d987b23de42de8ca48b8b003466a40df826a04e464d80df1f6d16ee2d582d68b67142404945b19c3233422d7cb2119050f661ec83e108923ebc62b45a9815a06c430045a79dd20c8c45b45a38c7e38ac31d44e98f3213a22c0c0ad119915fe5e98902853b03cc14e452f8abe45b2294c6ad115d143e2ea8df88a07007474244ed998233c410f8c2089bb1a1c70e826e857f0afc199889d23da02b445c42bfa19602b415f8a0c85f30be455d83330a062ca226bc30502590be65ad8503165213b457282f9060e135a17ccb5b09ba140c59490e709da2b943528b5d05f22d5a276cb5b0a5229e427684dd0a1e2d62294c503066a2ca2287ca250a1b097c0ec91172099141e0ff864b1bb5140e3568b5a862f097c18b44ed944a02b41788ae489bb2d6c34f8b5f05ae17ac26bc6a516b90c5e0da8c2885df02b41778897062e2182256c56d0ade1bdc058433f82960cfa1c0c0ad05dd097635088c2836f015403484750da106260568a1b21f905ce6168339066617ac19d85c10bde06dc0968569031205ca0dbc1b7185a34bc19c832d13360abc33085ef0bd60cec339846d1e66159c6e8825c836f30b4697899b06720ccc19d81b684bb0e846d082d71f8233bc31e85a306ee0e0442b88530f8a212a0dbc5eb0b8205ce13a869112b61aac43d81731126257412e81b71941129612e82dc893b0c1440b449987ea17646a582b98a220ae221bc3cb00a50fbe29f8ed087db12a45fa43db912a07fc47243c1a15e45a4794438f87da1a041d2437596c2068212ec25d06ea221a12ec25f04ba23ea1c0c939124624d449e90b712310c3e34f893e85f71a7c52142a99ade15bc317412d86760ccc187868d055204b2130c2fb13c228441308a4085f70bec5358b38855718ac482412d86660aac19c8275065a388c0c48da100be01746778dd10142027c00e801b09f611ac096820d07ce30545f88989131a261c67c898a86eb0974131889286d7306c4214367a2fe3f841164355819a459218dc2491add0c06356888685f7098c6c942f784a645cc6b742dd90ce0b6e356887a85b319fc53d42918cfe0d6453d42719f5a09ba0e0c42b1be1) (ReplayFast.packedGroup 6 0x5202cc0150166315c02c8c9b02760186213801280b3025400a402f80c200560728059181e117c669845d19b2112466d80b318ae005466a915d0ebe1e2c5d48e31194500560728059181e00bc04280b318ae336c22f8cd309c6117466c840509f6005464d80eb083226ca075c0b318ae000409b8ca302c638e2017c059181e039422f8cd3000200f40438135005e053465140e78376277a072c059181e022c02c8c0f007a016460780011e1900be0598c5719b6005464d80d91c061b740a9824719b200bc0b680e6802b016460780010abe05a400a81351fee04c404cc01b065e021a00ac09919b2336c02c8c0f090a157c7b08cd3080a02cc62b84e3007205a400080710162039464180d71c061b64370871f0eca1d8c8b38cd51a2e441c22483b7002a03ac1d08145194616146c340eb8bfa08bc1898209040a3332072c1690abe1214038800101ca04cc71d828f06be0ba2070c75f0f162ea204cc059181e157c0a3915a80b3336c0598c570062016465180b5027a004c23d80991936157c2bd8cd309c6038464180d714ae2fec2c18449130a068c33e870c81c3157c097915e8133016465180b318ae04f40098cdb01ce05b401786dd021500be381802e80b3016404c80058826001204cc05900c6120c03980b318ae000400981350276326c0af8a2101321f24883855f03b6351c2be8365074102667fb83df1a8601c4013801b01d6134488340638002480a02cccdb016633540318cd3020a3364201805880c7335466d8063080234b402c404399b602cc62b800102c2016c00d80430236334c6b991f080c70ff4214805999aa336c0598c5719b2004c05c81350276326c8af8c8309fe11c4000855f03ba0e84117800f02ba0c7c66840358f52303a009c05919b202cc62b803119a6397436287690dba004c1ff840519aa336c284803501ee136c070401399b2334c72e86c50dba1da40598c57006204e466d801309b6138401a80f500c6335428480e080c73974362875f0ed21b04228806300aa0e542e9809907721ac433781b30506370201ac0b318ae035c06c8c8319363dcc65d85b319a9004e72e86c50dba02e40188035002603da09cce5d0d8a1b7405c84e31c06004c01a4061883e0004030412f866204ca093c1550166315c05a80012292174437285830d863ebc224844f19a6107488540bb88ba02ec60786c50d8e1b9c382812f024e326a097c0b50166315c09e81531cb61492093c0b318ae05a42af82d309fa142c8a48c82821f11ec0008589084a12ca085c0b318ae04dc06c8cdb1c06041466940bb8166315c224845d1f5e303a017c0011b5e11ec0598c570de639040178ccf1c1a092418a402f8166315c06c81530de6049c2a780011b5e042c66e80bb01c605dc668824f021e336c0178cd5074610446ad8ee70b423a42017c15300ca015423c802e821f160c2bd8cd30166315c06c847b01ce380c36c87650af2354c27e8cd508f23dba085c24b04ae333c0718cd0820b0e74021841d1f65039e0598c8318ae036468c8cd31c061b643718c4109de335427e8d1481c702ec70c40e181c20e6c2068e6081c3001c6698cd919b610140598c5709c6106448140978892117c04b849a81bf055416884ff01aa1bfa06dcd1919a503563b286e307ca004c08740cd8f0e174a059c0011b61026e083810301c613ca03dc7a919b101de71c8db6809f00f402740598002349202bccad12dd013e0008056806b11441a64033800234946698cbb09fa3dcc2158d5d1f8633547b48ca5199e303c10f87d2800f10ac002c00100bd000e22890bd1cb9000600280c91946000c04f80c1181e000409c813d1936315c8f9803f051100060008cd3019a33640608c0f08a2032c66780050006026c0648ca301b6016472e86c10d961b343c785df19ba001c1c48167059a320c5678c9a800f033466c80c1181e00046698e5d0d8e1c140658ccf0006026c0648ca301b602cc2d840058002334c001809b0192328c06d8059019a33640598135000a326c06580c1199e303c01a84511cba35f436386cb0e0a1e3c2ef8cdd059633441c88379046a206c0bc8b250fb216142388cdb082e3352002c1350002334c001809b0192328c06d865f0cb601640668cd90166027c06580c1199e303c01a84511cba035436386c90d961c1435d878f0bbe33741658cd106f208d40bc826b092214541f987e28003000c04d80c91946036c02c80cd19b202cc06580c10086333c60780630002336c205842119aa01542388005000e00cc62b814f0062035403b86c1093e1ddc668823705963372019c4211e99001e0648ca300860304607800119b6001421080cb199e026c0018059019a3364059809f0142001c1c481671906326c6aa83d6800f333c6518cd1072226aa002c003013e04d409c813d1936315c74f84f11ff900060608c0f0196333c001809b0192328c06d8059019a3364059809f0b0a00cc09a8139000e326c66b80d523e611bc03d8313064e00040028e89199900ce0608c0f0006026c0648ca301b6033466c8e510e0e1e3c027803307360e7466a8cd7089a2ea2027c0cd19b2032465180030136036c72887010d8616140608c0f0196333c0598e6b00f2013c226839d19ad036e0ab815519a20e2464140338182303c001865b0cc202740198031194a315c0708d74800f))) (q (ReplayFast.packedGroup 6 0xc401c803719a200f464d832b074100f61b98619002a335c2a88e470ce20aec7084037891a20c2018c0091946058c0008323199a02cc62b80d7026a00c464d8e79006e33440c08c96806304d40048ca30166315c03681451dfe303c6678031016e01e201bc0091946058c0008323199a02cc62b80d71be639e41898cd104ae372a01accd5002a335c1cc84751906004401783eb002e1b943bc84330b2e17f42ee86eb0e621b6c361916107fa02cc62b80d700aa00246518069000233747a086230b86186c31086d3194a00dc35a8191032e00d464d81590aa200f401c813501ea06bc03e8049829a303a01ec7d70e8a00f41a0912b06a20b041a98af8807b0dcc668834b06260cd410940398012328c0b18001009100d602a801519ae01a40598c5701ae0e6401b86b503220024651816308ea1de421985fd0bba153c1fe8001006a33440ae8039007a01260c580d10b1633642018cda807b02cc62b80370db61b0c0048ca3026a051407a8c0f035e01f201cc37306960c4c8be902e806b0c948954017802a335c66a8c83002200bc8b083fd073211d40598c5701ae01540048ca300d200048e684ef23820ac464d8cd10da6329401b801708661dec35b8195199a0e0c76c4017800201b473a80150bfa005a017c0b318ae005466b839908ea00043b3876b0ef2353421991cd09de47042fe82b1193633440368e75002f3d041118dd5064a1a5c53940119906005466b8cd50892004466c801719a6113c60780b318ae035c00a8cd708ea0024651803d1d4a030c69f81351936336c0ac840109fe380c06a86d8802f320c0088cd9089200246518001083a16348854011889202cc62b80d7002a335c66a839900aa00246518069000211342258c0f19a6012451780c31936056400880bf199e34cc114822b19b6333465284ff1aa2065400b401182b233540048ca3002a335c00886e7036e08bc0b18eb7091a337411b823d199e08a4666401182b202cc62b8cd50012328c89784ff1a66336a004c059002a335c004847519aa11bc66c847719ba104c68c8cd30022145c04940118166315c66d84e3002a335c64180d71ed201946074009801200440278085181d004606d801119ba016466d800907fa005466b840119aa02140498c0f09fa145c0938c828013004466e802f19a2000401a800900b608d411d8ccf064609dc0598c5700223374000802f19a200d4004805b04760c8c0b48c9b026e03640b68c8302ae016466d8cd9009e16141238c0f01be334c0458cd48013016466d801519ae02cc62b8051001201546418cd500d633640278c0f0116334c271844b007101ae02a8cd500a2320c28b8cdb0166315c20484131ca6334c7b384e3104d016e0088cdd091a00bc668815700b2336c00a8cd700d202cc62b80010da21b3c3bb875f0d861bfc0488c0f00d600f403d8135026e022464d844902d202c41258ccf06f205ec2c1858500b63364689841d19aa4574669407b82ae005466b80690d9e1b0c3bb86ff0122303c728807a8123055c0598c57027a013c3ea80e302ea085c66783730b9900460088cd30122303c68c804e812302140088cd3005e3344121805919b6022c66a8055012233643f6833d08c102460ab801519ae01a400080bd0b0a30f4724878f026a025c73d408b881e3da2008c05919b6005466b80b318ae0eb4271801100a2002402a8c8319aa019460780850072112c66c84fb0826209a01cc01519ae0e5c0598c5700720edc3ae87610eb61b7c21880f70a9e04d409b9025193501962278bfa8023005466b8069005e33440ab82430166315c0088085181e02d422791c30d9d004602c8cdb005e33440088035817a02d401a8cd88023005466b806902ae090c1cb80b318ae138c01c86d10d9e3ae436e875f1b7a1bfc1db8449089e303c01e8ea5011604d410b80e31c06333c0088f0304063332017c0b318ae016466d806519a6138c00a8cd7000200bc66e8d3d1cea303c036844f17f6036464d402f8166315c0328cd3007205bc000802f08fe3ba46668171002a335c11e80911c5201b40358c9b029e2a9c60787f1089e1f62048c01519ae33342ff8cd30002333c2148d31194a3b7c39386ef1c2603b2032cd19005f013c607805919b633642c280bd002a335c0598c57010a019466a802f19a6112c0708090805f108c017409188964572032c00100d639d466e816f002a335c244806501623ba41178249199a333c25086450f1a122c3d68cd30c4a0e6c2078e6c810b0ff47b4405988560164017c04f005d019600a80011a7a05bc7748f4080b310ac0008090809f02cc62b813d002500be7b48c0e802b00bc607804f194602cc62b813d0026005405d810e805f00bc66a8151002900be0278ca300b2117466c84490166315c0178cd3010a326c0328153026e025404c848500e2000411780b102de3344121823b046a3374667860b04522cf410740998166315c0278ca3010a326c09b815300ca121402c845d19b211240178cd300e200047c78331012a08bc058816f19a2090c11d8cdd0c16343a04ac3ff08e2015405e8dff0d563922042c1470002157c7fb809907410166752833d0115013e02c804f181d01660178cd3002a02cc62b805909fa021466a842719b2004c05c84510ba611c41ff813502761da464d878b0242075a042c0590a12) (q (ReplayFast.packedGroup 6 0x35e16e80d7066a217a06bc0d70656219206bcdcf10fa31f443f8337123e04ac01882810626048443a81bb042e19cc41e85670ad221c443784c1178e04a443b88790bde18ac06b8e61166104be43b85ef10d104ae16d833310cd04960178876824321ec4df85f1024221dc48f812710d621ec092886f10d212541f18735016621b2093c5f1017d049648f887b0d3e15a443f412190f61a942f5887c821f15042a181aa805f21ec48f8c8910f63fac17686ad10ce0c2401783351022217c469886282170c140b54105815a43ea07bc2f10a1903d67ef836681db37dc71940eb8b520bf2072c6610a25038e32b869281c3151469740df9092249a06dc3592089036602985f4802f18ac33d8fe5002d035e315897e81ab02b40d8823881a3166c00f83d3202234440298ef90c2a02bc21f40c38d56237202cce7300b102fe7b4805f19de180a05ec1fb1bad02ee12f81b503f6419a05cc3b103723e9453a40b78e9a2bfa001c0b9000502d64dc8390813730b456a406180c2150c29f908c812f0a9415180ad04fe2332049c80f04dd019e05681b10311018635386a50a7e255a01ec3371bee147427d84f3006b026c32e87a68063018401a803111520cdc01b83cf007214742b2809309f500e601a8061006222a48e38037066a220445791c51162218412f85eb1156049445185f1113a0f8c76d80390a823fac1c58cf2806f22bc01b86a50be222c201bc0371142471c44e852b0ad243aa01bc035238e019c2f680370079019e01a8061238e0cdc42088af007a1aac4538567065622941d088990246019c31e8d2e80cf21844558035238e0c1c44b82f703b21a3464e406180c222a4018d1c7238a00c44584061915e227c35288b10be2227424a85eb238e019c05a8061012e471c455889d11463b6c1f1835905ee374467040b5913e1a9445880670be2227424a85eb115621848e38d6f0c3202dc451866f03261ebc3e886ad0c8e226c12f80b4816f025c8e340678bd622ac43091c703aa076444b80611aee0c1c1ac8af305b100c601a802f90c200bc45580310c32019c183889708b61ef43d98f13016b0cd44404067806218642d58067113a218401788ab0b260cac6978f371132150c45188a10cde12f44e2889706b202c614889bd221100c62d58067113a00c444f88af016234bc2a28038816335bc1c38f31007100be01780678b561fcc1fe8067115600dc4578031113e00e4034c35b0a8201a42c7856f0cd1019e2e083fd00cd00c6195803100670cd40044031807a226443088a9006602c419a88a111020ed401885b50c321ec43e18f23115a18ac45788ab0d5602644538ae1112d00ce01e8033006e17d2019c861066a00ca058c03d0ce6226443088a90162150c2f788970d1e22ac14282ed0ce2076476b8dc10f621d0c3dd84870586172428088a2806700f405888970ce622a44408009006622742a185ef115e1a3c455825f05da076438c8ed6806700f41fe8033114e02ce2a08e2281631124056835917e60c1c1bd8811066a1fa444e88a7039600242498cbe8133116c7698f86812f1aac2b488a6812b0f2c416853f0127012c04d407786c615a414791eb19da15b47ac8ec1197602841288076810b02b452880851159024632c8661099a10d2045c42f12d5022602591a0810b0bc457b407d8c4213b203dcd891bde3f7203cc921231a216a03bc35f20a90026173800880d706fc6394069830605fc1ad8b0080cb1a7c575406389263772030c6ad1135016e36b8d2a80b314fc767814880ab02b473488b10aba2332028c7a50e9607f200bc62b06b619ec00b404f8d0e382413740498e2a09ba021c3b1025500f68e288b080731aac4534037914217ac4548039006e228a01cc89d066a0b9c65540378ad2229c019c6ab115d00c601888a1115600cc4518037113219bc25e8217115e1ab4173889b1b823f8c0de40379ade0d4c01ac529113500ce6b78569114e00cc44c8353200500ce4508571114a12fc2b485931692226c7f18897050a19c432a87b51e262182018c8a1042e0b9c01885ef0ad215c444e852b213a2292018c8a3042e0b9c655802f8bde227200bc5991c5a2cc48378d0d23363be430685110dd1005607989ca80271a7c5544009912222a40da8874800f433413a885d0396069c6758ce6800b18dc15240018002018c00084190166315c669801519ae001466c844b000e336c271840500122d447b484648013001c05984fa800b0014000c009194633540088001084e10a40214001800200246518135002d00060088009194634dc0188cd9005e0024651801102c2335400a8cd70166315c000858300ee303c00980b9089a348409d83fd193600cc02140318012328c2c68009194600440b08001030d00be018802f09fa0024651801102c204740be80b309ea336c0048ca302c2005462b8001030a047465d832b1aee0ccc64d85630dae36945ce8123186900c60178009194600046e2402f89fa0024651801102c200bc018811d197605f41488982806300bc0048ca300220584000818c805f04d40048ca30b1a005e0098048802333540048ca30002320c00884ff19b6371409a8da100c2303a008ccd5002a335c1cc84751906004401783eb002e1b943bc84330b2e17f42ee854f0dd61cc436186f10b8245840048ca30002058c01a8323199a) (ReplayFast.packedGroup 6 0xcdc0b082691a02094c0f58fe1003a009c1c883351b32178c27a898b1382056431083fa82c3055419b807d00261a3c07886591a5235dc0b0800103b225ec23686a11399058603e80130d1e03c4199865902b211b441c815f80260ccc178803082b32664178897a82af00040ec886c82ab01f434780f10cb234bc27a893280fb01f41998d2f09b60cdc8fd407d866600c419b84db00260ccc6948d7701e600bc0ec82f1000209a468082531fbe07ac7f0801d004e0e442f183351b32215c03e91f882a703cc4264065866600c2009c1531aee0cdc009806501e61efa032c15502a635dc03241558d1e19640788d7708da09740a940139aee0ccc00981539a5e35dc467415180ce436c3f08739054a47120a6c1b51511019e86989b51c9a05340338da6829b30bc06e851d020a272404a406792d21a94293869d12e220946178cff00ce037445740678b561a1c0338acd035a3cfc140814d065e00120a6c0dd0395051e6ed88dc8227208c0894133895217cc7988da101923494235410b9296038635688f081bb042c2b480dd185a1a34184810b09ae0cec2148b4681bb042c2b38c2d0ce63fac79980e1050e04cc19d849d1ba6110454f80dc81c330b408580e11e9a30b408580e11a5e04cc0b982af028e17d2099cc2d1aba34ba085cc2d02661a34085414584960c6a085c1330216051461685ef1aba3d340b94145826605144d04149866a22420a2c133028a051e32f8d971aba16fa0a2cc2d0be204cc0a28547028e30b433981c3038e16e43318e3d1a05051661685f1026605140a3cf4d055d051661686730b721412085c133185a0c1408585f10289042e61683050266042c2f781459aba04f67a6881682170c1479b810a827307643468000826f131c1d24133985a34bc1848782808719dc153830504da010c6ab85f4826309fc3f5412f804600640e440c3878a324c27d4069875e0452008c0610a95001609b8133005e001409788e6800b004446f8333006201a400281b911ae23842f781151956236447185690185001600888df006201a40dc8ed70f721d0453a88b5015a0cdc002401191c604c447286ad0d3e1aac46888e711ba17c42b4811506662364018806911ae14842f588e11db60f8c00880ad066e0c1c4228107149631ba008c5f1022a236447083e31db600bc45a918705ee04ac0ec80110d1a338a034c03100d2237c09888e511c61ab435588d111ba0cd44088885116a17ac01780f711c101a6034813791ca04c635288e280d300c4099802f00d2237435588e280d304bc47387f70ad2159c408813111b2236c45a88d5098201a47c088e08267234435688e2826306e409788e70fee15042b485671fd6204446c88db116a130413f80b9178e04545ec88e0825f1a7c47140b7918617ac4ab8953005e19c40ec812f00620ccc47982f504c607e438b874306860cb405b412f918617ac4a9802f03b2255c09580f7111e04bc39e871b03f2098c19a88f2825f1e14095c2f1005d02ce059832f005e06e40978335067a0e0409886ad025504c61c0802f0d5a159c0dc88d1108e23c414081231f0a370c2c388f6825f0cd453e412b91a21acc47c40b385360b9c08a812b0b6a0ecc059888a825700bc14d82e711261ee409587411bae2214356832b110d04ae05682f111050496079812183720a9410084e90e7d04566e3810fa31e244c087890f0ffa166c488869f0d5a1aac48a88e9121219cc2f5856906662434018802f172a222407b88b906c215bc183835901420452087c10f117200bc4888b951112464434f86ad122a23a416b8333006203dc2f5890c821f24448c885fd0d3e1ab4355891511d2242416b8bf306b20c1c6bb85eb1fc636a42c58390820b159413740d78d56249a03acf5307fa2402021c659098e135c347402f8c2600bc4368033008621dc2f7887b10d21aac34f852110e621fc2b4886e808700cc28e80430d1e0bb406b812110ea00bc1ab886d10d604ac018859306e21ec43db87b90f321d0455984df207e218c6bb82dc8087035c0908875005e0d5c436812b0062199433a86770cf221dc43788630b2612f456e402f90f6048443a80d710d604c4309802f10ee00cc28e812b0d561a7c2f7887310fe21a42b4856710de2a6c4388661008627dc43c403390f6322443d861300ea035c33980f110d6048443a86ab0d5a21cc433856710e200cc01785410ad211b4408887709f621bc33085ef06b6392c6dd886903ce010c39788788067159c438812b024221d44368033213d01d606b812110ea01d41ab886d09d61e6c3a0812b0062043c056886304fe0a8c004812b066a0412087c0d7024221d403a835710da13ac3cb87b5025600c47658f1880eb01d4087886f1e4e247a087c10f05da035c0958031024a21f4188866b10761a2c0d6901c824b043c17680d710d604ac090812f02660022087c125021e21ba092c0751e4e21cc6bf8cfc821f01d409080d7024a043c2fd86751fd2247a087c12509fa048443a81370bee043c63941258256048443a806118e601542f78124826f04ac02a886b024221d443b85930ede00bc436407581ae04c403a813390f61ab419a8866825f04ac01882a51e56048443a85b51dae0ec409740758256041c09087cb107a21ac018887510be00248d98075181a0184278886907622b42098c33705b9)))) (q (q (ReplayFast.packedGroup 6 0x2fcc8cc80e504aa2f7431d400f866e018c2f780131aee002c05985eb001e00bc18480aa80c702cc04c800f005e002c27e80131aee02ec2f883e70962018c08784971186021c4a940639aee004c005802f001e026405980bb0be213f41f380630d562444258849712c6021e27e81d907c633940438cfa80c735dc05d85f1118e003c059800b1aee1aac4888aeb15ce018c58640bb80260c240188d77001600bc0078099016603a405d8d7700260c24005802f001e0264059900f019903a66bb80130612002c017800f013202cc3f280cd8062254c4a880bb89fa40d43dc874114ea0c7205cc4191f81021e2ed80868167002c27e8099016613247128df71b6213ea059c1c102c102ae1ea81070062045405580b9016622f205cc52118ee2cb448e40b3922e02e449440ab80623d4c8eb81b9195602e448b409982e63882043c1ed015e0692007c0130612003c018403f82c646ba007c013001e00fc1c68f30807f077c0078013071a163a007c01306120cd405d800f0be2072a007c0bb0bde0cd419b80ab001e17c40438d7700263f841c28309001600bc00484fd05da37ec08e803f18a6330c6538c81057a475a043c0bb0be217bc19a83370156003c6bb80130612002c017800905da026401fc03f23ae021a01fc03f0f0a147c39e89291116414c4954099805e002c009830905da02cc0da91f90be20cac04c40bb866a0cdc055800f005e002c27e8013061235dc1f380ef227a02ec0668c5323ae099c2bf83e303b233240ac8ca6819b06d48fc8c6b03e2296462f40bb8bd60024059cc53197247e412f87aa8157003c8f74099836a06e481e89db22ae29fa007c161066e004c184800f1da1021e462837d118d00fe4a9895701ee223a013c75511b9002e0178155004e002c01f85eb12ba1aac34f89510ad2258201fcd770026002c33a80270bde0cdc18482ed007e021c04c857f23ae09fc05d80ab076602cc06b40ab866e002c01380990cea35dc0098309010e0bb48eb827f0372438a04cc01306120cdc6bb800b0cea17bc0138087020e06e467780ef03be057c08a403f9aee004c33a85eb0bde0c2401f8087898e208409b8bf90b9e467201fc01305da244418487ab125e36540904027801617bc00982ed1aee0be40aa8027007e06e445f827f053e1cf43da85b5075a0ecc27d8922807f002c2f58938804f0734005400f820e00fc1a7400b804e17c4009800b004e0c241768d7707fa00c445f893b1272003c49f400b804e35dc33b800b1e3e04dc20690628017021c01385f10cee0cdc00983091aee041c0b980991d36368411f8803001602ac42a409982e6004c1848337020e021c01385f10cee35dc6d08df70852106404c823f039602ac4bb8c4b189a314461380cd184902ae0e580091439026674d847c8017002c0e58099188628741b5409992ee298c0ec8bf6810f009c2f883fd066e004c18482ed1aee03c40438d7304ce475c3d58f53001e0552043c0270be20ff419b801306120bb46bb83ad010e099c8eb87ab1ea6003c2c985ad01321ec430c80e90e861eec750848706a6292c4ca408781e23c7a013c3370262009c11f801301e20c246bb882104ce47e401891d501ee1eaa013c1310cee0cdc009830905da35dc0ae8d0103d63f7c0f68fe1003a009c01585030656028405580af02320fd428d84bb099e021c07a850f0062001441f8be31119021e11f808682bb04c433b833700260c246bb815d02d605b40b84173871a004a0b8ccef1ed2017c02e809f0192006c86e84cf1a0e045418c836a82d7004c1848d77026219dc19583a71b050576677816b02b905b609b810682bb44f47b48f4d01de077c62a800b02ba087c621416b80be017405191f4826335dc00982ed117e24ec3388309006207640b6813102e20be46778f4d03be05aa0b8c8bf05ee250c1a3816f865600120b6c013066e2134184803105f203c4079892319de3da402f8edb03be13dc04f80c914d20dda0b5cc5d18be101462c416199de3d3427d414d837205320aecc5d0016316c3e98c58801f076413f86710b2606e47f687b10f721d0c3dd871d05820b0c2e385c903f20574121861f04ca003a0abc6ab1185055600983090061004e1998031002621ec0aa8d291aee05840ab88ca82c307ac0f6801d0285057e6258c53080a31420abc1d905e20002009cdf7002634bc6bb8db280270554009868f0cae34a46978d7702ae17c4095815f04fe076407b800104d2340419a83c11f0a184454c415f84fe1a7c5278775066a27b20abcd771a521a3c32b815502ae00ba0acc3f707f200ac4d8415783b20bc42fa80011fbe16fa0aacd291a5e259c694869f12c5004e0aa8013066634a419b826682ab03c43478659002634a4697846d02aa2ebc3558bc282ab03c43478659002634a4236869f0d422eb203ecb7316e9004e03e8155002621b20aac0f102aa004e0af801282ab1a3c32c846d1a5e33a2009c68f01e2196427a8155026a01f400983331a5234bc6bb81571476076400082691a02094c7ef81eb1fc20cac00e802707220cd43858d990bc62a1460881ff1709055e0aa813500fa004c6948d7702ae0ccc1348d0104a63f7c0f58fe1065600740138391066a36642f181590c4233dc276834714cd05664568aad13220d1c60e415580fa004c34780f1066619646948d7702aa) (q (ReplayFast.packedGroup 6 0x3a4058402b85fe00aa058cac1006200ae05880ad022e0bb401585eb02320afc17888c7119604747f58f33117a22fc1f18b55024e22ea08ec0ad121500ae17880ad118a0e0408b811905ae045c01581b905da34bc28e82f1015a232c08e88bd0a82055a08ec0ad06a622d414083b304f20cdc421411985da045c69782f1015a1514485411785e202b446782f1015a378a058c2f10b01025e68d8b61042900de058894f01ba003c2a08097006e2b1a04bc00f129e15a405889470bd6025c4a4887111820bdc09581388163252c35680b10e66045c492894f01ba0b8405b83b30b6a1edc3cc8031016e0ecc007851d08a60cdc42741178e66253c06e80b1005e0b8405b8b2f156a29b41d990c3022e1ee43a0833114ea2bf456f80ad0e21045e14e89ac81c3150400740b1929603840078541016104366bf8539001e0c2a05bc0b7129501e635387e10e7201e2024c6a700f100f6024803d04de16746a084b4816f02dc3528020816f1ab448388f1001e1514058c6ab128902661ac83070bde19cc4de835d14f5025e1ac8fe3060e02c2047cc1104b20874658406b8a9201aa046c8ad03722ef2045ce0f0be501e60188adb013101ce582809a80b73b5415240518d4e342201ed01504dd00e606e80550057037417782ed1a5e0374056832b005e00c4002802b05e217ac3fa88cb118e0cd444181b504be1aac08680b71192162c15480cb072100ae1958d6f015a42ac01580dd005e00c400282f111821fd446588c503720cd419b88830396210c1d08bb704be048c4648c990c6237ec7bf402b81ba02b41768567005634bc28e8039005e0bc4485402b81ba0152014c0dd06150086846803d185a0144010811700e6022c098889500f200a436b8107011a016c05080a3011e0314221801d18d2313c107821918c900a608b8021026201e401e807301162534490885b12d627f447e802b12de00a4327859712ca17b408a849508aa1dfc6b58d0b024605ba014c131112a00f401080730116253408b885b124225ac4fe88fd00520eb45e0877f0f86181419583da805300ac4b78117004204c403c803d00e6022c4a689210a6a25042608029105a045424a84550d7e1dfa014cc2d00e6008401e8117005204c403c88950116014401891b3181206d443e402b985a00f4010811700e600a4098807901162484028896b12be069c2ca8457181246cc04b4029888a00ac014801f09962ee2010c9fd11fa0cdc4fe88fd02de0084039c5672191008661681190262225401088230062216c01e896b129a048c8d6874f0dfa050409f80731685008642d803d12d627f447e8c2d006224c48648567129a048c8d6874b0e761e546ed80211ae1046642d89fd11fa00f44b58c2d006203c436b80c712be04740028129066a225204bc3ad0762269c4894051835a27f447e8051012e1cf439b872d0e8e05bc4fe88fd066a30b40188313007a25ac4fe88fd112a0f6c8d6822502760cdc42d4097835a30b4018811d000a01546eb4051835a30b401880510e76025a028c9fd11fa0cd44fe88fd02de2254395803d12d625bc0d6822104be21f201ec03d035a30b4018811d000a0a04028873b00aa0a7a028c11912be25bc01e811710b60474002859b0f4a1a7c4b986ab12b204c42b385690c2a25344a0842d0ab100f683c89590262225408c895f00a60eb408b885b185a25bc4fe88fd00a210dc1e781151242125422c869f0f0225cc3b98017007a15a4203896507c62502028d07912b204644af8053075a045c42d8c2d00620474002828112de24c436b8051129a159c59340518246421c3ca8050826327f439241198232001408ec9fd065623f208cc119119a045c42d90c712e625bc08e862b0cf61a6c1a086ab12b2159c2b4894d0aaa250208ecc2d00620464466827f12ca00bc02a8f848233431c4b989fd11fa30b401880ad23620cac4b2800505023e1443e411793fa0cdc47e410f8ace15c40df410380c23b4207bcdc91d5d03d635288af0cce0e4a076c28f06623a8c19440af956e166433f80af0c6a079481485ed057103a606e8a7c81ab159c840405785be1a9c87781b10b56085c06e868701aa00c40dd83490fc203a435280dd0d0e072c02b85270a62478441d40e9815a1a2c32686491e59008628e800f00a9006600c802081cb00c46ed8004819b051c01840bb81ba428a059c0dd168902ae0d889ae807700ec081409b853e22ba04cc29f006100ee08b8685007602642068d6c8133107c01dc02900760adc1f081170d0a35b407d8a8d09a60a4c6a4403b8036134c08b829300521a1404c870905c60ea401d40998036045c34280870ff61c4c8ce4087860a30b2031c063002617c440e4063802602a405380a5013a3f8c2f685a28027018c0098087066a17c47f3833701ba15c4029832b1fc62fcc30c80ad0b7e16441d5809901da09ba04cc6d7013628c454b85071bb1021e04385b90026026400e81c5009630ec0318fe30ae217c40d680ad0bda4424072902704fa0a3c055809b053e1cdc6b5896f112a1aac5188b791742293418b8e8d1bb210b430a40ab84fa03740568b9921b61f8439c829f20fd02662f8809900562d0406e833503910266882867f221a00b4331819b05d5004e03183cd077a44340438571078e19fc2f685b70026198a043c35900c717c45a040139fc6) (ReplayFast.packedGroup 6 0x332035c32b007e15a4008807f00ae09bc02883751236037405a405180ae00fc2b4808306b22fcc195826f00fe004406e805117c2034403d40518ad23f8c1ac80dd014e09546c48eb30f8e198482b910c807f0044062832b00ae09bc2b080dd1b1234440d6806b007e02bc1fe80b70bda014425f86a7124d0316008832b00ae09bc2b080dd1b1234440d6807f00d6049c06e8eb3025e147403384c7034204640e884f680d7004402b826f0656158406e8d891a2204bc0d680ad00d6019c0098a22812b03747598094815f2a94035405184de06b4343907f1bb247644ec8050812b0dd4057910080ff0cdc02b80c504de03746c48057018a09bc0d6867d0cb2004406e807f0656025468885bd09f203c42628150812b015c062826f0022037a03fc07f00ae0314137867f0cfa004434380dd061a0254195822700aa034a04ac697072101fe03f867d00ae031413781810cf6004434380dd1b12015419588f5012a034c06fc0e32269034e13781ad01ba344403380cd8f4603d2062c05700fe19ec32b8687066e03141a286870b7e074c0ed85f8818b19fc03f8057066e19ec32b868701ba1a5c06285bf0bf2076c18681f2818b19ec02b83c711e901fe06e80570cf601fc027867f019a0044195856122b238ac6c48d110d2a1a1c06f830d0722034c06285bd08d5037e0668337235d033602b867b00fe013c717807f00ae0044195867b009e15848ac8dfb01ba1a5433f8687134902d66c48d1080ff19fc06e8e4301ba004433e867b0cfe019c332868b0fbe1a1c35386a520fe37648ec80510bc2322c5cf4057866e015c03f91b1125901fe0d88da680af24b419590d701ba015c1ac81b100fe15a403380b519fe16a4076407f81be015e03f856f066a1a9c35289af00ae2a5204dc27d0d4a026a03fc33501ba435c075824100fe20cc79e407f81ba03ac120867b0d3618cc1ad801121ae2f6c816807f03c2412c07b85691ce61a9408280cd174e14b45be410580ae224a07bc0dd01d6435c0088e2500ce0da486d87e10d4a22bc06687ab0606398a076c6a5019b274c45789a316f902d606e806718062b340d6807381ba436c3f086a50e7201ca055c0dd0532111a008c3350022159c05583370656037400880eb048215c42b3868701861f8439c80b5019a169205ac56701ba02d406140cd81e2033206fc359015501ce03988ae8183019c06e84c521b602d63f084af0f261a1c2f08b79094e41fa040d1d90d4e1a9483f84af05e6037c488406b81ba0204076403f81ba390a008c3370ace004406e806b00221a1c087803f035a159c06e86a720fe249c0fb82a51e363d52035c6a720fe402c493403f84de0cdc2b380c10ae20f4419a85b7007e02d478e806b2096156c07b8466816b09bc045c6870106022a035c01104de1a1c06e8337020e03041e383d10ace15c469380b506fe01ac06e87a2807f1a1c13780c10b6e041401f40b58d0e02d2082c67b011500fe13783370022159c34380c1078e153406e8107021e198c01f838302ce158c22f8e3e807f09bc19b85670d0e03041e3913b07a20cac21c910d1372349c01f8390818309bc0088687021e159c02985bf0cae16642b981050ae2030434d812b1c3e006c0a1863a825716fc2cc865f00a604ac6768a00825716fc32b85990b3e037419b81070d0e424c0f782b323ae01ae261806a81832f5c0608602820b159c2b885488023159c343812b020a15c4008412ba0b20cd406e85bd066e468476441279c8601e606e807921b5033635380cc824702c4017411d8cde1b5208cc04b01ba4182076c0310f9a3852057cd891d661362041c1190d06020c0918217065616641478663023a0d8c05780ed025641ac093820e82571a1c2b38b40823b020c1958ef28233020c198812b03c6030c3f08739023202b42cc8093035a0a94078811d0bda020c341832b0d0e031c1558b4e8257166408e81190246024c10b829b01061a0c1478663099604bc5ff832b0d0e340c648804716862d3c093c68306c63e8208ec0830b32024c09182170656047477941238246020c19590ce823b1664341828f0cc604741b180af1d8603b2091c32f010717b408c80c30fc21ce405681230106049c3878dd7067a148c0da8a76824f166408c80ad01861f8439c81271bae06b42df83ad01060cf4091879302561a945458a82825706d46e7412781060cdc35440838246046414d80c30fc21ce4056808304de06b40934083824617b408c812b01062cd429181b514ee0cd437d408381861f8408c812302561d240988829027204ec14086a5147206d4541833516661a8c5c485670ada15bc37b8083095904ee5888a07036a299c19a86ad15f504e6343813102462de2098c599025606b42df83d1075a17b426e811901861f843c980ad134604c2041c6690106081c0f041318b3213946b184bb1002447a095c12302320a6c05680c30fc21ce4093cdd7054a1a9431441238232166404980c30fc21ce40d680ad1bae001208ec62b0b320a3c2a98ab6823347142f680868187433435386a50d0e02b40618bb521b6149c298823f12222a540318057174d030e19a86a5015a1a7408c86670d16147403389710fb6209406e8fe317e615bc06186310482477c5e841198d4a1a745b3411782ca00ea043c08701de04f2074c56d0b4d02c601580310666))) (q (q (ReplayFast.packedGroup 6 0x3ccc023800106de052c20d4001847e006c29c81cb008a011c07c90630d0a15a42b5804d075a002c07880ad098e000419885f504ea012c0538e7f000e0146402880d1016301440a40078056001c167404b877e44341cf40459e3e006a003c1bb1e5a001a01ec04506660cdc01e80030d110116070801a80770ffc08a4037887a00da01ac573006d00ce05881f48063013401d402f81620c5a005c4fd001500ae0158200805302c47c240218ae200da00ec4930229006e02580208033132401b4013851e198a008c545001d002629e800e800b02c438840038ada15bc001854512da00140a28f7e800b000c2a28f69006200a42c5856f022a1504002856701ba1a346ae80190022048c02f805d1e9a004c050801d0036083c02980090065006e7b4814f0662304a00cc0030a7602e2008c0030d1a00bc00185451ed200c42c58011022a150400280dd016201747a6815b003647e400c814e8063365c00140298c7a000a013cdb708d500462c48002800f06ec15240039bee000c2b480b8800734bc00780050ace19cc06e8e2102c603247188c191bd234d40148dd11e3a06141fe85f10bde04cc4d3801b06c201dc09a85690236084400480d5000a003c13a80110b06000c00380270f9e143c5a58e8a804f001400783011fa900662b381691f3a2f52003c275196a331463f84ff04c1000e6638c0d1992332c2388002800b001400380119c5e34c42c74007800a15140774005800a032c0028145100d00163398da1045a15a400285670ade03a2002c3550a8a150405180a11b4215a411685670ce633bc02e801f017e10fc197809707d20362000c0012312001407f80dd0a86003c2408e730aee4314254843a800b00042a1800f000a004405d8006802300042a1800f1e9619640029072800f00042a1800f168900066168007000a00440108001000a004401082c91451001e0308007078a13cc01a8ed080230fbc1f680450a7e001c1a780dd06720162003c00700ae00dc1e280110a7e0fbc2548f2f0f3a0cec07884630976062421687ef01c9000600082c9209d004619b8b40800f0cc40038e07065e0162003c0270041001601880510022016c00385ef00b6001402a8031002201440038f4b099a19848c48503003212ac25484a31ce607a45a28e271425016e02a84a9002202ca018c01100aa0f1485385f100b6018c1568310800b004400285f106760c4402d40058676014400880ad066200c401780050012129405e401180aa12a41bd80111769018e212856480b717b402a83c51ce6109427980910ac9014619c8055084a0cbc19e8ed1069e01141e28469085a13cc76780f1097602b402880e480af018476740559b422fd2028c7ef006d013e34282c70cc5012e01390d2806f00dc085404987660452023c11720c500de01b80210002011a01bc94b00921a7c01b4049928a1aac4a54043810e04b4346853500863c9a023c69d129d010e02184d6807f249c8058030807b1e8c36b4033820e32f403a8c48805b2cfc01e8033007e003c28e802d007a16ac01982d7008e0ecc06e88ad009226046ef812080930374456812510f5011e1d980dd115a1aac4e78125149100fe2d582d7076603740138bb313ae2d8c456808514a202341264033804e008401e8b3f01ba22b400780330a3a14f46f08099007e011c4e79155138d011e8b8873f0f32139c25e893c807f2bc44ff8aed0372016a01ecff9124d00ce1768d2f0a3a00b60588032804f000486640178bae3f8a009cc11011e27e460b40118042000619a80570022037401f83370002004c013856900c602b400b8aa50091009e06e801100ae00fc19b8001002615a400b80270059005e0638089002d009e01e803f00260cac2b48011066e0ff473984ab094602dc5eb8039004d00f602b803f00260cac2b4801100020cdc06e807f007a02ac25c804707fa02dc560802781ba1a1c35384af16f2009c83f40498d0e155a023c057007e0cac000801100fe00f405584b901ba004c2b48337010100f62ba8012805b0374040401381ba004402b803f066e00040098017065600f4045901500ce2b0486d87e10e72463c35288af10f62c14833802c807b015c2cc80dd002200fc19b80010026005c34380c1007a17e200bc09304e20f3c08940138002015c01f833701ba3acc0098e45018d004e06e8d890002015c01f807f00220dd40e483d1008e2d0a000c057007e1a1c06e8017000202b40618fe30fc218c47048739035a3acc6c580130136294a009c00100ae005c34391df0ad2004c2fc40018656015c0008017009d00b654188491325000602b8001002201fc02483750ad203742cd8017033a45640d084bb0c2a10b40d686870d3200e40168f9f016d012602b80010b36005c01f807f003a0cdc06e86870bf24674081402d8fde0122000c03f00ae005c8ef868700a200041e78d030096011c2fc84fb084a32ba000c0570b3601fc008809500ae166c01f833701ba01fc0848051002e07bc0d6823300220e848ef856909a600b4023806b0d0e0c3402a80011732247c60f836a80d71a1c06e851d00aa01e2028c0570b3601fc06e8eb50cc500fe03f805700220374137832b00a200fc2cd8615053245b201fc03f0ad2019c02b832b00a209bc0d684c500e5014602b803f04de06b406e80ad0ad201440358067066e) (ReplayFast.packedGroup 5 0x6c0018337000e2142002c0490009001e00d8023016201940018001065623741408927001e147407991430e7e1e6427384bd000e00242f7800d005224ea003c335000d003600d8003001217c45c840078036000c000892700ca03cc007851d004602c419588dd22861cfc3cc84e70976047c1d6867300320ccc00391a300a5001e00d80030002249c032800f0a3a1d5408f83ad009201a45b68007006e00d400640238036000c000832b11ba019419b8927001e14744be80f302461d548a1873f0f32139c25e8021147d006619a801b0006000419588dd00ca0cdc493800f0a3a006401185eb004a263454989e5152203cc05885970dda450c39b811d00422a1a012c01b066e000c000832b11ba019400c80230bd619cc7008281124e003c28e8025139e292407980b1036a1bb42f380211725009600d800300020cac46e8065066e249c19981ff004a274443d80f3016206d463183dd1951009600d81ff0502000c0178a4712fa186c2cb80f3048a141c1a08038804701945d38a8f174a00bc5224019803601941408001000600b401989e503fe06ec0948a03106a190c4e840138d5600fa000c01b001e150c000400d896e12c2005c0b110f5000607080011e9a017c6fb809f014613e47dc8018800f00dc23140018036000408686770a72000400581370832003400385f4801b418c29c80010cee002c09b83f1098e0e3c07d810101ba001c146806d00e202943ab80431e65002e06e853900163c9c5a240079e3e001c2f585f10cee14e400084c7020203ec09b83c90cc60a2c69c80251a89001e29c800b0e42000600d9063003614e400085f10bd6299426383d3078616dc3a880231a8a013c64f40018002021c29b827b0035000600d853900160004003881f001a15a43518836801b002c06740078036001c0008539001626ea003c0450036418c0188539001608fc00380fd06620cfc20d85f4800f006c29c90631e66011402684c70d0a012a000c0450036418c01883ad0a72002c0788685047e02b426380010b2219442ca80130396011c799856b0ad2003401588ad05421cf43da8006801b1a1400983ad015a027405380a904e60db40278051081a01040068fa719662022023c01b20c614e4022800b0062011c55c404b8cc6013c1cd910c808f0004328804501e202b400d8539047e1a14263859100260a8439e87b50b2a418c1d68d7f000e00ac027806f00e2003430b4007833216d2000c001003614e40058007157100ae07c804d047e082c11983bb0589001e022801b20c603c400383ad0055001e83183ad0a72002c11f80ad10f63e9c4ee4001808a006c83185390d0a)) (q (ReplayFast.packedGroup 4 0x109c02f805d18da31c4051801f00760fd4637400b90f6006c003800f001614ec674400b800e0bea002c01b000a17ac4ae801b00160ccc0008337000a1eac083887b016217ac2f780650372012462481cf18d9002e000892f000b1aac00d833700ca001419585ef0016004c0038123002e012400a8fa7066a25d200bc0050016004c19a801b0666048c19b8001020e17ac03281cb01ce312200ac01b00ca003c28e8049023e1a7c5054013803600142f5800705c9001600d85eb000e0cdc19980010026001408886a1007a01940008015124d001600d8001002600f419585ef000e0cdc03283330d3e1c2c00280d68027006c00980b10bd60ccc5778337066600046af4013803617ac03281b503720522006c3370666000401e8012801700f419b8065000246d449340078032002c00d8019001a001c19b83330002003c08387ab084e31c2006c01b0856003a003c019091e001c00e802100460034000892e801b006c00c8065001a0cac007851d01e63c6c01286510ca609f41408b0509ce3f8c06d87970c32075400b87c10b8e2c7a012c01b00ca003419a8337001e14746ac83ad004d008600c800b00360194006801900022da4079832b1616001c007851d0dda455c0108b6a804702c400c887a801b003400cc6ab000d003619b8858800f) (ReplayFast.packedGroup 3 0x14001800112ae1abc00340038006006a000c0011501001e00088fa800b29f4000c01b001e1a3419b83330002001400687aa800b006c0048005097a0ccc091800f0a3a139c3cd874106560392002c01b0666048c19b8001020e001400780070022004a003c001000e2dea004c001000e002c03e801b001200541998001000e0cdc01e81a88017006c19b8065002e00240a9801b002e17c419a801b002e0024005833302460cdc000810700ca072c0a68c48802f001c00b830f1285005e00d83330002001c19b800f0a7606a400ac01b066e0ccc00081070246003c002801399de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24764 : (runProg 6 (evenMask 217) (s24764,get4 s24764 0) p24764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h68 h76 h84 h94 h111 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u47 := (R u111 Z2401 111)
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s24764 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4088,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1044,(R (R Z5099 u84 84) u120 120),Z1044,Z1044⟩,⟨Z1820,Z6946,Z1820,Z1820⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z288,(R (R Z4768 u12 12) u76 76),Z288,Z288⟩,⟨(R u57 Z1242 57),Z5273,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2013 71),Z7211,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3058 121)⟩,⟨⟨Z486,(R (R Z4838 u12 12) u76 76),Z486,Z486⟩,⟨Z1412,(R Z5518 u120 120),Z1412,Z1412⟩,Z2204,Z3470⟩,⟨⟨Z800,(R Z4917 u84 84),Z800,Z800⟩,⟨(R u94 Z1634 94),(R Z5780 u120 120),(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R u111 Z2453 111),Z3674⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4451,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5127 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u68 Z1859 68),Z7000,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2836⟩,⟨⟨(R u71 Z321 71),(R (R Z4789 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5311 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2055,Z7400,Z2055,Z2055⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z599,(R (R Z4857 u12 12) u76 76),Z599,Z599⟩,⟨(R u94 Z1481 94),(R Z5584 u120 120),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2244,Z3519⟩,⟨⟨(R u65 Z847 65),Z4959,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),Z5821,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2544 121),Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4735 u12 12) u76 76),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1148 7),(R (R Z5162 u84 84) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1920,Z7078,Z1920,Z1920⟩,Z2877⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4805 u12 12) u76 76),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1363,(R Z5370 u120 120),Z1363,Z1363⟩,⟨(R u57 Z2095 57),Z7530,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3372⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4874 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,(R Z5635 u120 120),Z1553,Z1553⟩,Z2280,Z3570⟩,⟨⟨Z897,Z5017,Z897,Z897⟩,⟨Z1744,Z5862,Z1744,Z1744⟩,Z2613,Z3789⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R Z4752 u12 12) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1197,Z5207,Z1197,Z1197⟩,⟨Z1963,Z7107,Z1963,Z1963⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4821 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,Z5436,Z1388,Z1388⟩,⟨Z2145,Z7613,Z2145,Z2145⟩,Z3420⟩,⟨⟨(R u71 Z736 71),(R (R Z4893 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1591,(R Z5690 u120 120),Z1591,Z1591⟩,Z2339,Z3637⟩,⟨⟨Z943,(R Z5064 u84 84),Z943,Z943⟩,⟨Z1765,Z6897,Z1765,Z1765⟩,Z2655,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4240,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1064,(R (R Z5112 u84 84) u120 120),Z1064,Z1064⟩,⟨Z1845,Z6953,Z1845,Z1845⟩,Z2758⟩,⟨⟨Z295,(R (R Z4772 u12 12) u76 76),Z295,Z295⟩,⟨(R u121 Z1268 121),Z5279,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z7261,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u64 Z3090 64)⟩,⟨⟨Z491,(R (R Z4842 u12 12) u76 76),Z491,Z491⟩,⟨Z1433,Z5532,Z1433,Z1433⟩,(R u111 Z2220 111),Z3489⟩,⟨⟨(R Z807 u76 76),Z4926,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1640,(R Z5787 u120 120),Z1640,Z1640⟩,(R u111 Z2485 111),Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4580 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R Z5132 u84 84),Z1105,Z1105⟩,⟨(R u116 (R u68 Z1863 68) 116),Z7055,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,Z2851⟩,⟨⟨(R u71 Z326 71),(R (R Z4793 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u94 Z1325 94),(R Z5324 u120 120),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2067,Z7502,Z2067,Z2067⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z625,(R (R Z4862 u12 12) u76 76),Z625,Z625⟩,⟨(R Z1499 u125 125),Z5589,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2250,Z3527⟩,⟨⟨(R u65 Z854 65),Z4978,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),Z5841,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2551 121),Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4739 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),(R Z5174 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1924,Z7085,Z1924,Z1924⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4809 u12 12) u76 76),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1372,(R Z5394 u120 120),Z1372,Z1372⟩,⟨(R u121 Z2115 121),Z7548,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3378⟩,⟨⟨Z689,(R (R Z4878 u12 12) u76 76),Z689,Z689⟩,⟨Z1574,(R Z5647 u120 120),Z1574,Z1574⟩,(R Z2291 u76 76),Z3591⟩,⟨⟨(R Z911 u84 84),(R Z5026 u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1751,Z6885,Z1751,Z1751⟩,(R Z2637 u52 52),Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1205,Z5229,Z1205,Z1205⟩,⟨(R (R Z1975 u110 110) u118 118),Z7122,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4826 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,Z5466,Z1392,Z1392⟩,⟨(R (R Z2161 u46 46) u58 58),Z7634,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3427⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R (R Z4898 u12 12) u76 76) u120 120),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1598,(R Z5714 u120 120),Z1598,Z1598⟩,(R u111 Z2433 111),Z3645⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5070 u84 84) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1790,Z6922,Z1790,Z1790⟩,Z2665,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4301 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1073,(R Z5118 u84 84),Z1073,Z1073⟩,⟨Z1849,Z6972,Z1849,Z1849⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z304 7),(R (R Z4778 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),Z5293,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2038,Z7299,Z2038,Z2038⟩,Z3211⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4846 u12 12) u76 76) u120 120),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5548 u120 120),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R u111 Z2226 111),Z3503⟩,⟨⟨Z811,Z4933,Z811,Z811⟩,⟨(R Z1657 u128 128),Z5796,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2507,Z3707⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4655,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),(R Z5142 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1893,Z7063,Z1893,Z1893⟩,Z2866⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4797 u12 12) u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1341,Z5338,Z1341,Z1341⟩,⟨(R Z2077 u120 120),Z7512,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3317⟩,⟨⟨Z649,(R (R Z4866 u12 12) u76 76),Z649,Z649⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5610,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2259,Z3545⟩,⟨⟨Z871,Z4991,Z871,Z871⟩,⟨Z1724,(R Z5847 u120 120),Z1724,Z1724⟩,(R (R Z2584 u52 52) u58 58),Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4744 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5188 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1937,Z7090,Z1937,Z1937⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z4813 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1377,(R Z5405 u120 120),Z1377,Z1377⟩,⟨(R u121 Z2123 121),Z7588,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3385⟩,⟨⟨Z705,(R (R Z4883 u12 12) u76 76),Z705,Z705⟩,⟨Z1580,Z5653,Z1580,Z1580⟩,Z2313,Z3596⟩,⟨⟨Z915,(R Z5039 u120 120),Z915,Z915⟩,⟨Z1757,Z6889,Z1757,Z1757⟩,(R u116 Z2643 116),Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R Z5244 u120 120),Z1222,Z1222⟩,⟨(R u7 Z1984 7),Z7132,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z440,(R (R Z4830 u12 12) u76 76),Z440,Z440⟩,⟨Z1396,Z5490,Z1396,Z1396⟩,⟨Z2177,Z7696,Z2177,Z2177⟩,Z3443⟩,⟨⟨Z758,(R (R (R Z4902 u12 12) u76 76) u120 120),Z758,Z758⟩,⟨Z1605,(R Z5740 u120 120),Z1605,Z1605⟩,(R u111 Z2439 111),Z3653⟩,⟨⟨Z971,(R Z5075 u84 84),Z971,Z971⟩,⟨Z1808,Z6928,Z1808,Z1808⟩,(R u116 Z2706 116),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4423,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,(R Z5123 u84 84),Z1077,Z1077⟩,⟨(R u116 (R u68 Z1854 68) 116),Z6983,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,Z2825⟩,⟨⟨(R u7 Z316 7),(R (R Z4785 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1282,Z5299,Z1282,Z1282⟩,⟨Z2047,Z7309,Z2047,Z2047⟩,(R u111 Z3257 111)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4850 u12 12) u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5569 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u111 Z2234 111),Z3509⟩,⟨⟨(R u1 Z823 1),Z4942,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5808 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2535 121),Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4699 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),(R (R Z5154 u84 84) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1902,Z7072,Z1902,Z1902⟩,(R Z2873 u120 120)⟩,⟨⟨(R u7 Z338 7),(R (R Z4801 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1352,(R Z5349 u120 120),Z1352,Z1352⟩,⟨(R Z2082 u120 120),Z7518,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3323⟩,⟨⟨Z654,(R (R Z4870 u12 12) u76 76),Z654,Z654⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5622 u120 120),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2271,Z3564⟩,⟨⟨Z879,Z5002,Z879,Z879⟩,⟨Z1735,Z5852,Z1735,Z1735⟩,(R u116 Z2590 116),Z3783⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R (R Z4748 u12 12) u76 76) u120 120),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1182,Z5195,Z1182,Z1182⟩,⟨(R (R Z1950 u46 46) u54 54),Z7099,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4817 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,Z5417,Z1384,Z1384⟩,⟨Z2131,Z7592,Z2131,Z2131⟩,Z3412⟩,⟨⟨(R u7 Z716 7),(R (R Z4887 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1586,Z5675,Z1586,Z1586⟩,(R (R Z2320 u46 46) u61 61),Z3613⟩,⟨⟨Z926,(R Z5055 u120 120),Z926,Z926⟩,⟨Z1761,Z6893,Z1761,Z1761⟩,(R u116 Z2647 116),Z3837⟩⟩,⟨⟨⟨Z269,(R (R (R Z4764 u12 12) u76 76) u84 84),Z269,Z269⟩,⟨(R (R Z1233 u84 84) u120 120),Z5249,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u7 Z1996 7),Z7158,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z473,(R (R Z4834 u12 12) u76 76),Z473,Z473⟩,⟨Z1403,(R Z5507 u120 120),Z1403,Z1403⟩,⟨(R (R Z2187 u110 110) u122 122),Z7808,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3449⟩,⟨⟨Z782,(R Z4908 u84 84),Z782,Z782⟩,⟨Z1614,Z5772,Z1614,Z1614⟩,(R u111 Z2449 111),Z3663⟩,⟨⟨(R Z992 u52 52),(R Z5092 u84 84),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R Z1816 u67 67),Z6938,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R Z3997 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4124 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1046,(R Z5100 u84 84),Z1046,Z1046⟩,⟨Z1823,Z6949,Z1823,Z1823⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z289,(R (R Z4769 u12 12) u76 76),Z289,Z289⟩,⟨(R u57 Z1244 57),(R Z5274 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2016 71),Z7217,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z487 u76 76),(R (R Z4839 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1421,Z5522,Z1421,Z1421⟩,(R Z2210 u47 47),Z3471⟩,⟨⟨Z804,(R (R Z4918 u84 84) u120 120),Z804,Z804⟩,⟨(R u94 Z1635 94),(R Z5783 u120 120),(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2454,Z3675⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4464,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5128 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z7017,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,Z2838⟩,⟨⟨(R u71 Z322 71),(R (R Z4790 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5318,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2057,Z7413,Z2057,Z2057⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z609,(R (R Z4859 u12 12) u76 76),Z609,Z609⟩,⟨Z1485,(R Z5585 u120 120),Z1485,Z1485⟩,Z2245,Z3522⟩,⟨⟨(R u65 Z849 65),(R Z4963 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z5825 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2547 121),Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4736 u12 12) u76 76),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1149 7),(R Z5164 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1921,Z7082,Z1921,Z1921⟩,(R u64 Z2887 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z4806 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1365,(R Z5379 u120 120),Z1365,Z1365⟩,⟨(R u57 Z2097 57),Z7535,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3373⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4875 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1554,Z5636,Z1554,Z1554⟩,Z2282,Z3572⟩,⟨⟨Z899,(R Z5018 u120 120),Z899,Z899⟩,⟨Z1746,(R Z5867 u120 120),Z1746,Z1746⟩,Z2630,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1200,Z5216,Z1200,Z1200⟩,⟨(R (R Z1971 u110 110) u118 118),Z7108,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4823 u12 12) u76 76) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R Z5440 u120 120),Z1389,Z1389⟩,⟨Z2151,Z7614,Z2151,Z2151⟩,Z3422⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1592,Z5703,Z1592,Z1592⟩,(R (R Z2346 u110 110) u125 125),Z3641⟩,⟨⟨Z958,(R Z5065 u84 84),Z958,Z958⟩,⟨Z1773,Z6900,Z1773,Z1773⟩,Z2656,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4260,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1067,(R Z5114 u84 84),Z1067,Z1067⟩,⟨Z1846,Z6954,Z1846,Z1846⟩,Z2761⟩,⟨⟨Z296,(R (R Z4774 u12 12) u76 76),Z296,Z296⟩,⟨(R u121 Z1270 121),(R Z5282 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2022 71),Z7293,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R Z492 u76 76),(R (R Z4843 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5539 u120 120),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R u111 Z2222 111),Z3498⟩,⟨⟨Z808,Z4927,Z808,Z808⟩,⟨(R u94 Z1643 94),Z5788,(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R u111 Z2487 111),Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4612 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R (R Z5135 u84 84) u120 120),Z1114,Z1114⟩,⟨(R u116 (R u68 Z1864 68) 116),Z7058,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,Z2862⟩,⟨⟨(R u71 Z330 71),(R (R Z4794 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 Z1326 94),Z5327,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2069,Z7503,Z2069,Z2069⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z644,(R (R Z4863 u12 12) u76 76),Z644,Z644⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5597,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,Z2253,Z3530⟩,⟨⟨(R u65 Z856 65),Z4979,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),Z5842,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2560,Z3741⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4741 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),(R (R Z5175 u84 84) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1925,Z7087,Z1925,Z1925⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R (R Z4810 u12 12) u76 76) u120 120),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1373,Z5395,Z1373,Z1373⟩,⟨(R u121 Z2117 121),Z7557,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3380⟩,⟨⟨(R u94 Z690 94),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1577,(R Z5650 u120 120),Z1577,Z1577⟩,(R Z2293 u76 76),Z3593⟩,⟨⟨(R Z912 u84 84),Z5036,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1752,Z6886,Z1752,Z1752⟩,(R Z2638 u52 52),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1206,Z5238,Z1206,Z1206⟩,⟨(R (R Z1976 u110 110) u118 118),Z7124,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4827 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R Z5470 u120 120),Z1393,Z1393⟩,⟨(R (R Z2162 u46 46) u58 58),Z7639,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3428⟩,⟨⟨(R u71 Z748 71),(R (R Z4899 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1600,(R Z5722 u120 120),Z1600,Z1600⟩,(R u111 Z2434 111),Z3647⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5071 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1791,Z6924,Z1791,Z1791⟩,(R u116 Z2694 116),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4303 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1074,(R Z5119 u84 84),Z1074,Z1074⟩,⟨(R u68 Z1851 68),Z6973,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1277 121),Z5294,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2041,Z7300,Z2041,Z2041⟩,(R u111 Z3254 111)⟩,⟨⟨(R Z518 u12 12),(R (R Z4847 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1447,Z5550,Z1447,Z1447⟩,(R u111 Z2228 111),Z3505⟩,⟨⟨(R u1 Z814 1),(R Z4934 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5798,Z1659,Z1659⟩,(R u57 Z2509 57),Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4664 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R Z5148 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1894,Z7064,Z1894,Z1894⟩,Z2868⟩,⟨⟨Z334,(R (R Z4798 u12 12) u76 76),Z334,Z334⟩,⟨Z1346,Z5339,Z1346,Z1346⟩,⟨Z2078,Z7513,Z2078,Z2078⟩,Z3318⟩,⟨⟨Z651,(R (R Z4867 u12 12) u76 76),Z651,Z651⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5614 u120 120),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,(R Z2264 u12 12),Z3547⟩,⟨⟨Z873,Z4992,Z873,Z873⟩,⟨Z1726,Z5848,Z1726,Z1726⟩,(R (R Z2585 u54 54) u58 58),Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4745 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5190 u84 84) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7091,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z4814 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1378,Z5407,Z1378,Z1378⟩,⟨(R u121 Z2125 121),Z7589,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3386⟩,⟨⟨(R u7 Z707 7),(R (R Z4884 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1583,(R Z5660 u120 120),Z1583,Z1583⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3609⟩,⟨⟨(R Z916 u84 84),(R Z5044 u120 120),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1758,Z6890,Z1758,Z1758⟩,(R u116 Z2644 116),Z3830⟩⟩,⟨⟨⟨Z247,(R (R (R Z4761 u12 12) u76 76) u84 84),Z247,Z247⟩,⟨(R Z1229 u84 84),Z5245,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1987 7),Z7133,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3045 121)⟩,⟨⟨Z459,(R (R Z4831 u12 12) u76 76),Z459,Z459⟩,⟨Z1398,(R Z5491 u120 120),Z1398,Z1398⟩,⟨(R (R Z2183 u110 110) u122 122),Z7714,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3445⟩,⟨⟨Z774,(R (R Z4903 u12 12) u76 76),Z774,Z774⟩,⟨Z1606,(R Z5758 u120 120),Z1606,Z1606⟩,(R u111 Z2441 111),Z3654⟩,⟨⟨Z972,(R Z5080 u84 84),Z972,Z972⟩,⟨(R Z1813 u67 67),Z6932,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4425,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R (R Z5124 u84 84) u120 120),Z1079,Z1079⟩,⟨(R u116 Z1856 116),Z6988,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2826⟩,⟨⟨(R u7 Z317 7),(R (R Z4786 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1288,(R Z5300 u120 120),Z1288,Z1288⟩,⟨Z2052,Z7322,Z2052,Z2052⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4852 u12 12) u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5570,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2239,Z3512⟩,⟨⟨(R u65 Z840 65),Z4946,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z5811 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2538 121),Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1143 7),(R Z5156 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1903,Z7074,Z1903,Z1903⟩,(R Z2874 u120 120)⟩,⟨⟨(R u7 Z342 7),(R (R Z4802 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1353,Z5354,Z1353,Z1353⟩,⟨Z2083,Z7522,Z2083,Z2083⟩,Z3326⟩,⟨⟨Z657,(R (R Z4871 u12 12) u76 76),Z657,Z657⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5624,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2274,Z3566⟩,⟨⟨Z882,Z5005,Z882,Z882⟩,⟨Z1740,(R Z5857 u120 120),Z1740,Z1740⟩,Z2596,Z3784⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z4749 u12 12) u76 76),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1191,Z5200,Z1191,Z1191⟩,⟨Z1951,Z7100,Z1951,Z1951⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4818 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1385,Z5424,Z1385,Z1385⟩,⟨Z2136,Z7593,Z2136,Z2136⟩,Z3413⟩,⟨⟨(R u7 Z719 7),(R (R Z4888 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1588,(R Z5677 u120 120),Z1588,Z1588⟩,(R u111 Z2332 111),Z3620⟩,⟨⟨Z938,(R Z5059 u84 84),Z938,Z938⟩,⟨Z1762,Z6894,Z1762,Z1762⟩,(R u116 Z2649 116),Z3839⟩⟩,⟨⟨⟨Z270,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),Z270,Z270⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5265 u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2007 71),Z7175,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3055 121)⟩,⟨⟨Z476,(R (R (R Z4835 u12 12) u76 76) u120 120),Z476,Z476⟩,⟨Z1405,Z5511,Z1405,Z1405⟩,⟨(R (R Z2188 u110 110) u122 122),Z7823,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3454⟩,⟨⟨(R Z783 u12 12),(R Z4911 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u64 Z1616 64),Z5773,(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u111 Z2450 111),Z3665⟩,⟨⟨(R (R Z996 u4 4) u52 52),(R Z5095 u84 84),(R (R Z996 u4 4) u52 52),(R (R Z996 u4 4) u52 52)⟩,⟨(R Z1817 u67 67),Z6939,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R Z4000 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4192,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1049,(R Z5102 u84 84),Z1049,Z1049⟩,⟨Z1829,Z6950,Z1829,Z1829⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z293,(R (R Z4770 u12 12) u76 76),Z293,Z293⟩,⟨(R u57 Z1248 57),Z5276,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7223,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z488 u76 76),(R (R Z4840 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1424,Z5523,Z1424,Z1424⟩,(R u111 Z2216 111),Z3472⟩,⟨⟨(R Z805 u76 76),Z4921,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1637,Z5785,Z1637,Z1637⟩,Z2472,Z3677⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4469,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5129 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u116 Z1861 116),Z7039,(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2848⟩,⟨⟨(R u71 Z324 71),(R (R Z4791 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5320,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2058,Z7491,Z2058,Z2058⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z620,(R (R Z4860 u12 12) u76 76),Z620,Z620⟩,⟨Z1487,Z5587,Z1487,Z1487⟩,Z2247,Z3524⟩,⟨⟨(R u65 Z851 65),Z4973,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z5839,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2548 121),Z3737⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4737 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),(R Z5172 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1922,Z7083,Z1922,Z1922⟩,Z2888⟩,⟨⟨(R u71 Z363 71),(R (R Z4807 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1369,(R Z5387 u120 120),Z1369,Z1369⟩,⟨(R u57 Z2099 57),Z7539,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3375⟩,⟨⟨Z680,(R (R Z4876 u12 12) u76 76),Z680,Z680⟩,⟨Z1557,Z5637,Z1557,Z1557⟩,Z2285,Z3574⟩,⟨⟨Z909,Z5021,Z909,Z909⟩,⟨Z1749,(R Z5872 u120 120),Z1749,Z1749⟩,Z2632,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1201,(R Z5219 u120 120),Z1201,Z1201⟩,⟨(R Z1973 u118 118),Z7112,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3018⟩,⟨⟨(R u65 Z424 65),(R (R Z4824 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,Z5445,Z1390,Z1390⟩,⟨(R (R Z2157 u46 46) u58 58),Z7623,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R u71 Z742 71),(R (R Z4896 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1594,(R Z5706 u120 120),Z1594,Z1594⟩,(R u111 Z2428 111),Z3642⟩,⟨⟨Z961,(R Z5066 u84 84),Z961,Z961⟩,⟨Z1787,Z6918,Z1787,Z1787⟩,Z2657,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4264,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1070,(R Z5115 u84 84),Z1070,Z1070⟩,⟨(R u116 Z1847 116),Z6955,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2764⟩,⟨⟨Z297,(R (R Z4776 u12 12) u76 76),Z297,Z297⟩,⟨(R u121 Z1271 121),(R Z5289 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7294,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u116 Z3117 116)⟩,⟨⟨(R Z514 u12 12),(R (R Z4844 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5542,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,Z2224,Z3500⟩,⟨⟨(R Z809 u76 76),Z4930,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u94 Z1644 94),(R Z5793 u120 120),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R u111 Z2489 111),Z3694⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4631,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1125 u118 118),(R Z5137 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1871,Z7060,Z1871,Z1871⟩,Z2863⟩,⟨⟨(R u71 Z331 71),(R (R Z4795 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1328,Z5336,Z1328,Z1328⟩,⟨Z2071,Z7507,Z2071,Z2071⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z646,(R (R Z4864 u12 12) u76 76),Z646,Z646⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5608,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2254,Z3531⟩,⟨⟨Z864,Z4983,Z864,Z864⟩,⟨Z1712,(R Z5844 u120 120),Z1712,Z1712⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4742 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R Z5176 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1928,Z7088,Z1928,Z1928⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4811 u12 12) u76 76),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1375,(R Z5400 u120 120),Z1375,Z1375⟩,⟨(R u121 Z2119 121),Z7568,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382⟩,⟨⟨(R u94 Z692 94),(R (R Z4881 u12 12) u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1578,(R Z5651 u120 120),Z1578,Z1578⟩,(R Z2294 u76 76),Z3594⟩,⟨⟨(R Z913 u84 84),Z5037,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1754,Z6887,Z1754,Z1754⟩,(R u116 Z2640 116),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1207,Z5239,Z1207,Z1207⟩,⟨Z1977,Z7129,Z1977,Z1977⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4828 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1394,Z5477,Z1394,Z1394⟩,⟨Z2164,Z7651,Z2164,Z2164⟩,Z3430⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4900 u12 12) u76 76),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1603,Z5732,Z1603,Z1603⟩,(R u111 Z2435 111),Z3649⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5072 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1799,Z6925,Z1799,Z1799⟩,(R u116 Z2695 116),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4312,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1075,(R Z5120 u84 84),Z1075,Z1075⟩,⟨(R u116 Z1852 116),Z6978,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 Z314 7),(R (R Z4782 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),(R Z5295 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2042,Z7302,Z2042,Z2042⟩,Z3255⟩,⟨⟨Z519,(R (R Z4848 u12 12) u76 76),Z519,Z519⟩,⟨Z1461,Z5553,Z1461,Z1461⟩,(R u111 Z2232 111),Z3506⟩,⟨⟨(R u1 Z817 1),Z4938,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R Z5799 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2512 57),Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),(R Z5150 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1897,Z7068,Z1897,Z1897⟩,Z2869⟩,⟨⟨(R u7 Z336 7),(R (R Z4799 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1347,Z5344,Z1347,Z1347⟩,⟨(R Z2079 u120 120),Z7514,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3319⟩,⟨⟨Z652,(R (R Z4868 u12 12) u76 76),Z652,Z652⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5617,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,Z2269,Z3550⟩,⟨⟨Z875,Z4996,Z875,Z875⟩,⟨Z1729,(R Z5850 u120 120),Z1729,Z1729⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4746 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),Z5193,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7096,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z387,(R (R Z4815 u12 12) u76 76),Z387,Z387⟩,⟨Z1379,(R Z5415 u120 120),Z1379,Z1379⟩,⟨(R u121 Z2126 121),Z7590,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨(R u7 Z710 7),(R (R Z4885 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,(R Z5669 u120 120),Z1584,Z1584⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3610⟩,⟨⟨Z917,Z5046,Z917,Z917⟩,⟨Z1759,Z6891,Z1759,Z1759⟩,(R u116 Z2645 116),Z3833⟩⟩,⟨⟨⟨Z267,(R (R (R Z4762 u12 12) u76 76) u84 84),Z267,Z267⟩,⟨(R (R Z1230 u84 84) u120 120),Z5246,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1990 7),Z7141,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z461 u12 12),(R (R Z4832 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1399,Z5492,Z1399,Z1399⟩,⟨(R (R Z2185 u110 110) u122 122),Z7737,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3446⟩,⟨⟨(R Z779 u12 12),(R Z4904 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1611,Z5760,Z1611,Z1611⟩,(R u111 Z2444 111),Z3658⟩,⟨⟨Z975,(R (R Z5085 u84 84) u120 120),Z975,Z975⟩,⟨(R Z1814 u67 67),Z6933,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R Z3992 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4444,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R Z5125 u84 84),Z1082,Z1082⟩,⟨(R u68 Z1857 68),Z6992,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2830⟩,⟨⟨(R u71 Z318 71),(R (R Z4787 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1290,(R Z5307 u120 120),Z1290,Z1290⟩,⟨Z2053,Z7328,Z2053,Z2053⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4853 u12 12) u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u94 Z1475 94),(R Z5574 u120 120),(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2242,Z3515⟩,⟨⟨(R u65 Z843 65),(R Z4949 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z5815 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2541 121),Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1145 7),(R Z5157 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1905,Z7075,Z1905,Z1905⟩,(R Z2875 u120 120)⟩,⟨⟨(R u7 Z343 7),(R (R Z4803 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,(R Z5360 u120 120),Z1358,Z1358⟩,⟨(R u57 Z2086 57),Z7523,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3328⟩,⟨⟨Z663,(R (R Z4872 u12 12) u76 76),Z663,Z663⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5632,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2276,Z3568⟩,⟨⟨Z883,Z5012,Z883,Z883⟩,⟨Z1741,Z5858,Z1741,Z1741⟩,(R u116 Z2602 116),Z3786⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R Z4750 u12 12) u76 76),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1193,(R Z5205 u120 120),Z1193,Z1193⟩,⟨Z1954,Z7102,Z1954,Z1954⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4819 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1386,(R Z5428 u120 120),Z1386,Z1386⟩,⟨Z2138,Z7596,Z2138,Z2138⟩,Z3415⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1589,Z5678,Z1589,Z1589⟩,(R u111 Z2334 111),Z3632⟩,⟨⟨Z940,(R Z5060 u84 84),Z940,Z940⟩,⟨Z1763,Z6895,Z1763,Z1763⟩,Z2651,Z3854⟩⟩,⟨⟨⟨Z272,(R (R (R Z4766 u12 12) u76 76) u84 84),Z272,Z272⟩,⟨Z1235,Z5268,Z1235,Z1235⟩,⟨(R u71 Z2010 71),Z7189,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3056 121)⟩,⟨⟨Z484,(R (R Z4836 u12 12) u76 76),Z484,Z484⟩,⟨Z1407,Z5513,Z1407,Z1407⟩,Z2189,Z3456⟩,⟨⟨(R Z784 u12 12),(R Z4914 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1623,(R Z5776 u120 120),Z1623,Z1623⟩,(R u111 Z2451 111),Z3670⟩,⟨⟨Z1023,(R Z5096 u84 84),Z1023,Z1023⟩,⟨Z1818,Z6941,Z1818,Z1818⟩,Z2719,(R (R Z4004 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4235,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1058,(R Z5105 u84 84),Z1058,Z1058⟩,⟨(R Z1839 u52 52),Z6951,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2757⟩,⟨⟨Z294,(R (R Z4771 u12 12) u76 76),Z294,Z294⟩,⟨(R u121 Z1265 121),Z5278,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2019 71),Z7253,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3071⟩,⟨⟨(R Z489 u76 76),(R (R Z4841 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1427,Z5531,Z1427,Z1427⟩,Z2219,Z3475⟩,⟨⟨(R Z806 u76 76),Z4925,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1638,(R Z5786 u120 120),Z1638,Z1638⟩,(R u64 Z2473 64),Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4473,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,(R Z5131 u84 84),Z1103,Z1103⟩,⟨(R u68 Z1862 68),Z7054,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2850⟩,⟨⟨(R u71 Z325 71),(R (R Z4792 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1317,Z5321,Z1317,Z1317⟩,⟨Z2061,Z7497,Z2061,Z2061⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z621,(R (R Z4861 u12 12) u76 76),Z621,Z621⟩,⟨Z1490,Z5588,Z1490,Z1490⟩,Z2248,Z3525⟩,⟨⟨(R u65 Z853 65),(R Z4976 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),(R Z5840 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2550 121),Z3738⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4738 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),(R Z5173 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1923,Z7084,Z1923,Z1923⟩,(R (R Z2901 u52 52) u54 54)⟩,⟨⟨(R u71 Z364 71),(R (R Z4808 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1370,Z5391,Z1370,Z1370⟩,⟨(R u121 Z2112 121),Z7542,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3376⟩,⟨⟨(R u94 Z686 94),(R (R Z4877 u12 12) u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1566,(R Z5640 u120 120),Z1566,Z1566⟩,(R Z2290 u76 76),Z3589⟩,⟨⟨Z910,Z5025,Z910,Z910⟩,⟨Z1750,Z6884,Z1750,Z1750⟩,(R Z2635 u52 52),Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,Z5225,Z1203,Z1203⟩,⟨(R (R Z1974 u110 110) u118 118),Z7114,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4825 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z5461 u120 120),Z1391,Z1391⟩,⟨(R (R Z2159 u46 46) u58 58),Z7633,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3425⟩,⟨⟨(R u71 Z745 71),(R (R Z4897 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1597,Z5709,Z1597,Z1597⟩,(R u111 Z2430 111),Z3644⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5069 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1788,Z6919,Z1788,Z1788⟩,Z2658,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4295,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1072,(R Z5117 u84 84),Z1072,Z1072⟩,⟨(R u68 Z1848 68),Z6961,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z298,(R (R Z4777 u12 12) u76 76),Z298,Z298⟩,⟨(R u121 Z1274 121),Z5292,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2030,Z7297,Z2030,Z2030⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R Z515 u12 12),(R (R Z4845 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5545,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2225,Z3501⟩,⟨⟨(R Z810 u76 76),Z4931,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1649,Z5795,Z1649,Z1649⟩,(R (R Z2506 u110 110) u128 128),Z3696⟩⟩,⟨⟨⟨Z35,Z4652,Z35,Z35⟩,⟨Z1129,(R Z5138 u84 84),Z1129,Z1129⟩,⟨Z1879,Z7061,Z1879,Z1879⟩,Z2865⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1338 u122 122),(R Z5337 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2074,Z7508,Z2074,Z2074⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z647,(R (R (R Z4865 u12 12) u76 76) u120 120),Z647,Z647⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5609,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2256,Z3534⟩,⟨⟨Z869,(R Z4988 u120 120),Z869,Z869⟩,⟨Z1723,Z5846,Z1723,Z1723⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4743 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),(R Z5182 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1931,Z7089,Z1931,Z1931⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z4812 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1376,Z5401,Z1376,Z1376⟩,⟨(R u121 Z2121 121),Z7578,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3384⟩,⟨⟨(R Z700 u110 110),(R (R Z4882 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1579,Z5652,Z1579,Z1579⟩,Z2295,Z3595⟩,⟨⟨(R Z914 u84 84),Z5038,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1755,Z6888,Z1755,Z1755⟩,(R u116 Z2642 116),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,Z5243,Z1210,Z1210⟩,⟨(R u7 Z1981 7),Z7130,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z436,(R (R Z4829 u12 12) u76 76),Z436,Z436⟩,⟨Z1395,(R Z5478 u120 120),Z1395,Z1395⟩,⟨Z2166,Z7688,Z2166,Z2166⟩,Z3441⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1604,(R Z5735 u120 120),Z1604,Z1604⟩,(R u111 Z2437 111),Z3651⟩,⟨⟨(R Z969 u67 67),(R Z5073 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1805,Z6927,Z1805,Z1805⟩,(R u116 Z2700 116),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4403,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R Z5121 u84 84),Z1076,Z1076⟩,⟨(R u68 Z1853 68),Z6982,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z315 7),(R (R Z4784 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),Z5296,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2044,Z7303,Z2044,Z2044⟩,(R u111 Z3256 111)⟩,⟨⟨Z535,(R (R Z4849 u12 12) u76 76),Z535,Z535⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5556 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u111 Z2233 111),Z3508⟩,⟨⟨(R u1 Z819 1),Z4939,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1666 1),(R Z5804 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2518 57),Z3712⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4692,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1139 7),(R Z5151 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1900,Z7069,Z1900,Z1900⟩,(R Z2872 u120 120)⟩,⟨⟨(R u7 Z337 7),(R (R Z4800 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1349,Z5345,Z1349,Z1349⟩,⟨(R Z2081 u120 120),Z7517,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3321⟩,⟨⟨Z653,(R (R Z4869 u12 12) u76 76),Z653,Z653⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5621,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,Z2270,Z3563⟩,⟨⟨Z877,Z5001,Z877,Z877⟩,⟨Z1734,(R Z5851 u120 120),Z1734,Z1734⟩,(R u116 Z2589 116),Z3782⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z4747 u12 12) u76 76),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1175 71),Z5194,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7097,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4816 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R Z5416 u120 120),Z1381,Z1381⟩,⟨(R u121 Z2128 121),Z7591,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1585,Z5673,Z1585,Z1585⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3611⟩,⟨⟨Z919,Z5052,Z919,Z919⟩,⟨Z1760,Z6892,Z1760,Z1760⟩,(R u116 Z2646 116),Z3835⟩⟩,⟨⟨⟨Z268,(R (R (R Z4763 u12 12) u76 76) u84 84),Z268,Z268⟩,⟨(R (R Z1231 u84 84) u120 120),Z5248,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1993 7),Z7148,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z462 u12 12),(R (R Z4833 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1401,Z5504,Z1401,Z1401⟩,⟨(R Z2186 u122 122),Z7740,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3447⟩,⟨⟨(R Z780 u12 12),(R Z4905 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1612,(R Z5771 u120 120),Z1612,Z1612⟩,(R u111 Z2448 111),Z3661⟩,⟨⟨Z981,(R Z5087 u84 84),Z981,Z981⟩,⟨(R Z1815 u67 67),Z6936,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z3996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4448,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R Z5126 u84 84),Z1088,Z1088⟩,⟨(R u116 Z1858 116),Z6997,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2831⟩,⟨⟨(R u71 Z320 71),(R (R Z4788 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5310 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2054,Z7358,Z2054,Z2054⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R Z545 u67 67),(R (R (R Z4856 u12 12) u76 76) u120 120),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u94 Z1476 94),(R Z5578 u120 120),(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2243,Z3517⟩,⟨⟨(R u65 Z845 65),Z4950,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5820 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2542 121),Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4734 u12 12) u76 76),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1146 7),(R Z5158 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1919,Z7077,Z1919,Z1919⟩,(R Z2876 u120 120)⟩,⟨⟨(R u7 Z344 7),(R (R Z4804 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1359,Z5362,Z1359,Z1359⟩,⟨(R u57 Z2089 57),Z7526,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3341⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4873 u12 12) u76 76) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u94 Z1547 94),Z5634,(R u94 Z1547 94),(R u94 Z1547 94)⟩,Z2279,Z3569⟩,⟨⟨Z885,Z5013,Z885,Z885⟩,⟨Z1743,(R Z5861 u120 120),Z1743,Z1743⟩,(R (R Z2611 u118 118) u122 122),Z3787⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R Z4751 u12 12) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1195,Z5206,Z1195,Z1195⟩,⟨Z1957,Z7103,Z1957,Z1957⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4820 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1387,Z5435,Z1387,Z1387⟩,⟨Z2140,Z7601,Z2140,Z2140⟩,Z3417⟩,⟨⟨(R u71 Z733 71),(R (R Z4892 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1590,Z5679,Z1590,Z1590⟩,(R u111 Z2336 111),Z3635⟩,⟨⟨Z942,(R Z5063 u84 84),Z942,Z942⟩,⟨Z1764,Z6896,Z1764,Z1764⟩,Z2652,Z3858⟩⟩,⟨⟨⟨Z286,(R (R (R Z4767 u12 12) u76 76) u84 84),Z286,Z286⟩,⟨(R u57 Z1239 57),Z5271,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z7207,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R u121 Z3057 121)⟩,⟨⟨Z485,(R (R Z4837 u12 12) u76 76),Z485,Z485⟩,⟨Z1409,Z5514,Z1409,Z1409⟩,Z2198,Z3469⟩,⟨⟨Z794,(R Z4915 u84 84),Z794,Z794⟩,⟨(R u94 Z1633 94),Z5778,(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R u111 Z2452 111),Z3671⟩,⟨⟨Z1032,(R Z5098 u84 84),Z1032,Z1032⟩,⟨Z1819,Z6942,Z1819,Z1819⟩,Z2735,(R (R Z4044 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24764 ok24764)
