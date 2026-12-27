import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s27516 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 131950724382784) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11879702699) (lf 900818889976905780) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 8634085152666482901082) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 7305793433487435923464) (lf 7986798647) (lf 7986798647))) (node (node (lf 663601) (lf 9150359763266782461976) (lf 663601) (lf 663601)) (node (lf 31339772813337) (lf 8486466144289054965814) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794139) (lf 1130500272888872972) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 882782498684698636) (lf 3490073) (lf 3490073))) (node (node (lf 120407060603027) (lf 7822239228152575868956) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362477601) (lf 954873077803057216) (lf 4362477601) (lf 4362477601)) (node (lf 15504007363) (lf 1130514568150859812) (lf 15504007363) (lf 15504007363)) (node (lf 3424599) (lf 891795195497594902) (lf 3424599) (lf 3424599))) (node (node (lf 56628540137507) (lf 1035922479140831276) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964805) (lf 136347898544192) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906480301) (lf 138002265931850) (lf 15906480301) (lf 15906480301)) (node (lf 1116976279800709144) (lf 101162049732664) (lf 1116976279800709144) (lf 1116976279800709144)))) (node (node (node (lf 7158066364012550996100) (lf 1117004867103031372) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132503030849709) (lf 9150593965840568942644) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 1053965466563592288) (lf 14698569923) (lf 14698569923)) (node (lf 136905708437688) (lf 675616911396077580) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237015) (lf 819738703521300504) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 8855491097756464660534) (lf 12416622745) (lf 12416622745)) (node (lf 9224362949183415074970) (lf 138001460477972) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195179) (lf 828750296124751892) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397517) (lf 85770363207708) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530236715075) (lf 1053954470104891456) (lf 55530236715075) (lf 55530236715075)) (node (lf 1892455) (lf 1130525563401519142) (lf 1892455) (lf 1892455)) (node (lf 3539301) (lf 999887084515426336) (lf 3539301) (lf 3539301))) (node (node (lf 12416508041) (lf 8486484153190006341676) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852041) (lf 1080973870188331080) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080995317913600174) (lf 7231754255613330292744) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 981879286095626284) (lf 891820483728162884) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 13490135177) (lf 1117012563684425818) (lf 13490135177) (lf 13490135177)) (node (lf 12550824099) (lf 8043618185729653817398) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1080992561886003306) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523735135) (lf 1071933684510261260) (lf 8523735135) (lf 8523735135))) (node (node (lf 48929945346069) (lf 7527172385566955733016) (lf 48929945346069) (lf 48929945346069)) (node (lf 102816351084699) (lf 1116994970222854202) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451415) (lf 1130534358420930582) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424567) (lf 882809985133166612) (lf 3424567) (lf 3424567))) (node (node (lf 123156108116120) (lf 8855473069064303984668) (lf 123156108116120) (lf 123156108116120)) (node (lf 125907571875973) (lf 1035945568885194816) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498697) (lf 1130512369932877872) (lf 57731273498697) (lf 57731273498697)) (node (lf 3482023) (lf 8191120071929467584550) (lf 3482023) (lf 3482023))) (node (node (lf 102815948431523) (lf 1116987274044571692) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 9150611993433217990732) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 7305586267904576503816) (lf 811091) (lf 811091)) (node (lf 837769595577647158) (lf 1071967769371410506) (lf 837769595577647158) (lf 837769595577647158)))) (node (node (node (lf 7527046286980775231620) (lf 128652189614186) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638441930775) (lf 1116992771199598646) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882133) (lf 1130507969201946632) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 7305649320498383061004) (lf 3252619) (lf 3252619))) (node (node (lf 84628054252196339615170568) (lf 1035911485635477528) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823350956087) (lf 8634058113476532584506) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510223393) (lf 1130494776672829472) (lf 6510223393) (lf 6510223393)) (node (lf 3490121) (lf 6789122477532624715798) (lf 3490121) (lf 3490121))) (node (node (lf 10773348923200854310916) (lf 7896026213243641315372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1468229559387742274) (lf 1117015860944044096) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 131407411962059) (lf 1130512370872401982) (lf 131407411962059) (lf 131407411962059)) (node (lf 3383707) (lf 828755796904312874) (lf 3383707) (lf 3383707))) (node (node (lf 1351104630041640972) (lf 900818886352961588) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495239061920104460) (lf 1035944470984310868) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859795) (lf 6789167505832317108232) (lf 1859795) (lf 1859795)) (lf 1008908580441292858)))) (node (node (node (node (lf 1335429) (lf 918844284475113544) (lf 1335429) (lf 1335429)) (node (lf 11745452199) (lf 9150503893848021368884) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 8855473103149164445786) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 882780300735184904) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 810731500105793560) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136281) (lf 8634058111277509328950) (lf 66524279136281) (lf 66524279136281)) (node (lf 1558295504352788506) (lf 1130514566540247052) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375389) (lf 76972793987084) (lf 3375389) (lf 3375389))) (node (node (lf 981870491076804746) (lf 837755301054070812) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033730115) (lf 1026930672914726976) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 134701181108260) (lf 1876069) (lf 1876069)) (node (lf 3440987) (lf 999881586957221910) (lf 3440987) (lf 3440987))) (node (node (lf 1324114369164140578) (lf 94566456229932) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 57729796874311) (lf 954873080621727816) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826572574827) (lf 16845045840) (lf 69826572574827) (lf 69826572574827)) (node (lf 819740903416971292) (lf 7305793463174249873470) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 9463472261) (lf 1008923973335646294) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 8634112153373526245428) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 8855473108646722584676) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056411) (lf 747674506507747340) (lf 2056411) (lf 2056411))) (node (node (lf 100615582834835) (lf 900803493190172696) (lf 100615582834835) (lf 100615582834835)) (node (lf 1116994424628740248) (lf 1080963974583681078) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 14832853197) (lf 1130488178931875862) (lf 14832853197) (lf 14832853197)) (node (lf 3440941) (lf 87966836064276) (lf 3440941) (lf 3440941))) (node (node (lf 990879889489084556) (lf 9150503880653881835548) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042086981) (lf 963886874261880896) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 1130504672948715562) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539303) (lf 7305703376888051138596) (lf 3539303) (lf 3539303))) (node (node (lf 12416589961) (lf 9150593961442522431532) (lf 12416589961) (lf 12416589961)) (node (lf 110514274869385) (lf 954875279644983372) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856913457) (lf 675614712372822024) (lf 62129856913457) (lf 62129856913457)) (node (lf 94567329153068) (lf 107759119499332) (lf 94567329153068) (lf 94567329153068)))) (node (node (node (lf 1400971) (lf 1117015861950873696) (lf 1400971) (lf 1400971)) (node (lf 1387139475112869924) (lf 9150422830154240180278) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 103367511405016791359471638) (lf 1130480481410842632) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040505) (lf 7231799293808627335180) (lf 1040505) (lf 1040505))) (node (node (lf 31337759301641) (lf 900803496814116888) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224218816401005428890) (lf 7822338323837052616762) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025195727) (lf 1130496975293464602) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391803) (lf 107757508788244) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 1080949680932519964) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 117656200593472) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454227529) (lf 1130525564072607792) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506547) (lf 828753596807315494) (lf 3506547) (lf 3506547))) (node (node (lf 6862972516324592599178) (lf 7896026217641687826484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314768067) (lf 9150639015030982262860) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023669) (lf 6125012661583527231496) (lf 2023669) (lf 2023669)) (lf 981884783653765174))) (node (node (node (lf 1695879) (lf 136348771008632) (lf 1695879) (lf 1695879)) (node (lf 93696104730989123407855654) (lf 7822338321638029361206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882121) (lf 1130525561388253192) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 7010528436916257636364) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349897) (lf 1116976278928293912) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015844192430) (lf 8634103149472806371386) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101313184) (lf 1130507970812559392) (lf 15101313184) (lf 15101313184)) (node (lf 3457357) (lf 6494019608349008805910) (lf 3457357) (lf 3457357))) (node (node (lf 125906229436579) (lf 837764092986343468) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486189767) (lf 1080989262411497536) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224444023324234301610) (lf 138001460691006) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 819738704125280280) (lf 8781505956480817807402) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 97318390292621) (lf 981883680853590068) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 1080980467258097748) (lf 121509793849485) (lf 121509793849485)) (node (lf 2040053) (lf 7010555456314998652936) (lf 2040053) (lf 2040053)) (lf 1116994971498381370)))) (node (node (node (node (lf 1335431) (lf 1117002667811340360) (lf 1335431) (lf 1335431)) (node (lf 16040452263) (lf 9150539922645040398388) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 1053962168028708954) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 8191246156226359771144) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 810731504266543128) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023577) (lf 9150593966940080570422) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733373595) (lf 134699570495500) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522845) (lf 855766396733407252) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236565) (lf 963856087936139292) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 1117002666804314176) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339044) (lf 1130500274633703462) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3318163) (lf 7231844337501482516506) (lf 3318163) (lf 3318163))) (node (node (lf 15503646887) (lf 8265060173910305767468) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 9150593976835685220424) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192090855) (lf 134705073340504) (lf 132507192090855) (lf 132507192090855)) (node (lf 1026906486276390940) (lf 891817185193279550) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 13221601413) (lf 1117010364661170262) (lf 13221601413) (lf 13221601413)) (node (lf 3959840787) (lf 1053941277307781172) (lf 3959840787) (lf 3959840787)) (node (lf 1531272257522401300) (lf 1053967665586847844) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056381) (lf 855760899175251980) (lf 2056381) (lf 2056381))) (node (node (lf 963853893275631750) (lf 981868287690801176) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1414164371814629402) (lf 954865381221597242) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101304989) (lf 1130500273559961622) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 90165322481684) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 963856090620674076) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 1035944469373550656) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846534) (lf 1130514568553513002) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359083) (lf 882795692287361060) (lf 3359083) (lf 3359083))) (node (node (lf 101166211170440) (lf 8634112148975479734316) (lf 101166211170440) (lf 101166211170440)) (node (lf 13490503816) (lf 9150566957436944203852) (lf 13490503816) (lf 13490503816)) (node (lf 132507192107185) (lf 882780298318872584) (lf 132507192107185) (lf 132507192107185)) (node (lf 954862086109429812) (lf 108857557385286) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 42334217805837) (lf 1117018061242564708) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915996995749) (lf 954863182198341686) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108007568553951430) (lf 1130491476527284232) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 991345) (lf 7010456379322219577356) (lf 991345) (lf 991345))) (node (node (lf 31338296188949) (lf 954846692342661144) (lf 31338296188949) (lf 31338296188949)) (node (lf 12685107357) (lf 918836587021303866) (lf 12685107357) (lf 12685107357)) (node (lf 123160269340878) (lf 1130512368456482842) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211583) (lf 108858631045140) (lf 3211583) (lf 3211583))) (node (node (lf 12013838499) (lf 7822230229749414133804) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 1053962166686400576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196226605860044872) (lf 1130512370469748792) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3424633) (lf 909818391173873702) (lf 3424633) (lf 3424633))) (node (node (lf 8633913991695749628042) (lf 9150404814656219037748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058123378647646346) (lf 9150566961834990714964) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007219) (lf 7305631303900850290696) (lf 2007219) (lf 2007219)) (lf 1080963975456096310))) (node (node (node (lf 270349) (lf 702645109048705048) (lf 270349) (lf 270349)) (node (lf 7010591510958326464662) (lf 8486421108292781178934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 137998104690700) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 7010555458514021908492) (lf 3383707) (lf 3383707))) (node (node (lf 101165338640520) (lf 774704906270769180) (lf 101165338640520) (lf 101165338640520)) (node (lf 105015844192430) (lf 8855473085556978401338) (lf 105015844192430) (lf 105015844192430)) (node (lf 7181475939) (lf 1103503965234642976) (lf 7181475939) (lf 7181475939)) (node (lf 3375445) (lf 7010591492808599076886) (lf 3375445) (lf 3375445))) (node (node (lf 12148056197) (lf 837764097147093036) (lf 12148056197) (lf 12148056197)) (node (lf 127008023109831) (lf 1080990361923141696) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726117) (lf 1130514570298343492) (lf 15906726117) (lf 15906726117)) (node (lf 900803497418096664) (lf 8781541985277836836906) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 97318390243469) (lf 1053941275965259828) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097464460) (lf 1008923972731666518) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523817079) (lf 828737105206640648) (lf 8523817079) (lf 8523817079)) (lf 116557561364544)))) (node (node (node (node (lf 1597579) (lf 981896878281670732) (lf 1597579) (lf 1597579)) (node (lf 62126769446957) (lf 9150566944242804670516) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 8634103170363527299168) (lf 14295916691) (lf 14295916691)) (node (lf 66527500640313) (lf 74772696924168) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 46732801155093) (lf 7822239225953552613400) (lf 46732801155093) (lf 46732801155093)) (node (lf 136901614297269) (lf 1026920779055136822) (lf 136901614297269) (lf 136901614297269)) (node (lf 120410684874907) (lf 137999849668628) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 855768595756695572) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635348) (lf 1035913683047809052) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235342531) (lf 981896874993221696) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820260004) (lf 1130514568285077542) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391845) (lf 7010591495007622332442) (lf 3391845) (lf 3391845))) (node (node (lf 12416508069) (lf 9150539918246993887276) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745221) (lf 8855473093253559795784) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192058031) (lf 138004682096744) (lf 132507192058031) (lf 132507192058031)) (node (lf 819749699509993516) (lf 104459510874174) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 1368199) (lf 1035947770123173978) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 837769590544482358) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364932) (lf 9150639029324633423974) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1941725) (lf 76971182817292) (lf 1941725) (lf 1941725))) (node (node (lf 1253401) (lf 1053925882802470936) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 1026922976333267002) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 1130514567211335702) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 96762392346644) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293657) (lf 9150593952646429409308) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747322053) (lf 116556688949312) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720617126) (lf 138000118644778) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506539) (lf 909817290588504100) (lf 3506539) (lf 3506539))) (node (node (lf 58827831877675) (lf 8855491092258906521644) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979607107) (lf 9150593979034708475980) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175186096) (lf 74773770174472) (lf 16175186096) (lf 16175186096)) (node (lf 1053941277911760948) (lf 999907975907491910) (lf 1053941277911760948) (lf 1053941277911760948)))) (node (node (node (lf 774704907278172292) (lf 1117019160754192486) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1098981675319574692) (lf 1026920777310011446) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553853078) (lf 1130496974085505032) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 925761) (lf 7231844329804901122060) (lf 925761) (lf 925761))) (node (node (lf 31338296188937) (lf 9150566928849641881624) (lf 31338296188937) (lf 31338296188937)) (node (lf 851282596235411612) (lf 8043744288718243676218) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 6510338129) (lf 1130525562596212762) (lf 6510338129) (lf 6510338129)) (node (lf 3195205) (lf 130849266335764) (lf 3195205) (lf 3195205))) (node (node (lf 15235113123) (lf 9150395803058917769260) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 1026943867054456896) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098538) (lf 1130525564609478712) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539321) (lf 7010555475006696325162) (lf 3539321) (lf 3539321))) (node (node (lf 24741897609229) (lf 8043618184630142189620) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 8486529211176512684116) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 7010510420318724866056) (lf 2023603) (lf 2023603)) (lf 918836587893719098))) (node (node (node (lf 401417) (lf 6715389545532692463640) (lf 401417) (lf 401417)) (node (lf 9076653869361651826838) (lf 7896161326730020814902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865689) (lf 1130493675819008012) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 828739304229896204) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 9150395794262824747036) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592305) (lf 1053944575842664506) (lf 4362592305) (lf 4362592305)) (node (lf 15772459235) (lf 1130496975964553252) (lf 15772459235) (lf 15772459235)) (node (lf 3490133) (lf 8191210135125922136086) (lf 3490133) (lf 3490133))) (node (node (lf 125905692565637) (lf 963864884029161516) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489772093574) (lf 1117021358502264896) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175177933) (lf 138001997561926) (lf 16175177933) (lf 16175177933)) (node (lf 963853892201398296) (lf 855785090176237624) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 8707655931444491223180) (lf 7527172400960118521908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 1035945570495938646) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 855758701360300040) (lf 8523800679) (lf 8523800679)) (lf 123154362794048))))) (node (node (node (node (node (lf 1106053) (lf 136348502523968) (lf 1106053) (lf 1106053)) (node (lf 11879702695) (lf 7822338320538517733428) (lf 11879702695) (lf 11879702695)) (node (lf 1071978770998051014) (lf 1008926171754922074) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 7453367386077380771848) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 774702707247513624) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 9150548930943806783542) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232909840411) (lf 1130504670935449612) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 8781532961585907662860) (lf 3195163) (lf 3195163))) (node (node (lf 120409073885339) (lf 9150404801462079504412) (lf 120409073885339) (lf 120409073885339)) (node (lf 11806208975238511067168) (lf 963880277192015936) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15772442819) (lf 134701180977188) (lf 15772442819) (lf 15772442819)) (node (lf 3490135) (lf 891795196571336726) (lf 3490135) (lf 3490135))) (node (node (lf 161631833481250) (lf 1053936877918748716) (lf 161631833481250) (lf 161631833481250)) (node (lf 57729259987013) (lf 8486421118188385828936) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855504637150434525356) (lf 1130525565817438282) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 83572212875288) (lf 999900278654959672) (lf 83572212875288) (lf 83572212875288)))) (node (node (node (lf 1089541) (lf 1008922873824018516) (lf 1089541) (lf 1089541)) (node (lf 16174686383) (lf 1008905281033994292) (lf 16174686383) (lf 16174686383)) (node (lf 14698569875) (lf 9150666047623862812768) (lf 14698569875) (lf 14698569875)) (node (lf 136905708437688) (lf 693631310173995020) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 47832447000599) (lf 837753097870065688) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622837) (lf 9150639002936354357302) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956382669815962) (lf 138002265882644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244331) (lf 855771894291628052) (lf 3244331) (lf 3244331))) (node (node (lf 103914654638235) (lf 9150485866255372320796) (lf 103914654638235) (lf 103914654638235)) (node (lf 46734412161093) (lf 1080976068271767616) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 137999850209318) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359079) (lf 7010528450110397169700) (lf 3359079) (lf 3359079))) (node (node (lf 12416589989) (lf 8855419034664868462636) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874249) (lf 1117002667207360584) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080995317645164718) (lf 7305541231908302716936) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1035922481624170540) (lf 891820484265033796) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 900803497552822404) (lf 119856096591962) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12550824083) (lf 8412553067204515938358) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1117021358905032810) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523735103) (lf 6051207673089068548108) (lf 8523735103) (lf 8523735103))) (node (node (lf 18143619768329) (lf 7822320290746845429784) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224227824150620029098) (lf 102263037624378) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1576312652513886294) (lf 1130491477735243802) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3522871) (lf 104458973855764) (lf 3522871) (lf 3522871))) (node (node (lf 15033704604) (lf 9150620974244193681436) (lf 15033704604) (lf 15033704604)) (node (lf 125908377247941) (lf 1053959967663112256) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243913) (lf 1130514568956166192) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359091) (lf 8781415882289246978086) (lf 3359091) (lf 3359091))) (node (node (lf 129204227498147) (lf 819754092523339828) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206375243971) (lf 1026932873683042380) (lf 129206375243971) (lf 129206375243971)) (node (lf 811059) (lf 7453160220494521352200) (lf 811059) (lf 811059)) (node (lf 100064886784054) (lf 6980042832) (lf 100064886784054) (lf 100064886784054)))) (node (node (node (lf 1433739) (lf 1117024658312331376) (lf 1433739) (lf 1433739)) (node (lf 31339772698647) (lf 100064014368822) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603545) (lf 1130512367248523272) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260675) (lf 738667310608580620) (lf 3260675) (lf 3260675))) (node (node (lf 84628054252200188107210760) (lf 9150638986443679940632) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 69823216705591) (lf 9150566947541339553850) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101313244) (lf 1130496975696117792) (lf 15101313244) (lf 15101313244)) (node (lf 3375437) (lf 720658409657204758) (lf 3375437) (lf 3375437))) (node (node (lf 11611185315) (lf 8633895976193365557292) (lf 11611185315) (lf 11611185315)) (node (lf 118210990497987) (lf 123153758814272) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407411962027) (lf 1130514569895690302) (lf 131407411962027) (lf 131407411962027)) (node (lf 702645114081869848) (lf 7231979454286396899370) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 1351106279510409228) (lf 918833285130879028) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495237412451287052) (lf 9150639019429028773972) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859763) (lf 7010528434717234380808) (lf 1859763) (lf 1859763)) (lf 1035930178205564986)))) (node (node (node (node (lf 1597573) (lf 954873081225707592) (lf 1597573) (lf 1597573)) (node (lf 12819226795) (lf 918833288486420532) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 1035947769519194202) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 7453376393276635529224) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 7379508360984463310872) (lf 10403111059) (lf 10403111059)) (node (lf 35737953542169) (lf 8855419040162426601526) (lf 35737953542169) (lf 35737953542169)) (node (lf 122610379350219) (lf 134699570298892) (lf 122610379350219) (lf 122610379350219)) (node (lf 3440925) (lf 693636807732150292) (lf 3440925) (lf 3440925))) (node (node (lf 981886983818403978) (lf 900805692213428252) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 5033746499) (lf 1035937872303685696) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264581) (lf 137999715991588) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473755) (lf 999881586957287446) (lf 3473755) (lf 3473755))) (node (node (lf 12282290339) (lf 9150485875051465343020) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453641) (lf 9150548940839411433544) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574823) (lf 138003608223824) (lf 69826572574823) (lf 69826572574823)) (node (lf 837755301926486044) (lf 882809985938522174) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 11074084997) (lf 1026938372113596502) (lf 11074084997) (lf 11074084997)) (node (lf 3691421747) (lf 9150620987438333214772) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522516036) (lf 9150621013826612281444) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056379) (lf 765688905285664780) (lf 2056379) (lf 2056379))) (node (node (lf 118209782161559) (lf 918817891968090136) (lf 118209782161559) (lf 118209782161559)) (node (lf 1531963) (lf 1116992771602710582) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 1130491477466808342) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 1071944679626637332) (lf 3457325) (lf 3457325))) (node (node (lf 990895282853224602) (lf 918820094346887196) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 97926681079912863791333380) (lf 981901273039798336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 1130507971483648042) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178857) (lf 828752498369429540) (lf 3178857) (lf 3178857))) (node (node (lf 828759099600830600) (lf 1008900882987483180) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490503876) (lf 8043744298613848326220) (lf 13490503876) (lf 13490503876)) (node (lf 7584210993) (lf 693629111150739464) (lf 7584210993) (lf 7584210993)) (node (lf 837768496066019380) (lf 107759119564868) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 1663115) (lf 1117015862219309152) (lf 1663115) (lf 1663115)) (node (lf 1387139475112869908) (lf 837769594705231926) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 103367511432038939215052822) (lf 1103464381204840456) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1040497) (lf 7453160222693544607756) (lf 1040497) (lf 1040497))) (node (node (lf 48929945346057) (lf 9150503878454858579992) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227823600260169882) (lf 8043699252721969889338) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025162959) (lf 1130500273828397082) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440955) (lf 999906875724562452) (lf 3440955) (lf 3440955))) (node (node (lf 2885984291) (lf 1116978477951549468) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 1008926169741606976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500738633) (lf 138000521297968) (lf 66527500738633) (lf 66527500738633)) (node (lf 3252619) (lf 8191210143922015158310) (lf 3252619) (lf 3252619))) (node (node (lf 8633859947400709554314) (lf 8264961099116549947444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8043708269824413548682) (lf 1053954471447314508) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056437) (lf 7010456377123196321800) (lf 2056437) (lf 2056437)) (lf 1026920779927552054))) (node (node (node (lf 1695919) (lf 6346382606463792283672) (lf 1695919) (lf 1695919)) (node (lf 93696104730989123407855638) (lf 7896125297933001785398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106505241) (lf 134699302060040) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326211) (lf 7305676342096147333132) (lf 3326211) (lf 3326211))) (node (node (lf 828750302635278472) (lf 6641602571436743295004) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819316918) (lf 9150611983537613340730) (lf 12819316918) (lf 12819316918)) (node (lf 15101296800) (lf 1130514567882424352) (lf 15101296800) (lf 15101296800)) (node (lf 3490125) (lf 7010528442413815775254) (lf 3490125) (lf 3490125))) (node (node (lf 12148121765) (lf 7527109346167288709164) (lf 12148121765) (lf 12148121765)) (node (lf 127008023060679) (lf 1117018059967332416) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224435015574619766954) (lf 1130525565012131902) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 819738704393715736) (lf 7453367404769078444074) (lf 819738704393715736) (lf 819738704393715736))) (node (node (lf 103915460059301) (lf 1008905279020466228) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472097464516) (lf 1117009264277127252) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007269) (lf 7305703361494888349704) (lf 2007269) (lf 2007269)) (lf 102263910547514)))) (node (node (node (node (lf 1597575) (lf 1117002668079775816) (lf 1597575) (lf 1597575)) (node (lf 16040583343) (lf 954862085505450036) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 1080983765792981082) (lf 14430150867) (lf 14430150867)) (node (lf 8121147481) (lf 891787499989942280) (lf 8121147481) (lf 8121147481))) (node (node (lf 945853788618670227) (lf 6863008534118911098904) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11511056563710617616408) (lf 1008906380545622070) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 122610245066955) (lf 1130534357749841932) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195173) (lf 82468740972564) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236557) (lf 981870486714056732) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 109959619084352) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 1130504672680280102) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342687) (lf 7010510430214329516058) (lf 3342687) (lf 3342687))) (node (node (lf 127005875364007) (lf 918828890439909420) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 1008916276150272072) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192090831) (lf 138003608223832) (lf 132507192090831) (lf 132507192090831)) (node (lf 1035913685531148316) (lf 8191246185913173721150) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 13221798021) (lf 117657073336406) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 9150666023434607001652) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 1080989263351119972) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007277) (lf 882782497342128140) (lf 2007277) (lf 2007277))) (node (node (lf 7896026202252887867526) (lf 1008889885857677336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414164371814563866) (lf 963872580610555962) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832804045) (lf 1130504671606538262) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 90165859352596) (lf 3391797) (lf 3391797))) (node (node (lf 2214830105) (lf 9150566931048665137180) (lf 2214830105) (lf 2214830105)) (node (lf 117111747289283) (lf 1053958868151468096) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846502) (lf 138000118448170) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391851) (lf 8191237164420267802660) (lf 3391851) (lf 3391851))) (node (node (lf 101166882275464) (lf 8855473077860397006892) (lf 101166882275464) (lf 101166882275464)) (node (lf 13490487432) (lf 981896877409255500) (lf 13490487432) (lf 13490487432)) (node (lf 16175186156) (lf 891787497707831304) (lf 16175186156) (lf 16175186156)) (node (lf 954862086377865268) (lf 108858631127110) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 9887797121271134789636) (lf 125353654730852) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9002857885867424759972) (lf 963870381587300406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917328870719638) (lf 1130493675550572552) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 991329) (lf 7231817308207136849932) (lf 991329) (lf 991329))) (node (node (lf 31337759285257) (lf 9150548914451132366872) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058221) (lf 8412670162993851039802) (lf 12685058221) (lf 12685058221)) (node (lf 122610177982670) (lf 1130514567479771162) (lf 122610177982670) (lf 122610177982670)) (node (lf 3350935) (lf 111056043720724) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 7896017206044386557996) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 1080983764853276736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 1130514569493037112) (lf 1925227) (lf 1925227)) (node (lf 3449251) (lf 8781559997477323096102) (lf 3449251) (lf 3449251))) (node (node (lf 1417261) (lf 819754096684089396) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 981901275455766612) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056439) (lf 720650713075810312) (lf 2056439) (lf 2056439)) (lf 1116992772475125814))) (node (node (node (lf 401421) (lf 9150287705672744402968) (lf 401421) (lf 401421)) (node (lf 9076653869361651925158) (lf 8633995060882726027318) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332377) (lf 1130485979237498892) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 7305703363693911605260) (lf 3244301) (lf 3244301))) (node (node (lf 828750302635278472) (lf 6715425576528734748700) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738356228145) (lf 1035930177333149754) (lf 35738356228145) (lf 35738356228145)) (node (lf 6778806339) (lf 1130525562998865952) (lf 6778806339) (lf 6778806339)) (node (lf 3391829) (lf 828744800714293270) (lf 3391829) (lf 3391829))) (node (node (lf 15369412773) (lf 900814488306450476) (lf 15369412773) (lf 15369412773)) (node (lf 7896134315035445444742) (lf 1117019159478976576) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726093) (lf 138001863475268) (lf 15906726093) (lf 15906726093)) (node (lf 918817896196046872) (lf 7010591507102250238000) (lf 918817896196046872) (lf 918817896196046872))) (node (node (lf 130304007577765) (lf 1080962874132135988) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 9150611998930776129622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147495) (lf 7231979435594699227144) (lf 8121147495) (lf 8121147495)) (lf 117656804573248)))) (node (node (node (node (lf 1335443) (lf 1026932874555457612) (lf 1335443) (lf 1335443)) (node (lf 7583703085) (lf 981883683269722164) (lf 7583703085) (lf 7583703085)) (node (lf 14698602707) (lf 9150612004428334268512) (lf 14698602707) (lf 14698602707)) (node (lf 13872496543862660726840) (lf 74773770665992) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 46732801187861) (lf 7896026202248525037592) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639129) (lf 8634112154473037873206) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675210) (lf 138000118136852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260711) (lf 882790193923571732) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305635340) (lf 1053928081825726492) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161633475) (lf 1008918473160097856) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 134701315129382) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424613) (lf 828746999737548826) (lf 3424613) (lf 3424613))) (node (node (lf 11208532105) (lf 954857687458938924) (lf 11208532105) (lf 11208532105)) (node (lf 48933166948361) (lf 9150620998433449492552) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080995317913796814) (lf 630578715964833800) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 837764098019508268) (lf 104460584615998) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1630343) (lf 1035947770391609434) (lf 1630343) (lf 1630343)) (node (lf 12550856883) (lf 7527109351664846848054) (lf 12550856883) (lf 12550856883)) (node (lf 134155184283844) (lf 1053968765098475622) (lf 134155184283844) (lf 134155184283844)) (node (lf 1941693) (lf 76971719688204) (lf 1941693) (lf 1941693))) (node (node (lf 18143619768341) (lf 1080947480969347096) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916399648923) (lf 1035930175722225722) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034775) (lf 134700241387542) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 855785088431357972) (lf 3522869) (lf 3522869))) (node (node (lf 123705863938201) (lf 1008892086894460956) (lf 123705863938201) (lf 123705863938201)) (node (lf 125907840344261) (lf 981902372551442496) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 1130534359763107882) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539307) (lf 7010528451209908797478) (lf 3539307) (lf 3539307))) (node (node (lf 1342104577746755618) (lf 9150638997438796218412) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 113813212455107) (lf 1008918475173527628) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175169712) (lf 5903633718300100444168) (lf 16175169712) (lf 16175169712)) (node (lf 1080962875944468532) (lf 8781650087062056714310) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 918820095354028164) (lf 126453166358630) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1098981675520925860) (lf 1035927976698970166) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076798001593970114710) (lf 1130500272620437512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 794689) (lf 720652913172807692) (lf 794689) (lf 794689))) (node (node (lf 48930482233353) (lf 981868290106933272) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 963872583295090746) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 137999044902938) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 6980042772) (lf 3227975) (lf 3227975))) (node (node (lf 8338730055520019054755) (lf 810742499382820908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468220762355195970) (lf 1035951066443415616) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1630361895557480490) (lf 134702523285560) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3187075) (lf 7305703380186586021930) (lf 3187075) (lf 3187075))) (node (node (lf 26941055082509) (lf 8633913994989921583156) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 9150611997831264501844) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 7305658325498614562824) (lf 2056419) (lf 2056419)) (lf 963872584167505978))) (node (node (node (lf 663561) (lf 774702703086764056) (lf 663561) (lf 663561)) (node (lf 9076653868811560468630) (lf 9150539923744552026166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 1130494775330652172) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277079) (lf 7231979437793722482700) (lf 3277079) (lf 3277079))) (node (node (lf 1270046982634954770) (lf 810733703289798684) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 4362592289) (lf 1080966173606936634) (lf 4362592289) (lf 4362592289)) (node (lf 15369789635) (lf 1130500274499485732) (lf 15369789635) (lf 15369789635)) (node (lf 3539285) (lf 7453367393773962166294) (lf 3539285) (lf 3539285))) (node (node (lf 125906229436549) (lf 981879282807078956) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 128651317035072) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177901) (lf 1130525565549002822) (lf 16175177901) (lf 16175177901)) (node (lf 1008889888475185176) (lf 8191210153817619808312) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 8707709976289488486540) (lf 7822320306140008218676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 1053959969005453398) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 855758701897170952) (lf 8523800663) (lf 8523800663)) (lf 125353654517824))))) (node (node (node (node (node (lf 1138821) (lf 136348770959424) (lf 1138821) (lf 1138821)) (node (lf 12819243183) (lf 8265060178308352278580) (lf 12819243183) (lf 12819243183)) (node (lf 5436448841) (lf 9150612001129799385178) (lf 5436448841) (lf 5436448841)) (node (lf 16712130791) (lf 882780299124572168) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 6715425574329711493144) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 963870384271835190) (lf 35737953558553) (lf 35737953558553)) (node (lf 1558297154224275530) (lf 1130507969470382092) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 891789699013197836) (lf 3244315) (lf 3244315))) (node (node (lf 120409073868947) (lf 819740902544556060) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 981894675969933376) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 1103503965503078436) (lf 15772442787) (lf 15772442787)) (node (lf 3359067) (lf 909809593470238742) (lf 3359067) (lf 3359067))) (node (node (lf 161635054706722) (lf 1080958476085624876) (lf 161635054706722) (lf 161635054706722)) (node (lf 40136939708425) (lf 9150503904843137646664) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 138002266128458) (lf 1957999) (lf 1957999)) (node (lf 810733704162213916) (lf 101162049798200) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 2483200005) (lf 1117009264881107028) (lf 2483200005) (lf 2483200005)) (node (lf 16174686381) (lf 8634103146174271488052) (lf 16174686381) (lf 16174686381)) (node (lf 48933972369429) (lf 1080987064327864416) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712106168) (lf 720652908340871180) (lf 16712106168) (lf 16712106168))) (node (node (lf 1252030384833749010) (lf 9150422813661565763608) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 136901614280857) (lf 1053942376819408950) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101305051) (lf 16442327060) (lf 15101305051) (lf 15101305051)) (node (lf 3260715) (lf 882793492458504212) (lf 3260715) (lf 3260715))) (node (node (lf 103914654638221) (lf 900805695837372444) (lf 103914654638221) (lf 103914654638221)) (node (lf 55530505183301) (lf 1117004865827602496) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 1130534359494672422) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408231) (lf 7305676355290286866468) (lf 3408231) (lf 3408231))) (node (node (lf 11879620745) (lf 9150566939844758159404) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745161) (lf 8486457149184428113996) (lf 57730333745161) (lf 57730333745161)) (node (lf 1076488969238724782) (lf 7453115184498247565320) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 1053936880133685292) (lf 891820485338775620) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 1155211) (lf 1035951068926492768) (lf 1155211) (lf 1155211)) (node (lf 31339638579237) (lf 8486340043499488362550) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151174) (lf 1117024657439916144) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523604031) (lf 6272568601973985820684) (lf 8523604031) (lf 8523604031))) (node (node (lf 31338296188951) (lf 8412616101106624823320) (lf 31338296188951) (lf 31338296188951)) (node (lf 9224227824150620029082) (lf 8486403096093294919738) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1576329145255452762) (lf 1130493676758532122) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3178809) (lf 891820483057057812) (lf 3178809) (lf 3178809))) (node (node (lf 15033704600) (lf 1035913684658733084) (lf 15033704600) (lf 15033704600)) (node (lf 117111747289221) (lf 1080981565829988416) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755017) (lf 138000521101360) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391859) (lf 6789194543922755797030) (lf 3391859) (lf 3391859))) (node (node (lf 129205167038635) (lf 7527091336166825705524) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314784459) (lf 9150621000632472748108) (lf 129207314784459) (lf 129207314784459)) (node (lf 679987) (lf 675614716802023432) (lf 679987) (lf 679987)) (node (lf 900819990092513334) (lf 1071978764487688286) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 1695883) (lf 131950724497520) (lf 1695883) (lf 1695883)) (node (lf 65424767508503) (lf 9150485880549023481910) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348809) (lf 1130514566271811592) (lf 53332287348809) (lf 53332287348809)) (node (lf 3285391) (lf 8191093036038052151308) (lf 3285391) (lf 3285391))) (node (node (lf 88520954929289) (lf 1053925884144992280) (lf 88520954929289) (lf 88520954929289)) (node (lf 1432179870104240182) (lf 981886981804605498) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 123709958095008) (lf 1130500274231050272) (lf 123709958095008) (lf 123709958095008)) (node (lf 3391821) (lf 6272631657866327261206) (lf 3391821) (lf 3391821))) (node (node (lf 12148056227) (lf 9150404810258172526636) (lf 12148056227) (lf 12148056227)) (node (lf 127007083520195) (lf 1035953265466703936) (lf 127007083520195) (lf 127007083520195)) (node (lf 9224444023324234498250) (lf 134702925742142) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 774702708119928856) (lf 7453340383171314171946) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 97318390292645) (lf 954862082686713908) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 1053958869493825620) (lf 121509793849541) (lf 121509793849541)) (node (lf 1728691) (lf 7305676339897124077576) (lf 1728691) (lf 1728691)) (lf 1053944576715079738)))) (node (node (node (node (lf 1138823) (lf 963880280480464968) (lf 1138823) (lf 1138823)) (node (lf 16040452267) (lf 7896161325630509187124) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 8855491117547673960538) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 891787498379329544) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 7527082313574408159256) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 981884782781349942) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610379350171) (lf 137998105182220) (lf 122610379350171) (lf 122610379350171)) (node (lf 3473693) (lf 720658405899026452) (lf 3473693) (lf 3473693))) (node (node (lf 981886983751221386) (lf 918820090991345692) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13356277955) (lf 1053952271081603136) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1130534359360454692) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490139) (lf 1071939182069088278) (lf 3490139) (lf 3490139))) (node (node (lf 12282355879) (lf 900814491930394668) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745223) (lf 963880279876485192) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438324327) (lf 16845176912) (lf 69826438324327) (lf 69826438324327)) (node (lf 85771235622940) (lf 882809986475393086) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 13221568645) (lf 1035945571368353878) (lf 13221568645) (lf 13221568645)) (node (lf 3959857203) (lf 1035926878798266420) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522515988) (lf 1035953267077333092) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056429) (lf 792710503452540940) (lf 2056429) (lf 2056429))) (node (node (lf 118209782145171) (lf 954846689523925016) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 900822184887844922) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 1130494776001740822) (lf 15101305045) (lf 15101305045)) (node (lf 3506477) (lf 855774093314916372) (lf 3506477) (lf 3506477))) (node (node (lf 990895282651873420) (lf 9150539909450900865052) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 112713432342723) (lf 1008922871206674496) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214755541699262988326) (lf 1130511270018580522) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3309929) (lf 7231979450987862016036) (lf 3309929) (lf 3309929))) (node (node (lf 101166882275492) (lf 9150611975841031946284) (lf 101166882275492) (lf 101166882275492)) (node (lf 110514207752328) (lf 8265105227498765598796) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856716849) (lf 720650709317615624) (lf 62129856716849) (lf 62129856716849)) (node (lf 98965375156276) (lf 909835983359918150) (lf 98965375156276) (lf 98965375156276)))) (node (node (node (lf 1155085) (lf 123154363039840) (lf 1155085) (lf 1155085)) (node (lf 1387137825643986964) (lf 900819985864589366) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976631495) (lf 1130485978969063432) (lf 122609976631495) (lf 122609976631495)) (node (lf 1040481) (lf 675616915288408076) (lf 1040481) (lf 1040481))) (node (node (lf 48932092846103) (lf 918817895323631640) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685107381) (lf 8486421110491804434490) (lf 12685107381) (lf 12685107381)) (node (lf 122610245099727) (lf 1130504671874973722) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473723) (lf 107759119400980) (lf 3473723) (lf 3473723))) (node (node (lf 2886000675) (lf 6715425585324827770924) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 1026940568519524416) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960349040712) (lf 1130534360165761072) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375481) (lf 7453376409769309945894) (lf 3375481) (lf 3375481))) (node (node (lf 8633913991695816810634) (lf 8633895980591412068404) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634004080183119200394) (lf 1117004866230616140) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007267) (lf 7305604282303086018568) (lf 2007267) (lf 2007267)) (lf 1035927979182309430))) (node (node (node (lf 113261375733894) (lf 6641530511643681980440) (lf 113261375733894) (lf 113261375733894)) (node (lf 93696104703966975552176150) (lf 8043699250522946633782) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526426882073) (lf 1130534357481406472) (lf 66526426882073) (lf 66526426882073)) (node (lf 3514795) (lf 7453250294686092181516) (lf 3514795) (lf 3514795))) (node (node (lf 87971199107208) (lf 774704902110019612) (lf 87971199107208) (lf 87971199107208)) (node (lf 12819316910) (lf 1026922978078392378) (lf 12819316910) (lf 12819316910)) (node (lf 1859683) (lf 137999447359520) (lf 1859683) (lf 1859683)) (node (lf 3539277) (lf 7453250300183650320406) (lf 3539277) (lf 3539277))) (node (node (lf 11611185285) (lf 8043618180232095678508) (lf 11611185285) (lf 11611185285)) (node (lf 127007486173379) (lf 125352782102592) (lf 127007486173379) (lf 127007486173379)) (node (lf 9224444022773874507946) (lf 138001460822078) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 837753102903230488) (lf 8781532978078582079530) (lf 837753102903230488) (lf 837753102903230488))) (node (node (lf 95119232770189) (lf 1026919677798383668) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 8855419057754612645974) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007253) (lf 7010591485112017682440) (lf 2007253) (lf 2007253)) (lf 109960223064128)))) (node (node (node (node (lf 1204363) (lf 109960223506504) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 9150548929844295155764) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 1117012562812010586) (lf 14698586323) (lf 14698586323)) (node (lf 8121032761) (lf 8781541966586139164680) (lf 8121032761) (lf 8121032761))) (node (node (lf 29139004497941) (lf 819738699360550936) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 8634103147273783115830) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 137999044263956) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 82469277843476) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 1008892084880932892) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 954875276826345536) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727093284) (lf 1130507971215212582) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3514795) (lf 7305658335394219212826) (lf 3514795) (lf 3514795))) (node (node (lf 8486322024707295297670) (lf 7896161321232462676012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 9150611991234194735176) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192090799) (lf 138003608305758) (lf 132507192090799) (lf 132507192090799)) (node (lf 1116978478823964700) (lf 891817186803892286) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1122439) (lf 1008926172627337306) (lf 1122439) (lf 1122439)) (node (lf 12550840499) (lf 1080962875072053300) (lf 12550840499) (lf 12550840499)) (node (lf 134155184283858) (lf 1117018060370149476) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007261) (lf 891789696731086860) (lf 2007261) (lf 2007261))) (node (node (lf 963870386017198214) (lf 1026904284635594776) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1414162721943142426) (lf 981886979388473402) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832803997) (lf 1130507970141470742) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 999889283538255892) (lf 3424565) (lf 3424565))) (node (node (lf 35736342732825) (lf 981870489130188828) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840311491) (lf 1080980466318344256) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 138000118513706) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3441003) (lf 882795693897973796) (lf 3441003) (lf 3441003))) (node (node (lf 101166882259080) (lf 9150620983040286703660) (lf 101166882259080) (lf 101166882259080)) (node (lf 1663051) (lf 8412724216084984234060) (lf 1663051) (lf 1663051)) (node (lf 132507124990128) (lf 74772159561736) (lf 132507124990128) (lf 132507124990128)) (node (lf 963869285364187188) (lf 999907975236354118) (lf 963869285364187188) (lf 963869285364187188)))) (node (node (node (lf 112710479093893) (lf 1053968765970890854) (lf 112710479093893) (lf 112710479093893)) (node (lf 1098981675520925874) (lf 981884780365217846) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1108007568553951382) (lf 1103473177297993736) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991297) (lf 8781343810401557757964) (lf 991297) (lf 991297))) (node (node (lf 48929945329673) (lf 963853891597418520) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058205) (lf 9150539925943575281722) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 137999044706330) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 5906235412) (lf 3375425) (lf 3375425))) (node (node (lf 11476983971) (lf 8043591158634331406380) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 1117012562409111616) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076604459) (lf 138001057972280) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473785) (lf 999890383050309670) (lf 3473785) (lf 3473785))) (node (node (lf 26941055131685) (lf 837768491032854580) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 9150593983432754987092) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 7305649318299359805448) (lf 2023651) (lf 2023651)) (lf 100064887291958))) (node (node (node (lf 663565) (lf 702645113209454616) (lf 663565) (lf 663565)) (node (lf 9076653869361651925142) (lf 9150503894947532996662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 1130488178260787212) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178773) (lf 7010591487311040937996) (lf 3178773) (lf 3178773))) (node (node (lf 101165808427144) (lf 810733699129049116) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738356228129) (lf 8855491099955487916090) (lf 35738356228129) (lf 35738356228129)) (node (lf 7181492323) (lf 1130534359092019232) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 828744801788035094) (lf 3424597) (lf 3424597))) (node (node (lf 15369281669) (lf 918828887084367916) (lf 15369281669) (lf 15369281669)) (node (lf 8486430125394151096454) (lf 126452293746752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726061) (lf 1130514570432561222) (lf 15906726061) (lf 15906726061)) (node (lf 954846692946640920) (lf 855780692129726512) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 6936768500368374268044) (lf 1116991671687970868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097415308) (lf 1026938371241181270) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121147479) (lf 7305766411889671651336) (lf 8121147479) (lf 8121147479)) (lf 117657073008704)))) (node (node (node (node (lf 1597587) (lf 1035940073810214988) (lf 1597587) (lf 1597587)) (node (lf 7583834161) (lf 8412724202890844700724) (lf 7583834161) (lf 7583834161)) (node (lf 14430134467) (lf 1026943868799320160) (lf 14430134467) (lf 14430134467)) (node (lf 16712122612) (lf 999873890375893000) (lf 16712122612) (lf 16712122612))) (node (node (lf 46732801122309) (lf 8855256894083166552088) (lf 46732801122309) (lf 46732801122309)) (node (lf 16711622839) (lf 8855473083357955145782) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 134701985955860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309863) (lf 84668301131796) (lf 3309863) (lf 3309863))) (node (node (lf 1279038238836817932) (lf 1080949679992602652) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235375299) (lf 1026932871938015296) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 137999850012710) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457381) (lf 7305766421785276301338) (lf 3457381) (lf 3457381))) (node (node (lf 12416589991) (lf 9150548925446248644652) (lf 12416589991) (lf 12416589991)) (node (lf 57729259970569) (lf 1035937873914544200) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080995317913796782) (lf 6789032397843495747592) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 94567328645164) (lf 999903577189843006) (lf 94567328645164) (lf 94567328645164)))) (node (node (node (lf 1122313) (lf 1053962168901124186) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 7822257256844736544822) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 1080990362862747750) (lf 1761367) (lf 1761367)) (node (lf 1810621) (lf 999876089398591500) (lf 1810621) (lf 1810621))) (node (node (lf 13745439023113) (lf 1116976278525181976) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276699) (lf 1053944574500143162) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 137998776270870) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359031) (lf 101160975794196) (lf 3359031) (lf 3359031))) (node (node (lf 10805805208) (lf 9150611967044938924060) (lf 10805805208) (lf 10805805208)) (node (lf 125908377215173) (lf 1008923970718318656) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454243941) (lf 1130504673351368752) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244399) (lf 7305676356389798494246) (lf 3244399) (lf 3244399))) (node (node (lf 1342130966025822242) (lf 1053936879261270060) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 120410416455883) (lf 8486529206778466173004) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 6789077433839769534472) (lf 974931) (lf 974931)) (node (lf 1116991672963498036) (lf 111056580640842) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 918828891447050372) (lf 1080992562758418538) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 1053942375476887606) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1130504670667014152) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 7010501415318493364236) (lf 3187075) (lf 3187075))) (node (node (lf 48932092846089) (lf 1026904286380720152) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738356244535) (lf 8265123232001670463546) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288977) (lf 1130534358689366042) (lf 6510288977) (lf 6510288977)) (node (lf 3293511) (lf 5903651740395191353366) (lf 3293511) (lf 3293511))) (node (node (lf 1351717) (lf 6863008545114027376684) (lf 1351717) (lf 1351717)) (node (lf 1468229558448218178) (lf 1053965465221333056) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 13355938164155175485482) (lf 1130534360702631992) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3219847) (lf 7010591503803715354666) (lf 3219847) (lf 3219847))) (node (node (lf 1351106279510458404) (lf 9150422829054728552500) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388872717) (lf 1026937271729553492) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 7453232278088559411208) (lf 2056403) (lf 2056403)) (lf 981886982408585274))) (node (node (node (lf 401441) (lf 7822194189957278826520) (lf 401441) (lf 401441)) (node (lf 1515577) (lf 954863185017077814) (lf 1515577) (lf 1515577)) (node (lf 53332287234073) (lf 1130496974353940492) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293463) (lf 855760900920426508) (lf 3293463) (lf 3293463))) (node (node (lf 1270064574820999186) (lf 6863008536317934354460) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 35737953509409) (lf 1116994970625966138) (lf 35737953509409) (lf 35737953509409)) (node (lf 15369789603) (lf 1130504672546062372) (lf 15369789603) (lf 15369789603)) (node (lf 3359063) (lf 882787995705966614) (lf 3359063) (lf 3359063))) (node (node (lf 8412526040113556504708) (lf 1008900880973955116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 1117024657037197376) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 138001997692998) (lf 15906676941) (lf 15906676941)) (node (lf 1026904287253135384) (lf 891813888269008952) (lf 1026904287253135384) (lf 1026904287253135384))) (node (node (lf 8707709974640019669132) (lf 8412616116499787612212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 1080981566769725526) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 855758702970912776) (lf 8523800631) (lf 8523800631)) (lf 126453166161984))))) (node (node (node (node (node (lf 1204357) (lf 9329164352) (lf 1204357) (lf 1204357)) (node (lf 16040468655) (lf 8412634130898297126964) (lf 16040468655) (lf 16040468655)) (node (lf 12396716473473078755400) (lf 8634112174264247173210) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16712130775) (lf 882780299661443080) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 6862999526919656341528) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023607) (lf 8486484158687564480566) (lf 66524816023607) (lf 66524816023607)) (node (lf 1558297154224275482) (lf 1130512367516958732) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293467) (lf 909804096448970764) (lf 3293467) (lf 3293467))) (node (node (lf 837755303000948874) (lf 837755296893321244) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4765294659) (lf 1008916274136809536) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 1130525563267301412) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391835) (lf 82469278318614) (lf 3391835) (lf 3391835))) (node (node (lf 161635054829607) (lf 1116987273641459756) (lf 161635054829607) (lf 161635054829607)) (node (lf 48933703852103) (lf 9150539933640156676168) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856929895) (lf 1130534361910591562) (lf 62129856929895) (lf 62129856929895)) (node (lf 819740903148535836) (lf 1071957873766760504) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 4630814725) (lf 1117009265149542484) (lf 4630814725) (lf 4630814725)) (node (lf 131953275027628) (lf 1026919679543509044) (lf 131953275027628) (lf 131953275027628)) (node (lf 46734814781461) (lf 1117015861346893920) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056427) (lf 738667307118788620) (lf 2056427) (lf 2056427))) (node (node (lf 1252047979033059346) (lf 837753102030815256) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 16711622809) (lf 9150666024534118629430) (lf 16711622809) (lf 16711622809)) (node (lf 14832853205) (lf 16844980244) (lf 14832853205) (lf 14832853205)) (node (lf 3375405) (lf 87966299193364) (lf 3375405) (lf 3375405))) (node (node (lf 846764701413228684) (lf 8265060165114212745244) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 55531042054213) (lf 112158642372672) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 1130500274902138922) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457383) (lf 7010555471708161441828) (lf 3457383) (lf 3457383))) (node (node (lf 12416491657) (lf 981879285223211052) (lf 12416491657) (lf 12416491657)) (node (lf 99135754527527676485877828) (lf 9150539935839179931724) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856913489) (lf 630578719991365640) (lf 62129856913489) (lf 62129856913489)) (node (lf 1116987274916986924) (lf 107758045757508) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1269899) (lf 1080987065200279648) (lf 1269899) (lf 1269899)) (node (lf 31339638464533) (lf 8633913996089433210934) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1103458883646619656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438225983) (lf 6493929530858903093260) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48930482233367) (lf 9150485864056349065240) (lf 48930482233367) (lf 48930482233367)) (node (lf 9224227824150619963546) (lf 9150485882748046737466) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025195735) (lf 1130494776270176282) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359035) (lf 909834881834975252) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 1053928083168247836) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 1117010363385823296) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642341) (lf 138000521166896) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424627) (lf 7010591501604692099110) (lf 3424627) (lf 3424627))) (node (node (lf 129205167022243) (lf 7822239241346715402292) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314800843) (lf 1035940072937799756) (lf 129207314800843) (lf 129207314800843)) (node (lf 1666396739890462770) (lf 8191029983444245594120) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 918834388870463542))) (node (node (node (lf 1433735) (lf 136348502573176) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 900819989488533558) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 137997836746760) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293443) (lf 8781397853597086302220) (lf 3293443) (lf 3293443))) (node (node (lf 101715631349911) (lf 1080947481909264408) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911309487) (lf 1008908579568877626) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709958095008) (lf 1130504672277626912) (lf 123709958095008) (lf 123709958095008)) (node (lf 3440973) (lf 6493992586751244533782) (lf 3440973) (lf 3440973))) (node (node (lf 15369281699) (lf 819749698637578284) (lf 15369281699) (lf 15369281699)) (node (lf 118211393167559) (lf 1053967664244621376) (lf 118211393167559) (lf 118211393167559)) (node (lf 9224444023324234498218) (lf 138001460625470) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 810731505138958360) (lf 855777393594843178) (lf 810731505138958360) (lf 810731505138958360))) (node (node (lf 103915728511147) (lf 963869282075672628) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 9150666041026793046100) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 6789194527430081380360) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1080966174479351866)))) (node (node (node (node (lf 1204359) (lf 1008916276754251848) (lf 1204359) (lf 1204359)) (node (lf 12819226791) (lf 8412670159695316156468) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 9150639022727563657306) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 891787498916200456) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 9150395792063801491480) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119897) (lf 8412724203990356328502) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733439179) (lf 1130525561656688652) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490077) (lf 828744798566531092) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 954848888547180572) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1080973869248479296) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339076) (lf 1130496976098770982) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3293535) (lf 7010483408616565243930) (lf 3293535) (lf 3293535))) (node (node (lf 15503581351) (lf 8043699245025388494892) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 9150566955237920948296) (lf 48933166964745) (lf 48933166964745)) (node (lf 1648379043718709350) (lf 138004682096720) (lf 1648379043718709350) (lf 1648379043718709350)) (node (lf 954848892238331932) (lf 882809987549134910) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 11074117765) (lf 1080981567642140758) (lf 11074117765) (lf 11074117765)) (node (lf 3959873587) (lf 9150639001836842729524) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 9150639028225121796196) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056413) (lf 828739301008375820) (lf 2056413) (lf 2056413))) (node (node (lf 819738705199775878) (lf 963853888912883736) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1414164371814629418) (lf 918836583665762362) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305037) (lf 1130496975025029142) (lf 15101305037) (lf 15101305037)) (node (lf 3522861) (lf 891802890870751252) (lf 3522861) (lf 3522861))) (node (node (lf 990895282853224588) (lf 954848891365916700) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117111478853827) (lf 1026937269984591936) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805189808295) (lf 1130512369530224682) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342697) (lf 7305793448880598712356) (lf 3342697) (lf 3342697))) (node (node (lf 96768164659336) (lf 1026915281496997932) (lf 96768164659336) (lf 96768164659336)) (node (lf 110514207752328) (lf 963882478899740748) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584161841) (lf 828737101985120264) (lf 7584161841) (lf 7584161841)) (node (lf 900818890580885556) (lf 8781560015069509140550) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 3020005381) (lf 1053967666459263076) (lf 3020005381) (lf 3020005381)) (node (lf 1387139475112755220) (lf 918834384642506806) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122609976533143) (lf 1130488177992351752) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040449) (lf 6272586616372495335436) (lf 1040449) (lf 1040449))) (node (node (lf 18143619751945) (lf 9150539907251877609496) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107373) (lf 8633995063081749282874) (lf 12685107373) (lf 12685107373)) (node (lf 123160269373646) (lf 1130507970409906202) (lf 123160269373646) (lf 123160269373646)) (node (lf 3506491) (lf 108857020432404) (lf 3506491) (lf 3506491))) (node (node (lf 11476967587) (lf 810742495222071340) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 1035947767908483136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196222757368004680) (lf 1130507972423172152) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408249) (lf 8191246172719034187814) (lf 3408249) (lf 3408249))) (node (node (lf 8633913990596238000266) (lf 8855256909476329340980) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058124478226456714) (lf 963886876946251860) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2007251) (lf 6789122469836043321352) (lf 2007251) (lf 2007251)) (lf 1053942377691824182))) (node (node (node (lf 106505) (lf 6715317487938654404632) (lf 106505) (lf 106505)) (node (lf 105015777091735) (lf 8265060179407863906358) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 134699569807372) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 765688909446594572) (lf 3547567) (lf 3547567))) (node (node (lf 101165808427158) (lf 7822194192156302082076) (lf 101165808427158) (lf 101165808427158)) (node (lf 12819284142) (lf 8634112156672061128762) (lf 12819284142) (lf 12819284142)) (node (lf 6913040483) (lf 134700912541728) (lf 6913040483) (lf 6913040483)) (node (lf 3211601) (lf 6789194535126662774806) (lf 3211601) (lf 3211601))) (node (node (lf 15369347237) (lf 8633913990591875072044) (lf 15369347237) (lf 15369347237)) (node (lf 127008023044291) (lf 1053968763756265536) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177963) (lf 1130534361105285182) (lf 16175177963) (lf 16175177963)) (node (lf 83572212367384) (lf 7453376411968333201450) (lf 83572212367384) (lf 83572212367384))) (node (node (lf 103915460059277) (lf 1035926877187342388) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062962225558880396) (lf 981902374967394390) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007221) (lf 828737104132898824) (lf 2007221) (lf 2007221)) (lf 109960491499584)))) (node (node (node (node (lf 1335435) (lf 963882479772155980) (lf 1335435) (lf 1335435)) (node (lf 4362477613) (lf 8486484157588052852788) (lf 4362477613) (lf 4362477613)) (node (lf 14295916739) (lf 8486529217773582450784) (lf 14295916739) (lf 14295916739)) (node (lf 8120901689) (lf 909801896888844296) (lf 8120901689) (lf 8120901689))) (node (node (lf 46731190542357) (lf 7379517368183718068248) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107974297) (lf 9150611981338590085174) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245001371) (lf 137999446966292) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 720660604922314772) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 1026906483658850332) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 963882476215304256) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260036) (lf 1130512369261789222) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375461) (lf 8191102050933888303130) (lf 3375461) (lf 3375461))) (node (node (lf 11879637157) (lf 8412670155297269645356) (lf 11879637157) (lf 11879637157)) (node (lf 44535120437257) (lf 1026930674659786824) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058063) (lf 1130534363252768862) (lf 132507192058063) (lf 132507192058063)) (node (lf 85771236130844) (lf 909831584239665214) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 1237127) (lf 1026940571136852058) (lf 1237127) (lf 1237127)) (node (lf 12148170915) (lf 1116991672091082804) (lf 12148170915) (lf 12148170915)) (node (lf 134154714497220) (lf 8855491124144743727206) (lf 134154714497220) (lf 134154714497220)) (node (lf 2007229) (lf 909804095509004300) (lf 2007229) (lf 2007229))) (node (node (lf 963870385950048390) (lf 1035911484024553496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105016045559979) (lf 1008908577555349562) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832738461) (lf 1130512368188047382) (lf 14832738461) (lf 14832738461)) (node (lf 3473717) (lf 91264834125844) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293661) (lf 8486511165991677591580) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 1117009263874179136) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108012517094375590) (lf 1130525563669954602) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457387) (lf 8781532974780047196196) (lf 3457387) (lf 3457387))) (node (node (lf 1400875) (lf 1035922480751755308) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 8634085144969901506636) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507124990128) (lf 74772696432648) (lf 132507124990128) (lf 132507124990128)) (node (lf 1026919680147488820) (lf 108858631192646) (lf 1026919680147488820) (lf 1026919680147488820)))) (node (node (node (lf 112711552966797) (lf 1080990363735162982) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098979476296319140) (lf 1008906378532094006) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108003719927611542) (lf 1130494775062216712) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 925793) (lf 7010483400919983849484) (lf 925793) (lf 925793))) (node (node (lf 48932092846101) (lf 8855419023669752184856) (lf 48932092846101) (lf 48932092846101)) (node (lf 12684992669) (lf 954865384040333370) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018385) (lf 137999044771866) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 6979977236) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 8264952087519248678956) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 119855223881792) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098570) (lf 138001058037816) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506553) (lf 8781650069469870669862) (lf 3506553) (lf 3506553))) (node (node (lf 26941055131661) (lf 7896044232040197341236) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 1008922873220038740) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 6272640657369000624136) (lf 2023635) (lf 2023635)) (lf 102263910039610))) (node (node (node (lf 270345) (lf 6641602569237720039448) (lf 270345) (lf 270345)) (node (lf 9076626847213796245654) (lf 918834387998048310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972287513) (lf 1130491476795719692) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162391) (lf 828739303156154380) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 7527082315773431414812) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 9150639005135377612858) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 1130494776941264932) (lf 15504023779) (lf 15504023779)) (node (lf 3473749) (lf 855766398478565398) (lf 3473749) (lf 3473749))) (node (node (lf 125906229502117) (lf 954857684640202796) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 1080992560946430016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177957) (lf 138001997496390) (lf 16175177957) (lf 16175177957)) (node (lf 954846693215076376) (lf 7305766438277950718008) (lf 954846693215076376) (lf 954846693215076376))) (node (node (lf 8707709976289488486564) (lf 98964502741044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 9150621006130030886998) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 7453340364479616499720) (lf 8121147447) (lf 8121147447)) (lf 119856096297024)))) (node (node (node (node (lf 1597603) (lf 1080976070084001868) (lf 1597603) (lf 1597603)) (node (lf 11879702701) (lf 8486511179185817124916) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 1035951068054077536) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437688) (lf 74773770731528) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 83417800140907063963435012) (lf 9150404799263056248856) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136901614297241) (lf 1035927978309894198) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029609626) (lf 138000520839188) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326247) (lf 1071941381091704852) (lf 3326247) (lf 3326247))) (node (node (lf 1279039888305586188) (lf 1116978477548437532) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1613893) (lf 1035940071326974016) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 137999850078246) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3506533) (lf 7453376403172240179226) (lf 3506533) (lf 3506533))) (node (node (lf 11879637129) (lf 963864886713696300) (lf 11879637129) (lf 11879637129)) (node (lf 57730333810761) (lf 9150639012831959007304) (lf 57730333810761) (lf 57730333810761)) (node (lf 8855513644349823500462) (lf 7010393326728413020168) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 963864887586111532) (lf 8781650082664010203198) (lf 963864887586111532) (lf 963864887586111532)))) (node (node (node (lf 10268778629) (lf 1080983766665396314) (lf 10268778629) (lf 10268778629)) (node (lf 12282388627) (lf 7896044233139708969014) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 1117019159881777254) (lf 52232775721031) (lf 52232775721031)) (node (lf 1126034063100707004) (lf 76972793430028) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 31337759301653) (lf 83571339952152) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015911211163) (lf 1080966172667019322) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 1130525562327777302) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408183) (lf 101162049536020) (lf 3408183) (lf 3408183))) (node (node (lf 123156108116120) (lf 1026906485403975708) (lf 123156108116120) (lf 123156108116120)) (node (lf 117111478853765) (lf 1026938369496236096) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755045) (lf 1130507971886301232) (lf 66527500755045) (lf 66527500755045)) (node (lf 3285391) (lf 7453250308979743342630) (lf 3285391) (lf 3285391))) (node (node (lf 102816082665643) (lf 1080958477025542188) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509478091) (lf 8634103159368411021388) (lf 129206509478091) (lf 129206509478091)) (node (lf 974899) (lf 7010438362724686807048) (lf 974899) (lf 974899)) (node (lf 98965375664180) (lf 8781650089261079969866) (lf 98965375664180) (lf 98965375664180)))) (node (node (node (lf 918828892453707914) (lf 1117021359777448042) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 34638441930791) (lf 1080963973643763766) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106603593) (lf 1103486371437723656) (lf 48934106603593) (lf 48934106603593)) (node (lf 3219847) (lf 7231862344203410636812) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107210772) (lf 9150620972045170425880) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 69823350956091) (lf 8486484160886587736122) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332287299617) (lf 1130493677161185312) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457353) (lf 7010456384819777716246) (lf 3457353) (lf 3457353))) (node (node (lf 55528894341157) (lf 819749694476828716) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468229559387750471) (lf 1080987063388209216) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 131407546245347) (lf 1130511271360757822) (lf 131407546245347) (lf 131407546245347)) (node (lf 3416479) (lf 828755795830571050) (lf 3416479) (lf 3416479))) (node (node (lf 1351106279510458380) (lf 837768495193604148) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061920104516) (lf 9150621005030519259220) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056371) (lf 8781397851398063046664) (lf 2056371) (lf 2056371)) (lf 981886982677020730))) (node (node (node (lf 663585) (lf 7895981166252251250712) (lf 663585) (lf 663585)) (node (lf 35737953558581) (lf 8043744286519220420662) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426767385) (lf 1103478675124649996) (lf 66526426767385) (lf 66526426767385)) (node (lf 3408153) (lf 7453367388276404027404) (lf 3408153) (lf 3408153))) (node (node (lf 102814874558611) (lf 819740898383806492) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543137) (lf 918844280247222336) (lf 4362543137) (lf 4362543137)) (node (lf 15772475619) (lf 1130507971080994852) (lf 15772475619) (lf 15772475619)) (node (lf 3408215) (lf 882787996242837526) (lf 3408215) (lf 3408215))) (node (node (lf 1368103) (lf 1026915279751872556) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 131949851967552) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 1130534361642156102) (lf 15906676909) (lf 15906676909)) (node (lf 1080947482781679640) (lf 909828286778523704) (lf 1080947482781679640) (lf 1080947482781679640))) (node (node (lf 8707709976289488437388) (lf 9150485879449511854132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 1117010363788755030) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 8781505937789120135176) (lf 7986798679) (lf 7986798679)) (lf 128652189450304))))))
set_option maxRecDepth 524288 in
private def p27516 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x51e33286c5028e16ac334c0811a6516ae31586270437012410581cd03a20bc40b18668828f051c227903f20ce1994362821b0b5615548378cc7136e3482837c14d1a8206f434b90498eba1a824dbd0670d8a19940a385ab0aaa18a431385db0ba6120c2998c068437086c227903f0b5615542c7873d0cc21a644db8d411a4126de31685b50c52189c6068d410906331a2d5c6270c52400c822444f87fa113a0a3c6650d8a18b42ed85d30a76051c2d5821b0b6a25063158627212230da2d5d03f0cca16ac395c08119a916ae3168147136e1cac36285d30bb614ec83386650b6e16ac8229083008a18a4313894100ae41241e75045810236022d5c6270aaa16ac61b49b78d8a174c2ed853b20ce18b42db89b18c4e26c44db85892101051e3159075028d4016022802900b1351e315862715e6162457749418c5618a46048af101f2250269ac0370c6218bc5cc804301ca04aa5ccc6310c5e00a40964147a0ce34bc0a386c50ba6176c29d86650c5a16dc69985ad17320e1c69a49b380e631f20a3c1470e571994040807319191a5669c8d350c3234a2334c26f035907b634e87110db9051e022837d0d8a174c2ed853b20ce19943148081028e07b468e8d771a821a7433486dd06ba0d7c185843d1b0219761fc84d283db00dc3158d331a3a35dc10582f100da09741fc81871b021a7418586690dba0d720a3c081008a18ac313865d03da26cc6998d1d041606140a381d083db011431586271a6e082c0e6904503da06b232ec37d1a8e34846a090450d2a35646c98d950cba18642d4872b0aa1351e2ee85d30b9626cc6a08d17208a348c30f8d1f08a2344c30c843f17ed35060a68184936702041be86950d3a1974334872b0dba26cc8228d511af235f430c85a90aa126ce1be835f087e3622332c6c520ce344484380450cca00dc81f90711996349c0a689b30052351403f8ce501ca010c1be90051a92422c0c2869d0cd21b748378d4106be10fc6a3506f9a22422c31486270bb6174c8018d430a6615542418c06a00b40fc01b85df20de1b74334869d211a061412e8529015e02d48028d40a0df42141fe83f91a82350c294830b06b926ce82281b28ccb421c3628d11196241c4693814d1366316c03b8ce520ba41bc665818301121a6c332867b014a02f464f49b38d8a419c838908f1a22349c0a686310c5a18ac2ed85d3034e16d42998d4b03ee14940c286990cc21cf46a285a71366163c848c1b915e1423e31585df0ba609dc175444f8c52113a846c62b0c4e060c82081471a4e082c0e8506f8c5641ba227c44f09a5422e2928d4aa113176c2e98532a10f351403a8c80a07f011c81f50858c52134c21e844f1a8e35041c3852906bd420e2d685a91b19420631389b3137216344df507fa00635ea83ec74b0cf141ee3138b7f16ee16345b85079810201e463346c5841e415a149c247017e0a4c05286c50eb619da83bc62b0c4e05540e8507584160bb2839c1f720e3082c82b506f84ba0baa82ec12120b941263159048a0db18c4316862b0c4e07ec0ff80490416053c0e8506b8c5641a610282eca0cf18ac176820520cb35340408d8ea09f413c67a5063a0b218ac2ef85d320c309dc82fc20f05d94176315862920b7011c08550598c560baa82bc62b05d941560c1867b0e7e1a6a829c7610e8541463158627208f0124823504f80fe363a7fac04b1fe9413633e814d0306412e334869ca09301ac17647338ebe1cca81fc62b0c5240fa823c20b03994116315826f05d5410e023903ea08305340c1503f8116043281ecd7f2006361a81dc62b0c5240e6023810ca06f0ff4269503587fa138a361c62b04260bb2219c5ed067212cc219466f8cde1b0a813d0270d8d19b63368756a06702ac13b503181f20462359c75f0d6540b62f7902ca05f17fc1ac8444a05b08cc12a502b8bd2104c21a42a585a20a9235ec7610d790a962f48235054a0952814c5ed082612d421a50278ec21ac2812c5ed046a0952811c40d08594086051826a8e8f1d1c2e3470d8d161bd63a986f48e0b17a430f46818cda1a02338c6710e0a1212367c70d0e2a1b3a80fc6f1203b1d84382501b8bd2187237ec7610df91ad63a986b4a033006c00e8506a02f056410681caa02b180c23380a3088d404e10581c8a02308240e5500f8ae612a41e283eaa01b117c805c40b08554026003801d0699401e1628fff0092053c10581ca83d7053c0f581c8a00b113c22680929fc30c547f0500380960fdc18a83d2a003400470c83891c1d40067fe8e1b071a3832164c62b059e0b227ffc62b05913ff61cf83871c253fee166823504a53fe60328069004105460a881530bcd114e305845300760fdc1ba4ff780760fdc1b94ff587f20f4a7f9c03b0c3a1814303837a9fe3039409e4fef8b6616ec7f6c207080201b27f5c4af07e13fa62ea85e108a9188e3028622827f039409f4fe7895e0fd27f2c989059e2b0a312c5e90c493f8e313862b15f13f8602583f70795116622c85d708a53f7e632848318d105ee2f781730a3d05a60bd816900413f762c085dd0b9e3f6e25b82d70c7d3f6625b863e9faf05540e44fd58e9e1c663af87189fa712bc31f4fd1876e12227e7c09102113f3620b841900413f2e11782dd055d3e7e7cf8f930a523d2a7e4c155041206527e3c4bb081e12121d3c359074d) (q (ReplayFast.packedGroup 6 0xbc2132c6310b96177c2e986270c563f8c4b78225043e2bd455e905704ca40fc33a8275148e0b8465a8d4f04c609fc68a89db032e094a33ac62b0c4e2bd47f185cb0bbe176c2e9862d033a068c13d8519148e2ba41708d6d0a7a2bbc17ec5330a6e0ffc2d042659fc6172c2ed862d0c4e18ac66782e1148e09940d1829d19b6146457b854715d1099666782651999051e34c9040813f027c0a342b385c2291a132cfe30c62172c2ef85d30c4e18ac1708a4704e6065c129861f13b60a3457b41479fc6189c315864f1579027e63c809e821708b4124409f828e19d4667903f0566027c69f810b034633fc3279050821719d40a38ccf207e0acc3278d0a813f051c33a8ccf207e32d40e9875b1a56042c36387610d6207540eb8c851942021404f822d049209f468582fd20ba33a20a3c67502161b2c3a986c103a609741178147207e416465a875b1a5628a468a8a2f1a9e09945124a2f8332067467f81d51a7d28a612e905903a61d6c695903f196a098c6a78a2903aa076469f8c850352318482e807719d11d6e02386270c561d6a514cd4f19fe069c0d18a28944b097482c8d1504d2289467f819b032e28a663080791a7d28962ef86310b9609f40ae825304ba41642e986271942091c4f8828705e3187c517414784ba19d43158ccf028e0bc233ac6271a2e19d23adc1cf0e57006c81d46758cea0b6c2ef85d30c4e28a416f8a250e5640fc3ad4a298cea0b6c159903f0e552896313906d053a426a085c5df0ba6189c08582db0cea0ad4117822d0e5640fc15982df144a28a40cc827b14b928a681f86310b96177c2e9862704ea09544e64a258c62172c2ef862713e2297414a82528e57074c313862b199201240e682010cef1cac665467585b619dc6b88d2d05be289451486750346313c03c8cca945333342e585d30c4e187c66d8b790c32335a512c6310b96177c2ed85d30c5a189c662905104a641b413981910c3e336c28c8fdf144a28a429f8a2e9fbf189c7ef506d8c4e2972828c5cb0bb618b4313851914ba0a544f88fdf82be2d9a696c5cb0bb618b43138aa51fbe331482882951a59414631885cb0bbe176c316862704a634b27efc2db0bbe174c3138fdf04e633340cb8ccb05e62dea7efc6270c5a068c6658b7b043216ec6204d718c4e345a696ca3102be146461846778c4e19dc68bc2e305ba2dea33bd03f05b60acc16f86769a1740fc2ef85d30c4e1d6a33bd03f0bbe174c31386770eb709d452e4677a07e0acc3138a5d0c4e0a743248b788567177c2e98627154a09d414e8b7b04631954621410b85620acc118822f045a027e0858c79013d19d60d481a719960754662409f83a6333c630903f196a325464290050242328467480bb207e32d465080a50cee19ec3ad873f0cea1a6c04f9041004a34540cd8cfe992b07640eb8cff034a34fa085cc79199e01dc674905d00de321204fc0470c5218ac650809f021e042a63cd057028f084c102814698e333242aa8cd298533f7c62749b18c5a189c20089418b76168239ec5370b49199636181468cc319843328c71022231d2332c11702263252330cc971986045463b4217845a085a32fc6551311061e0c38c7918f9163e31486271a62400c697421d80f201cc624418783b6075c67c41478d8a199484881470d8a423c3328187034e41e210bc249204e0ac20dec7610d8d061e0c382170cca1b1483386310c5a176c2e985b50a6606f468590710b5214940fb8cf9128226c20dec5db0b9618b428c81af212a18c410e81bd20e207dc2c785a90b0e34e40ea89b08b1f012c84081d503b634bc63e8d390a5200a4614805d0a1a0f9c69641bd8c6218b44db81bd20e626c210ec0350c52189c8018d85037a16a42929081185241b428680291ae20ea402141bd83a607548288d30830f1b1433282170ba6419c31486270bb60874801853b030e18b42da8d16830f1b142e985db0c4e18a48338665042e18ac175825d030e0874801853b029a410434b865f0d4206f431686270b6a426484682191afa14a461b421d8c5a189c2ed85d31a3216d4299908d1b09061e315818720ea34c20c3c62b05d6097483386290c4e176c2e990030a76415c1058d0f1a5e14a45b781870d32198439e821d0b1d418e3148627200635da68bc6290c4e346469190030b52345c2918c36843701f403c8c50842f086c849814d20ce155483186650c56189c175825d053a410434b865f0d4206f410b909b96f219245bd50998c4e2dbc83d858b16f54256315829b05d5424e33290932129425e0a48184a12b41443345093a0c61994318862d20e207dc0d3807918b142362d48525186d418e0a3906298f3075463c50858c4e2a94550858b1535086e83386c50cca41c468785550c5a189c2ed85d30b6a14cc69185a91882193c83d41478d8a18ac313821b028d26de68c85291ae9051e0a386c5136e421468c86c520ce189c3149003211942168338147136e18a43138525210a400c6c25085a0ce41be29485251af926de81f81470d8a419c4db8cc70a4a336a4dbd067136e051c362908520dd42460408d1c827f34d409f506f8aaa18a4313906f1a42113c846cd170a46348a842d067028e199429490850102421e6bb844f1b15414e2e390530e2d421683389b70aaa18a4313906f8906190460849b78cd219922d5c02f00b1) (ReplayFast.packedGroup 6 0x363c85082ad21462b845728d8b0aaa16346c08adf20060fe4603853a8fbb01ec037807907ce172c31485d30c5635146b38c8d2142081c15680450fba01b46b9819d1aaa187c6c68ae30c3236226b9c3ff210e18a42ed85d30c5634746b9853715bd345e17b8ab499af18a43138d169883310466b509d8a66302a849c2ad04ce2902606c6470a52302a604c6290c4e304c606858d1811301e84e8d80958b2b148438d332126359c60390a38c5218ac156864715c9424e6c7908787fe35da83bc4011b15342e27584ce980f18a4313862b1af634dc6cb9003055a342c6c1481987b2206256cc6290c562b9456e84bf15b1268669b83fd1a5d20e66b78d150c52176c2e986270c560d5c294853b107220ec6038adf181601b42c48201181234ac11081b91341418e156864515c935ce2938d8c879f012c1e74d47855a1f7a63dc04900d92bc66878aa118f50c161ab835b06be0c141858acf136e361a568cc85154234aa1f3c62b07ce01e403d8d6720d235124a0c62d0c4e2502567c6290c4e0f4e02583d2959b18ac6a38af08d8b18bc316804d07b20fc4313862b159e2b442c68acc87cf1b1403c806f00f6351485082ad191a01141f38ac52132418c56282db0972177c2e986270c5635dc6c09087211e347401d827b04ce424c52385551b1d2b161fe8d7687cf01bc03d8c8d008a01e46a290a1055a00f431485db0ba6189c315835720ee426439e90a31b1e14ec1e78d1d07ce14a46b983ad1589426601c9098a0ef1b141fc9076a1470d5c39e903b9b02363c2aa903aa14332345508d32a13f34ec5508c928e7b176c2e986270e7941de03d806f00f21b1483b8d811a8a32345508d711a6540ee1ab85db0ba6189c315903b1a39427602586290c4e0f4c0099099840601b284ac2f71579424e2ed85d30c4e081c2d290710a6d423e8438cbca11b0ff42008d7e928308444a0473d840e1cf283bc4011b1d41c61fe806ca0a318b4313862b0b5a16dc57d858d15e91b163629050a0cf34846cb85db0ba6189c3158d7b207714ec577c52915dd2a861008aa08d8b41c481d907720ce423403d86c51acd423615686270c52400c03d8d8f0c8e423403d86270c52400c6bb85231b1942362ed85d30c564232833d06700f201ec6b3906b1a89419e838903b20ee0ab483386470c56189c57c85d30c52400c2ed853b15e6161c57d862d0b65419e03d8d8e9b33149c6cc4d6fa0ce35ba83bd08f2126080483b509380f634ca847c07900de01ec6998d4515423232846c53115e542066c385db0ba618ac29d89b715e52b9e6c0862f0c56139c67584db15cd41fe2718144a0e341c48284d7387220e146b95071a0e2081c83bc07b00f23512839c4db0fc141c631486272076415e0259056a0db0fec036503b890640ea82bc3fb07a6004c036505180f6362a81ec62b0092189c10681d1003e18a41fd83d2a07701ec6c04d71855a189c3158d70997f32fc2418cb89fc7365c24186290c4e40f27efc6290c4e35846b590030906358a2c7c58f090634da638c09f18e233726b8c5550c862be2696c64f1821345e83f8d829a17155457047458ebe1d142e34c418c5218ac62082dd05c22b9266bc6290c5629545ab82e315690b9615682e4988318a43158a8d05be290261dcd3f04ce32c2610c089055a099c07d8a2f20fa1a1257bc2b315792ba610385a495430114313862b03d20732492c64912492a5610385b2810f021c0428cc7207e32b24b1c04912c50bf62ed85d30c4e0bf2517c089014928a615681ba944b18c431686270c5607fc0fe89db840207424b1c6270c56258a364c75f0d9127363248bfa8b57192c5bd41f1808a07c42d5421785be085a4b1c155041207423a8c7110ccd19b633686f88e0f1d7c38346f38cb6308234cc7530ea10bc6667903f196909963af86f2843f08b4125409f813e087c63c82f104ca1a64363cce900fa34fa34cc2651a7e41742a3c0731909099681f82650c42151c31885df0ba618b413d8275031a41dc0cc81f70d3109962a386310bbe174c3168699056609ec13a818d20ee0992159c6270c561b1c1598fe28c43189c31586208f4b16b457a46998c4e18ac34c896e8c431b1c55e45478c6218b43138049008a07ec3d242f1843e19da132c19903ed087e04f8c7904ca172c2ef85db0ba618b431382f1199e258c11286c7043e0b7c620854704e6065c0c88cdb0a3230ec29e8c308a8f172c2ed862d0c4e068c14e8cdb0a32310c2a38c30843f09941788ccf12c61b1c10f82250bbe174c4e6819104e6188466d49cd8c4e167484c8cdc92c70bc466782650c4e1a664de82df13050bc613285df0ba640fc178819d04f61a64363c6271a2e189c55282df14b91a661788d6d0c42189c32789bd044a19d632c8c408c43189c2ed85cb034618b428c819d0ba6260c5b38225043e2ddc29e82fd16dd0bc681f85df0ba609d413286270c4208944de896313060b7c1788cb48c43177c2e9827504ca172c2ed862d0c4e188452e8b7716f60b8c65a8d4f04c634540cb861f0a3235b45bc854716cd18862ef85d304ea0994313862105be0b7455246218bbe174c13a85cb0c4e32d417889630c4205bc30f8d6d152a2a8c2a38aa08c43189c6a786310b96177c2e98253139a0a343108aa285e3353c31885cb0bbe174c313826304fe0a1c68a819704a6))) (q (q (ReplayFast.packedGroup 6 0x13e2418cbf04ce3482011c2ad0c52189c31587c11482291c2418d8d0aaa0ee40448d251b2e42340a684d3087a029c33d86790e7e1d2c33186a50d0a00040dd80fb0046013c0e9810f00b2324a203c403060a177c2e9813f04f60f9c2ed86270a76101c6308d631a2a35846b78cb50a52155436d8a9a880f174c18285db0a76100c63885df027e09ec31582ad080e346465c8d87136e099c522440788060c1463885df0ba604fc13d84068e7b23f41708906880f0ab420385d30bb614ec313862b0e7a34943e4c55515ed1cf6313862b04ce32dc6608d8d15dd1a6e6b88d24880f174c2ed853b0c4e18ac5238a450aaa301a201c30518e2177c2e9813f04f60f9c3148c591a56343c6578d3b0112099c2018357080e0ff4269843d014e19ec39f869b034a33e42c7c1490305101e3148d370b1e191c54644039a76176c2e98d2f0a7636241b0c643153d0c162ef85d3027e09ec1f3862f0c5a081c182809f199e334c6278cc71952335401a826708060ffc036804506c235ca201ccc71952099c2e985dd2142334422d8cd9088619145424305840e177c2e9813f04f618bc314862d0c4e0c14201803b06ae0ffc2d2840720e2134c022836b07e21cf46b18d671ada32146b483d9073e202239ec62b0ddf0ab43e087eb05c21f5a203c2070bbe174c13d862f0c5218b4036804507e2101c6b18fdf1ace206464244078c52189c31582ad0f821f7c3f287d9197e0edc1338d188807177c2e9827b0c521774850845b0806101c6b18d151ac235ac65a8443090629fc36dc2630352353a203c5dd0ba6428422d862b055a310465f84071a3235d46c18267088628fa341ccad04be32ca203c5dd0ba6116c3158cbf090634846bd8267147e11046c944038bbe174c13d83e70c5218ac62b8c4d18c230a48494305840e177c2e9827b07ce18bc314862d0c4e31646958d311a1e32bc01a8267060a0ffc03680450f9e1f241b0c3f1076e1f1a182ccaf0c52174c2ee90a11a5e116c69b8443090629fa09fc62f06c21cf46388835027e0c142278cc306c21cf4638813f060a113c1ab84031ac63f7c6b785551ad633a431786290c4e139c6b384db1801100e227835718e20ab42018d7115ba335a201c44f06ae3f8c6cb862f08050c1641a8037014218bc2e585df0bb6174c31686270bba14ec3ee80e519e610f40a28ff109aa043c5cc8d3508a206941be84b9035214641d582730b6602bc00e8083086a0d4c1ea8305055a358c68a8d6f15ce359a182cae101f61a14341874b0eba1b6c3778305080e35f42d38d7e8fbb18bc31487dd1ac6358441c84831a1635aa3eec5d30bb614ec01b862b055a1f7468c8d751b0e14a456687e3153b088c03647dd8c5e18a468582ad0c4e18ac3ee855515f2191c83347dd8ba6176c29d8d7f1b2e120c3ee440389ce2a746c7413f8e7a0d843178835158a33cc20183fd06ce138c09f4403906a33cc072840309960512573cd6d20de15542d38c3695bf349412f8d5c958b0d8439e8ac5089e2b7c6b18d87055a190c8404adf8e7a0d8456284b91a7202841568adf15c340ec8474adf9ae201fc67a4ac588060d5c5628d631b06361c1568add8c8e2b9a562c62f09ce2b146b58d711b2d2b16314862709062b1454e8ce91ade136c2aa8c00953b18a431582ad21462b7426d8cf48fbb18a431582ad21461f7456f483587ce18a42ed85d30c4e18ac62b8c6118ca31b4156855515c230a4227853b15de318a39ec361006e0f9c3138207106a2a7439e85a500da113c00290731a8e313a839c03701ca33cc1b580429a8f0f9c314862b1852351c6304a9d906a0f9c2e985dd08020ffc54e9073189d2a761ff8401106a0f9c2e985dd20ee2a748398c68a0ef0f9c2e985dd20e6319254ec835153a0d82839c45119e5418e29b859c99e7039401b85df0ba602d40d48272953b10043178a9d1987039483f4a9d89060f9c314862b20c6318241ac83519aa01fc661483586c22a7439e844f106a33cc03f8d8a906b18bc22784e706ae081c01b862b106a3f7c24182ad1b0233ac839806c906b18bc22784e7040e00dc3149077055a359c67484db106a01b283bc207006e18a431587df00d92a761b084011a7242ac54e8cf300fe41da855cd8100fe33aa69ccd6700fe33a254ec4830c5218ac83149a187ce314403f8c6686c30f9c3148c591a62343c8568ce313422a7422784d31a5e10f41858d8906c21b7438881a50d3a425c67c4a9d87ce31646648d311a5634dc24185df0ba642aa4d0c3e718b234ec6878d2b0bbe176c2e9862d215e12e422789a10a7634cc6c481a904e634a42d98d3904be169c54e50af87ce3164072862f20fd42b61f38c59006e189c1038ce301ca42b439e85a500da001400a804306d602c2856cd31199234ac1f38c590bbe174c2008d37090642ae0d48ae499c734cc03f8ce2a15309741f38c41185206a485384831a42097c6ac50a79a32097c6a950a58906310217ec2fd0b394286200873ca10f10044a04d8d9b1a33026cccd431a4e15546a64d8d8aaa32ba6c4cd3b0a52343a6b9c62f0c5218b40238045009631d41f8881919a51996007806c87cf0f9c03b806f00f633b4646905d19a90f9e1f3866520d60f9a603cd251b3235fa572c27318811f766cc8d2487cf0f9c03c806f00f61f7431485db0ba6189c3158d451ace) (ReplayFast.packedGroup 6 0x1cc63b407180fa01c4640414792c60f9c62d8147210e1982261c36b08ad0be6011819f134104fe0cf8c608113067c63240238112008c33b40898046022469f80811acd03f610685a481130224011862d0b6e177c2e9906509aa03f413982f9098616b409f8d1c898718ac55f8b7f05c6297a09fc6210b5a16246aa825f14c503f6011808920ca13548488023011204fc07e862d0b6e419426a867b0c62172c2ef85db0ba641e407481a70a66420c30e8259055209ec227906f098519ee2ed85d30a66420c83d404f809e0b7c53b46478c4e18ac15687c889ab18b42db85db0ba634446a285331a9614942d386431879110e1f386270c56316463382ad0aaa1e9207ec089004603f46c38d830c8e361c6a18d190bb6174c316869a81fb04fc044802301fa19ec2218d210bb6174c31685b50a6636542d4852520f6130e56682df1879110e2ed85d30c5a1a1207ec3e70bbe174c6368d251b2e00d42418443188203a40d3825d04f634347f88149028a043c0c184d50d3a1c44343870f01fa130c041843d01611a6e2da85331b0a16a42928c3c8d0b16d429986290c4e120c3238c091822161c605467b9a9a352424186471a9a344431485db0ba6422c84e467983aa25b2334c5890b6e2afa331c64d124119861f386270c5631b462c8c510aaa0ab484a40898046189c3158089009208340e8801100da0ffc2ed85d30c5a189c2dd9062880f350c03e8cea8113008c04490451a850d860398c8885cb18a43158ab5158618bc6c184bd09ca2ada0a3c3e70c5218ac62c8c5b18a230a41568d168113008c0448d1d01023442044c023011218c4314862d027e0d8420084cf0cc2101c156814d0cc6074c0fb81470376069c350875d0da202046aa82f304be0b92331c029008a00d431785db0ba618b4313900500ba04ec1f58043075216ec29b859a828f053415686310c5a074c0fb81bb034e1a8c69e874b04be051a330c6290c6218bc31686270c5607ec1f88661055a198c6a28c8d03ae25bc4b683b712d5198e03a8081190119864d98d2686c3101c15683610cc2362a1b0c3610052011401a86310c5e174c31685dd0906110c07481a7008607dc02e83eb075211442718ad88cc302046a444078cd2349a1b0c6310c5e18a4316862b03f60fc41b082ad0cc2101c6a28d8b03ae120c4b646618c6218b40fd86290c563204647848312da061c0d384438bbe174c57244078c5218ac1ec896b1596075c2418d4886c318c431681fb0c52177c2e9862b1a4e31f469b8d3309060f644c78acb1766061c17181a704e629b209fc02301f703ec6a2807d19d903ee040807f19c9029e318862f02564012044c3e718ce020462d404f8c52189c3158a4714820edc51d40238c5e18b4313862b00460124550820103a2004409f804f199e334c6638cdd18ea0224838908919aa33641f88cdb07b2191c2928bc68113174c09f85db0a76013c66e8cc707ce313c6698ccf00462a8431785df0c5a06a41398ccd07e2097c33c404f804606dc0278ad100ea359a027c13f0c56008c3138049040207440088aa1036e177c2e9862d014e0d5c838808906c209ec84485b3009e361468c8d871b02335c2d385250c8e30f2027c62d0b6618bc1f880fb080e110c0278267181234742d38d228887198c842858d0b0e2aa2203cd2504ce18a46c7909f1fc60f6453643618046012431586270402074400880a720e2006c55086310c5e177c2e981a904e602bc072812d0cc242a420340a7827e008c2ef85db0ba614ec053827b0886346465c8d87136e099c1b044438c5a18bc55083f10112174c2ed853b036e110c33c867b195a09840d48d128cf718b431783f104ce32f46398cb707b21b1429482e3178d19e655081b70c4e198c33d8af10cf23472331c6290c4e198c543467b8c4e14a46bb8c870cf30f64539858d14ed198e54d83b714e1110e6c78075213d029e2e9813f0bb614ec31580230c4e012410081d10036004455081b70c6218bc2ef862d014e0fc404481a900da09cc05780b701ca132c0968661080e2b7c2218af11a3e347467084df124e0f64853444384be35446738d551aae14a426f8936880f18ac48288fd05be23fa053c13f0c56008c31380490402074405385d30bb614ec1f3862918ae31b46318c29181a31a209fc62b0046189c024820103a22a841f3862f0bbe174c31685dd07e2101c20083ff027e33646688ccf19a6313c6638cd518ea029c1ec827b1952116c133844314d504fe011840707fe1004316862f15420fc43158627009208040e881b707ce18a42e985dd027e31846b18d6715a235ac6b080a707b2120c65a845b08862eaa203c62b0c4e0124201c20103a2004463d413f8c4e008c02482010c56074455090a10112029c09f83059b0201d4644413fa142174c2ef827b154242946c58075191d03ee316862f07e218a43158cbf197a31cc1ec8acb17660b8c53640a7803600442ef85d30bba06a41398451016d02261f38c6700ea3122011c3e70bbe174c09f827b060a31c42018407004631846b18d151ade32d42aa86db01120d5c314862715123f7c1fe84d3087a413405340238bbe174c13d86290c4e18ac15680231a3232e46c3814d0112099c5258a470c8e16346c1818907fa134c34e843d0e2219f405340238bbe174c13d835700461a6c1338d711981)) (q (ReplayFast.packedGroup 6 0xf2a030c04500c10176022805c8a2f17ac28c42578bde095a12cc5ef04b10f3602583cc87a3012c1e844a38c4e159a0cac0390329074602481d0839301240e441cb8092072a0e6c049039912860248fd6839f01240e742c58c560b1221ac5ed08691276314849c893f189c2b5449b8c52127a227c6290941110e314849a86eb00ec1ba40b5806e02d205bc037016d010e01a804280b7011402d4059808a016202fc04500bd02ce01b80b2816300dc058443b8bd6145a21cc5eb0a3d10de2f5851a880f17ac28e43e78bda10ea1dcc5ed086d0dee2f6843886f3189c2b443778c4e15b21b9c6270ac909562f7825484b717bc12d42538bde094a165c62b05950b1e31582c6858718ac1614361808e3f3a084c0470211041e0238106865b18a4251430580760dda17ec03b06f10be601d837285ef0ed403e42f58c0a406a178c5ef1ff50b9618a8ff6852700e47e4426187ce3192123c3e718c508761f38c5c84370f9c63040af806e039c05741878a06008209fc037015d04a63a086aa824f15bc2dd410d825218f409340fb8c0e187204fc57d06760faa044c267145d021e01d837a810b133c268841b094101f68358022809f34b45a840259226193c49a40238046013c0128d4300fa0434675407d804a013c03e8d42804b008c027808520ba00942a38d3e804b0214011905d0bbe174c81f802504ea013c318862d0436021c4b181fb01f602240cd8187013e09840398c82813f18ac4af895d05be259a044c023207e013c012808520ba03dc2ef85d304ea027c07d862f0c5a34f4130808881f732c40398c72810f008c07b85df0ba640fc0128275013e021482e862f0c5a021c044c3f10111021602780fa804b013c01180251a860214086d05d06c10216011804f080e009681f86310b96177c2e9813f0342069c13d802501d209642e585d30c3a0aa2012c6c7207e177c2e9827b01ee027c62083b9043a011c314862b021a020c0428ce119be325c1338149004a060c00087510d39021681f807d1a22327c67d8c3b02924154042421da07e32ac03e8cb0827f04fc10dd05d07ce087462d413f87ce086c62d4085810a02ec052404f804640fc1f385df0ba6013c0ce819f04ea31846268c5d1342098482e813e80e300741a9404f804640fc07b804707ce18c42e586290bbe174c315827b00e24174086801b0526013c1788c611a2a32146508d2b0352069464a8d4f04aa33fc5128263048d013e82e80f7013e40fc0278087027d091e123894c809f06a402742938c4e18ac4ed413f81ee027c317862d07e20c14044c13f1881021e0448682809f31041f3862f0c5a315c6328c4d04ce0edc1f8804e80e334e401180470c4e18ac03889a10352021c0d2802301ee40fc04f82e519d6354c6808cb9214e328c17a808505250b966718555209d021e01189a1040e06a40d282e5044a1d6c01180f7207e177c2e9827b013e18ac0438ceb1a62354c85382f505ed021e2ed85df02b6310401a903f01ee027c023862f0c5a0ee41db8ce305f2022402783f107d600a4043814d20821a74388866705fa02e4021832d0042020c0008443192e009466f444380fe03146aa40878112338464c8d1319ee021c17a829285fb19f40528085192e01fc65342f98c5632b46558cb305ea097c17bca390372257a172c62705f904fe1db804e811309841338d12809f013c527407184021cac0e8402387ce18c4316802312c601c46678c4f199231c41088089199606840cd89b1199a33140fb8cd905e607543228988811301c401183e7033e313a038c02312c60f9c31885cb0c52177c2e9862d00e231846b18d2b011234fc0d0819b0c3e353c67f81f704a6075409f84831ad6421c17b413f92aa2694146897a81130f9c09f407180e2008c4b186310b96177c2e9862d01120b9415682f90342066c30f81f704a616b422185bb210e19a422782750c8e1982227c62d0b76172c2e9861f0bb618ac072844f0a6219dc1798ac113aa0a3c45146779aba35548288acc8cd3189c3158d4b1b3235346a285a715e916b63158d431aa619a468044438bbe18c42e58253055a18a431584430cee120c4b685ad03aa33f233bc62b1ab2341c334c2f303aa25a2221cd491a7a120c2d642f985ca0ab4044802312c60f9c314862b18b60be42218669033231741798ab48cd30f9c62d86310c5218b43158c5303ee19e2330c62b1aba330417982611471110e1f3908718510be61f38c5b18ca18b463685b708850b96011896301120f9c31885cb0bbe174c62c8d270342066c30f8d2919f2094c1798c9b048e1a544fa408980460224172819f07ce31946b88c6c8113008c1f3808900460b940cf82f889ab007c1a942f9855a0f9c31885cb0bbe174c26a8045032e067462e861f04a60be42d6c6290c562ad4571828d13b113561f38c670c5e18a4316862b18920fc41ec87d915960be6614840121310b96011896307ce067c62c40718046258c17c80711ac634ac17282f79ade15546b789631a5634fc1f38c610c6218b4313819b0b6a35b467f81f70b5207544dc42e599d218bc3148d67128210042738d6b0906136c0a3cc030c9e2d2a038c2f90046258c31686270c5601c46a18ceb1a620bdc1568ac3157a0b9484386691b0d029e054809280e3008c17c8631028e258c316819b03ee029c17c807119ca) (ReplayFast.packedGroup 6 0x26c628b843b006626c2654c60f08a10d0625e848486630cc41a08020994f047c386842e80e3001c0384ca38062018236dc04b00921b6a650c4f10a22263e4c7872082ef0114024857f02ee07f264fceef1e8a099c7b944478de21bf42234c9b8e0a32660328063009601242ea860506ed325e04b8c60992b16e42dd856f0b49324e6498e4d07ae3922649c3d907b63bf2647cf7b1df2098c7a54c8d863e24da644c0650096011c2eb84d106591ece25787b2990f012c022857307e132161948c838ad23206335842a98fb19ac2b44377893e0ddc2b785a29893312435c47b38af21eca63dc51118ef188435b4c7582de07d2639c22b012a092a638c22b0495130e30584c298db12b44934c6983b207547384c679cba075c79347b3809601141f8478f89e214423c5c4f1037215623c2c3b709091dde0258047094e1e2a3b3c7850f1e1d9c04d87768f1f025c04a87b28f0b1d8c3c280990f1d31967458e2102263a32631c603204131862058463085931760dc83b71eca3bb41338f3e98b713c40dc83b70ab531662168c3b8496302633e86fa8f17105422740e78f1630ec6048015027e02dc03182e918b2039c153879498b33004629c80518a3193c43440e781ce315a3c5cc3b0f16005409f80b718a20a9c6004c518fa60b7440242b583720ad42ac8c4d8c8e1b32620c6210a1d30ee3c58c3b18a21f5416f87c2987731046048c3b00c60ba4604878b002a02dc0258c4d18a61cb40a18c57808a011c606cc0d1817302c75181151cad314e32a87f6989b3134628c2dd189f0b8c4034c4d987603e402280471d32394408b8f0f1fe201bc6e54c0d981a3c3a337c66f0eb13126335842c988319543e14c3b8caa1e3261bc04b008e106c2274c0998223022614c06305d1304632a8649100d302600a813f016e2eac057813b18022014603c65b10952eae022804702191f8613f88048f17005409f8bab0f160114023810d02761f5c32d87e097572eac6048c070fd1303674c81171ca1302e08881131c61302632a87d6980f0054153813e9757005405b8bab0fd23006303870497571f5c3e082870fae1f0403182e9008a011c3f582e11e3239d408a8eba973300c402e415782ae05642f34b518bce05647ff4af9857e041a17ec3ff05f92bde10081e5029e072257ac02b00852bc61938faa95df192432a8b7495cf2b84572cae50c96193c5be4ae5988a19645c04ae397d6193c59b4ae18ca2192432a8b7e95bf12c42714add86c600823ecc41b0fb12b66278851295a32b1403680471ffd2b361ec83d71c652b2e1d083971dfd2b16024820b00d92a862b984a2837700cc010414b829607640dd4a9b8a460d72544c08b016d2a1e1fe82fc93730fdc4dc4a7f846629ce16a82548a370afc28d4a718c120a643824a6d89de1442535c40b08ba10b230ec61d0e2d292e25884e4948f12b431f4a41895a0dea51dc6090e0928e620d849c945f178421d4a2584160bba4edc4c9079927662b7863e93730c541ba49b7854618924d9c24d0b86144a1aac5770b750d2e1a5800b06a926c6187834c934b406c4d0c5d50a2d263e33e824892df129c20a843492db08d47ff496b84ca1c6428785c10855258e20a837a92ab0d0c1bd494d82e6095a4a0c60f04e924de37a842a926b178428b843b00660c441a64927882610d2489c23304ad23f61a184069073183c0558274906b1bd4365481989f20dca404c4ab0fb11f7602083b28fb3040c24e47c98e121bd421647a589fa13ec0104761844201b23afc2cf0c7d047604d811c8ebb1bb433d81e08d1306f4344475b838a128a3a9c4f90a2d1d4611682b48e97053c0e5474989e2156a3a3c40d09111d0e254844e8e830f3c1e9830f1fcd1cfe27f83728e6f12c409747318052016a397c08b020d0fce2c083f282a3179c0a8802109f605f2052c26701491cb620d84a5098e110a395c0f5027d1c9e1cf86190aa11b4e2b886d2830f14140c347238c7616ca38ec319062e179a38dc2d504a51c5625783ea8113099c82a80888e2709e41a647118af216ca387c6910e071c2424241ed9fde138a0c4c1ed03111c0611982528df30ff404346eb8ae6127a374c4f908751b8617682ef05a21b82372c4ef0a251b8611d8ffe8dbf168c2d086db89fe127a36cc59300d91b5e019834c8da713e424f41ed83da0d7a368c56f093d1b1e11682ae8d8b0c341a646c1803e0d3a35dc5e90c7d1abe10985a28d570c3404346a582a205f2351c3ff061a0dd20fcc5670d6107d60fc863b03e9049609280588d43084c177408d8036023412a817c8cef19dc2b4469d861a0d42189c25d05dd09e618983110bcd09c613885d904f1114e22984548d3717a47f946958c56401a349c3a11ff903ee2f480fa8d231d4c3a3468f8ea61c02343c7530d811a163a9871a8d071d7c372467d8dae1aea33dc6d70d5d19e636b86908cef1c54381466b8e2a1be2334c7150dd5199e38a86e08cc31c5434746478e821cda317c7410e4d18b63a086e88c471d0436f46218e821c722b3c7610acd187e3b087308c3b1d8439145cb8da61cba2e3c6d30e2516b6388872c8adb1d7436c456b8eba1a4a2b4c7490b8d159e3a185c6800319ac00042b3856618822b2c4b52055151e16690248a3f012480b451d8092404228dc049202514662f4862283d701240f543cb8096)))) (q (q (q (ReplayFast.packedGroup 6 0x19c01045c98b922d723c3c27d0e091c362548673893a173c314875e8ccb09fc63845c98c9a2dea26fc67d18e105e61a38179080d136e19d83ae80a7014c25484e289af1a4439a44038806192c32c89f6880728d432789f282ab19243288a34813b02743258651146d014e029840302aa1264572865108b912661128d2882ab18a42548499077a135c2f4863f03ce055430280fd0b69135e22e864b0cb22d8a22ecc250c9e2d7a201c4a90c520b3c31f8053077a012c57c85e9101d046604d84310e1a0462160c84d08610afe32d81ef9672020e3248b3680a707bc0418052841319245b641e98cb619344fb41558bd218fc0ab81e703a2050e10685b4814b055410481d0813b28d43248a328107001c0834053877a07a425481ef078218a41ea805303ce0ef469484da80a7012c31f8cef00a6020c20185ba8107193432b8be880a7100c332872f03a607fc0a781d100ce08240108083057e027404c809b0582014c339907d014a050c26b40a59a3635940528cba8583322c0408c7e857f329403a8c6e83df07a424c84a9077a18a40db804b059e0b0415f863f03de2be222dc16d03fd07be2e483b5006e00e401d827b08b600d42f483f5063e07bc22e84df0f0e026c32988248f0f00e401b803500de1e1c62f8c5504ce312a26fc07519491176623807b191507be2f585e90f621edc22e87b90f6a13c42ad840b126e1cd20f4c4a9077a07a40f784df0c5218fc2f48d3112722f565ea864917ad24e62f48939194a020464e4939813624e4699c649127534c65108cf18c92288a57cc1bf00d9137e0f485bb09b734bc69844d789b6135c26f8cf08ccb082c3328af89a63193432b865b0b6e2dfa697c20d0b411176238845d142933be31f85e90cb634b226dccef09b63642696c9f51a5719244fb4c698a7a1dd2633cc6918cd147e2f1851e99f317d467c4cf38aea33ca65ec5ed1979292e09d8a4a9a5315e42dd4d1f8956347a687c4a71a1d321e2578c869913181c64447d989561f623a9c5770ea5341e11a8d06903315c440c41eb841607aa0bbc2d302ed128610484a09a4f15ec2b785791a42017c02e8d1d00160f42690cd2100b93496187837a9a4706a42dc4d218012002c0e5806b0799347e081849a9a3b18ec31c8d19820612742f28ffe9a2f18e42714d158802344e106806c9a23057c0f04d0f820633da686c23b04e5318604c8c609a17175c80d4d07859a0b0a28fc2c505960b3c28f4d018bc614da67fc4f90ae2145a09bc2dd026e3a8a67ecf7f1f0e15547b0488785220a344434cfb86522b6267cc46108161122445c4ad086920362ff85f50bf630fa06bc0d71b510e461c890008d271a4c4f0828f11511a4e1468291111512561c88e1b0d26387a1c8c3911019113622690368123024424a4cf7882a127267ac13b00da132c058451d82aa1472414c5730a060f0c1b9459d89620b5c414459b8b3601ac2ce4cf3838a07da676c03100b133ae6db80c91d2933a6259837a856f103421541eb856e07aa673c1a30a2d33962f0837a99c306e47e5484d8df619f4127484990920e444264cd782be093c600cc770a290e461c7839107163f0a426c84d109125562929096909b00ec4064849807600d48008e13007600d48008e1f007600d480083871c3520a62bd863e85ef0ba46fa426185ee0982411ce1707b6369a407c8490c922132406c80d07420e8c7db480d9f620e947d9480b8c36159c3a6466d8cda186a3f9c4f70a2d1f162f085d508ad14e62f78cd68a6b14e42ea85348ef712cc4934771882612cc4aa476982be145223ec4f50ced11962bb843a827313bc287406988ca1da409c8069007600d470e838b1f6904e63bd847d08ca00dc01a8771028a04e47718dd3017a3aa223ec4650ed200ec01c8037006a0a9c3bd8c011f0638747858f551f6a098c1c587790f891196671877b08fa181c232477b807600d41d847798c120a7c3824775931e29b23b4c76900d301a480d447d88fa119440587f288fb1dec2328771101611bc3ba446588ca1de4414847d10191de6233846b101d11963bd877108ca1de2405c03b006e104c22b47f38fe611dc239880e8fe7208c23e880a80d301a430384d08ed300e46728f55006e3c2c3f98ce10c4a019c67181451e42030c14e876904ce0bbc7ce4ce5806e3c243f9844119c2032c3128ce3053a00ec01c8f4f00ce1da413382ef1f25338e153862499c300ec01b80351c3a371c2208e108fe700dc01d84590fe530060348c0109a103160628da899bf02ec6de40d999be036406180cf1d1d337e66f8ea101923a3266fc0bd01a63b8266eccdd1f7214947dd4cdd8a4e14a47e24cdb8d66092a66cc15d042a06ba09cc80f0ee204e43f64cd785aa3f6266ac099043e1ae43358c608fe720a432d87f299a713dc29b46778bfe19dc817415b8bc217940ad4cd1859e0b12667c029008533361ff837490db21cc438828d10d9332e18783ca892b125481c4cc985a23f62663c41d198b0c742f34cc387620d3a2b0c3fb0ac20c741e64cc18c8e1c2a3acc3b50aad142e358867d0ace1d64285861a997f00dc058801500d9329e0288ca6997b104c65cc60f0bcd32de20b834e996b182414e870499670c9c62cc4f10a1d16fe30784548b7b16f42df8c5899630a5c53f4caf864a152c2874cad89ee10ea655c6690e3d) (ReplayFast.packedGroup 6 0x1b8c1da8d491a96026c08c864f12fe0ca4327805b0c56261c0df86bb079a0c6c187849d1d960ae43228ec08233016c6a5809b184618ac4e089af0d760ca44c481bf079a0c6c187849d17ae3b1476580f70572267c21f8ec105f6046208ec09b07c61b9c37686f50cf210bc08e840901ee12726a5c9930c9e25d26a4c6550c92197c593805116da07960af832903c9197e324865e9a8f1c1461a46e38dc6351663781bf0799253e27a858d0aad1b8e37184a503d11b8e02d862b076a327435d8d4509e2351c194894f00a20f8c371861f0aae1614391494f92b6193c4a74d479416193c4f14d4593da193c5134d3f80a20f8a690cd2105a2040c09645cf893a173c31f4d1b82be01440f04be58c922f925dbcbb70c9a2f2a5dac67d049926465f4864d14de2ed44c84be9932629dc5dac15f0456093250ecbb50c9a2f0a4abc95b0c9a255a502ca0b0c9a2812339ca270c9a28720a1c05b037e0f3400f8143039506fe1fd85b280b70b3c3158be90ce606fc68d86bb09220b1c7ff823b00b60bba68dc08317d206fc11886731a3534ce3298d329a370b3c6198c9d1a3617ac69f8d43813634d669a87b78caa1eda69fcd430ac235143278d3f16d5351669f8c349a8719543248b2716da34fe1948d3f19f634e638f87210cfa19ac69c824c9a7f0574110c22503ed016e0358221079a07ec005805a9a7b08940b781f69a7716344f74d398b8a10ba69bc66b08611ce62fa8b4883cb33ec65583e2837f06fc04185e91a3619d20dfcbe90ce60b3c3158d370bd21aec68d848f092207942e481b7076a07a449b87490e6a1ce437a866909ba06fc49d864f122906fe17a809b076a06dc49b87490e6a1a1435a81c10a0e06fc1498af914ae2c6c6388cfb04fa057411281ac95f3193c3328a92837f06fc11d8af88a0f0c7428344dd8cb619344908b2701360ca41efc43109ba0f7a69bcc33094a138a69ac94b0c9e247a2b0cb250c9e2f320f2c5bb03ca145c2b085b29a6306d4697c73103fd34ae74f8eab0226390268dc4a50ebd33c621181050939137e04d84de991708942dd4c23862a0fdc1e646738956040c33943e987f61692029c053059e0fa41678c2287d30fa46454be9859e18ac2548be899772d5c7e38b48991708940fd4c5f842616da3afc62b0ebd204626084848fdb2124408455d90921fb2029c0530aba12dc16b805718be322c81c812c98bf12dc16b8c238c562fa631f85e915f7138c61947478e8e193c3248b548e8f2d5c32a8c148abb2fa43da8be90aba06dc1da840315f619643258b5712421d1c5614afb95f6193c55f8b530e8e247257dc94918261d1c57d4be998be15762ae8c2297cf2fa4325864917cd2fa65f4865117d5308e167862b0cea12bc35d808397aa193c0414bd5967219545f542bf857e2f5232bc6570cb2195432d8c228caf195c329865116bd195e5be865716c1157616781b719761574677c4af09c508c684d864f046115762e4855d186730cc668c6530caa19245b14c339866193c32d8c2698672e043268b608abb0ed407d855d0c9e196c6018bf1081a0bd460f84f50bfe156c39a8691045632d4549455d8f72102c6198b6316961304242870b0c8e0bd42ae8b5a986719344908b57013630ca65dc62b03d212bc35d8c9d993a329632a8d2a993b28dc32789f4991f323c3298cf0991f288432d89f49917006c00e81d100d60f4a3a3c0f90e8e1b3c3a84c5f98be16ca63fc42f18fb19ac38f4c5f87f6083462f4c6f863a0c3c21d41438402050a62fc1d1003e0f4a62ac5e10baa1142625c33b1959311e18f843a987b1d3c3598265049617142164c339f8e407c5354c2589ee2d725ebc60708a12d76302853095f317a431585e719a218241774ae58d6a093a43ac09b013221d21a0c40d068128d60108243092b107c2f343918722125249cc40d0e8e407c21547b78c9224823d8c09b013221c222dc4c1191d05e61fd85b680a718a4254805305ae05e431f81e78bd22b9a0bcc1e7095205e20f3c04b07820ef40f3805705ae04043db81d10f62080422d4937926e193c32d8c1c926f2db43268b58906b193c32a8afc901f1d44813810a8f6f00440a7876103fd079e254810302f33f7424e40538952014c24e85cf02f2079c3dac7b51672192c59a47b58c9e19645f446758cea1c36327865b17ad19d6596864d167114ee594864f179d11f65f2864f1665101e509864f13c905e6029870d014a12a424e84230bc2175c2e7840914720ef41e08629036e012c1da86750f6e079c697880f02f21ec40a78407063e0cec17c853b03a618fc41a864f0c962c3c55f8b450f6a2dc422f822d0c8a11f241ac835127219645898b75126e3f9249ccafb174230f449bc22d201a13d42ff8c7c906b2d2432c8bfc8abb13d42c6855c901f06dc0e9863f101e19643278afb17fa30cc116853309e230f42ad85ff09ad203e407864b157e2d145b4822d0bf613c4412c6910e6a156a407cb6d1fca2d24278822d0ab614cc39a8b750bfe1a4222ec80f0cb2196c22e480f901e19343258b5e901f2dfc32b8b628f732d243268b3c8f6f100c0f3c4a90c5218fc0f385ba83d307a4511864f13d51ed655f8b0f0d8e20d480646f3864e403233ac0530952127425486290b9e18fc0f385bb0b5716ac32786748b5716ac5bb45c98b92193c37947b183a2)) (q (ReplayFast.packedGroup 6 0x2daa537c32912d5287e02083b0922b2be448a802f0c5608c42e4892b837e24ac1e749af822a0f8a48ac02f122a31bc0df83d2922b285c57c8a1f013600bc31583b514de193c32689af095e245457d49af926e30cc4be815f151e09344d7822b0c12295a537ca1715f2287c017862b076a2eb40df83d3003e002c0be892b14dd245648a84e694df026c49b8bb702be3ad475884d916c632d45374bb79312196c4d54bad99de30ca5c9c967133e028c4414b1d80a2047a57cc02f00a60f3c112817895d3072c1614915895e06fc35d83d3122a1d0250fc02f0c56285c0298a1e952b025c4484a1f993a07a4495c1bf1255285e017893b837e0f3a1f4c3e107d124ae1e98741095e139c35d8915801604921a0c94f142e0d0450f411d8caa25dc5978b3114a2057c29f822b05061dd2017c02f023a198a376c27d0c491b8e094864703c6155c10a85850b71198e68b867489c32f743278b2e89bb06dc3a4411d805e15e42bd83b50cc6137437185790c720bec27086ed023a2f2c3fcc64f16411bb62bb8c310c9a345c60c44e18af6138226ec02f0af615e433183b50ff224ac54a86ed02be0ca467d8a6b0e3e19a433584dd0c9e193468b891489bb15e468b84dd12752b9661d84308ddb00bc2bb86390dd92a560178a950c9a193c2bc8d1716352a562bc8d171776196c5934a6b813634e456c49a98caa2c9a4c7c099127f34dc38f492b805e24ac327864d0af6345c4be492b8af626242bd86390cb62c723fcc02f1a2e07a2331c6391a4234722b4c1a30b75136e27a83f5845618042b341198a8228aa017c02f023212a42718674857708ac124405b98ee093a017c1190952016c01782bb0cc50f8654a85ba868f2ba42dd42bb85a212a41de810307c212742f282c50416072c0088ac4805f046425484e3005d092e673870482a308ec3068276805f012c315805b023212a4678824b021e00bc2f583c1076a07a461985c90c7e026c0a884db0c9a1fe41fa841b0c0e28e438282bb04fa179c27e84f700422d6c1a3894f08721cd40ae8ae487eb19345838c330f7232d420585fb08be295c216822b0de21bec2b3867d07e9136e0a88c3303d2026c07d8b6318661ee465a840b14d6298c37d866b0456180c33e856907eb0934276815d0a2d054661981e901f6193c32d8b9301362fc465a840b08be312457c402f86760fd421d90050bc6136c01d85eb06760fd421d84390bc21754017815084970464254824b07be198e27185cf8b9e198c48a45cf8c9e196c49d43df8c560b4408185ce84970464254824b09c61722125c05b023224ac25483b5127e263c4d48bad0496057c271809b076a2a3c126822b14c6193452b424b89c618ac155824b0d760f7c7f24bad89c629be32d84f1013629bc57c4b1d89c626aa547c4f114df1adc3238557143b16142d949af8f0e093a4d4ccb515f5263e25486ec928f30ec630493f81360ed432a864916da13c44c4815f0b6616142ab87350d6a1a1412786150a2124c669d89f6925712a427181e8921b288c2c68a1e91e308ac13f824891db08ac13f815f0491101e19482b982be13bc115827f131e144a0a1c3e31956144a08ec32900a2047208cc14307c2046415c892f0c9e243a15ccd450232101c15c88ec8c8b00bc03042b98c9e050c1f0805b0c56020c33a8977037e2c5459784a5079a01440af86bb003e002c18d806102fa127473282b90c8a3972476c11900b6050c215840707c22ea45f5899b17ba01440af8c23037e0f3400f800b063601840be8bd71cca39845e7843f1cc510ae30880828233050c1f0811908561b8e4a3864f123510ae6a2805b02860f8408c86e3135223b41da88f10856193c48b84f102be0ca40df8cfb079a1c5c00f800b061e187c0be8f330c82155a215c8f11846252c49f81bf02be0ca41e68cfb003e002c18d830f0e3e05f45eb8f2f1e6619ac498840b087e10aa478c92b0c9e2432476c8f10c9e23b24d4c3e10f6d2646141898f19f525fe115828304911b8e47d864f11e90f8625582d11a3104666a2805b02320bec04d83b5091e0f8427080510dc6193c2e48b67094a0ca408e46e398620ca408e84a50b9113864de864f13050f8602d8bb71a962efc5e584a507c1124618d8cc4891f184411842fb9462193c4f841199a8a0462125c9c10c9a26a20f2c7f30a6a065c2dc41198dc6026c0a18c2300b60ed46a4811905f61934270863d094a123c24882c71ffe0b6c11485d90bc608ec4bf805103ca306c54785fd0f0e092c35b86b10c8e1af44a78269182e05fc29b497f8c9a2ee450e8a6f132213c42fe86b10ace102c5eb8bac89c3016c37182fb02320ed46a4809b12fe193c58e83e182be016c3158561037e1aec1e6801f00160c6c0be849d1d6a0ae43228eac85f704641da805b02861b8c6a4809b18460bec31e84a5091e12447ff82290bb208ec4d7805103ca30745e1824b0d6e1ae4316866107c2138408f4bc384fa351a4d7cbcd17862eec5f486b90cd629ac5eb8bae85f704641da805b0dc6352404d82fb12ff01440f286ed89c624da17dcc23179a2f0c0af81bf079a007c005831b17ae05f45d78eaf1d6a10fc7594119876a016c0a186e31a92026c6a581190c7a12942488fff0452176417d864f07bf19344be42fb938226bc4d583290f0e092c35b86b90c5a19ac1ef411980b6) (ReplayFast.packedGroup 6 0x132468f4dcb824213aa6d4c327170929ce58a8b3314a22ca47e884f114e501a6301806911d9362e25a8434998333047e84939927209226c1c57906720faa285c5f70a1513362668d9695a33f34199c33306f5133616881030fb20b1410584cd05ce00445684d738206289265dcb81051623a2331c6850d6a09242e18662839705940b88295039530760b2817100412fa630681910a020d9429b420f85de084c107853497770dac1d5405580aa30ca5b1c329127e33ea5a8c32919f62bee63e82b6952705c412c450b84560a0c2b38c830a161d34124850d0c3529ce347870894af0a845394a238e3212ec3c749378af22bea46dc3b50e911c0e604842e8b93360c56c456591b60a661158281128d07e663e8cfa80ab35cc49b80fb0aca2a4c14c80550b922eec0a383b7196a051c0fc87030c9e103c59e493998ee2b62381c4f103d2051c0fc864f167a295c260870283f307e45b14565846a0b446c542a598fa2b6214cc64d0cb60a9425a8a2300aa2d5c59385c9076e0a64493864d0cb626244fb815f0b9213c43dc8cbb0e1224e465a8a6285332d5c2b2829894470a9425a82d10c56288a152c65b0c9a2a4c33a8b51054a2d5c59389f70b92262419483b709e2057c28980fb183a1c5a338c6710e2d0a965a88a930cb619341688235054a384a4abc95719f52d4602a8a9385a218ac25b8a239b8e117202ac0551b5126ae3038dca8e071a3c38141f9980607e44d5424385a2006c12141f989e22a4c5f88a2302be08ac207860303f223c2034c22b03f101563ec84b900d2040c26684ab0c5602143ec84cd05a217a420d81030c0e2d442558c3700aa2a2e1e689a38016354202ac4ab02060b441e08055048124e6347840917d1235e4d18a8b1272235a347c22b0c061a4225dc15d04b10a66152823505a22c9c5a48b7b117e0edc20784bb1976095438482990d1e40545314e13964e2d5c5bd88bf167211cc26e4dcb85461c126e3c5790d7536de27885589b5312ac08182d11b5217946bacd7504152d463158b51041536a625581031012351e6a3844e9b4f057c3b481e11b3319ec390405580aa04b26cbc1031b2b0b445124d9382be32826c8c4f109ea2d926c7c6b30cfd363666085569b170a8c12a4d89885e31f462c4d878a8229b249cc2810b8f057c15d40018b8e000226ec3b706520adc49c86f701ee191c26e8ffe9b0b12d41f38259006609e41a74d83a03a1c5a6c0c5bb1aff06941d74d7d86520adc28acc7d0a2935ee1948ade9ae735cc6194d7788aa115c1fe84ce9aeb00246a84d7388ba35c62bb89a51adf15a43124bbb9636193c5dd4d6d8bb2406a6b5c5ff0816320a6b4c3591f6d0f3e1fc83ce9acf05cc21b441d883a179a0e5c2d1046a347401081cb00ce0bbc6834d659aa200c40964d638bb21c12512cfff144a0b124a3c099128d35861db894e9abb0fe41e64d59864640326abc36b076135562bb87f29aa715dc21c4d5180ba04b26a7c40d1fa135360ba843893d70a3452849cb93d60a1c4e5447b965a11ec58046938d2627fc463828b1621352668c888511120a1c4474d4787f21342640ca1113ca0a1c4e34a9199022a423d7c8490f5d349e023800d1a6d072e0e58d269a3b011c00b820a9a33343468e8d189a8b17c42fb85f3153d34ee05882708397019c0e544bd897a16341db8fbe9a6f0b1416380490481349e16882410042090e07f820a8483090412180209a4b011c022812c9a4317dc2fa8a529a3b0a3413f828b113d3466530828111793436141828f051a2252548ca9104fe2d82678c2010395339e424881499930c3c1e64cc5896a0f9a656c60d032213dc2994cab88120dea640c283051a295a625c5370a6630c61ff82f8979715f462549638bd615f457d4811881e204213dc60904760b4416182c50a3a03fc13d475f98620ca45e543d1a00a0eba0dfc57b0ebd00be0178963037e0f3c1fd83d1189318e42d943d192c600bc0df8c4907a106fe2bc84b3037e0f4c624c31b1a49258e4b7802e853f129c4b1427b84f6343414f80b09877057c5f4420b9ffe0b1410581ca983b407465d4c1b895a138a60cc39f07320e347d04c178bc60b0a5f4c6850cc7198c2894bd79faa186a5e1c4fd02ce145a5dfc57719592e465938051131124ae13f896480b7016c56c4663863e0dea1a0c4a7082a00cc1bd40538aee31ba017c0530cc62e441a0802f0c5615e4495867480a7198c2bc8052977315dc2d94663805e0f3c1a08663037d2ede2bb8c6f07a12eb62ec853697230d040414b5d85de0b0a5acc22b19092b7e4ab8c58942f102c502c3271966255e640871e922b1034486c09b194d19ce14588808b9f194c32a8b588683173c31c84e3068113664d485608683172401785cf0af20f4418e83cf07f6400c6198b5d0af601ac00f81cb001615dc0be830f1a4e0ed426c83410c9e193449b8b5b12fa2c6c2c6815f06523cda1a0c3410e2e19343398957140a24341948cfb1eda076474144d98af20f4418e83cf07f6400c5ae857b003e002c2bb817d061e07a449b85790af62edc0af84d91776307c1948f2f1e6e148c79a44d98cb62c9c1948f3309b23cc22e7c02f0c562b7c2f485cf142e12bc3af892a8b9f2b7c2f48915142e173c57dc62b19910d0680e861f06812be65d1864d17212b7e48a8c3315be34d2547cc350c9e))) (q (q (ReplayFast.packedGroup 6 0x2a8e17682709527108c24e4a898be62fe24eac9c305c627524cac4b10c7d24de168825488fb22e45a1846b1619048623e812108ee117c46a447d979e23442358b88877b11f459b42c5926e118449b8479115d04865c684631191004602a84b105a20b1411d8d1d077a2a242bc84eb09c62654090820b00223fba545cb1308d22d22544c2c513d732d457348e793d6196432788e693d722ec32588be937f0ff41d843bd84760ef249bcb2908da22b246bc8d71fd511f65a3846311790b1602a84b105a211f42bc893709d6138c2e882c5144a04844cac3f111af1d041dd8ff490ff27ac3088283190117262e4846108f221fa2e4c99508da21f22d5cb0108d22ca223ecae708fa16ac327864b130916ae4df8659131111f623e89a700a911f607d85c90b561ed402a82d10962406c27584e30bb2181409d84b91b2a0ef407b812109a601ac1fc82ef07da0b0c18f81b70806057c56c87170e42407430f867b0cfa36dc0ee8a8911ae11f42434a89843216242c38b74949704ec6464a318c1614ca076ca8901d926ae46a864f115d17262e489ab15cd26f61b183b08b9308d402a84b105a2289412c81030b9201ac34ac4d309c51726177874b1a0d13364cc899d08c622020e5cc010491013e02780550962219c0e543cf827e115a0e5c4cd0c22072c02785ed05a226f449b88091496192432a82310e8e262459383cf02be0edc79c8695146203dc2f68055126e2c9c2588b49081e0f9c7e8831f0b910f3e1e7802e94e7297445c80a31685292e266861103963272518cc6d00a9276e2788cae93a327dc1488890937718446a482910512270a4c8c1b713211336027805509621334433c5e50869133602785ed00aa26f449b88090c5612c4168863f039626ec1188c9d09e2133444583e710ce102418f80f70a261c5c80e8747090e12e468b49bd93762b9a404c05505a21054081820b003e20224ddc055009e269e685888a932717247e848098962343c4ed844e899b20240af84cc93230ed42ad480993ea057c4c346f5861a0c12121cd190485160e2788556848735244fa828513a1072e02781cb0bda015449b82d1046a096412a8d1d0c5605c40d381651116175c7e68d8500760ec20e5c04f05a201542f684b10c5618fc2c1823505a2096412a82431a3a01542588a930dea004c0e546f582ca2b4460e44dd8e9e186a23ec40d08162fb2027c04f0c2208c423e823b046a1744114804f09e2269c32a8ae1126e137437a8809081a264c4af8a4f02be2d42404c97b14aa2c640af89908deb27a44e189e3081a17dc64244dd8ba224dc37a447d809e1844118804f0caa013c23e8649131111f6404804f134e26ec23e80550c220b4464e84dd02be340a4ddc6550bde24dc16889bb09bb1844324874709ba2c9a4ddc2d102061a5412982951b29269e215804e88fb0b1423e499389e2142a4abc22b1b252026570804e8ff3195432889848ebf10342058b3a854b194432a8b34809f013c6b682a50ebd0ade1948da8854b174449b823b046a1bd45718c9d056e1d1c385815f054a1f661948560856f26ec5e48c0f15462de419482b68ebf013c6b68ae68deb179402a84b105a2040c404844f09922a2a15bc8ed18120ada13dcba10c9e2c3a027c04f01f608c43ec804f04f603ec02a875f05a21bd43a384dd0c9e2c923ecc04f01f6020a3afc4c70fb109ee02780fb04f61c2e4c384cd8c9e270213dc4cd15ce01542bc89370c5614e45628c9d02be09ea371cba307bf193c58842a5854a0ada13dc3df00a9013e13d804f0dc51bd660a84dd17991b8e168808308fa1d1c11884dd0ac11a3e09d84ea88fb0b44081820b00120b4402a84b102063542027c05510ce03dc081868f136e013c23e870b0dc6103426084870e121bd415b83290ff11c2e206875f137a28c415b815f0dee1bc437d8621203a19f428984870b8612e41268a4b01322392371c64f16851a3e433810300aa0b44258862b0d76160c4db870b0d1e14ec26e8c13175d1a3e278886701ee0b4420786e30982255c26e84870e12193c65a8a4f0d1e278a4abccb5081e193c53989e48dc7103c2788867020603dc16886e309ba2c9c4c98a0b00d232d453b470b8e162ea45f7470b89e2255c3858cb5081617ec3278b1914aa2d644f449579766269c5e98a1b0652102c0af89569827193c58b4ba98c9e2cea385c64f16551b8e278899b1752304c1db8fd10e121c2c3428ad9063e0c945c486e307ba0eac8018fbc90cf0154401c2d1096235d213dc27b05a2347402a84b10c56219c5738579126e14e41628ac50e8e32743278803130e2d1c2608d0502423fbc2734d0582be347434a8fef1a090b162bc805505a2040c16280110415219e02a862b1382219c57385790a7228dc0af82c51a072b1402a893707bf12c46e583de958b15e47f5802f07f21d021efc2d10d2a340a162c4b105a2040c1ef82c51ffe132456243bd85a2040c6cb82c505ce0ef2646c4b109d509ee13d80551b8e406c304840d090212c416884e309d612e451284d301ee04841fc848707da32343844dc78c560b4402a84b11b8e1ed2609c15d02be284c151825284f718ac16880550962371c709827b05ce0ef46094e1380aa0b44258862b1b2e371c609ce130c9e19646094e1396ae347e3258b52877b0b4468e80550206082c008806d077a) (ReplayFast.packedGroup 6 0xb5c0b782251a7a1fcc21c851703fe01242ed85e30baa13ec27c80310e26019c0078bb2800715dc5e180130006043c3d78121002630cc2bb8bc30006043c09185eb1ca21ebc472824308f605e40298781126a13dc13049358bd615dc7288bc302f2073c34983050c92193c5aa8b47130e2de45b98b2515820edc1ac81b91edd239625a8e83008a2eca3c0d02900051d4e23d86490ea505e62bb84f902f2145a3a9c781100a0a2c3de42618c1a0644625421d95562e0413f8a36824713ec19b843a8007004c0018bbf1d5e26c4619403793a63272001c5eb0aee30cc728801304fa272c01b800304c216ec2bb85eb0c52265472884b1126a2f0c1118753043a048c8048da9089d229e11684d68ea7088c02e88a684c315dc2dd85eb0aee000c1a68c331ca21d4c5db82610c62004c13e89cb006e088c472821c93e3192423d4261981226540d2826093a7192432a828314c5272e61980131363292c12147ed9522272a1a6c4390a2e13ec1a64243848634644dd47af8fda1ebc146855c80a7014c5db8ad11ff121fe143828d13a5203e43f8c80800715dc009827d178617ac00181751a9a00b428b81b1036a176c101819518663944472401380260d5223ec55d0caa1fb2087c57706923532009c013096a15dc0878bbf0fe613dc19b8197186631b462585d70869043e2bb8ba90446043c619847d002513f65ba84f516f511f644585d70bc2179428b8197034627c210ec4390876065c0d18eaa8403178c2ea8274821f004c25a8577021e339421d410f821e004c19b84fd034630cc0ba805d096a2ea47418167136208041118c6d111625bc20c8bb71ff2169423e8655043911f63f6806d1062204c2358780843b157423e806d19fa1ff42a287ee821f13f400981a5034608742bb85eb186626540ba819702ba2ea44d8820100ba12d474182eb021e31b44078123016a308227ec223002612d45d485770872145c1a48b9909fa065451f8e83186528fe1548043036126c60098ba90aee13e421d85170692059c0bc81210aba193c67341218eee2eca009c5770b7626c42bb80130876176c2f58ba90ea62efc619899509620484111807d0e4628fc27149b18aee004c6a6843900ba068c0d289b0947f132c2d249b19bde01bc73b480f821a371c40741218aee004c21c81a3034a30cc07ac13b01e9004e2bb80130b7501f603e812091031034217407d8c92193c73880828027004c6198ba9110201f431888e48027000c009834c91cb292c11184b10aee17ac64682ed11ca145c2f185d50e2600140f648e5a01205d40cb81a3069a09c400c830d016233d451f48a7821a011c731407d896215dc2f5863f0bb626c403e4881986612c42bb8ae302ea0d3400c801303d9203e0868cdf01ee220432488a711ca220c407889091270b7c4494ae39732088c6199009175215dc2f587f30a2e176c2f185d509fa26543898195005a06c4154813b021a2b8c0764e63896201b426484e695c704ec2588e6315c51d4e2bb84f913621d4a757c5770fe613dc0c88eaf02ea1b12757c60d0a6d2ea62f5857717513ab620a841920713aae2f185d513e13a662ed863e9adb35b45c04e9589fa3922746c23b16c11076307841c951320345444e83827613940868091086939c6588845f168d39962ca84a283bb06e40ee4e63898e397409184e48b5716ac2308475160539762638a389caf3cac73c81d91ec1373e3248655117d337e06c8dcf19be36ba728c62b05a22652726c35917fd365e19b841706f52bde2c884a282f3365c57b8178946312845184753981e1d4a724c5770a2d319e6338f591cd2076c7914da9809636a270ec6291c39257617082df12b938766098cb895270b744e94a318a6a28c4172410182022a4a100c201039932e620d8cb88937021424d405380a60f3270bc201040e128a709c1b9055d374e019843a9b2b293414488a8829f053c0e74179981e05e46ca4c219bde3c6c7a48f5f1d7a3de477980bd1841372e11a825482f315dc2c98179103133ae67580d3017e37126e3c08b027d220645288e3111e2204407c1b9101d36a618780209b2f13e42bb84a3093e164c6cac053079502ee05d8dc5019e3b8a05dc0bb017a374a567cacf0045361610985a49aeb0ff41ba4d079a0e27026b6cafd05ba2aaa607c4f90aee206424f814f1a05019e7fc802100ce303a568c4ab084604045688d499aba113a568c4ab15a212741e681011ff12ea631582d1175130063068c130bcd29265248c009a3b187c2ac4aa5958606e45bd472b85ba06e455240eb8e5603aa687c277011e179a683cc4303722bf224ac60f0929341628b85e304a5340e24f8595039132ee28b85e304b1321611b82390041304e11e8c12806f00e40338036982708fc0104c0f8b4a16e2604c9950b6a1b0e361802298032b041718a6093e30bb4139493194ba163452d43bd926227c2162c2c507792fb6307841f047e179a5d9c4b51f9a10d25d4c63f096230ca5b0c60f20652d660558270947f32a430789d18bca09ca23dc9d108f632ec51b49d1917e2e0414789f688f70a344e8447185be0b8451f446f88e22c4459b846f16c111c623d847508e22c1a5a8c2dd114d2ac655882e314a1292617082df14912c6625886ba961f08fc13943f3896e0fca571d03902192b462558442958b0b844e24037806e)) (q (ReplayFast.packedGroup 6 0x20fa36fc53d0c96214a254c8570c96216a123c5a50b1a3da2006c00d048e1b7c00686ef0a8232d425446ef996a214236fccb510b10036123800d099e1b6c293885b0c9e1ff236dc063002e06540328049008e375c6e486db0b4a0ddc2f182ef1bb20b2c37746db80c6005c0ca8ddf0a46406c42c45538fa61f843de44cf8baa17640318017032a012402382ef05960bdc1bb84cf0f9d0dde0328063009601241bb44cf90aa21843f2852705c6376217bc0e700c6005c0ca80650092154c2d282f7099e1b6c29387cd10b60b8c3f146db9bae15546ef44cf9bc615546ff42f780c6005c0ca804b1bee370c6ee811504ce1f32123c2f518a5083e03280fb09a5067639587a8818f0b8413f8dec8113012402382cf058d02160248047059a25b2006c089018e018c042863b001a0bb4006804700923ffc11d820e8297018c176400d808e37340248de5001a00640028df51a6e0ab43f440858112031c36d885f009237940258e0b0aaa3854428806500c6021436f87b3076220841238813064a3802063c6050e0a18140248de5008a0a9c151829d029606740cc80c71bd607d46ea81d50ec9052e29080471b9a01246f28063000a005c6ed8537029a35042f186972092052c6ea817d03a60b2451482f6829701246f2814d008e37340228da300c607640a58a2905560bda063c015053a0a9c09f8dc100923794022819d033237ac0fa8dd503aa1e6405180fb0f3d02260318019002a001400b8ef9097e3bfc2678773054e0a7409f81951b82376c2928e150112031c6e881450f66330a063c0c71c1d02260248de5029a005409f8dc1008e373404486a11be91dce77f80150ee60a9c14e877d027e1f2c6e080a301f620aa3b9ceff002a14f4153829d027e1dfc3e88dc1014603ec41744cf809601146d18e0b1c020f6c1f68015054e0a7407d813f0ee61f1c40b80a31b8112fe428854109530ec44094247803200144108353076e1ddc420408590d221441238065009600640028047109612fc04284cf09521ddc4108353104e0ca470044bf808e37340258e111a4e12fc420883108360cb277fc70500ca018c00b8c990c1216940ca8efd9c2a14946ed4ef990b2189442d8063053a1ff417787cd05c237d2779c06500c60bd42d24eef8da601246f2804b1c1638542aa885f184a2152645c63b19153396112857b0b751aee2bd86ba91fb12cc1a18ce511f91d0e00e8421020e1d0a369c04900961b4a776c2d302d607da624cc4909c53b8e3288b449dc30ca462c4d998c9228020f1c1e31b32144a765c21309453b1609d8d34910b131c271486f910a226404d886e9d8318cc2dd4ebd8c922d2275dc5c304913ad6474864f11793ace3248b889d57414c28746358c6a3aac0364c8189de0fd2407c80f190229ec13f8b3698bf088c62f48e585362392755c4cb09c533662f48c328dab24b404c88f886071ac436a88f119b20c0a49ac29b126927d648f809b13e93aa63278bfe9d4b088c0c681b2892718d431981ec87a708ac650431b8636124c1e94cbd8bda09dc6878cbd01611b0600486c09d3b19544594e9b82de15fc28b4495892a008255dc98116de06e455d4e8b8c1e02ac22b402980520172338c40d09e20ca428783b70ce13a0e171822f055d1e16207878495ef13fc57b4e778afa10e2738c4b506f51c0614a87008e7f164439f487190e221cc143886e9cc73ddc2938f469cbb17bc12a86310bcd396632488be97ef2fdc46f846317bd27462eb89d09ca72dd455d82e314b5074610681d09bdf06440d64dcb89660f9a6e3c3250a1d045e08a8f511f5a14a47e04115822a3d342918f52822b149c2928fae8223045c08a81111cb1045e72981171e21044e71d8e9d02263aa26d5ce9b02263a926d4c8510f4e057c3de4d8380320d3a69ec1570391349e70884831c1534661fc8cca8563023c05b40d1845e0ac2062c0d1018933f674580c31b55031609880d9018a337a58cc2d70aea2c62045c08b01610fde1fb8315010d153629290970d3e172c2a64cf7861e3572610c571184133d631d85ba99b7026466d49c599ea293c14689c499eb0a1c14189e299e7026c63840f3815603ca26ac03309aa05f2673c03302f91b3e15181731ac6094c31d86ce929b0a844a64cbb990a09522e4c2cd04b11406280836f0a6d0c762f0849d089e0c746ae44cd8b921332646c4ff0a65268631e84348d9f26843824487806636a20e6c6cf090d05660e681c902b20dca610c4f90945305e2538cf69813178c2ea8276976f08b42b340e380f601fc071475b8452159a0e2c75b038a305a3adc5750eb52bde2b78af687e7015c1f94bb3895e13aa5d4c4b31b0523f62be88fc8b1f0b3c67944ab894a3972080c4ab02010fbe1668dca87db0fbc31c83ec84bf097c2c74ae383ae39d2568c22502d606d252ec4ad09d528fe169816b04a5274e21d8bc30661087e04d821e93970b4c31f49b18caa29721a3c3470b6524d602088e5815603c243fcceb1d7a37bc05e8ef2800715dc001847d85aa05cc65d400388fa15dc00184b718661ecc0f647af808e012c2274781815a115c6ba84548dc318340c880ad04ed1256609849482f321fc531828313ed0486054827680cf09d4029c18d05d900c611185990b71004e2eb85d90125003e16880470092018c3708d26800715dc5e185eb0006) (ReplayFast.packedGroup 6 0x2141748017032a01940258049008e0a8c0d880cf02d6066438286071932043426985a5022e02dc7cf8483018e1e8205dc063001e02141748113002e0654006803d10b21f3415182dd036202ec0b587a30372326c42a4113801e314c06dc2a30a31033e0678c4f0f85033e0f982dd0fa902ee022804900de39a200ac4f5008a01240ef8e6b0d4e148c68e400f801a314c05d8cb501b60a9c089800f00c604f41778015027e011c08a8177033a02f40678edc833b1e0c170876a82ef011c76f8c57017a1d8a08ac045008e01bc7114113802a32d406d82a7027e02ec01e800f0ede1eb4023813d0f1a025467e8e9681b732d408a851900c632d41778113017600f403280050092005c0238195036606c40bb80db044a05f436985a5016e06640f9819d0fd507ce16f82e10f81066678e85271e25036e65a8113007a018c00b8195036606c40ae81770176019402580490b46089c0f9837901b61f9c3e888650f7609fc10b41778c9e216a06dc53d01b61efc3f5886110a608b427a858702de0ad43d440db808a011c2c5806f1ca902ee05d82a701b632d408ac80702261f5c03182ed00ca005c07387c30e0a0b8c3028607021a065426987f508b61fda06dc64f01760a9c08980db0f7d044e0318049008e28ec1778d630595036e153806305da32d43f580450faa0b7413f806f1ce902ee05d800f975601940318019000a005c09880fb196a0cb40078625203609f43028c99021a06542d284d3022a05dc06d87f50fee201c08987fc82ef019426987db0fbe1fac3f181138982337206dc0db05ba0b7c3ea40db80c6005c0ca803d0c9e1f543df88611066210c42d830309ea030e20783f4817704f400a80c3017632d409f40bb807a05dc06a80ba81870054031817701b61e5c3c68cb5027e1e2417782e10185036e0228015008e044c06e80cb01b63194750829d027d05de0318045008e1d8c3c18cb50ed60bbc3b782e11819030e0228c0b1d463a440618762822b01940318049008e18143038c990b4a04547a78f411e963d5c78b82ad0a461f8a08ac06300ca169408a885b1076130441641158096011402480b7022a05dc0378e6682ef011c29185551e2a120c41e40c78fbe06e441e40b7816e14942918f3c816f3dc42938f42801b12f40064089996a2164369885f00ca018c0228049008e167c113886302ee15fc74d808902de150c2c387bd0fd207f421c88130c7a0b5c19d833d063a1e544138841013603e474f40898092011c11d82c8801b0034369806500c6022405b80c7034a067c6aa8198818f13dc74d832d018d06662d08534818f018c1138d55034605cc10c87d30f7a20140638868816f0664614800d011202dc369806500c6169412382f71ddd06660068063033202241138577016e0124023832d099e0b2c2ec85e3049506660068089016e1b4c0318049008e3a6c11285e305920ba412384330ff902de0248047016e05dc74d81a90bc617541648198816f018c00b81950da601240d281a9016e1b3c04287d310be1e9c3f4885901ce30a40dc880505ba398c77582631e7502de03182270aee145c2f185d5016e0666382806305d2005c0ca87d3100a1ef43f4885904fe0b7473140b780c6012402382ef05950226196800d008a02dc25487d3100a133c04487e905ba367c0398de8811320143e986d3008a01240238085058e02240fa87bd0c761e9c13f87f3033237846ce81d71bcd133e12388588953003405b84a90432091c3fe44a9801a02dc369806500c608642d28247086615dc2da424780c6003436980650b4a005c0ca8efd099e091a219c06300ca169442b885b0f9a21542c482e11bfd0866369806500c6309410c85770b410bde00686d305ee133c42a82478a4e1b6a10cc4f70c0a14dc3f981990e0902de62982470432193c3ea8433016e1ea2219c2dd0da62184022804903723f2c7348f590d96076c35a8f2311e205cc3df4219816e091c254879b086615dc3f3821909521f04073804500921b3c3d5827f0a3e0a9c0d380fb0eda1f6c0518ee71dd20764723451f80c6005c3828c9f0c0a0652219c4a90f82018c00b86cf0f5609fc21987050fd6181417081951cc61f8a123c4a9048e1f5a254c049008e0b2c16385d90bc618ec38281a70a2d091e36987ff0f8602dc3ce81b9048e15dc4008c4f009216bc7ac42478da61ffc3ce81b9048e10ce0d389a4848f1ffc032806300921c14403860505c6091c3fe40b7808a012463a400d801a12f405b8c52865b018c177420f8bb234020fac5350092011c165851f175902de31280b7203632647798d22826f389c2868e32821b012c02385d7021a322205bc0650096011c80d85d70c0e02dc10784d1021b129422740b7802a406c30380b700c6005c30281951932166c02380490bb20bbc16585d70096011419686250352069c15382a303ea04346778137022e1b7c21983b7106e14f441f4433909e14f442e413780c6005c0ca804b009220ec3f187cd103a215462e87a2821b0014021804b0bae011c1968c990092018c2ec82ef059618142cd804509520514219810d0ece1bbc3f187cd108a1ff409b87928ddf1bbc429853d10c91bbe377864f10011bbe0228047021a14f42c58d2b0f2112a62cd84a8897b32d462944a9895212f436fc81b0a7a207a25ec04b0dbe2194423885d097a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dbe083844e8edb18e41b9476b881e130422247438bee17c454243c187821d0a027c509009d1b662e686d8866712cc19947158af21c523b3c6271631140630585008dbf184436f46e98ae21ba239fc56f0e7d1d9625683e68ea308fc687472b8ade340a393c235126d0236003808c8ddf18a465c46df8be22a2236ecd0d13750c5e186831706f51b6e17283f08a870dcc24f83ff1a250e3e00e813e83cb15dc2cb836903c90ad615a8543071e0e1c1c08e04856b0ad436d839b0726383236dcfa10742380215ac2b51f451b662ea85e30bb6148a04fc4af013d1866277853f08c21862367c34308ca178473846198c32402a35ac3b30d560ec2353c22f18c51a7e30c86f285630ac421a469b9d5e2efa344c5ed148d186662086f68b970c7c5df45c98652102c04b8ca6856b0ad47d8421d843a27cc5198287139d087610e8a5f051a2a9a10ec27f05062df20bcc1790439122e59c809b12410136026848b1c8909b6051826c8a9b028c2a645af81f204d416e90310d1203422d6cd6304a5155e1db8cc10aad16a611787448b4f057c38c86b31d7614420c2c1850a65169604a8099121d072e11681ca8b430cec73b459f8a7e1dd22cac5bf195202b456e45899c0a0f64701458799263bea026c04d09163b940ed8ee88aff1c7417c455993fa15564fc832913f50b0604d82c08aa30ca46c4454f899613a2062c2a1095a10d42f2841708320312161c559189a0aba07ec0fd1b0a0b0a2a6c0950502037c6c78c708a471c74182436f8c1606448198b59015617942ef85d10bc6115422b83fd06de01b46008205007e00ac0d5449b88e2294a21fc7ed152228821afc01f0392073c106882886bb15e47e942618826105c130435b8c4e2762189c9d317861e941988d4c8617165436c43078652143a14bc233052e20e2108c2d7025500ae01580f081af08cc14b8b6081ab0b4c0b587008073012c01c821120d9030643f80d701823a3c06a8dbc8183032c0608dae856b150c1cb8e0e84f317bc4e542678672372a12fc2a115a106ee16a8258833b06e4741418981ee1d420c2c5e30baa09ca06bcceb019a037406b4183856a126c17082e3114505362cd85a307f6127a09bc2350b9103a6133818280ff01fc71c40e5833e14d2040c00b008501fe03d807f0101023e31c85ba810338940408d9a810f0ffc043408181ca38ec71c80811c7e003401a808f1c6a0ffc0368081040e161a040ce3f1c7602041cf8e38810338fc09b8e3b029a03a471786191c52390429280811c4e425c34f85cb0aaa15420a6ce3b005a38fc02183a91c72023c71a41379c7e38a47208e33026e38ec1cc814d010306940408e2c826f38cc71f8e290a4a16a471681a9034a38bc7138137212e1a7c2e58e3b073218642a7414d9c4e04dc2a640e59c72067c2c34081810238e2058c2790375023e0478e33060e0612047c00d006a06141858e37011e05341fd80b10a4e38a4108806c816315fc01a835f087e38f47f68586811f06141858e370afe0d5c72080810a4638b40d48e2f0c3206241af843d088210fc7108e3d01ca02d4058819d196a067c04784350a6a2fda0c4c0811c5a06a471785a70a461b742d68726830b15fc0c28e410102148c54d85a71c5a1b740d485ad0e4e38ba0c2c57f029a0d741ad8527087a110421f8e291c4238f410880e5080232fa0a6c00d006a1b74825814d0dba412c2bf806b080238f421f80811c5a06a471781a51c4e067c714852704be05240c483131c610536036820d042238ac714814d0a4e061218dc3f90635161e0408e2c8aff0e1c71d45558b4e38e22a1c5431c0e0e2c7d3454386fe0e1470c43e587ca150c147828b1649150e4f18291141114de3298e9c8a3f15ec1128eec8a33394c57982dd153d133e54c8b6d05ba2bb225fc4bf14b20b8c55c44bf85c20b7c52144bd9ca60b8416f8a44895312a44af896905c62622254c95d12ce0b744b8449b856a2d4445f42b5856a2282246ca491ad9122e24581d903aa391a245ce4303ae3b9a241c9f5166d116e15688d0886710cc22d88ef013223aa22dc095012e2542219c87d10d6026c43b403d881e00f2216c4b707d50f96465888d051a22aa196cacd1d910c0e1818ed307b638e2181c3dd07ae38da17bc03306a50ba604481fc85970c3c1a842c98b223232163c48d20b50ad64498894855b21d454a88fa849710343e48484848f057c4c4421994fa2b5c16e8b38842f2b6c54282dd169107d6500864f13c107ce2b78e170b2a16d206cc64f1151031660e8256817f036466f80c51b5a02fc6dd41df872a3ec20cec3e5091634620ccc585177105de0c881b2822f0b5425a8d24822b0a5c489411380960124368410d80ca018c2d240cf8816118421640c78372012c0228049008e01447368e4f076e03e43f240bb82e6355205bc33d145e2902044c005002e0222006cc1100190226112817c807b0edc6c68484802b18a4032804b008e126a006c00d00ca006434d8c52801f16047ed400d816e003465a8804801b02dc65a8c07001e02140068113016e32d43f48295046628fc3d38859007a02ec369817310be06d438d81b9042a02243ca80150f66014441040bb82262164006803d097d02de0078085016e26dc3f440b7801e044c006803d0176201405b87fc8177044c007800d007a02ec62880b780c6) (ReplayFast.packedGroup 6 0x8fc15681730f7633fc38083470c7a1856200813d09cd0ab6432857719a20cd42dd85b3001a0c4c00e83e11212243c043893706762e6411f80b70bd618541568e510caa192459c89f7169222fc66a8ac2855b192432a88fb055a2ce249bcd7f1aa5243e2bb841f11f202b42df84cb068d08fe11f86aa92130794036490585aa265247dc07f118f19545c887b6866b0cd44328cd10aee16cc34d8851895a1b5e20084e28d3715dc006837187c201b219ac8650f3a334443286110006231c3068bbf09ee064434d8335189635542bb85bb03e221fc5df80330c1e13dc1b885eb001a1b5c42887410f7d23e62f5862709f22fb2477ca13051a2ce20c9c60d0b32064c29948eb810e16ca3c0c60f0f011b5e2bb84650dae145a465cd5d005d231e3248655118d1e5e27d8796918f2dd42a28b128eb31c442bc87590f7d225e32a853f112d2116315884490cb2194460c6550411226e65180290765226631587e68d57287c3ee86ab07fa0ffc62448658caa14fc43288978c922dd21f4c7110af20fa43df48938e222ea43acc5850eb1223e80c8bec8b1f08942c7488d894a18fa298c3ff143d05660ac837886e3165c1b88530910f09bc13b48858b2e14c243fc56f0b2216ca173c2e700d921f61db8b1684df08cc137825490ef15e43df4345896610d42598847068a0f9a047c08f09c521d62bc8867909233ba432c8670caa1924432486795c206444338031001a01b2436c96f09a521ae5878d3a90cf165c1b4853490cb2c4c2a58b6c868310541a04863807e06c21b7c03105d90a6e14d836e8d4b0fdc1d7423f81560a6c020823f031a09c47469069036508fe006806d040b0d9c50f41858c1a08141038184824308fc09043418bda18a41a086a490c3289c1468b6c859f0ff4036411582e204520e2c2cf03890dee31c837a90bb209437140eb847203aa22ac4c708a919be337861a81d704ec39b859d06ba00a407548258c922092110c57b05ae0882412c655162509e625782788ab712c409d812b208603ba0abc157039d0f6e27886cb0d9a1a1409486470a2634441ed855a904706e441248158456167a3d6c1170f5a222a2c4c8151b2a2c421eec1b90e910f5e2c4882307ae0f746d2485b896a06ec662888b006632da415c2d7105509862f082608f9b12d4347454d826a153201ac0350f99115e01a8456884700d42114421806a108220ec03508391eb601a87ac82db00d40b641ed806a07b22a1c0350a85216601a8a9c818b00d40624595806a16521b7c03506dd0c2e01a830a816300d40584487806a121a31ac0350c691e9601a87a490af00d451a4493806a124a42ac0351975214e01a8fec862700d41894851806a3872427c0351909213601a8c12909700d460e4241806a0902198c03506611d8601a8760909300d47f74169806a05a2036c03500d9008601a8020908f00d47e647e78bde1f9a422c4b105a216741ad804e90873184145884c907f0ca446042798b0209e241ec15f14d520ee20585ff09de320a41bd02711d920ce1178c82906317bc16a835a905f09bc05a44dd94de1372416caf90caa194c58344eb87e220b402c4125895e15e467784eb11ae04941f8882d80163fd2415c58100ae07f240fc15f18d10ade5c382b71729061e01a8186903b0ca4580481b806a059460e85030845205e2bc8fe6902b2054463828514c920561438291112d16262c48da08377219c0dd480788f2025c163469f864e13bc34f455d8bca222a01dc17319fd00d6424803b006a15741d888148abb193c2ae47fd863e0a7a3fbc0990cc91fb616a8e710bca09523f5c57b04f1157601a855c8fcf0b341ae47e586e6127c1068d3c8fc7025c06745598ab2283c1918a068fc3416401141df8706077a3efcfab1f6e0dfc7e147c5810a0bb222bc60f08ae1f142ee85e508391d0e2fa8742892b0b8c55f441d883a12523edc57b0b69179e2078b2a884718a42f3842188461082108c13b09620842210c42100411f5632a86511645161e64985871c960f7478247d18c92120a3e7c64f17f915d62528884838715d428281c309451286250904704e51f360248d148ee72e0c5d2832717791cf639e877312111e5e3cb8fe88f9700b41a94455883611523e4c7c90f96227c230889a8f97118c23c8a828f93226453c846d14f51f1e169816b04b51f0e31c868e8f83057c2cf47bf895e0fc23ddc29514fd1eb62f28417083230740dd42c7865224fc183409181220b1c21a43f187e233b41f54557881e03e42ab41ed8c7a18ec0f647ab9a32138a3d4c3fb19951e8e2a084ef1b8d1e8667188ac8f3f00146c1479d844a0d523cccc8b0f311e6e31e90348f3303ec573445b855a116c49780951425024e2f185e1015a024a3c8c79110711dfe443877f051622923cbcd750f89073607c840d039a03422aec03b076215723c9c8f3051a240a39ec7730e791e4682f8b6082db058c0b680208ee71dcc49082e311fd1e3609e84ea8f13104c520478381f61d1a3bfc88713b91b563bf86d5012e0254508477f919e21cc04d888e8efb03ec61947759526277a3b9c2df05ba2412229c41b08a50a3e436828f11f20a4447a428f90da0a3c145891e88a7114c22144cf898e33ba25fc9c514122c9413f8a7488a7106c51c872f08a5074625f84ce814b178c2ec85df0bca055c05281d10a65)) (q (ReplayFast.packedGroup 6 0x6040b48173035e328c72484ed0bb60a0434482cd039e0cf41908199163e260448c8abb00a239ba190c979162e24441908ab283330d640cc852a867b25cc57f890b155a0c8602881b91cdd0a064168b3d1ad22d6a0c0c0e502831844099c2a91f09038e30881bb0caa194430d82ad15ce15dc32980e302f612b43a786b30c220aa409989f3067a2dc2099cd5308ca057436c897f1efa27844f7835913cd038e32b882d167a2d6c23283590db23eda000c95d01ca1eb40dd861b0e9e1c64099814101c620944608c59063e03943d681bb0c361d3437e87550c5e1d3c39987190c92194432986550f1e31644ed8321004e00045b886cf0f2d0006278828111762d141ac852d03020002140c4f1198a1b3c1408979162e1c5444c83b507ba2aca140c3590a5a060400087591155000605184490896104420780010989038e07281bb0c361d5c34087550c461d3c38c865505020c7c62c8b09116a2cfc5b283a70146038a140c0e50376186c0a084ad0e9e1acc32a83f309e20ecc45483bd13de246414088b6877b1d5431787ed077a27821f9cb65067a27b21d9c0e50376186c0a084ad0e9e1acc32a861109e20ecc027885d07e627bc2e3898087e71d54317874f0d921fb44a983bd86b20ef429543b381ca1c643c7815d09e21ccc1f988d482831d3437e874f0e32194c32a8611105a173c4598b3d16b631644ed80a306b20c7c58d8449081233a2099c1bb0c361d3c38c813302820c7c62c88c08283290420b83ab0df2306a099c74f0e661acc38c86530caa184432b85cf116613c462c8893063e2c6c6628d3302820a04647851912fa014402f81331cb50cf627a87ec855b0cf41d982ad034e3e12454c8af13ce0a044884519912614620e0c8470382056a438c61111fe21c23f6c74d19560fd23cbcb1f11321c5455d88da8d9f15ec11285ed095a06fc17589370b6d07c636781f08ed713dc3cb40eb996203aa0c2c203030917462fd876a814b17440524117822e1fb20b4c11702d10a061408c728667105c19948578c56215a442cead086913ce5998cdb11710fce415899107e50c8619084f30a1d1f9e32488c68f5b09bc3adc61105521b740728f848e871d3c380874c88ff11fc23c8475115111fe456847f16011c06278840b0eb6288a137c26f09af3394570436580c6089a137c26f0c2205cc6aa8ae684df0d9457082330c1a0a540c8827304ee09bc1b7436589ae2b84668888506ca219c41280e50696184404188c108ea2bc21b2c0410766287c1b2870110ce0d4a380c2a1000a05c40f6825a8833179420c84171096095a26bcae119a21eb426b862b0fce27e46688ae109ae18ac3f387ad01ca1c044db882489af1eb45708cd1145227e438885850e86184432a864901062304118895d1692272c561840b09e236dc11784d693f3039430889f90c92195404188c104622d24593840b1af528a63808a290e221ecc517cd290b2e2162514c82501ca26da510c327064a2b224dbc6110caa192404188c112ba22fc59384750bee0a2426e470186d60eac38088678af21ecc43348d58c92039446a87430c22209432a88c104622c9c45f84f1144232ba46ac649104a11fc23488d48f5b1eb46684975936e25d23d6c7ad113928861448bd6941f1d64593489d827a2972148c291050e0a2445d429194be0a4444e47c580c61f12137c2cd04dd179e2f38b2890ab0a8442a4a098b521d3a067cb3f019e2cba4dec0410fba26f41a943318bc608dc11c83311acd281e0598419111527f615083ee8f970b3455f450b88c2102c285470180e2355c305836b0e021f2a4fdc0f70235032e77880cb1bd927e630889f58caa0b12072c61101ca2b9a4efc33d1aa51f6e11287da93bb0cfc1f349d78a7e12f24e4c59d18651c0618883ce8a3f0ec41d9836506a51466112857b05a6147c149816b0e0112f625e851892a70bec4f389d712a633844e445f5834a0eca0ddc5f30be9039607281bb13ba15dc66884b10daf16cc36b8346837706ec0728cd113ba15dc2d9834707fe287c200878093bb03943248655118214fc5ba43d187ee0f424ecc41b1472110c3978c2308b103960dd800d01c91fb616a87ed04aa0cfc197884e93a7298c5a48ac30d4e22fa4e5caa5131127164e5817113890396018806d0b2e0da42dc80e50761273e2f28239079d272e16a825a938b0b5442a48ff85120a4447f49bb95c63d724dbcaaf033a2c824cac23704b125c6005805885830b04041488592de306c4458c6d09a611342eb85e1110900ae015817c92db25dc0af8b2e92d3195475e495d8caa208e3248a6283ff08bc41141af85a615ec28f816b044a0a4c0ff81af035a0a8466745f58bea17dc540490980a224224a8c287051222da47dc4c7183507c62bb83431a523f9c0f88d528ee70c8c3b941bb904a23ec2a28aee82d312d46cb81bb086a10640b448fb904a23ec57049378fd6147c81e802291f723ec2bb85b30b2e1a6a487c287051222d2484c09700fd0b0664e82c11a6903ae15085ef14ae0b542ef80ea90cb0a0c43248fb8a962302432c28713d91e0609e84e8825f00a409747019a5e06ba21cc655157d10de27b8cd3061a312a20fc41f0f010dee2768c46847f08fc570416782ea059c0104335908e222a156c437087217841bd423f99ca21942bb8cd1066a0f842d9800d1212) (ReplayFast.packedGroup 6 0x8a43ce8611043a2b9c308864905020604132c6490c22020c5b687b7164e1d1c7708329081a0edc38b871f0aa2407433489af1a9d087630886490502194467289f3043a2cd4132891d09be1c820fdc2e903f500be252872d098e00bc4ec4281827612c4272808316da2c9c25c84c70ce21d1a132cb3516d23b84591425f864a2072114ccd1016e18443c48ae7183623ec2bd8d19095a17b43cc8689037e0bac01141f18c22194c2e78c8f12fa10fc4ab412b8ca610fa05bc655016d03b609d84b105aa1cdc076812a83330a843e340ed805203b20a0c13b1765033e42c85b6816f2b840678001057e18443248179016d043e2bb8bc3021e0cd205bc0cf19a2098c00080e50f3a02dc2fb8611028216ac30d874f0eaa1acc31781f104521ccc132857704be06641438d590b8608ac3ac89e283332cc427a819884bf2c044f0822b050d07c65df8d55063e057416041418aee1aac1f081e5182201b205bc0cf0aee334405b810f17860cd43fa87ef08d2033c08780e504c633443ce81f100c20502114c2291651038e2bb80e284b30fec42c42298522279a067c0cf1181080e4b883ec819f192406782291692185c00080e508160a2456f8203104908a612c842a819f230412c80cf0bee0394278865104522cd45a2828108161d3c3a685a90f961c02114c00104c633440678259045219242fb80e50856097c3a7861b08c22d2212fc64909e21c643998307141d08a632885f701ca0b4c1148b35168a1d0c14042298bee0394114874f0c36097c2d5422983020a0c16984f101ca1c643a2878f045212ea141c75f0bcd09660678cd10bee000407284ad086a0f9c204831f04b20a0c11782f10ff60312141c27d0a8e1f5c0624259918217dc25683e70c920c7c072861118b21c5c310901d0eaa186c545896f04ce12b421a8409183612e43a3825910fa121212cc7470f0a2c9a067c00101ca184419080cf0506219440789e70512102c2308adf13c2080e18f87dc819f0c84131820313da245c597833101361ae433580ce84070394190861104b2080c64e84f104563284285896c84b319443088c9d09e209642858ce516890cc64f6891719e62cba190ccd1095a17dc072861111160f9c204831f06420bc4460432184563272178c4f11d550afe4a681730bc6392212fc04104bd0ab615f8d3319e6323a154c33b0fb90a466798910851311a450b428784ca102c805837b0e890a0630d84611dc5098e0008a4b19a109666728b3483ff10546a48c168003195472c81ff0caa396432a800108da19246688c6d169108263248611193a23044ab89888407279c4bc8957167d07fe0008479085506ee6728ae6835f1ec42d288ac830318a425287ea82f715dc3d980e38f7e1c441f083fb00d9000632a8823091e2b8432a80e30eb600040b98d53063e09bc3ce817b01ca060432487b707d22e446518e88830317dc30882bf1a6614dc04b82890cda10c20bdc79d02e6043c47e806101ca050632488c71d11038e3088ae7000215dc23e875a80032b8446080e309ae000407286550bee0504278861b09ba1d3c3998cd10eb205ea071c8c10002135c3ad80e3009e09bc2fb80e50c3613743a787190d921ccc62c831f0caa06042bc842d076a160c3a489cb0b1a2aea0c0c975164d05ee3248b26800310ac32a800102830a2472c40018002082407285f70c361d3c38c8c59063e1e2466841238bb2273c1b1884e8003048c4d88123139a05040bd80e504de06ec09181810c361d3437e874f04ca00045f2865502e609bc5398b6f11721ffc67c87e306b2246c58682d5066209620bdc14104de06ec0918181000205ec5f2865501ca060430d874f04ca2dbc45c8b4316ce13bc3f1840b123616a40278abc83030a1c14488b882f705040b5826f0376048c00080e50c3619543a781bb16662dbc5a18b6709de102c2d4813715790506091800113620bec36e80e50bee08ac30d874f0caa13ca091c655024504ce1018194824725740918d210002039430881330dba0604144858904de1bfc39288ad116e22bc27a83590a5a098c67c41338c922d240728d210c361d3c1328123000218440a08ae70106102c805831f02f6209450288c0824725743288d210002048c13e86dd05220a2413788ad0a6e22dc457840b19ca13d443d8133121e05cc0bd82f1063e20cc451413389ea102c30c8329063e22ac44c871511460ed40ff412381ca1844091826f0265048e3248b4901ca348430d874d0e9e099432880010c22048c041840b05022dc445d84f50fc616a455f81af026e1c040b98b6885031d3c132900b063e19240bd8281117d05ee2bb817a850336443a686fd014633e41ab874f04ca1f8c805831f08161d142d48229035e095412c81a7075d06be16a82cd120d048e0728611055206bc2058123116e136c44441af8552048c456418184ca1c6469080e504fa1b74137818114a222545298a5b08161f8c27a874510e208a438d815d02e629b452c418184fa1c644a8828909ea22b4457840b0b52228c178815d02e629b448741698bde2412091c0a3016a3bd2000c611046200044ae80e38c92195414488be8003194432a87ad0376039430d87550c5e00040718a5b14a6297c27a82ad03322932071c00101ca1eb40dd861b0eaa18bc32986550c220ab457385771786048c18280e30686))) (q (q (ReplayFast.packedGroup 6 0x5c417580010246189408b848d00ba09546a8823920723ad405f819b034a138c24b8253058a1f2426682851376327a091c3a1008e12c42f7820d06b6096c0b9816b01d60c540a7862505d60004246885b02450c561d0820d10ce0e8412d804704aa05c40b584b10bca176411c831520723542091c34b10ba01f4091435f9ec63cb40ec8e7a862b12c43d7872d098e271418a845085df01ac177434389de14ac30e851083ef2f8c0fb8ad4827f073409f8f89072a3e420e6cf95039a3e6a19ec35f06790b762cd81870ac6157c031834284a70bac1298f751cfa075c7b342798a060dea131c207044d094e17584a91f2e3e6473e83d91a95085e10b849b05c611c455941df85063a020dacb730c9e30fa066c5450a962f62023c04713fa03320d9c8590365039e32483de81bb039c60c80dd1f520e1c7d240e78fbe077c7d383891f4503761c983811f650336066816b0b5a033451f85df186609e4066816b06fe2b9a064c0c901ba2f6a066c20d0c4a03340b98262819b08341d082eb008e06d42f780cd0f660d74073857910aa18a4011800107761d0424690050435033602381b50742033410683d3083e21741a5806105d60b7400083dd091a032473d8253029e0f3a129c0c91abe17bc12985e50bb2055c1e7441f937a1aaa16ec2dd0823230454742dd90ba0e84066834b041a17bc1ad84a507a606d403082eb05ba0fcc04183271f1d0fce2a58541019239ec5e289b500a2250a16ec85d097a0ecc10c821d05ba0c9c57d874687a7011c1d080cd036a0f4c1f0c0410a3d0f4e1d080cd041a21fc1ee834b07a621721eec001151d0f4e000848d008e06d403083a1019a0bac0648f8f1cf6003442a801f039e0f3e7b183859a0e0a0e69a864f130e014459240e7836a0a0c643825b10aa059428180e68503131c229421d891a11d410cc21915620b7c1708a3c836b05c412d4133836a04cc0d841fd8c9e2c22091cf8d1ece087406480dd03f9039e2b986eb05020dca06ec323064e2f02064c325064e2e9a023c3ef0c4a06ec0238eb51b9e011e12d817307422b9c12d82eb01920234091804715ce096c064856f10fe049c2d981a50b261ad2064c04701ba0e84573825b02e20bac07380c9024700043c6848d0c7202fc065c1a50b7503260b881650bde189c1c2812706ba0d4c2fa408d811a02ca05fc0c9017e032a073c25501ce023409180b2878317841bb8846876707444eb848c86ff08942bd8d308643044c1858264808f0c84023420d8c4a2b9a0e6c37f1f1d04fe1c483831f15030632c864f1741011e1f782eb018204f402340c1818205ac56883b2818309542ec870504aa096c0b8884f047217642f2817302ca03741e1834b041a1a741e08001079e04fc24680c1039904fe11c813e878708a442e43bd8c52223216ec4ef0a1e1e8c1938a2114d20b7458a43b38b5a2b9a06ec3a1019b157412a40c99dee37ec0648f78817f033406e8dbe808f039c0228047017e060c6068762874318946194375897a15040e8415986ea33344dc806b02b10e6e57b84ff0e7e164451843858a0609541f785d906f60c544e7437b8ade1cac1b9437987921dba0a6c1c902990d8e5ff8bcd186a2fac2e4894a841f01b41b483b0839b21cc10788d9113e233c0e688a486af0ddc20e43438a0609947fc85a2867b0f0c3754331845e06e42c682c2865b351c24e432195ea096a179c01d083d0b061c886c504530b0411483a507320e7c70242f189f215c42a1428785e20a1c1c283971f210bc67c58df307163e22174c303065a3b1a160c22905820e6c1c98e1a858338241d08fa8855b3c1c5658dc4845308a41568395072e387a156ce19073a3f0a154c7a51c910a4661885b2850f37d41bf8df8841f234c46c84c111d1067e0cf820e8507012c1e18854841b0d2c1a8830f0ae620a4281849f041a0fbc0e4414d829a128a140c20d0391099625183790096061a131c5771a0908a67d58fa70746381a10ecbe306462f22104cfab1c3e0e5c7e141ff8466183444341fd95a606e44cb41fb864e24fc65941f7837226620f8c3270a2a1bca0ccc60f015611520c0ccef0cba1c520bdca41183611341d5412b882a07fc187844e800300044ae40b785e60772000c48f0caa0002057c049008a07f2017c579041100060bd80b7005e04ac0008cd1015e2b84092c4af0bde15e42678cef024a0bac31f84cb11ae25c456740af805e3344095889915c1000601780af000105ee000819902572b8401780b7000203940c081f10ee207dc154817b0c2211bc09585f70c22186c3a786b3055907de000802f03e218440fb41f1830200bc2bc80b701ca07ec0f88209895e133c67784eb11ad07ee0c0802f000203940a081f083031e740c041f78552000a0c0c0b70f3200bc2bc80e50c2207ec6688cef09961d842db803503ee057432488c1193a05e41e940af8c220504619402f95c2195405b8cd1000200bc07580af18da039415f8264815f129426389d9094a12ac39684c7020a308c2728459015e0fba017cae10caa02dc6688263005e06042fb80e50c22082410e8649010605e44fb8747118e34d4593822b19e610341db86b70d6218b42b383e30b9613f210ec0e519a206041048c11021d0826308864902f208220c0c655030107ee2bd8049008a07ea0c0c61115ce039400080b719a2) (ReplayFast.packedGroup 6 0xcf40104117822e044a09fc9a1205904de5a48461167104d645f84791671048e0b2842106f2212a08bc5e10f5d03fe35283ea81a3194421c40bb81f21222023c2950063034401c82a30062063c023817319fe00042468e4909da15dc5e180bb1aa60bac0e7847d033a0fa465180ff0c9e27044a58d07179a014473440ff800212344c38b7316f229845c083311581011e02380d199ca063a023c047006200e4151848d0caa00e40188047054612340e8818f033a00042b7862702d221fc1d984bd0c9213bc39e82a1030603445938807113a020a068ca6300622b0c0c0804703a2063c0ce803905461234000887f097a13bc1d98d450ade189c0b482a104fa03445ab83c50f7d0346246818301a2020c6368123042e186c2078a0881a311e4206880a808f063c67280ff008e063c0ce803105d600e415082a304fa04d457e88e9186a2aac4e080d1096204dc41885791a0e045c6218bcd0d961b3434386470d4e1d2462d8bff076a1cb460a40d180720a8c55582a111d200c457e827d129604fc683811718861b2c36686870c8e1a9c3a48bff076a03443968746827f00e415082a311d2252c4e08aab00622bf40c7827d027e2f3402880d10e8e055c04b896f0105055e02f807e827f15bc474894b155609f425780d10e8e0f141f840d18b5e03e404b80d101061b2c63686870d4e2ffa09bc169043606a42dd41358c9e011a07fc655008f063c672819d031e011c313856f02d203fa023c0390546011c5b5898714c200c4560822f170217f415088bd033a0bac0c7827d0bde2de409f84f103721b2c36682c30d0e1a4432385850b1a1a9c13484090e922dcc5a3817f076a14d430580230e2231b41b58157164a0d2c12f8f6281ff011c01c82a3123e2dac0188ac114c20a8445e818f033a21fc5b984ef01fe1d1c252878c81ff08bc5c085fd04fa03e406886cb0d0e1a44353840d168e31b40414047833a00c40c7803905420a8c13e80010c4e15bc0b4864916da298c2fb8921158622fc000887f16ea14fc02386cb01a203dc07c874709562d244e9846d0cdd011e29f8a630bee22fc34c86850d0e186c09c89d308f20c7c3c48082806305ac01880ff026e08d416680fd00d6011c09a8994826f063c2b780390ad204da0cac65508fd04ce2a086e281ff00e40c78137034616e2042c56f0b6500c601c862b031e0a8c2f7819f1392063c042803100ab16642cb806c8063063c0ca8235059a04cc042853500aa0da4018806c80ab063c11a8195059a04cc29a819f00aa12c401c82a30176000415080ff0a020c5c03e804f151d067e0c78ce5031e065411a82cd036616640cf8b5c8367063c01c82a1033a16cc0d5c6390f19067e3a58136833b00e41518c32832b21fc0c7c03905462b9a0b5c16b026d0606561822f14c505661948c7f060d03fe09b8235059a021442580ff144904fe0008b7914c2261c0ce8ac0826b1d2c5ae4133831e14745ae40bd85d20f5c05e8586824712340c1846d042d03c6474894b13822e0409a8362819f1004269404780d60bbc5744039808e18ec10681810072010406781731aaa04ca067c0470c7a00e40c0804101e208341d081ed000a1ecc066c3e1083d02fe12983ae8073060410682bf008e0b3410681810742189442e863b0c7a0b5416982550246401401f813f069602fc1758039019e04940e680cd1f120e347c6413f9fce0b2c1f84123841a06041d086250072033c023863d059a0b541698255017e217417586310c760494143834b024605641f4412585fa16ca067c039008e18f416682d505a6083412a83a10c4a02fc42e82eb0c76033c1a58125200a04fc00080c907ba0fcc7c7413f803e04fa092c34b0785033e09287b3014b33bc265830b019d00e6023863d059a0b54169820d04aa0e8431280bf10ba0bac31d839b000200e480280a50246053c40b80c903550296023863d059a0b54175820d04aa0e8431282d3017e0e6c0ca8039200a18ec12b80a5036634a43df82e5033d06ce000885d05d603241a581ab879e39ea01cc047059a0bac10682550742189431e82d505a602fc0ca885d0c6218ec2f7803904a2048c1438291035600641b681b28073011c166820d04aa0e84312863d05aa0b4c05f839b0c76095c0d880a5043a1c4401c87be843b000442e82eb01920d2c02f8e7b06be0a0c4e041ab8a5e1c74148419585a60b341cd800110ba0b5409280c906963e347c7839f1f1502fe42e8219091a08740e8864900020c9c4ae8655073617dc56184bd017e08bc2778c83081a1d1c39683c9050105662f782570bca17642f1823704720cf408987e500420efc01f885903560a4c732819482672f0c099401f9372056400f827884ab060410682550c4a30cc3d980c484ab083412d80470c7a0f9c3cf825484b705cc72485e304ad095620c843484a70fdc04383ff003e0c641bd834681a7034c461883f1189033606480cd0a8a1dca0c0c04705aa18f43c683a0824705cc0b8834b06a20c3c3df40f1924e0ac40784117800227040008c4315fa2e046708aaa81d709ec3258659162502fe0e884bd06ea086434f8216811b2bac0dc89ac80bb061c16e804904c9011e0238727008e0e842f7820d05d60c5402e857906ba1ecc1de8023138a0c3c0c0405d84b605cc0b583a1008e08340758315011a12c42f7835b029e)) (q (ReplayFast.packedGroup 6 0x4c30889f10aee33fc0098e9500fa01c40628355113633c405f81a907620d9c1a340c5832a024e3088c9d0106024c3db407d80fa33fc3088ae70aee16cc298834680fb18445738d5315c201f42f58e490bb6178c2ea84fb01521c4c182802d0722209205fce5708663afa04ec6490c22194404e8be701262522058c4130c1e02ac6bb40ad8bd63a6428b40a981561daa053c0f71ac9024e04d85bd187a186a046c09b0e0633ca03eccff000101c667f80e480d72e9c028899880c33f842a1404786c2082a018c051076e050a00cc00b0df1004e00c801301b6004c018860d0466011c0c8827303fe18ec0494013806232d400987bb0061004e573803101aa004c03083e9186501860098ae700620a5406a80be807339345d14013808e00e43dd801280bb26fc35a403b996a30ca00fca3b15cd006602383ee8027011c1f780470076006402e8012803332d401c40158d562b9a009c01f0076011c01c82330bde40b4489863d02ca05c40098ae70302063c00c801504ee01842114019808e00e48168913002600ec00f8ae7031e060431e85d7003201c413840198bae004c02380390076007c816863d05da01ac03e801d079a110c00c84d080fb175c31e8107065a00660c08ae68027011c01d801f00fa00e4489817102e60594816863d0032004c053819b011a17841bb8420811b02343978039205a18f41198e5d093a140c37c83ae814f011c0098039205a18ec119827301270bb410985b315cd023601c82330399004e0238039122605cc01d807d002603543228171205a18f42eb85d50f5e048c04680930152073a049c63b04e2063c063408d8c760bb40f58eca80fb10540a640718e5e0cb2030c72f0639007e0238039196a011c01d801f00bb17bc01c82330dde106c314902d122618f40b2817300ba223c283876e80bb00e4816863d186e244c0b8860f046617bc069881b031a02b4176894080a70d641a1401f8026011c01c80d5007601f402e808d01920454030902d122618ec31e815d02ca2b9c029814f031e01c4049844f0ede1cbc00f8c5f04e1024e21087c513a101c61da83f700e2074438b861f036a04cc11840538072244c816863d022a045c09180a90126175410080530241024e01c902d0c7a045c48981650c7603541bd83c706e10236119894c80fb0174023803901aa004c0bf80f101920d2c03e89130c8a077a038cbc1127a26b45f98c2b011a2e5402883591cd5017601d8777008e031401c403b808e00e465a81f30026011c01c803b0c1e035411985ef205a244c318816502e6191402e84a100e22a3c447813f0162331c0e480a680bb011c01c891302e2059481686310c7600ec11985ef01a60d5c0cb85bb00ba416c04941f3808e00e40b5803a83931f640414133929e341c3a44067826606d201dc047007229c401d8047007203544898173205a18ec0098ae700ce07240c08c328393053c322834b019224ec05340c981920ada053c2310e8e15841db8e7f070a3daa033c047007200ec00980d500e2031201dc013008e00e406a8233122605c465a82090076314c32281cf014e17540c380a900ce0482053c20d008e00e44898165205a18ec313823301aa17bc1bd80a709220f2c2c985b2814f011c01c80d51226004c01d82090c8a08cc65a81cf0bae072482d80a68393011c01c80d512260594106902d02e218ec0f981c90641073e0e7864f01e10836023820c8413011c01c891302ca05c465a83c1029b222c61940c7831606340a6408d811a30ba038c85f0f2a1fa43d38821018e210200cc17100e20d4c00c8122839f073c45e4111822236ac03f41d18a262b642778c38839f261c48f8b2512122cda009c01301aa00c2009c01302ff05cc0bf41cda0c209d20d9c6111c922b9a009c04715c2004c1378039033b18340c882c88027011c1f78012827f17bc81689130c62223c42540c5883204fa009cae1018a15e40098cd10b660fa41a3853907f61b0a011cc790045035e324865515150316018804701ae29fc30880c5113a30ca062c0d70c2230cc60880c482d7104c09f40d780621eec06b41358c92195409a40d780620674009823f01ae184469a88c10c92195404184fd164e201c45f40d781ae06340b5419d80621eec0098031047e18440ce88251182192432a819f810608c41448b48833b2b84018801319a2011c81681818c7618f40c0418f832e33d20c0c5b30d5618541a3416b85da0a5a0b4c6110c9219543a38231076e2c9a05dc40f0175004e0098031008e2b8405fc56f14fe40b431e872302d60c2a009c0bf008e00c40098a7f113a334205fc047006205fc0ce80d307de02fa069c17102ca189c11985ef0c1e0d5c13b82730a0602b43e2884a817f2b840bf816502e2067c0098031047e011c308902d19ea06942fa807d04123b6c70f8f8501a63eaa00fc0a91545004e00f803102fe2b84023861100262264619401382e2059405f8cb10ade40b431e816b02d202a4090801304e2175428d830b094502fe0cb8d28803f00c405f817f02e20594023801f078204fa05fc29701ae06344fe82ec803f05fc0b8816515c215bc02383ef031e067c05f801f0196060205fc041017d067e0388353090e09e20cec17f15c2065c093418f810a2b820c1cd7d164d060615a882482ff00c4023891282d7012c1f84169830e) (ReplayFast.packedGroup 6 0x9f42848059007601540308779002b24d400a40618026048408b87dd02e2135202ac0550ef2006403380f301621de402c80190a12126406480b101aa1e6401d819904fa016407981530ef2004c0308c9d0e8e08c42068d890136156c69a40618af6018206ac0190ef21b8c00c805900aa054c3bc8013064e06d464e812f01ce13bc122845f1ad5015605880f30af6089402a85b481631de40098c9d04fa006402c803b01e603543bc850902a606d438584ef02be039c055819901621d1c064840d0a261c7c335842f01363b1407740e7836a04bc08280f501cd02c600980b1005d054e3bc808281ab1de4009814b0282327428480c910fe0354118812f0e16057c56c871f0cd61bcc3714141945e1c42097cea9168d035659b8beb13322b540fb8be305be08b427882c30d8e161406a8711174d04165d18bff187e03d62a081f0814b26340af8a0080e32f341948bea80b3029413e80f30f9a01c41a28009015a054c02c888a80e309f405280f301ea12b463680710af608944b7869501ff21442db40f58082306c75282cf143d01c605287790bda006413e8c6d00e2062c0c880f50bae17742f288470a4600fc1c886e281eb222c05240718a12004c256888b07ce105c0388863069d03ce3bc8ae680b3058c0c581c100b100e601c8c3e814b1de461940598316056c83a89d08033304400980c50026185c13e84d70032334411f850900b20664052814b0c222b9c0178168814b19543248611193a020c4c487470282057c0c1402f814a00ba058c0ad0276153c079803f02fa01b40c68b591d1a41a40d640ad847a062c5b040598ef640a40b5860f18da00dc1a080b08033004c30b815501ea135c11f8cd100b203fc41280410d56006418f80ac81ff03fc66880590caa1924193812f02f503fe324815511dd016607a815509ae09f40b88104803312bc07f83ad0f860fdc27183ed003201620b8c04102ee0614433822682db17c439c415581ea135c3088cd10f9a2b9c0a9c579096633bc1f883f910d903d600980f519a2135c11f861702a6055435582a50faa0ca40564155847e1954324861115ce020c64e8989164e2d2443f83292016057c0bf415381ea2094082865502e619243088181010604be30c8b48820b183411f8191020902b60aa87f9015a31f43b441058c2205c41648ae681eb004c66884ad09ae142413e816d01ea00dc09789dd066a054c57086ab03260412097c4ad00e20f9a07ac4ad027604bc07a416d99a207b457041218c1a06440908be902da045a0c0c64902f505fe30886f70c421e3c118414b83222d64746814b053505ee516828d16e905ce1938325162905c630886490caa067c41241698c22192432a8169164d0596036863509960d9c2ca8c550bca10720a6c30b0b6504fe352842c822b20a455081c70041034e06986490c22004c0bc40a58ae60292069c01315c2135c000864910fe034a063c339017501c63608ce6806f01c401b88c080c31e440cc85e50bc60184745403d898200f201bc14d19a219240638037022a059430b8c6d04fa1844573813f022e1aaa09fc13f0caa08fc412817104c2222a0b8cb4916ea1e8c38f8667080a0e9a08ac65502ca1924063827d006e08fc308861702e218340c88115104a004c041809315ce07ec164823082e3004c01b823f0c2205a60418b7509de024c16341658c92031c308801308f50346194842e818f0534009803701a208fc3088649018e17b4652865515ce30cc3db84ad037e2624463813f0ed2369c38f81b70cd2222c4b78d3f0bc21d1c1da86d1076e08c209fc611063e0c940998824818f00dc11f86490caa135c06340d18caa00dc0688ca5047e19245618b7b045a364c26b898881a319540684133853e05ec61940d189ae192416c813f01a218444fb822d0266053e43f8ae681a3189c32980d1156e15bc344413f806e08fc32480c793ee262459c80930652335a01bccd115c218440098037018e000443f8896818f04fc063414d8c9226a209fc00110fe1924000858f0026034a099cb750f822622069c6110caa257464e8b7501a62622063c64913523394000856f0c4e004c16c8689024604cc0638655048d04ce308812b906a2b0a091c0131949045e0c88115808206c2083c15f00a2397a082c041041d03c604c884281b71b4c17840d7894e04aa06ac15f07b5034e0af8814818f08b40e5859f065221fc5f040bf98ee1da205dc29f02f502b63288655054a402c5a2407d9aaa37bc1318cac80e301c46aa8ae080e31844619861115ce01f403884b10aee1b5a03ec4f9036501c65708cd100fa004c25680710aee1e7416c80ac80e3004c038807d1aa602ec25685eb037e0cdc67f88cb00be185c0b487e71d0d02ee67f8777017501c63088ae70c2230cc038807d13be31b406b40bb8692034c15440718c2230cc32480bf00fa33fc03880c70dbe186c3a787070c2225bc0b486550e8e1edc5a480bb1585031e3248d53135233fc03e84ad0bd606fc03880bf0dbe186c3a78683063e031c0b487e707c5031e67f807d069212b43bb80c70551034e25380c7820a04aa05fc07d0c2231b4619409d8c92195409b407d8c222b9c3ce807c8127122c4fb407d802601f430889f1013a01f430889f500e2004c049409d80fa004c03880bf013a031630889f0813b04d404e40bf80fa)))) (q (q (q (ReplayFast.packedGroup 6 0x12c4098803f0df62204035c92d00da093c35c8661023e05bc035406d8006203a01fc15d026219e433e824f049a000c115816f007d00b6064893d180a2f6c206809b085e1bec33e824f049a000c1158a96802b018427184a5096218f431c8c1b19de161401689a519fe354c1a685170fe63a543ce86a320120052016c4e3096213a40168ce3027900b627184b119de023c112805f00c2306c1a584a500da0ffc7f0808110b1005601684ed0bc631541c8801517162e144918b8f173e155c563406d81ba354c4ff8b95170a248c4c580c9020d018667784e3094a027c27484b1063e018403e80370c72306c0988ce50b76338c1118a1f07fe01b43ca88210f7a209c42089150f4d027e3ee806081031e5441087bd104e026c174407d89c612942588cef09d201f43d4813d19c601f4019808f040e306c67781a5019a068c50f80db07fe01b434d8081000600042a940819be201ec7c0407d8bea023a00ec37d000e1bd4182801d01660ab2033c05d00c3138c27484b1027901660098c9c80ab3dfc1ec8e78808f2e343278b028083193c450403f9206259458e8a74807b012c2bb835504b216ca01dc8eb075d00be00182428057057c372402382be08b40dc8ad912721c5c39081bd0cf602dc1574021950e1e0200fcd0b07710056084820a800f02041824003800e000c3bc8c1118a5001e009803d0007004c00189eb0f3a007c00a8cb50c92001a00fc9eb00061e7465a801516d6193c003c8611869000e00380230076000c13e814b003e24d41798a4b015a02ac0178037005602a42bb80208047001c01d827d003e008c02086ab1d4a083a011c03b003e001c00180230aee0414525812501c6017c11f864902f6195441288c716920d64742402380060054460401f95c2000a003c0c5000709f409d80470006045c03e4003808e04ec01d801f01ce15dc5e180030b7615d42d983130446415c003802302c9000e09d801f0aee2f0c02380e7007632d40018c6d07d2035405482f3004302ac2f588e5007e008422b830d0875011e09d827d003e15dc023810502320c4a023c13b003e15dc01d810f196a17ac09086ab062616ec2d9806700c2011c00e880d0816021c04f8e51016204e41f2847b10a60c2c080805500b213d426080f2827315dc2d0833b1b01027e04f80d4824304ec00f810f007632d400180e3193a04bc001808300be1c2c09c82ff0ac234d4241812082731c2c371840b0ac234d4191890c81ab0f9406a828f0daa04e2087c13b0076043c00fc27d003d04ee00a8cb5151d027e5e5809e827301440ab409f813e15f419d83d11fcd0486028807e823300742f5860d03ca2f2c0ce819109ee0f34011875081cf15dc5e185eb0c4e13e40738577178633fc47c8c0f090e1ba208bc1750322140442686e102cd04163068bbf032210da077c1d91eb5039e11d843b0a2e00cc20e408b810608c407385608033263c09c40158026005400c803d807a1d4a029c3271405006600c803d8c121e1a00cc0530032004c00a803d008e30cc23d8ae7011601542ba8059081a339406a8c9d0c9e057c45e809901ce21d41f240e783f20342050c8591a51022e573856f0299014e00c8013002a022c573803d1866014c67280d5008e019c030847b00aa17fc277840b193a193c0af88bd058a318404c86f116c62edc1f280b100220fa2029c015002611ec00c808b00c213bc5738067007a011c619805300b2130467280d5193a193c0af88bd058a318404c86f7049618841da8513063e0ca438a83e480a70054009847b0032019c04580610bfe13bc01e80470816327432788bd18c21bdc37886210ace0914289831f0652014a045c01900260054573819d00aa064401e804700ce102c619827d08f617ec04580590982039c05881510142327432788bd058a111c63040e7802611ec26085fb09e2102c07983e51a521c44112858501aa06e464e88a71b6d022e0ce81910c1a21ac04585970b320b9c176408b894a183438885331812022c18e4053a01e0f9201ecc3318da039c11d8019002600540338c33095a17b423d85fb01de01842778ae7037e035407a80550b1a041402c803d07ca3274063815f00a61a4a082c01308f6163425685ed037e17ec64e815f00a61a4c06388091139014e2a0805281df005411d862b04fa18340c88cbd0bc2222a073cc33002a0064073801300ce018427780b108f6041402a858d01de0164260840f007a0f9464e864f018e08b445e869308d619da077c01300aa2b9c23d858d09de02c4256841501de06e46db8c9d18761cd2082cae701eb15bc4248c1a81cf09f400a80e715cd03ce1db870f045a3272077cce501a9039e0c8860d06de21aa06ac9870ce62562058c77f1581019e50a88d305162d1a030c8df16e60a2c5154059943223641458b5480ab0bec471828b16f1011e4678b370516284200ac01500321de4629401580761de402c850904fa011c0308014808f02c40338055047600ec3bc80590026006413e80d5015602b40cc883905ce153c265813b08b216fc7f484e313720ffc3cd876d008d035604180d501ce04644ff40e781060354073898b0a8226d206acc9d01aa039e0af80e681ab262c4ce869f1369019e03380b199ca03ca033c03b0ef2016400980190a1203cc0ce81410192020c5258c9d0e1608c441e8d3480ab) (ReplayFast.packedGroup 6 0x180c1364025946e08b457e401d821e03043a3801d1ae2347a00ec0c1169a04b45a9874719c6000405c80c114aa004c4f4822b021e02540238025116202b43c18b3b003a11ac049864d19b62d2c35f884500da2ad200ec0b9018229544588b3b01460254023846b0e8e048417a801d06b22d3a05cccb50e8d02563a380fb0e8e02e404a810e8173030401281250172292c45840b98e8e189400980ad01721d1c09280c113d22cec17a80eb021e0a7452a80b50456028c08280d91a2e00b206cc0d900b904160608b4f0e8e00945a9858b0a7a207c786897b0ece166a075c0c1169903660678d22818b0bd406340c3863e0c9405d8046804b0304012811919c62d52012c025018222c2057c327008d00960878747018200945a680959ae202ba012c025002603044f48095018625ec0928747015a02e40af824f0d7203ec3358b3b192e227404940c3821e339405740c18c9e043a057c64b0c9e2d4a052c505003600240e1811505b1023e1d486f48003079c0008ec08113373c75a406f8c9e024a006c3af008d000631b8633014a01140068001015e069403740018182029400680890bde029400280170bd605f4000808e818302940068045035201be635806f192102ae46e864f1169029666c849303cd028649589868113000c6ad40018b9a044c00082250bd617a42f7800d011236a4684408f8c6e18cc057836480db17ec1719020808f011c17a885c808f01b402380a080db217417a8b9d008f21740238d7101d5011e00980c503ea0294325864f04f602ac277885d196a338c07d8a4d01b2023c02382bb05321adc358806d0c42030c28987fd160902ae052864b04f6193c0fa80c502be33944b940a583ea031458980c10156339405240ab818a13bc42e8cb519c603ec53380d9008e23c414c86b70d622e2431080c30a261ff408740a18c9e2c2a04ec65b17e1024e3da806d8cea339400a806d166e024c05687a0812700545978977002627940368b3701262cc427787f1196a294407d8ce30456171c3008b29115a1ac406180a30d7a2cac13584a50432041480d863b0bb235cc3c6406d80262cbc0498b310a7e18444bb89e500da169c08e874f006d024e17a81ee806f195411f80030c222b9c6198c11006e31b40b6861b01ea027201bc23f0006192432a861115ce30cc00a8b6d167204ec30d8135026e11d40558199104a047c525840d006e2bbc27780130c2230cc5738a4b0caa2ce400a8b6d1822024c0ac8b27040a028201bc0150986219c5dd831105ee00da09dc6550006192459c8611182217cc309816d16ea004c64e813b053622fa09dc0990b7904e624a8b7e80a715541928052825b192c0874125821e04863268146822f057c63d88f081e3057c078410f96ae043c08c8c15134e045c5e9411f823232d460a41198c221d1a08bc7470026286c07d8cb519c62fbc2b28a8c821f196c601410d83ae076c79241098fa2024a083c5e10da1041642480ca812f025c040401d940e0074780410198da1df2073c0951b16039a05fc0bf0b8d027e437809f1202026447940f387221bd411440e5802a2b9a063cbf90c9e2d0204ec96908d2027466880e50c22192441280c70caa08c45738133164e005460d831f118212e462c8717203a1e14076c96f0e8d039e4b78932805b16ec2d9862505ea06a402e802c81c73394441864f10f5036e327845a81b3036446440d580061e4a068c003097d03360018178819700b462440c9996203b2062c1fd172d02de0af81b902161adc0948d1100e60772059c22d02be042c35b86b10c8e06f43c586431c2501560d788f4809722b432788d0807b374c28b40158166005401e8577016e21242dd8045009600343d980130346069406280010fa6201441087bd04fe01547c040c5800637c40378e78816f15dc01685b2816715dc01e8bb91de62124016401580262ee400a8d55007a15dc5dc810d109100f601e86d306162062058c57907e102b605c808e815302d4781409f812e02544e3408f8dda00be009802e810322243278890807f12dc16b8057007e20aa03ec70d165901ee398859d005101ae24084d2807f04b4019c1b7031100b60098015802a00b4006830b01c900b667784e30962005431c8037019600cc0168ed700f636e2019c4e30c7201842588cef002a00dc0658c1b007e00cc160403f99de138c31c84b1002a00dc0658228805b306c2718061002a366475984b10136249200ac015005a138c31c8d6e805b00540ae806109c612c460d8cef005a14240648c9d007e20844948ba714d60c2c5e4403f993a306c6778061005a1424064801502ba138c2588081007e01ac06885c11a72144a035cb8700d61c8433e824f049a000c1158a7a80d72b643d18be30b222f7a01fc6f70df6188433e89b2805b327460d801502ba018427184a5096233bc016807d007e020c04d89290646248a01fc01502ba138c2588c1b19de13a4098806b19de306c27184a500c201f4047831f177e005425884e9013e2e6c01f873b19de2e14409830b173e35845d1409f99de306c27184a500c201f4047831f177e005425884e90b0a0c8c4108bc5007e1bec394902307020e641858bc9179a13d42fc852a811f2f445d88323171d01f627184a500fa2d543278c1480fb306c00a84e3096233bc274807d0103350c041407d82ba)) (q (ReplayFast.packedGroup 6 0x1d605b823080730164116841102b6057c02d8ae7007208c449c8185194100e600a810100ea00e40018011073501d632780748137058c0c98a6c80eb056c03a80590822057c02d822d0006004400a810100f605e40b18083030a32840a78230810708b40e5893902ee08c41cd815280eb0054133805900b6000c2088ae7186602cc01b823080b7000c0898c32800700540098c9d01da2b9c619886700ea004c0dd800300b62b9c04d80d080eb06ec573815b1a6a020c0ac8411002a01d40618c3280eb01d4098801514ba30ca03ac0510192020c20880151866035c04d84ad01a601d41da817501ee046c345868d0d0a04a42898ad903c213b411881b70da1032604180c88117052c04584108193048c0a584d900a200540a384111866035c25680c30136034c064823109e22b640a181e30e3e0ed4180866113f605d2064c015186602e60ab80f4815b0144056409b8822005461980c301ae014401882310ade026c0b180ad8e7e2bdc1da81b70eba34fa04dc411002a040427781e31836085407f806a80eb005461980c30c9e34fc3738075002634b2045c15f0191020e0458083002a099c208810115ce30cc0ad812f01ae05e40b1887f046213c43c787170c3e1d62045c083002a099c0c28ae7002a099c0c9841118661c4443b887f0b0a0ed4118858309e21cd40ad868501ae144a041c49915cd01d60b880d30cc500ce20585fb0acd005657380b900ea004c64e8c330106193c04d8015019a1bc437d8411037a19f40198835037600440ad819f015900ce61980150822022c0978cd5043e042c0448d3502ba057c0ad82210066084205cc0750026024c0a38d2d01720554045812f1866102c2fd80150822026c3788bb701ab13bc278810d02c5026e619808b025e026c80580d51a6902e604981bb017201ec205814d002634b403a8c33002a1044008815f021234e40b2842e80eb01d40498c33002a1044194886702a101d66198083002a1044672801300ea022464e815b011603c40974075863e00543ee807481ab118c0b3409b81360692064c013025902e6573808b8116068c61940a79b6a3b540bf8ed6812b03946194071927208c202dc12504fe0352027c163076a1cfc1184011802230ca00ec0990329004602784b105a202e400880cf0039013e00980b900221044096811315ce06b40af84d90962025416880d90462013c5ea807100b602643478088809f12c406c82310f9a030c044805b1272039c2e28765014e264a00ec4b1012a0b4402781030192179400e817513463572064c1031005013e0ac804f0822022c097404f84620edc2088095009e06b421e88110e121a143278173193a035c0648ad901860b120b9c41102be33ec56c80c3010502ee06980bb02ea29040b98cc8802302542b98010835b056c04ac09518650696205842e834700542084075815e1042039c07500e63ae208cc119015e20ea0cfc12d0136048a0cec62718461f82073c0d301cd00c6278815b01ae05640188d348337193c03d419981a605c421a4197802627ba0cac0ad18ee00aa0c9c163023e10420c8c37d0655011e1c48046831f0e2c023418d872e011a0c5c3a3008d06261ca8046830b0e0c0234183873a011a0c0c477008d05fe1d2804682f711ac023417986b2011a0bbc549008d007624e801c82eb113c00e417389920072081c103003905c6253801c82d71f34017410d90fe08c2077c16b01de39ac0ea8e7281df043407741219532193c52c4003800604820b7c325008d03761d580dd008d03ce079804682db20dc670416b9e4a39840eb8f2882d320d40aa41658a261bec2e18bb4811730cc0098ae70aea00740b28c9d02d2219c6368083081a022a0b4cc6d0106026404d8089149634d20b3ca4b0111022e0418159065234e4045851310fe13bc0b1416595ce33940ad80d782be0162050c3d5076e035c00e403f8d661b2401f400380060282012c0030049039e00180e682c7000c0da4039800600e2038c00300e1056e001870a8117000c045412f800604ba0acc0030ac1055e001886882ab000c560415380062df20a8c0031649053600189868297000c4e0414780062e020a0c003188904ee0018bfe826f000c613413580062aaa096c003146d0496001891e8247000c4a5412180062562008c0030022258c547411f8a82011a001ccd115c2005400140d3882a0072067c0d915cd000e4608ae119ca000a05dcc17003900de258856f0176306c4b7888b124e1eac2f080cf06e5000e001812302be197a001c01301a600dc3a786b30e3208fc00186110a22170c1248c9c823b004c51340d781ae0a7a04ac4b1012a2b9a08cc45f008d045632780cc8143000c0504113949600ba056c15f049d003615a800c80f701ec05688af19c6044a03dcb49022601ec5a28cb514a6004c4f381150af2046459f864d167a00b424c804712f2057c2e386b70c42361c06241158f722c5c08a807b168a04746728978823b044c17a8119167e044c06384ef196a294c2e386b70d6218841fa802b08120c7c194811c801f0074314800e823b29040494119822635c403d8b44807f042c0ae803e822b004c4f341139d7a2d1a03dc64b16910006000807a821f0004422410580021672075c0010afd0366000835a8183000442b400f8002003a05cc0011ca1025600081be80db) (ReplayFast.packedGroup 6 0x9432c87ce800b193c00240098b66345c0418048800b00142c585210b0a00bc498808514bd0016009864f000a162c4f9858d05f615bc50e40058c9e009400d864f00120014292852900b217e4115802500f61bfc2778c810d62025c755831f0c821114214801f0125016632780050a4a018c004858b0b0a17e411584ef0e8a102402c8093111619344be87db16bd0166359822b0bf213bc3a28097084e10944b540058c9e001200dc07b081e102c0cc8092800b0024277822b0bf2001403986bf0e8a102400d8093081600f2002c00900c613bc115825d0b1a162c2fc8585056602540368093000a1c8c02c80d9130501b6012807b08161d1435f806d0fb6005443d409585b62ddc4c281c50271018e004822b0bf2022c0af86b70d62188435e8a6d0a4a190c03940098b1a162c2c2864f00122da40428b66807b009403d40098c9e162c2c6800316ee16142b88c21036e018c35881bd1d062afc00486bd09f22064400822b18de00f400a88bb012a01ec02880c0812b0974290843d014601b41fb85250a5202a2031c09502ba33fa02bc00500ae10d200ec0630039026e03180be80db018c036408d80c6023204bc06318e1025603182ba8123018c572400f905e003a047c06318c5022e03185c68113018c66d408780c6251a041cd23001d01fe03180de80fb06a40074079834e003a03ac06301c101ce031826880e3018c1354047804e01c4023818b1b6501c66dc818f1da101ae0358189030a3e42035cf8b008e3e22033c2ef057a03aa032c06500ce06240c68dfc80cf37e40c18f9a80cb3e2c6f9818b1f1d018e13e800e80ab116c04f82e1035e015404b80928037001421a4017807e1dd44fb40098036005c0048187038e128a02dc64b14bd000e6b88002805b00b4001401f803e000a02cc6bb0005015e685800280a7406c00140518c0e000a027c6050005012600180fb00b9011600180fb0189009e00180fb0006003c14e82a7008a068476b8eb705ea3b540138ecf0a4e031c22080b51d25009e0018045009e0bd400781a11d6e069c75881491dae0fdc0478ed31d921434184802700921a5c2b6856b032205841ea830303a600a2024c003008a0bd400781a11d6e069c75881491dae012414e82a712aa3b6404383ff071e3a4c0748ec304263254357404f8006003c02482a7199e01cc03f40458092011475c40498006003c15381a9009203ec05382f500cd0126001800f035236d41538077028a3a9a022c0791b6900fe32789d480730bd4001403781261c343da800300de004c509802f14fa00ac21e809319c600c4468817b0a9900c600181ab005900be65a8002805714ec012c0fb0005008e02985588023119c231807c800b12b422e80030c4a040431c85bb002206a40024011800618e42dd86250352004200acce300050046001901b0c0a040431c85b307620ffc35a400f8c4a000a002c003203618140794003812a00ac32780110246104400284d902ae003c00a8ae7186604cc52e80c3067e0cbc0988023000604ac0dd82410296022c028851303c61c7c39082150cc219ec08d81e10b7603dc0db863b1ffd000e0078c33002a306c25681330022048c00284d9000604041558091004a08c467b80bb014201ac07c83fd1e3d009600a8c3301722b9a011cae701aa1042008c00509b2003c0088023026e004c066812d004a2b9c0188ce50115008e32d802a801f30cc0098c9d15ce00e400780150f9a00bc015800508220564327816f0376052c0458023039608c443f8192801f003c01b4039801e004c0158c9d106a003c0098ae7002a12b4015800508220564327816f03760b640a580d9004608c201bc8350055003e0098c9d00560454208803702be00440028ae70056003c0ac816f0c9e048c09a822b057224e40b180ad0461003e208803702be00540dd8011000a12b469a815900a205bc00781b71a36369c354819304c2198a01bc1bb02b500ae0dd8c33005600440028151082200540b580131a5a00dc0b7805a806f00ac0088155002a00140b58411029a004c696815f045a05445738031800a104400a8037018601c2015c013082200140a88c33029a049402880151a5a057c57380c3006206dc68d86a90d5a1a14334802b15b2013c1f14031800a0544619814d1a5a0494028800f802a104457380c3000a003c11880310331003e00a80c302be2bdc0b184ef02860ed4083888a800b30cc573849900260054133800302020ccc0ad800f002e0124002804500c601943d9817d044e0be4077400f802a003c259803915ce15e467783f10636222a01cc015068a003c2598039014a033a01cc30b15cd003e02c8c33001e00541338113007200fc02b808b02161adc310808300ea21fc32c814080eb052c03a841080af193c007403f802220d40074039802a099c008803901120404007864f027605ec2c084b300ae1b6c0018ae71af20412007c011002a099c001810100f6051c0aa8c330226026c01c803f01121bfc0bd85d1001d026e6198113002205541168147002a040403d8267000610440a687cd02be0224124817b0d621bf42e880d300b60c7c67440838136104202dc155045a05340af82490d6e1884015808302c5000e0dd8002807312d444282108007000c00881690006005401c826700b62b9c01b8c3280b70164208815b00b6))) (q (q (ReplayFast.packedGroup 5 0x1af400e8217013a009400a810f00610076012807b045600bc00a80710cb62fc4672802d0062043c5c9856f15b605b45fd401780ae006c012800d0006002c115802f0126193c5e78037002e023c35f86b311da0066672899a802f015c10c810f0ce9003602b800b00e600540018025001a02ac00b800f09c1005e0cd8bf4801f026411580a3011219fc03a807700fd0036055805700c6193c5ee846317e9002e0178073024200bc005805700de29f2005c52100160c7c0578329003a005a005c01b19ca00340298051005e0054001800b005e005443c846312c1003600d802f002a1484001800d001e126400e831f001600644b3401d803634a403e85790932009409f83af00760fdc101400f805e0054001801d00160ca4007401d803600640178ce512cd006600d864f005e33944af4017805e003e53b864f149d003600d8003002a00bc057800b023e0064003400b803a010444a4007802a038a002c0af0121000e0f48057003e006c001803f0696005c0128015000a013c01080dc800b015c00d8003003e00fc011834b002a005c0148025005e002c172800700aa00140138ecd200a062c6d84007807e005c014805f00ae009400f800b05ca00bc01f819d0036000c011834b002a005c040800700ca0bac0078067027a02f408888f6800f00540128039000d002e02b801b0006007c01f80230696005c0178015001a01f466780830b76049c31c813d09ce1a84021800b1aba00140358f8e800b015c00f801b000600fc1a58015002e00bc002805b00aa0ba201fc057002a005c01480250036007c00284af1a5202c403e82e501b6011a00bc01b10ce0054040801f004a016400d8003000a005c087864f0239005e02b801b0006007c011834b002a02040128059005e005c1758f8c8053339400d401f83d2006c012802f000a00e40298ce5001200b443385d901961a84200863b0ade16c402e803501fa01e4014801718ce193c4ad4005803e021401789c313ee17f403989ed004a01ec03684ef023e00140bc850f0c3a14aa00fc1e913ee01cc4f68015010200bc01c80250036007c03180310012043c35080b5007e3bda042c05703d201cc4f680930652278c433801a80e7000c00d406d8072065a00dc015003500de02b8037125d006e473801300ae100c00d80990f69018e02b809308c601ea02cc057030205ec506401b8036016202dcac51415008e02b802280b3004c201401f802600bc4e180a300f5006e017801f00b2006c02d40598c9e007a024c05700dd007e00d801f005e298a00fc01b0cb200bc554401b8456006c02b8093010e00f200dc0570f6a199435c866b18c2) (ReplayFast.packedGroup 3 0x60411580048003015c006800b0036000c012800f000201ec00b864f179e11cc5f88ce510ce267c2038bae8003003c00684ef0006002c115801b002a0004231840b001200cc327801e8013006c00a8003117e339403488828003015c00d800f00a6174c2908025001600bc00a804911a200440518ce5001200b44338061133616c405a805d006a01e4000804c801f015c006800b002a000c007804b0036005c277822b002a007445f8033003f3394358808b10f5007600b84ef0c02193c205822b002a01a46418883065212644664017804a00544d5400f80360094006800b0c0200bc0018017001e01ec32787f70d62)) (q (ReplayFast.packedGroup 2 0x21c04688e114962512004c0130cb60012000c0130001001e02b8be0800b015c0498001000600e400a802f116e296c14c803c8003000c005822b001a000408f80050232015c277801b0126012408b8018800b001402b802a800b0034000800b000600140068001023e000c00580af0136001c00d40058132) (ReplayFast.packedGroup 1 0x26001401c80010c9e01cc0048007185a307c0098003003600bc0228867153e102c5e3822b0652))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27516 : (runProg 6 (evenMask 217) (s27516,get4 s27516 0) p27516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h23 h64 h74 h79 h84 h96 h104 h108 h116 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s27516 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4460 u96 96),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1158 71),(R Z5362 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z5819,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z6856,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),Z4782,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1397,Z5476,Z1397,Z1397⟩,⟨Z2295,Z6060,Z2295,Z2295⟩,⟨Z3437,(R Z7012 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z632,Z4956,Z632,Z632⟩,⟨(R u64 Z1626 64),(R Z5588 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2547 121),Z6380,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3719,(R Z7274 u108 108),Z3719,Z3719⟩⟩,⟨⟨Z932,(R Z5242 u96 96),Z932,Z932⟩,⟨Z1820,(R (R Z5652 u96 96) u127 127),Z1820,Z1820⟩,⟨(R u126 Z2818 126),(R Z6656 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4044,(R (R Z7761 u104 104) u116 116),Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4548,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1212,Z5401,Z1212,Z1212⟩,⟨(R u121 Z2126 121),(R Z5849 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6884 u74 74),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z493,(R Z4812 u127 127),Z493,Z493⟩,⟨(R u84 Z1434 84),Z5503,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2346,(R Z6136 u74 74),Z2346,Z2346⟩,⟨Z3519,(R Z7072 u74 74),Z3519,Z3519⟩⟩,⟨⟨Z680,(R (R Z4990 u96 96) u127 127),Z680,Z680⟩,⟨Z1715,(R Z5604 u96 96),Z1715,Z1715⟩,⟨Z2613,Z6440,Z2613,Z2613⟩,⟨Z3783,(R Z7483 u108 108),Z3783,Z3783⟩⟩,⟨⟨(R u84 Z1004 84),Z5287,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1836,(R Z5706 u127 127),Z1836,Z1836⟩,⟨(R Z2875 u127 127),Z6723,(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨Z4224,(R Z7798 u104 104),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4644,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u121 Z1279 121),Z5423,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R Z5870 u127 127),Z2198,Z2198⟩,⟨(R u64 Z3219 64),(R Z6900 u74 74),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z550,Z4838,Z550,Z550⟩,⟨Z1490,(R Z5519 u96 96),Z1490,Z1490⟩,⟨Z2413,Z6232,Z2413,Z2413⟩,⟨Z3575,(R Z7137 u74 74),Z3575,Z3575⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5048,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1754,(R Z5620 u96 96),Z1754,Z1754⟩,⟨Z2669,Z6508,Z2669,Z2669⟩,⟨Z3830,Z7575,Z3830,Z3830⟩⟩,⟨⟨Z1054,(R Z5312 u127 127),Z1054,Z1054⟩,⟨Z1902,Z5741,Z1902,Z1902⟩,⟨(R u57 Z2945 57),Z6757,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4316,(R Z7842 u116 116),Z4316,Z4316⟩⟩⟩,⟨⟨⟨Z298,(R Z4720 u127 127),Z298,Z298⟩,⟨Z1347,(R Z5441 u96 96),Z1347,Z1347⟩,⟨Z2245,Z5996,Z2245,Z2245⟩,⟨Z3322,Z6952,Z3322,Z3322⟩⟩,⟨⟨Z570,(R Z4897 u127 127),Z570,Z570⟩,⟨Z1560,Z5562,Z1560,Z1560⟩,⟨(R u64 Z2474 64),Z6300,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3658,Z7192,Z3658,Z3658⟩⟩,⟨⟨(R Z887 u20 20),Z5213,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5636 u96 96),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2757,Z6576,Z2757,Z2757⟩,⟨Z3881,(R Z7650 u116 116),Z3881,Z3881⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5340 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5782 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6819,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4472,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1167 71),Z5371,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z5829,Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R Z6861 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4786 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1404,Z5484,Z1404,Z1404⟩,⟨(R (R Z2320 u46 46) u61 61),Z6080,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3451,(R (R Z7032 u108 108) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R Z647 u79 79),(R Z4978 u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u1 Z1666 1),(R Z5592 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z6394 u116 116),Z2560,Z2560⟩,⟨Z3737,(R Z7284 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5246 u96 96) u127 127),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1824,(R Z5671 u127 127),Z1824,Z1824⟩,⟨Z2827,(R (R Z6676 u104 104) u108 108),Z2827,Z2827⟩,⟨Z4064,Z7769,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4594,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1235,Z5408,Z1235,Z1235⟩,⟨Z2151,Z5854,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6888 u74 74),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z522,(R Z4826 u96 96),Z522,Z522⟩,⟨(R Z1443 u96 96),(R Z5507 u127 127),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u126 Z2382 126),Z6172,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3530,(R (R Z7078 u74 74) u108 108),Z3530,Z3530⟩⟩,⟨⟨(R Z700 u74 74),Z5010,(R Z700 u74 74),(R Z700 u74 74)⟩,⟨Z1729,(R Z5608 u96 96),Z1729,Z1729⟩,⟨Z2632,Z6456,Z2632,Z2632⟩,⟨Z3792,Z7515,Z3792,Z3792⟩⟩,⟨⟨(R u84 Z1013 84),Z5296,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1848,(R Z5716 u127 127),Z1848,Z1848⟩,⟨Z2885,(R Z6731 u74 74),Z2885,Z2885⟩,⟨(R Z4252 u127 127),(R (R Z7810 u104 104) u116 116),(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4666,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5429,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2213,Z5956,Z2213,Z2213⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6909,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z554,(R Z4848 u127 127),Z554,Z554⟩,⟨Z1498,Z5532,Z1498,Z1498⟩,⟨Z2429,Z6248,Z2429,Z2429⟩,⟨Z3591,(R (R Z7147 u74 74) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),(R Z5055 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R (R Z5624 u96 96) u127 127),Z1758,Z1758⟩,⟨Z2678,Z6524,Z2678,Z2678⟩,⟨Z3840,(R Z7593 u108 108),Z3840,Z3840⟩⟩,⟨⟨Z1070,Z5318,Z1070,Z1070⟩,⟨Z1914,Z5748,Z1914,Z1914⟩,⟨(R u121 Z2949 121),Z6766,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4340⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z4732 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1363,Z5454,Z1363,Z1363⟩,⟨Z2250,Z6020,Z2250,Z2250⟩,⟨Z3326,Z6973,Z3326,Z3326⟩⟩,⟨⟨Z589,(R Z4903 u127 127),Z589,Z589⟩,⟨(R (R Z1600 u79 79) u96 96),Z5573,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6316,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3675,Z7227,Z3675,Z3675⟩⟩,⟨⟨Z899,(R Z5222 u96 96),Z899,Z899⟩,⟨Z1797,(R Z5640 u96 96),Z1797,Z1797⟩,⟨Z2769,(R Z6588 u108 108),Z2769,Z2769⟩,⟨Z3990,Z7659,Z3990,Z3990⟩⟩,⟨⟨Z1105,(R Z5344 u96 96),Z1105,Z1105⟩,⟨Z1959,(R Z5787 u127 127),Z1959,Z1959⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6830,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1174 71),Z5380,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),(R Z5834 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,Z6866,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),(R Z4798 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1413,Z5492,Z1413,Z1413⟩,⟨Z2330,(R Z6094 u116 116),Z2330,Z2330⟩,⟨Z3458,(R Z7044 u74 74),Z3458,Z3458⟩⟩,⟨⟨Z653,(R Z4982 u96 96),Z653,Z653⟩,⟨(R u65 Z1694 65),(R Z5596 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6408,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3756,Z7299,Z3756,Z3756⟩⟩,⟨⟨(R u84 Z952 84),Z5261,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1828,Z5691,Z1828,Z1828⟩,⟨Z2852,(R Z6690 u108 108),Z2852,Z2852⟩,⟨Z4100,(R Z7777 u104 104),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1254 57),(R Z5414 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5859 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3199 126),(R Z6892 u74 74),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4830 u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5511 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),Z6192,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3563,(R (R Z7090 u74 74) u104 104),Z3563,Z3563⟩⟩,⟨⟨Z758,(R Z5028 u127 127),Z758,Z758⟩,⟨Z1741,(R Z5612 u96 96),Z1741,Z1741⟩,⟨(R Z2660 u116 116),Z6472,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3801,(R Z7541 u104 104),Z3801,Z3801⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5303,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5730,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2908,(R Z6740 u74 74),Z2908,Z2908⟩,⟨Z4274,(R (R Z7823 u104 104) u108 108),Z4274,Z4274⟩⟩⟩,⟨⟨⟨Z267,Z4688,Z267,Z267⟩,⟨Z1319,(R Z5433 u96 96),Z1319,Z1319⟩,⟨(R Z2236 u108 108),Z5972,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6923,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z558,(R Z4867 u127 127),Z558,Z558⟩,⟨(R u126 Z1536 126),(R Z5541 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6268,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3608,(R (R Z7156 u74 74) u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z845 65),Z5198,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R Z5628 u96 96),Z1762,Z1762⟩,⟨(R Z2691 u20 20),Z6544,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3860,(R Z7621 u116 116),Z3860,Z3860⟩⟩,⟨⟨Z1075,Z5325,Z1075,Z1075⟩,⟨Z1922,Z5766,Z1922,Z1922⟩,⟨(R u121 Z2953 121),Z6786,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4360⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R Z4738 u96 96),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1388,Z5459,Z1388,Z1388⟩,⟨Z2254,(R Z6032 u74 74),Z2254,Z2254⟩,⟨Z3341,Z6983,Z3341,Z3341⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z4936 u127 127),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5578,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u57 Z2512 57),Z6338,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3707,Z7248,Z3707,Z3707⟩⟩,⟨⟨(R u84 Z904 84),(R Z5234 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1808,(R Z5644 u96 96),Z1808,Z1808⟩,⟨(R u126 Z2803 126),Z6608,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z4002,Z7672,Z4002,Z4002⟩⟩,⟨⟨Z1114,(R Z5348 u96 96),Z1114,Z1114⟩,⟨(R Z1974 u104 104),(R Z5801 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3019 57),(R Z6846 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4432 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4524,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1197,Z5395,Z1197,Z1197⟩,⟨(R u121 Z2119 121),Z5839,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3091,(R (R Z6874 u104 104) u108 108),Z3091,Z3091⟩⟩,⟨⟨Z456,Z4803,Z456,Z456⟩,⟨Z1424,(R Z5498 u127 127),Z1424,Z1424⟩,⟨Z2339,(R Z6120 u74 74),Z2339,Z2339⟩,⟨Z3501,(R Z7059 u74 74),Z3501,Z3501⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4986 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5600 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2608 u116 116),Z6428,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3776,Z7353,Z3776,Z3776⟩⟩,⟨⟨(R u84 Z998 84),Z5275,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1832,Z5699,Z1832,Z1832⟩,⟨Z2858,(R Z6712 u116 116),Z2858,Z2858⟩,⟨Z4196,(R (R Z7787 u104 104) u108 108),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4630,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1271 121),(R Z5418 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2187 u74 74),Z5864,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u126 Z3207 126),(R (R Z6896 u74 74) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z546,(R Z4834 u96 96),Z546,Z546⟩,⟨Z1476,(R Z5515 u96 96),Z1476,Z1476⟩,⟨Z2401,Z6212,Z2401,Z2401⟩,⟨Z3569,(R (R Z7123 u74 74) u104 104),Z3569,Z3569⟩⟩,⟨⟨Z777,Z5040,Z777,Z777⟩,⟨Z1749,(R (R Z5616 u96 96) u127 127),Z1749,Z1749⟩,⟨(R Z2664 u116 116),(R Z6488 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3808,(R Z7553 u108 108),Z3808,Z3808⟩⟩,⟨⟨Z1032,Z5307,Z1032,Z1032⟩,⟨Z1888,Z5736,Z1888,Z1888⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z6746 u74 74) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨Z4298,(R Z7830 u116 116),Z4298,Z4298⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4704,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1339 u74 74),(R Z5437 u96 96),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R Z2240 u108 108),Z5984,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6938,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z563,Z4881,Z563,Z563⟩,⟨(R Z1547 u96 96),Z5551,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u64 Z2462 64),Z6284,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3633,(R (R Z7166 u74 74) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z856 65),Z5206,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z5632 u96 96),Z1773,Z1773⟩,⟨(R (R Z2741 u54 54) u61 61),Z6560,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3864,Z7634,Z3864,Z3864⟩⟩,⟨⟨Z1082,Z5332,Z1082,Z1082⟩,⟨Z1928,Z5774,Z1928,Z1928⟩,⟨(R u121 Z2957 121),Z6809,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4380⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),Z4769,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1392,Z5464,Z1392,Z1392⟩,⟨Z2258,Z6048,Z2258,Z2258⟩,⟨Z3425,(R Z6999 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z609,Z4950,Z609,Z609⟩,⟨(R u64 Z1615 64),(R Z5583 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2538 121),Z6356,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3713,Z7262,Z3713,Z3713⟩⟩,⟨⟨Z909,(R Z5238 u96 96),Z909,Z909⟩,⟨Z1816,(R Z5648 u96 96),Z1816,Z1816⟩,⟨(R u126 Z2812 126),(R Z6640 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4014,(R Z7737 u108 108),Z4014,Z4014⟩⟩,⟨⟨Z1125,Z5352,Z1125,Z1125⟩,⟨(R u71 Z2018 71),(R Z5810 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),(R Z6851 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4442 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4462 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1161 71),Z5363,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2024 u104 104),(R Z5822 u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3034 57),Z6857,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,(R Z4783 u127 127),Z387,Z387⟩,⟨Z1398,Z5479,Z1398,Z1398⟩,⟨Z2310,Z6064,Z2310,Z2310⟩,⟨Z3443,Z7015,Z3443,Z3443⟩⟩,⟨⟨Z635,Z4964,Z635,Z635⟩,⟨(R Z1627 u30 30),(R Z5589 u96 96),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u121 Z2550 121),(R Z6386 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3722,(R Z7276 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5243 u96 96),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1821,Z5658,Z1821,Z1821⟩,⟨Z2821,Z6664,Z2821,Z2821⟩,⟨(R Z4048 u127 127),(R Z7763 u108 108),(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z4562,Z35,Z35⟩,⟨(R u84 Z1215 84),(R Z5402 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2128 121),Z5850,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6885 u74 74),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z503,(R Z4813 u96 96),Z503,Z503⟩,⟨(R u84 Z1435 84),Z5504,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2347,(R Z6148 u74 74),Z2347,Z2347⟩,⟨Z3521,(R Z7073 u74 74),Z3521,Z3521⟩⟩,⟨⟨Z681,Z5000,Z681,Z681⟩,⟨Z1723,(R Z5605 u96 96),Z1723,Z1723⟩,⟨Z2619,(R Z6444 u116 116),Z2619,Z2619⟩,⟨Z3784,Z7503,Z3784,Z3784⟩⟩,⟨⟨(R u84 Z1007 84),Z5289,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1837,(R Z5707 u127 127),Z1837,Z1837⟩,⟨(R Z2876 u127 127),Z6724,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4236,(R Z7799 u108 108),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4648 u127 127),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u121 Z1280 121),Z5425,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,(R Z5871 u127 127),Z2207,Z2207⟩,⟨(R u64 Z3220 64),Z6903,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z551,Z4839,Z551,Z551⟩,⟨Z1495,(R (R Z5520 u96 96) u127 127),Z1495,Z1495⟩,⟨(R (R Z2423 u15 15) u39 39),Z6236,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3579,(R (R Z7140 u74 74) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z5049,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1755,(R Z5621 u96 96),Z1755,Z1755⟩,⟨Z2672,Z6512,Z2672,Z2672⟩,⟨Z3833,Z7577,Z3833,Z3833⟩⟩,⟨⟨Z1056,(R Z5314 u96 96),Z1056,Z1056⟩,⟨Z1903,(R Z5742 u127 127),Z1903,Z1903⟩,⟨(R u57 Z2946 57),Z6758,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4320 u96 96),(R (R (R Z7844 u104 104) u108 108) u116 116),(R Z4320 u96 96),(R Z4320 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4724,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1349,(R (R Z5442 u96 96) u127 127),Z1349,Z1349⟩,⟨Z2246,Z6004,Z2246,Z2246⟩,⟨Z3323,(R Z6955 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z571,Z4899,Z571,Z571⟩,⟨Z1566,Z5564,Z1566,Z1566⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6304,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3671,(R Z7198 u108 108),Z3671,Z3671⟩⟩,⟨⟨(R u84 Z891 84),Z5218,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1793,(R (R Z5637 u96 96) u127 127),Z1793,Z1793⟩,⟨Z2758,Z6580,Z2758,Z2758⟩,⟨Z3976,Z7652,Z3976,Z3976⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5341 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5784,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z6820,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4474,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1169 71),(R Z5372 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R Z5831 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),Z6863,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4787,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1406,Z5485,Z1406,Z1406⟩,⟨Z2323,(R Z6082 u104 104),Z2323,Z2323⟩,⟨Z3454,(R Z7037 u74 74),Z3454,Z3454⟩⟩,⟨⟨(R Z649 u79 79),(R Z4979 u96 96),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u1 Z1672 1),(R Z5593 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2563,(R Z6396 u116 116),Z2563,Z2563⟩,⟨Z3738,(R Z7287 u108 108),Z3738,Z3738⟩⟩,⟨⟨(R u84 Z945 84),Z5256,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1825,Z5678,Z1825,Z1825⟩,⟨Z2830,(R Z6680 u104 104),Z2830,Z2830⟩,⟨Z4068,(R Z7771 u104 104),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4600,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1239 57),Z5410,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5855,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6889 u74 74),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z529,(R Z4827 u96 96),Z529,Z529⟩,⟨Z1447,(R Z5508 u127 127),Z1447,Z1447⟩,⟨(R u126 Z2384 126),Z6176,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3531,(R Z7081 u74 74),Z3531,Z3531⟩⟩,⟨⟨(R Z701 u74 74),(R Z5011 u127 127),(R Z701 u74 74),(R Z701 u74 74)⟩,⟨Z1735,(R Z5609 u96 96),Z1735,Z1735⟩,⟨Z2634,Z6460,Z2634,Z2634⟩,⟨Z3793,(R Z7529 u116 116),Z3793,Z3793⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5297 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5717,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u64 Z2887 64),(R Z6732 u74 74),(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨Z4260,(R (R Z7813 u108 108) u116 116),Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4668,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5430 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2214,Z5962,Z2214,Z2214⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6911,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z555,Z4857,Z555,Z555⟩,⟨Z1499,Z5534,Z1499,Z1499⟩,⟨Z2432,Z6252,Z2432,Z2432⟩,⟨Z3593,(R Z7149 u74 74),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z817 1),(R Z5056 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,(R Z5625 u96 96),Z1759,Z1759⟩,⟨Z2680,(R Z6528 u116 116),Z2680,Z2680⟩,⟨Z3854,Z7602,Z3854,Z3854⟩⟩,⟨⟨Z1072,Z5320,Z1072,Z1072⟩,⟨Z1919,(R Z5749 u127 127),Z1919,Z1919⟩,⟨(R u121 Z2950 121),Z6770,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4348⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4734,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1364,Z5455,Z1364,Z1364⟩,⟨Z2251,(R Z6022 u116 116),Z2251,Z2251⟩,⟨Z3327,Z6975,Z3327,Z3327⟩⟩,⟨⟨(R Z593 u74 74),Z4921,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5575,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6328,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3677,Z7229,Z3677,Z3677⟩⟩,⟨⟨(R u84 Z901 84),Z5224,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1799,(R Z5641 u96 96),Z1799,Z1799⟩,⟨Z2770,Z6592,Z2770,Z2770⟩,⟨Z3992,Z7661,Z3992,Z3992⟩⟩,⟨⟨Z1107,(R Z5345 u96 96),Z1107,Z1107⟩,⟨(R Z1971 u104 104),(R Z5788 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6832,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4508,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1175 71),(R Z5381 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),(R Z5836 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z3077 64),(R Z6867 u116 116),(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R Z436 u74 74),Z4799,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1415 u20 20),(R Z5493 u127 127),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2332,Z6100,Z2332,Z2332⟩,⟨Z3489,(R (R Z7048 u74 74) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z654,(R Z4983 u96 96),Z654,Z654⟩,⟨(R u65 Z1695 65),(R (R Z5597 u96 96) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6412,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3757,Z7323,Z3757,Z3757⟩⟩,⟨⟨Z961,(R Z5267 u127 127),Z961,Z961⟩,⟨Z1829,(R Z5692 u127 127),Z1829,Z1829⟩,⟨Z2854,(R Z6692 u108 108),Z2854,Z2854⟩,⟨Z4104,Z7779,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4620 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1265 121),Z5415,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2183 u108 108),(R Z5861 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3204 126),(R Z6893 u74 74),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z543,(R Z4831 u96 96),Z543,Z543⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5512 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6196,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3564,(R (R Z7091 u74 74) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u8 Z769 8),Z5034,(R u8 Z769 8),(R u8 Z769 8)⟩,⟨Z1743,(R Z5613 u96 96),Z1743,Z1743⟩,⟨(R Z2661 u116 116),(R Z6476 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3803,Z7543,Z3803,Z3803⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5304,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5731 u127 127),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6741 u74 74),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨Z4276,(R (R Z7825 u104 104) u116 116),Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4692 u127 127),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1336,(R Z5434 u96 96),Z1336,Z1336⟩,⟨(R Z2237 u108 108),Z5976,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6924,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z560,Z4874,Z560,Z560⟩,⟨(R u126 Z1544 126),Z5545,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6272,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3613,(R (R Z7158 u74 74) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),Z5199,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,(R Z5629 u96 96),Z1763,Z1763⟩,⟨Z2719,Z6548,Z2719,Z2719⟩,⟨Z3861,Z7622,Z3861,Z3861⟩⟩,⟨⟨Z1076,(R Z5326 u127 127),Z1076,Z1076⟩,⟨Z1923,(R Z5767 u127 127),Z1923,Z1923⟩,⟨(R u121 Z2954 121),(R Z6789 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4364⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),Z4749,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1389,Z5460,Z1389,Z1389⟩,⟨Z2255,Z6036,Z2255,Z2255⟩,⟨Z3375,Z6985,Z3375,Z3375⟩⟩,⟨⟨(R Z597 u108 108),Z4937,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1611,(R Z5580 u127 127),Z1611,Z1611⟩,⟨(R u57 Z2515 57),Z6340,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3708,(R Z7253 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u84 Z905 84),(R Z5235 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1813,(R Z5645 u96 96),Z1813,Z1813⟩,⟨(R u126 Z2806 126),(R Z6624 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z4008,Z7688,Z4008,Z4008⟩⟩,⟨⟨Z1115,(R Z5349 u96 96),Z1115,Z1115⟩,⟨Z1975,Z5805,Z1975,Z1975⟩,⟨(R u57 Z3020 57),Z6848,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4434 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4532,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u8 Z1198 8),(R Z5396 u127 127),(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨(R u121 Z2121 121),Z5841,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3095 u58 58),(R (R Z6876 u104 104) u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z459,Z4804,Z459,Z459⟩,⟨(R u84 Z1428 84),Z5499,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2342,(R Z6124 u74 74),Z2342,Z2342⟩,⟨Z3503,(R Z7060 u74 74),Z3503,Z3503⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4987 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5601 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u116 116),(R Z6430 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3778,(R Z7358 u108 108),Z3778,Z3778⟩⟩,⟨⟨(R u84 Z999 84),(R Z5276 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1833,Z5700,Z1833,Z1833⟩,⟨(R Z2872 u127 127),(R Z6713 u74 74),(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨Z4200,(R (R Z7789 u104 104) u116 116),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4632,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1274 121),Z5420,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z5865 u127 127),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u126 Z3208 126),(R (R Z6897 u74 74) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z547,(R Z4835 u96 96),Z547,Z547⟩,⟨Z1479,(R Z5516 u96 96),Z1479,Z1479⟩,⟨Z2402,(R Z6214 u104 104),Z2402,Z2402⟩,⟨Z3570,(R Z7128 u74 74),Z3570,Z3570⟩⟩,⟨⟨Z797,(R Z5041 u127 127),Z797,Z797⟩,⟨Z1750,(R Z5617 u96 96),Z1750,Z1750⟩,⟨Z2665,Z6492,Z2665,Z2665⟩,⟨Z3809,Z7569,Z3809,Z3809⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5308,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1898,(R Z5737 u127 127),Z1898,Z1898⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6749,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨Z4304,Z7831,Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z4708 u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1340 u74 74),(R Z5438 u96 96),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2241,Z5988,Z2241,Z2241⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6944 u116 116),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z564,(R Z4882 u127 127),Z564,Z564⟩,⟨Z1553,(R Z5558 u127 127),Z1553,Z1553⟩,⟨Z2463,(R Z6288 u116 116),Z2463,Z2463⟩,⟨Z3645,(R (R (R Z7168 u74 74) u108 108) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z859,(R Z5207 u127 127),Z859,Z859⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5633 u96 96),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6562 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3866,Z7636,Z3866,Z3866⟩⟩,⟨⟨Z1088,Z5336,Z1088,Z1088⟩,⟨Z1931,Z5777,Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z6811,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4388⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),(R Z4771 u96 96),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1393,Z5471,Z1393,Z1393⟩,⟨Z2259,Z6052,Z2259,Z2259⟩,⟨Z3427,Z7001,Z3427,Z3427⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z4951 u127 127),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u64 Z1616 64),(R Z5585 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2541 121),Z6360,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3715,Z7266,Z3715,Z3715⟩⟩,⟨⟨Z910,(R Z5239 u96 96),Z910,Z910⟩,⟨Z1817,(R (R Z5649 u96 96) u127 127),Z1817,Z1817⟩,⟨(R u126 Z2813 126),Z6644,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4022,Z7738,Z4022,Z4022⟩⟩,⟨⟨Z1126,Z5353,Z1126,Z1126⟩,⟨(R u71 Z2019 71),(R Z5813 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),(R Z6852 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4448 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4464 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1163 71),Z5366,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u8 Z2043 8),Z5826,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u121 Z3046 121),(R Z6858 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4784,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1400,(R Z5480 u127 127),Z1400,Z1400⟩,⟨(R (R Z2316 u46 46) u61 61),Z6068,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,(R Z7020 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z644,(R Z4965 u127 127),Z644,Z644⟩,⟨Z1659,(R Z5590 u96 96),Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z6390,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3733,(R Z7278 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5244 u96 96),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1822,Z5661,Z1822,Z1822⟩,⟨Z2825,(R Z6668 u116 116),Z2825,Z2825⟩,⟨Z4060,(R (R Z7764 u108 108) u116 116),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4582,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1221 84),Z5404,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2140,(R Z5851 u127 127),Z2140,Z2140⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z6886 u74 74),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z4824,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1436,(R Z5505 u127 127),Z1436,Z1436⟩,⟨(R u126 Z2377 126),(R (R Z6150 u74 74) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3522,(R Z7074 u74 74),Z3522,Z3522⟩⟩,⟨⟨Z692,(R Z5001 u127 127),Z692,Z692⟩,⟨Z1724,(R Z5606 u96 96),Z1724,Z1724⟩,⟨Z2620,Z6448,Z2620,Z2620⟩,⟨Z3786,Z7505,Z3786,Z3786⟩⟩,⟨⟨(R u84 Z1008 84),Z5290,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1838,Z5712,Z1838,Z1838⟩,⟨(R Z2877 u127 127),Z6725,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z4240,(R Z7801 u116 116),Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4656,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1290,Z5426,Z1290,Z1290⟩,⟨Z2210,(R Z5872 u127 127),Z2210,Z2210⟩,⟨(R u64 Z3221 64),Z6905,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z552,Z4843,Z552,Z552⟩,⟨Z1496,Z5527,Z1496,Z1496⟩,⟨(R (R Z2425 u15 15) u39 39),Z6240,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3581,(R Z7145 u74 74),Z3581,Z3581⟩⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R Z5050 u127 127),(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨Z1756,(R Z5622 u96 96),Z1756,Z1756⟩,⟨Z2674,(R Z6516 u104 104),Z2674,Z2674⟩,⟨Z3835,Z7578,Z3835,Z3835⟩⟩,⟨⟨Z1058,Z5316,Z1058,Z1058⟩,⟨Z1905,Z5745,Z1905,Z1905⟩,⟨(R u57 Z2947 57),(R Z6760 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4322,(R Z7852 u116 116),Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z4728 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1351,Z5452,Z1351,Z1351⟩,⟨Z2247,Z6008,Z2247,Z2247⟩,⟨Z3324,Z6956,Z3324,Z3324⟩⟩,⟨⟨Z577,(R Z4900 u127 127),Z577,Z577⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5565 u127 127),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6308,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3672,Z7203,Z3672,Z3672⟩⟩,⟨⟨(R u84 Z892 84),Z5220,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1794,(R Z5638 u96 96),Z1794,Z1794⟩,⟨Z2766,(R Z6582 u104 104),Z2766,Z2766⟩,⟨Z3984,Z7654,Z3984,Z3984⟩⟩,⟨⟨Z1103,(R Z5342 u96 96),Z1103,Z1103⟩,⟨Z1955,(R Z5785 u127 127),Z1955,Z1955⟩,⟨(R u121 Z2963 121),Z6822,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4478,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1171 71),Z5373,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),Z5832,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),(R Z6864 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4788,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1407,(R Z5487 u127 127),Z1407,Z1407⟩,⟨Z2325,(R Z6084 u104 104),Z2325,Z2325⟩,⟨Z3455,(R Z7038 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R Z651 u79 79),(R Z4980 u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1689 65),(R Z5594 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z6400,Z2576,Z2576⟩,⟨Z3739,(R Z7292 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u84 Z948 84),(R Z5257 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1826,(R Z5679 u127 127),Z1826,Z1826⟩,⟨Z2836,(R (R Z6684 u104 104) u116 116),Z2836,Z2836⟩,⟨(R Z4072 u96 96),(R Z7772 u108 108),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4604,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1242 57),(R Z5411 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5856 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),(R Z6890 u74 74),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z535,(R Z4828 u96 96),Z535,Z535⟩,⟨Z1461,(R Z5509 u96 96),Z1461,Z1461⟩,⟨(R u126 Z2386 126),Z6184,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3533,(R Z7086 u74 74),Z3533,Z3533⟩⟩,⟨⟨(R Z703 u74 74),Z5019,(R Z703 u74 74),(R Z703 u74 74)⟩,⟨Z1739,(R Z5610 u96 96),Z1739,Z1739⟩,⟨Z2637,Z6464,Z2637,Z2637⟩,⟨Z3799,Z7531,Z3799,Z3799⟩⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5301,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5718,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2888,(R Z6733 u74 74),Z2888,Z2888⟩,⟨(R Z4264 u96 96),(R Z7821 u116 116),(R Z4264 u96 96),(R Z4264 u96 96)⟩⟩⟩,⟨⟨⟨Z247,(R Z4670 u127 127),Z247,Z247⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5431 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2226,Z5964,Z2226,Z2226⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6912 u104 104),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z556,(R Z4858 u127 127),Z556,Z556⟩,⟨(R u126 Z1533 126),Z5537,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2438,Z6256,Z2438,Z2438⟩,⟨Z3594,(R (R Z7150 u74 74) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z823 1),Z5193,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,(R Z5626 u96 96),Z1760,Z1760⟩,⟨(R Z2689 u20 20),Z6532,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3858,Z7612,Z3858,Z3858⟩⟩,⟨⟨Z1073,Z5323,Z1073,Z1073⟩,⟨Z1920,(R Z5752 u127 127),Z1920,Z1920⟩,⟨(R u121 Z2951 121),Z6772,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4352⟩⟩,⟨⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z4735,(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1365,Z5456,Z1365,Z1365⟩,⟨Z2252,Z6028,Z2252,Z2252⟩,⟨Z3337,Z6976,Z3337,Z3337⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R Z4924 u96 96),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5576 u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2507,(R Z6332 u104 104),Z2507,Z2507⟩,⟨Z3679,Z7232,Z3679,Z3679⟩⟩,⟨⟨(R u84 Z902 84),Z5227,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1803,(R (R Z5642 u96 96) u127 127),Z1803,Z1803⟩,⟨Z2771,(R Z6596 u116 116),Z2771,Z2771⟩,⟨Z3996,Z7666,Z3996,Z3996⟩⟩,⟨⟨Z1108,(R Z5346 u96 96),Z1108,Z1108⟩,⟨(R Z1972 u104 104),Z5793,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6839,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4422 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4510 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1182,Z5388,Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R Z5837 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3089 64),Z6868,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z452,(R Z4800 u96 96),Z452,Z452⟩,⟨(R u84 Z1422 84),Z5495,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2334,(R Z6108 u74 74),Z2334,Z2334⟩,⟨Z3498,(R (R Z7049 u74 74) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z657,(R Z4984 u96 96),Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z5598 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6416,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3763,Z7325,Z3763,Z3763⟩⟩,⟨⟨Z969,Z5268,Z969,Z969⟩,⟨Z1830,Z5696,Z1830,Z1830⟩,⟨Z2855,(R Z6704 u116 116),Z2855,Z2855⟩,⟨Z4116,(R Z7780 u116 116),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4624,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1268 121),(R Z5416 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z5862 u127 127),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u126 Z3205 126),(R Z6894 u74 74),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4832 u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5513 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z6200,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3566,(R Z7092 u74 74),Z3566,Z3566⟩⟩,⟨⟨Z770,(R Z5035 u127 127),Z770,Z770⟩,⟨Z1744,(R Z5614 u96 96),Z1744,Z1744⟩,⟨(R Z2662 u116 116),(R Z6480 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3805,(R Z7544 u116 116),Z3805,Z3805⟩⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5305,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1871,Z5732,Z1871,Z1871⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z6743 u74 74) u104 104),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨Z4278,(R Z7827 u108 108),Z4278,Z4278⟩⟩⟩,⟨⟨⟨Z291,Z4696,Z291,Z291⟩,⟨(R Z1337 u74 74),(R Z5435 u96 96),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R Z2238 u108 108),Z5978,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6931,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z561,(R Z4875 u127 127),Z561,Z561⟩,⟨(R u126 Z1545 126),Z5549,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2454,(R Z6276 u104 104),Z2454,Z2454⟩,⟨Z3614,(R (R (R Z7163 u74 74) u104 104) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z849 65),Z5200,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,(R Z5630 u96 96),Z1764,Z1764⟩,⟨Z2735,(R Z6552 u104 104),Z2735,Z2735⟩,⟨Z3862,(R Z7627 u108 108),Z3862,Z3862⟩⟩,⟨⟨Z1077,(R Z5327 u96 96),Z1077,Z1077⟩,⟨Z1924,Z5772,Z1924,Z1924⟩,⟨(R u121 Z2955 121),Z6799,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),(R Z4750 u127 127),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1390,Z5462,Z1390,Z1390⟩,⟨Z2256,Z6040,Z2256,Z2256⟩,⟨Z3412,Z6992,Z3412,Z3412⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R Z4939 u96 96),(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1612,Z5581,Z1612,Z1612⟩,⟨(R u57 Z2518 57),Z6348,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,(R Z7255 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u84 Z906 84),(R Z5236 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1814,(R (R Z5646 u96 96) u127 127),Z1814,Z1814⟩,⟨(R u126 Z2807 126),Z6632,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z4010,(R Z7701 u108 108),Z4010,Z4010⟩⟩,⟨⟨Z1123,(R Z5350 u96 96),Z1123,Z1123⟩,⟨(R Z1976 u104 104),(R Z5806 u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3021 57),Z6849,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4436 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4536,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z1202 8),Z5397,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R u121 Z2123 121),(R Z5842 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z6878 u108 108),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z460,Z4810,Z460,Z460⟩,⟨(R u84 Z1429 84),Z5500,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2344,(R Z6126 u74 74),Z2344,Z2344⟩,⟨Z3505,(R (R Z7064 u74 74) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4988 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5602 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,(R Z6432 u104 104),Z2611,Z2611⟩,⟨Z3780,Z7363,Z3780,Z3780⟩⟩,⟨⟨(R u84 Z1001 84),Z5283,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1834,(R Z5701 u127 127),Z1834,Z1834⟩,⟨(R Z2873 u127 127),Z6721,(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨(R Z4204 u96 96),(R Z7791 u108 108),(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩⟩,⟨⟨⟨Z141,Z4636,Z141,Z141⟩,⟨(R u121 Z1276 121),Z5421,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z5867 u127 127),Z2189,Z2189⟩,⟨(R u126 Z3209 126),(R Z6898 u74 74),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z548,(R Z4836 u96 96),Z548,Z548⟩,⟨Z1485,(R Z5517 u96 96),Z1485,Z1485⟩,⟨Z2404,(R Z6216 u104 104),Z2404,Z2404⟩,⟨Z3572,(R (R Z7133 u74 74) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),Z5045,(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨Z1752,(R Z5618 u96 96),Z1752,Z1752⟩,⟨Z2667,Z6496,Z2667,Z2667⟩,⟨Z3821,Z7571,Z3821,Z3821⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5309 u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1899,Z5738,Z1899,Z1899⟩,⟨(R u57 Z2940 57),Z6754,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4308,(R (R Z7833 u104 104) u108 108),Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4712,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1341,(R Z5439 u96 96),Z1341,Z1341⟩,⟨Z2243,Z5992,Z2243,Z2243⟩,⟨Z3318,Z6950,Z3318,Z3318⟩⟩,⟨⟨Z566,(R Z4893 u127 127),Z566,Z566⟩,⟨Z1554,Z5559,Z1554,Z1554⟩,⟨(R u64 Z2471 64),Z6292,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3649,Z7173,Z3649,Z3649⟩⟩,⟨⟨Z864,Z5208,Z864,Z864⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5634 u96 96),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R Z2745 u61 61),Z6568,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3868,Z7643,Z3868,Z3868⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5338,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1937,(R Z5778 u127 127),Z1937,Z1937⟩,⟨(R u121 Z2959 121),Z6812,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4390⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),Z4774,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1394,(R Z5472 u127 127),Z1394,Z1394⟩,⟨Z2260,Z6056,Z2260,Z2260⟩,⟨Z3428,(R Z7005 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z4952,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1623,(R Z5586 u127 127),Z1623,Z1623⟩,⟨(R u121 Z2542 121),Z6364,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3716,(R Z7267 u104 104),Z3716,Z3716⟩⟩,⟨⟨Z915,(R Z5240 u96 96),Z915,Z915⟩,⟨Z1818,(R Z5650 u96 96),Z1818,Z1818⟩,⟨(R u126 Z2815 126),(R Z6648 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4028,(R Z7752 u116 116),Z4028,Z4028⟩⟩,⟨⟨Z1127,Z5357,Z1127,Z1127⟩,⟨(R u71 Z2021 71),(R Z5815 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),(R Z6854 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4452 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4468 u96 96) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1165 71),Z5367,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2051 u39 39),Z5828,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u121 Z3047 121),(R Z6859 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4785,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1401,Z5483,Z1401,Z1401⟩,⟨(R (R Z2318 u46 46) u61 61),Z6076,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3447,(R Z7023 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R Z646 u79 79),(R Z4966 u96 96),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u1 Z1663 1),(R Z5591 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,Z6392,Z2556,Z2556⟩,⟨Z3735,(R (R Z7283 u104 104) u108 108),Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5245 u96 96),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1823,Z5670,Z1823,Z1823⟩,⟨Z2826,Z6672,Z2826,Z2826⟩,⟨Z4062,(R Z7768 u116 116),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4584,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1232 u72 72) u96 96),(R Z5407 u127 127),(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨Z2145,(R Z5852 u127 127),Z2145,Z2145⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6887 u74 74),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4825 u127 127),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u84 Z1440 84),Z5506,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2380 126),(R (R Z6152 u74 74) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3527,(R (R Z7077 u74 74) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R Z699 u74 74),Z5005,(R Z699 u74 74),(R Z699 u74 74)⟩,⟨Z1726,(R (R Z5607 u96 96) u127 127),Z1726,Z1726⟩,⟨Z2623,Z6452,Z2623,Z2623⟩,⟨Z3789,Z7513,Z3789,Z3789⟩⟩,⟨⟨(R u84 Z1010 84),(R Z5291 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1839,Z5715,Z1839,Z1839⟩,⟨Z2884,(R Z6726 u104 104),Z2884,Z2884⟩,⟨Z4248,(R (R Z7808 u104 104) u108 108),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4664,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1302,Z5427,Z1302,Z1302⟩,⟨Z2212,Z5954,Z2212,Z2212⟩,⟨Z3231,Z6906,Z3231,Z3231⟩⟩,⟨⟨Z553,Z4847,Z553,Z553⟩,⟨Z1497,Z5530,Z1497,Z1497⟩,⟨Z2428,Z6244,Z2428,Z2428⟩,⟨Z3589,(R Z7146 u74 74),Z3589,Z3589⟩⟩,⟨⟨Z811,(R Z5053 u127 127),Z811,Z811⟩,⟨Z1757,(R Z5623 u96 96),Z1757,Z1757⟩,⟨Z2677,(R Z6520 u108 108),Z2677,Z2677⟩,⟨Z3837,Z7588,Z3837,Z3837⟩⟩,⟨⟨Z1067,Z5317,Z1067,Z1067⟩,⟨Z1911,(R Z5746 u127 127),Z1911,Z1911⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6761,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4328⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4730 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,(R Z5453 u127 127),Z1358,Z1358⟩,⟨Z2249,(R Z6012 u104 104),Z2249,Z2249⟩,⟨Z3325,Z6970,Z3325,Z3325⟩⟩,⟨⟨Z578,(R Z4902 u127 127),Z578,Z578⟩,⟨Z1590,(R Z5571 u127 127),Z1590,Z1590⟩,⟨(R (R Z2504 u104 104) u128 128),Z6312,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3674,Z7204,Z3674,Z3674⟩⟩,⟨⟨(R u84 Z894 84),(R Z5221 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1796,(R Z5639 u96 96),Z1796,Z1796⟩,⟨Z2767,(R Z6584 u104 104),Z2767,Z2767⟩,⟨Z3988,(R Z7656 u108 108),Z3988,Z3988⟩⟩,⟨⟨Z1104,(R Z5343 u96 96),Z1104,Z1104⟩,⟨Z1957,Z5786,Z1957,Z1957⟩,⟨(R u121 Z2964 121),Z6829,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4486,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1172 71),Z5376,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z5833,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),(R Z6865 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4797,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1410,Z5488,Z1410,Z1410⟩,⟨Z2326,Z6092,Z2326,Z2326⟩,⟨Z3456,(R Z7043 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z652,(R Z4981 u96 96),Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z5595 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6404,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3755,Z7298,Z3755,Z3755⟩⟩,⟨⟨(R u84 Z950 84),Z5260,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1827,Z5685,Z1827,Z1827⟩,⟨(R (R Z2848 u23 23) u39 39),(R Z6688 u104 104),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,⟨Z4084,(R Z7774 u116 116),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4612,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1248 57),Z5413,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5858,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),(R Z6891 u74 74),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4829 u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5510 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6188,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3534,(R Z7088 u74 74),Z3534,Z3534⟩⟩,⟨⟨(R Z704 u74 74),(R Z5020 u127 127),(R Z704 u74 74),(R Z704 u74 74)⟩,⟨Z1740,(R Z5611 u96 96),Z1740,Z1740⟩,⟨Z2659,Z6468,Z2659,Z2659⟩,⟨Z3800,Z7539,Z3800,Z3800⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5302 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5724 u127 127),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u64 Z2896 64),(R Z6738 u74 74),(R u64 Z2896 64),(R u64 Z2896 64)⟩,⟨Z4266,Z7822,Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u8 Z259 8),Z4680,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5432 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2233,Z5968,Z2233,Z2233⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6920,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z557,Z4866,Z557,Z557⟩,⟨(R u126 Z1535 126),Z5538,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6260,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3595,(R (R Z7153 u74 74) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z843 65),(R Z5195 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,(R Z5627 u96 96),Z1761,Z1761⟩,⟨(R Z2690 u20 20),Z6536,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3859,Z7615,Z3859,Z3859⟩⟩,⟨⟨Z1074,Z5324,Z1074,Z1074⟩,⟨Z1921,(R Z5760 u127 127),Z1921,Z1921⟩,⟨(R u121 Z2952 121),Z6783,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4356⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),Z4736,(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1373,Z5457,Z1373,Z1373⟩,⟨Z2253,(R Z6030 u74 74),Z2253,Z2253⟩,⟨Z3339,(R Z6980 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4927,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5577,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u57 Z2509 57),(R Z6334 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3690,Z7238,Z3690,Z3690⟩⟩,⟨⟨(R u84 Z903 84),Z5231,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1805,(R Z5643 u96 96),Z1805,Z1805⟩,⟨(R u126 Z2800 126),Z6600,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨(R Z4000 u96 96),Z7667,(R Z4000 u96 96),(R Z4000 u96 96)⟩⟩,⟨⟨Z1110,(R Z5347 u96 96),Z1110,Z1110⟩,⟨(R Z1973 u104 104),(R Z5795 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6844 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4424 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4520,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u8 Z1196 8),Z5392,(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u121 Z2117 121),Z5838,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3090 64),(R Z6869 u104 104),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z453,Z4801,Z453,Z453⟩,⟨Z1423,Z5497,Z1423,Z1423⟩,⟨Z2336,(R Z6112 u74 74),Z2336,Z2336⟩,⟨Z3500,(R Z7053 u74 74),Z3500,Z3500⟩⟩,⟨⟨Z663,(R Z4985 u96 96),Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z5599 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2607 u116 116),Z6424,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3775,Z7329,Z3775,Z3775⟩⟩,⟨⟨(R u84 Z997 84),Z5271,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1831,(R Z5697 u127 127),Z1831,Z1831⟩,⟨Z2857,Z6708,Z2857,Z2857⟩,⟨(R Z4120 u127 127),(R Z7783 u108 108),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4628,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1270 121),(R Z5417 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2186 u74 74) u108 108),Z5863,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u126 Z3206 126),(R Z6895 u74 74),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4833 u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1475,(R Z5514 u96 96),Z1475,Z1475⟩,⟨(R u126 Z2394 126),Z6208,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3568,(R (R Z7102 u74 74) u104 104),Z3568,Z3568⟩⟩,⟨⟨Z774,Z5037,Z774,Z774⟩,⟨Z1746,(R Z5615 u96 96),Z1746,Z1746⟩,⟨(R Z2663 u116 116),Z6484,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3806,Z7545,Z3806,Z3806⟩⟩,⟨⟨Z1023,(R Z5306 u127 127),Z1023,Z1023⟩,⟨Z1879,Z5734,Z1879,Z1879⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z6744 u74 74) u108 108),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨Z4290,(R (R Z7828 u108 108) u116 116),Z4290,Z4290⟩⟩⟩,⟨⟨⟨Z293,Z4700,Z293,Z293⟩,⟨(R Z1338 u74 74),(R Z5436 u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R Z2239 u108 108),Z5980,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6937,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z562,Z4880,Z562,Z562⟩,⟨(R u126 Z1546 126),(R Z5550 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2459,(R Z6280 u108 108),Z2459,Z2459⟩,⟨Z3620,(R (R (R Z7165 u74 74) u104 104) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),Z5201,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R (R Z5631 u96 96) u127 127),Z1765,Z1765⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6556 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3863,Z7631,Z3863,Z3863⟩⟩,⟨⟨Z1079,Z5331,Z1079,Z1079⟩,⟨Z1925,(R Z5773 u127 127),Z1925,Z1925⟩,⟨(R u121 Z2956 121),Z6806,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4372 u96 96)⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),Z4768,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1391,(R Z5463 u127 127),Z1391,Z1391⟩,⟨Z2257,Z6044,Z2257,Z2257⟩,⟨Z3422,(R Z6997 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z599,Z4941,Z599,Z599⟩,⟨Z1614,Z5582,Z1614,Z1614⟩,⟨(R u121 Z2535 121),Z6352,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3712,(R Z7261 u108 108),Z3712,Z3712⟩⟩,⟨⟨Z908,(R Z5237 u96 96),Z908,Z908⟩,⟨Z1815,(R Z5647 u96 96),Z1815,Z1815⟩,⟨(R u126 Z2809 126),(R Z6636 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4012,Z7734,Z4012,Z4012⟩⟩,⟨⟨Z1124,(R (R Z5351 u96 96) u127 127),Z1124,Z1124⟩,⟨(R u71 Z2016 71),Z5809,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z6850,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4440 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4544,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1209 84),Z5398,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2125 121),(R Z5846 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6879 u108 108) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z461,Z4811,Z461,Z461⟩,⟨Z1430,(R Z5502 u127 127),Z1430,Z1430⟩,⟨Z2345,(R Z6128 u74 74),Z2345,Z2345⟩,⟨Z3506,(R Z7067 u74 74),Z3506,Z3506⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4989 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1712,(R Z5603 u96 96),Z1712,Z1712⟩,⟨(R Z2612 u116 116),(R Z6436 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3782,Z7377,Z3782,Z3782⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5284 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1835,Z5703,Z1835,Z1835⟩,⟨Z2874,Z6722,Z2874,Z2874⟩,⟨Z4220,Z7795,Z4220,Z4220⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4640,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u121 Z1277 121),Z5422,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,(R Z5868 u127 127),Z2194,Z2194⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z6899 u74 74) u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z549,(R (R Z4837 u96 96) u127 127),Z549,Z549⟩,⟨Z1487,(R Z5518 u96 96),Z1487,Z1487⟩,⟨Z2407,Z6224,Z2407,Z2407⟩,⟨Z3574,(R (R Z7135 u74 74) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z5046 u127 127),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z1753,(R Z5619 u96 96),Z1753,Z1753⟩,⟨Z2668,Z6500,Z2668,Z2668⟩,⟨Z3823,Z7572,Z3823,Z3823⟩⟩,⟨⟨Z1051,(R Z5311 u127 127),Z1051,Z1051⟩,⟨Z1900,Z5739,Z1900,Z1900⟩,⟨(R u57 Z2941 57),Z6755,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4312 u127 127),Z7841,(R Z4312 u127 127),(R Z4312 u127 127)⟩⟩⟩,⟨⟨⟨(R Z297 u72 72),Z4716,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1346,(R Z5440 u96 96),Z1346,Z1346⟩,⟨Z2244,Z5994,Z2244,Z2244⟩,⟨Z3320,Z6951,Z3320,Z3320⟩⟩,⟨⟨Z569,Z4896,Z569,Z569⟩,⟨Z1557,Z5561,Z1557,Z1557⟩,⟨Z2472,Z6296,Z2472,Z2472⟩,⟨Z3656,Z7179,Z3656,Z3656⟩⟩,⟨⟨Z882,(R Z5209 u96 96),Z882,Z882⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5635 u96 96),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2746,Z6572,Z2746,Z2746⟩,⟨Z3875,(R Z7648 u108 108),Z3875,Z3875⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5339 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5781,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z6817,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4392⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),Z4775,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1395,Z5473,Z1395,Z1395⟩,⟨Z2262,Z6058,Z2262,Z2262⟩,⟨Z3433,Z7010,Z3433,Z3433⟩⟩,⟨⟨Z631,(R Z4953 u96 96),Z631,Z631⟩,⟨(R u64 Z1625 64),(R Z5587 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u121 Z2544 121),Z6368,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3718,(R Z7268 u108 108),Z3718,Z3718⟩⟩,⟨⟨Z917,(R Z5241 u96 96),Z917,Z917⟩,⟨Z1819,(R (R Z5651 u96 96) u127 127),Z1819,Z1819⟩,⟨(R u126 Z2816 126),Z6652,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4040,(R Z7757 u116 116),Z4040,Z4040⟩⟩,⟨⟨Z1128,Z5361,Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R Z5816 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z6855,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4456 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27516 ok27516)
