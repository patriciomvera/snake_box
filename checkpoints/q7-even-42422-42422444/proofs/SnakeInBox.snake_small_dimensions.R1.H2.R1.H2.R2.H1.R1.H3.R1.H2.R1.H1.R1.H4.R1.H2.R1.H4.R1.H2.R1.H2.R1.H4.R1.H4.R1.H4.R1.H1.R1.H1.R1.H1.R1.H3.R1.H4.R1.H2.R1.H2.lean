import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s35780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85765396955164) (lf 82469680889878) (lf 57349)) (node (lf 15436529831) (lf 1053936877918699564) (lf 15436529831) (lf 15436529831)) (node (lf 9003002018649834406036) (lf 981901273039798330) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3350935) (lf 1103489670241091596) (lf 3350935) (lf 3350935))) (node (node (lf 112710479093893) (lf 1035913683047759900) (lf 972867685371691044) (lf 112710479093893)) (node (lf 35737416572945) (lf 100060390408244) (lf 35737416572945) (lf 35737416572945)) (node (lf 14832804045) (lf 8412670166292385923136) (lf 14832804045) (lf 14832804045)) (node (lf 3473717) (lf 1103489671851704356) (lf 3473717) (lf 3473717))) (node (node (lf 12416458903) (lf 9150666010240467468316) (lf 12348932166) (lf 12416458903)) (node (lf 35738356244535) (lf 1080980466318344244) (lf 35738356244535) (lf 35738356244535)) (node (lf 16108011748) (lf 1144046255204073544) (lf 16108011748) (lf 16108011748)) (node (lf 3506533) (lf 5682263782215928414216) (lf 3506533) (lf 3506533))) (node (node (lf 2080595991) (lf 954875276826345512) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 963870381587365942) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056371) (lf 9371972930014716657754) (lf 2056371) (lf 2056371)) (node (lf 864785690750451723) (lf 7231817308207136849932) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 1597587) (lf 774704902646890524) (lf 6493992592248802672672) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 954857684640268332) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 118761685926038) (lf 1026940568519524410) (lf 118761685926038) (lf 118761685926038)) (node (lf 3211535) (lf 1130488178931875862) (lf 3211535) (lf 3211535))) (node (node (lf 3288473613) (lf 9371810766343270563868) (lf 855775194974240806) (lf 3288473613)) (node (lf 3691405347) (lf 117653516009524) (lf 3691405347) (lf 3691405347)) (node (lf 193520556818520) (lf 9371927879724791709760) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162439) (lf 138001058709546) (lf 3162439) (lf 3162439))) (node (node (lf 972865490509791368) (lf 1116987273641295912) (lf 7382581318) (lf 972865490509791368)) (node (lf 35738356162593) (lf 1117012562409111604) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906726117) (lf 8486529206778466173004) (lf 15906726117) (lf 15906726117)) (node (lf 3285391) (lf 7231862342004387381256) (lf 3285391) (lf 3285391))) (node (node (lf 12953329821) (lf 1026943867054456872) (lf 12953329821) (lf 12953329821)) (node (lf 42336231399437) (lf 8412679167994082541622) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798679) (lf 8855491120846208843872) (lf 7986798679) (lf 7986798679)) (node (lf 128649974415367) (lf 7969786150348663422988) (lf 128649974415367) (lf 128649974415367)))) (node (node (node (lf 13221568645) (lf 954848888547082268) (lf 882793492593016864) (lf 13221568645)) (node (lf 11068262641749675245580) (lf 8043744281021662281772) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12691792317210438565960) (lf 1053968763756265530) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244315) (lf 1130493676758532122) (lf 3244315) (lf 3244315))) (node (node (lf 14161207443) (lf 9150503880653881835548) (lf 93465870909482) (lf 14161207443)) (node (lf 105015777091751) (lf 1035933474257109044) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772475619) (lf 1117004865827602504) (lf 15772475619) (lf 15772475619)) (node (lf 3457357) (lf 16443179078) (lf 3457357) (lf 3457357))) (node (node (lf 119857237680274) (lf 139646432870440) (lf 119857237680274) (lf 119857237680274)) (node (lf 14161584323) (lf 1144040757645852724) (lf 14161584323) (lf 14161584323)) (node (lf 61030076833839) (lf 9150593983432754987092) (lf 61030076833839) (lf 61030076833839)) (node (lf 3408249) (lf 882806691161735176) (lf 3408249) (lf 3408249))) (node (node (lf 12013854883) (lf 918828887084269612) (lf 12013854883) (lf 12013854883)) (node (lf 16107962572) (lf 918839882200645690) (lf 16107962572) (lf 16107962572)) (node (lf 206716307161176) (lf 1130493675550572552) (lf 206716307161176) (lf 206716307161176)) (node (lf 117653516009479) (lf 693635711173345300) (lf 117653516009479) (lf 117653516009479)))) (node (node (node (lf 9740205138888510980100) (lf 8043600157037493141532) (lf 7969786163542802956324) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 9371954890327439704108) (lf 7449485359) (lf 7449485359)) (node (lf 52232909840411) (lf 1035933474257174592) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 1130500274231050272) (lf 3457321) (lf 3457321))) (node (node (lf 1237015) (lf 8265123215508996046876) (lf 972874282441457712) (lf 1237015)) (node (lf 136352328261814) (lf 954875276826345524) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369543845) (lf 1053962166686400584) (lf 15369543845) (lf 15369543845)) (node (lf 3440987) (lf 16844931142) (lf 3440987) (lf 3440987))) (node (node (lf 121506840682651) (lf 136347495383080) (lf 121506840682651) (lf 121506840682651)) (node (lf 125908377182403) (lf 1053942375476838454) (lf 125908377182403) (lf 125908377182403)) (node (lf 974931) (lf 9150566962934502342742) (lf 974931) (lf 974931)) (node (lf 774704900767711243) (lf 5534689831825006821388) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 125355869642914) (lf 8264961094718503436332) (lf 125355869642914) (lf 125355869642914)) (node (lf 8043744303020015894674) (lf 125351037042746) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826438225983) (lf 137997836861448) (lf 69826438225983) (lf 69826438225983)) (node (lf 105557948629003) (lf 882786895523250196) (lf 105557948629003) (lf 105557948629003))))) (node (node (node (node (lf 286727) (lf 918820090991149084) (lf 7969714100451206758426) (lf 286727)) (node (lf 26940786663433) (lf 864785691287486508) (lf 26940786663433) (lf 26940786663433)) (node (lf 1761367) (lf 1080980466318344250) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 137998105427980) (lf 3547567) (lf 3547567))) (node (node (lf 112160656171140) (lf 1144000075715264540) (lf 828759099599880230) (lf 112160656171140)) (node (lf 91882494582086001678942224) (lf 981884780365135924) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332690034775) (lf 9371900858127027437632) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408183) (lf 137999715909668) (lf 3408183) (lf 3408183))) (node (node (lf 14564139159) (lf 94561892663336) (lf 7969876249829001691198) (lf 14564139159)) (node (lf 96111964126363120197550110) (lf 1008923970718318644) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1925227) (lf 8486457149184428113996) (lf 1925227) (lf 1925227)) (node (lf 3424615) (lf 828744803935240200) (lf 3424615) (lf 3424615))) (node (node (lf 6375596055) (lf 1026937269984591912) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061188665412) (lf 1053942375476953142) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 9224480056518695862450) (lf 8855491117547673960538) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1144008871808172043) (lf 7231844329804901122060) (lf 1144008871808172043) (lf 1144008871808172043)))) (node (node (node (lf 872488965) (lf 8043555121041219354652) (lf 6494001599448057430048) (lf 872488965)) (node (lf 128654404575394) (lf 1053936877918814252) (lf 128654404575394) (lf 128654404575394)) (node (lf 135254360342678) (lf 1117012562409111610) (lf 135254360342678) (lf 135254360342678)) (node (lf 3326223) (lf 1130494776001740822) (lf 3326223) (lf 3326223))) (node (node (lf 1204243) (lf 981870486714122268) (lf 91264431734822) (lf 1204243)) (node (lf 100067571941522) (lf 126450682773556) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101304993) (lf 9150593972437638709312) (lf 15101304993) (lf 15101304993)) (node (lf 3293511) (lf 1130522265135022122) (lf 3293511) (lf 3293511))) (node (node (lf 972878685320413320) (lf 105557411659816) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691389089) (lf 1053965465221333044) (lf 106115691389089) (lf 106115691389089)) (node (lf 16175177933) (lf 9150639015030982262860) (lf 16175177933) (lf 16175177933)) (node (lf 3408241) (lf 828753600028393480) (lf 3408241) (lf 3408241))) (node (node (lf 123158188531868) (lf 1144039658134208552) (lf 123158188531868) (lf 123158188531868)) (node (lf 182524098150412) (lf 9371927874227233570870) (lf 182524098150412) (lf 182524098150412)) (node (lf 16712130791) (lf 9372063005305799114848) (lf 16712130791) (lf 16712130791)) (node (lf 136347495333899) (lf 101164465766412) (lf 136347495333899) (lf 136347495333899)))) (node (node (node (lf 11074183301) (lf 1026906483658752028) (lf 87967239028768) (lf 11074183301)) (node (lf 95119232770189) (lf 9150548925446248644652) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709622509781) (lf 1080992560946430010) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211553) (lf 138001058578458) (lf 3211553) (lf 3211553))) (node (node (lf 46732801187861) (lf 8265096193911231774748) (lf 972878686393663536) (lf 46732801187861)) (node (lf 105015642742935) (lf 1144019866924613684) (lf 105015642742935) (lf 105015642742935)) (node (lf 15772442787) (lf 1035944469373550664) (lf 15772442787) (lf 15772442787)) (node (lf 3424597) (lf 138003206307928) (lf 3424597) (lf 3424597))) (node (node (lf 1286173) (lf 1053942375476805672) (lf 1286173) (lf 1286173)) (node (lf 42336097181763) (lf 1117024657037197364) (lf 42336097181763) (lf 42336097181763)) (node (lf 13503584177088541573166) (lf 8634112170965712289876) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3506553) (lf 101164197330952) (lf 3506553) (lf 3506553))) (node (node (lf 8338730055520019054755) (lf 1008900880973856812) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5704933443) (lf 1008911876090232890) (lf 5704933443) (lf 5704933443)) (node (lf 16711884985) (lf 1130500272620437512) (lf 16711884985) (lf 16711884985)) (node (lf 123151745237003) (lf 720657308937617428) (lf 123151745237003) (lf 123151745237003)))) (node (node (node (lf 1122436) (lf 8633895967397272535068) (lf 972878685588357156) (lf 1122436)) (node (lf 4228243495) (lf 8634112148975479734316) (lf 4228243495) (lf 4228243495)) (node (lf 1558295504352788506) (lf 1144019866924679232) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 1103489671583268896) (lf 3244331) (lf 3244331))) (node (node (lf 10256777044239291965446) (lf 8412724189696705167388) (lf 104465953275966) (lf 10256777044239291965446)) (node (lf 11584834533905444192282) (lf 1026932871938015284) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 61029808136231) (lf 1035951066443415624) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 16845226054) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 954868679756480552) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182341) (lf 7527136373262611120182) (lf 125908377182341) (lf 125908377182341)) (node (lf 679987) (lf 9150593984532266614870) (lf 679987) (lf 679987)) (node (lf 1026906483658555403) (lf 6124985642184786214924) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 1368103) (lf 8855256905078282829868) (lf 1368103) (lf 1368103)) (node (lf 48933972254741) (lf 136347495497786) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884026638398) (lf 1130484879725854732) (lf 1720444884026638398) (lf 1720444884026638398)) (node (lf 954868679756480523) (lf 7231862349700968775702) (lf 954868679756480523) (lf 954868679756480523))))) (node (node (node (node (lf 286739) (lf 1008892084880736284) (lf 855785094605422618) (lf 286739)) (node (lf 1333091880732508168) (lf 8043645201829859950636) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 52232641470535) (lf 1008923970718318650) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227913) (lf 1103472078591655956) (lf 3227913) (lf 3227913))) (node (node (lf 139271) (lf 7896071240443822080028) (lf 855785095410728998) (lf 139271)) (node (lf 12886352044) (lf 1053942375476805684) (lf 12886352044) (lf 12886352044)) (node (lf 69825498701855) (lf 8634040102376557953088) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391803) (lf 134702523793446) (lf 3391803) (lf 3391803))) (node (node (lf 12416360585) (lf 954857684640038952) (lf 972881979425620030) (lf 12416360585)) (node (lf 12886466742) (lf 1080981565829988404) (lf 12886466742) (lf 12886466742)) (node (lf 1630363545429098538) (lf 8043744298613848326220) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391851) (lf 6051252706886319079432) (lf 3391851) (lf 3391851))) (node (node (lf 53328528777233) (lf 1026938369496236072) (lf 53328528777233) (lf 53328528777233)) (node (lf 1477229061188648968) (lf 9150503894947532996662) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2023543) (lf 9372063002007264231514) (lf 2023543) (lf 2023543)) (node (lf 4832264203) (lf 7969732107153134878732) (lf 4832264203) (lf 4832264203)))) (node (node (node (lf 1409392645) (lf 8633850931400998748188) (lf 828759099197227040) (lf 1409392645)) (node (lf 1417261) (lf 8265060173910305767468) (lf 1417261) (lf 1417261)) (node (lf 66526426882133) (lf 1053965465221333050) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277077) (lf 1130511268676403222) (lf 3277077) (lf 3277077))) (node (node (lf 3422740499) (lf 1116978477548503068) (lf 972868784883318822) (lf 3422740499)) (node (lf 1387137825643986964) (lf 139646432919604) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6913040483) (lf 8855464081656258527296) (lf 6913040483) (lf 6913040483)) (node (lf 3490121) (lf 1130507971886301232) (lf 3490121) (lf 3490121))) (node (node (lf 50031738740763) (lf 117653515960360) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115624272048) (lf 1035953265466703924) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906480301) (lf 8412679184486756958292) (lf 15906480301) (lf 15906480301)) (node (lf 3506545) (lf 7969741112153366380552) (lf 3506545) (lf 3506545))) (node (node (lf 2886000675) (lf 1080992560946429992) (lf 2886000675) (lf 2886000675)) (node (lf 14832738445) (lf 8634103147273783115830) (lf 14832738445) (lf 14832738445)) (node (lf 17114783959) (lf 1130480481410842632) (lf 17114783959) (lf 17114783959)) (node (lf 100059450884107) (lf 76970780573708) (lf 100059450884107) (lf 100059450884107)))) (node (node (node (lf 73735) (lf 1116978477548339228) (lf 747687702794911780) (lf 73735)) (node (lf 130303739076749) (lf 8634058105779951190060) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101272279) (lf 1144046255204073530) (lf 15101272279) (lf 15101272279)) (node (lf 3227941) (lf 137999044657178) (lf 3227941) (lf 3227941))) (node (node (lf 10537312403) (lf 8855392004271011168284) (lf 7969849220534656024624) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 119852807815220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 195719848542244) (lf 1144030862041055304) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359063) (lf 138001460576318) (lf 3359063) (lf 3359063))) (node (node (lf 15944730714125) (lf 116553870164008) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 100060390441014) (lf 55530505183301) (lf 55530505183301)) (node (lf 24696987758) (lf 8855491114249139077204) (lf 24696987758) (lf 24696987758)) (node (lf 3416479) (lf 7969849198544423469064) (lf 3416479) (lf 3416479))) (node (node (lf 55528357437477) (lf 1080958476085526572) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698586323) (lf 1080969471201902650) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 1103489669972656136) (lf 2056411) (lf 2056411)) (node (lf 128649974464519) (lf 828753600833699860) (lf 128649974464519) (lf 128649974464519)))) (node (node (node (lf 614411) (lf 864776894657544220) (lf 7969849213937586257956) (lf 614411)) (node (lf 35737416622125) (lf 8855491092258906521644) (lf 35737416622125) (lf 35737416622125)) (node (lf 1126020867820241050) (lf 8412634137495366893632) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3391789) (lf 137999447605280) (lf 3391789) (lf 3391789))) (node (node (lf 14429905047) (lf 9371954881531346681884) (lf 107764488126532) (lf 14429905047)) (node (lf 483357) (lf 1117004865827602484) (lf 483357) (lf 483357)) (node (lf 13208400242012120989734) (lf 1144037459110920264) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3440993) (lf 134704670687320) (lf 3440993) (lf 3440993))) (node (node (lf 990879889489084564) (lf 1035933474257109032) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1026937276495052932) (lf 8265006136212335362102) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007267) (lf 9150621006130030886998) (lf 2007267) (lf 2007267)) (node (lf 3489988619) (lf 7010429357724455305228) (lf 3489988619) (lf 3489988619))) (node (node (lf 88858040197222780681601030) (lf 94562832302124) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1531270608053633044) (lf 981896874993221690) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114808510) (lf 1103472078054785036) (lf 17114808510) (lf 17114808510)) (node (lf 963886874261880843) (lf 7231871356900223533078) (lf 963886874261880843) (lf 963886874261880843))))) (node (node (node (node (lf 1204357) (lf 774704901304713244) (lf 101165405290522) (lf 1204357)) (node (lf 58827831877675) (lf 8633941012189639344172) (lf 58827831877675) (lf 58827831877675)) (node (lf 103367511432038939215151174) (lf 1080981565829988410) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195149) (lf 138001058529300) (lf 3195149) (lf 3195149))) (node (node (lf 385055) (lf 8486367050803601473564) (lf 972878685722574886) (lf 385055)) (node (lf 1466419) (lf 105557411708980) (lf 1466419) (lf 1466419)) (node (lf 12913288357932668993566) (lf 8265123235300205346880) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3350935) (lf 137999849963558) (lf 3350935) (lf 3350935))) (node (node (lf 14563942537) (lf 1026915279751708712) (lf 107759522070596) (lf 14563942537)) (node (lf 17047216310) (lf 1026940568519524404) (lf 17047216310) (lf 17047216310)) (node (lf 137454793089250) (lf 9150566957436944203852) (lf 137454793089250) (lf 137454793089250)) (node (lf 3539307) (lf 720650711867850760) (lf 3539307) (lf 3539307))) (node (node (lf 10625756950164884652048) (lf 1035947767908483112) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12175328511995280900106) (lf 8486457137089800208438) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8121147447) (lf 8634112177562782056544) (lf 8121147447) (lf 8121147447)) (node (lf 119852807651339) (lf 747674508923813900) (lf 119852807651339) (lf 119852807651339)))) (node (node (node (lf 4630814725) (lf 85765799706652) (lf 882806692772347936) (lf 4630814725)) (node (lf 3020251173) (lf 8265096202707324796972) (lf 3020251173) (lf 3020251173)) (node (lf 53332287332425) (lf 1053967664244621370) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 134700241502230) (lf 3277079) (lf 3277079))) (node (node (lf 12013707411) (lf 8043699236229295472668) (lf 855785095679164458) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 963875879145439284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504023779) (lf 9150639008433912496192) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 138000521216048) (lf 3293515) (lf 3293515))) (node (node (lf 85232590957989897477251082) (lf 126450682724392) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 1144039658134208564) (lf 4765294659) (lf 4765294659)) (node (lf 69826572574823) (lf 8855419056655101018196) (lf 69826572574823) (lf 69826572574823)) (node (lf 3424627) (lf 7231916385199915925512) (lf 3424627) (lf 3424627))) (node (node (lf 11476967587) (lf 819749693805723692) (lf 11476967587) (lf 11476967587)) (node (lf 1843405) (lf 8855491097756464660534) (lf 1843405) (lf 1843405)) (node (lf 16577650871) (lf 1130485978969063432) (lf 16577650871) (lf 16577650871)) (node (lf 4832313351) (lf 6125012668180596998164) (lf 4832313351) (lf 4832313351)))) (node (node (node (lf 1122313) (lf 819740898920677404) (lf 828759099465662500) (lf 1122313)) (node (lf 1062946280693858444) (lf 8412724198492798189612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16711885013) (lf 963875879145504832) (lf 16711885013) (lf 16711885013)) (node (lf 3309863) (lf 1103472079396962336) (lf 3309863) (lf 3309863))) (node (node (lf 14295474325) (lf 8265105201110486532124) (lf 96761989873712) (lf 14295474325)) (node (lf 12953526455) (lf 128649974579252) (lf 12953526455) (lf 12953526455)) (node (lf 15369789637) (lf 1117010363385823304) (lf 15369789637) (lf 15369789637)) (node (lf 3227993) (lf 134703328313412) (lf 3227993) (lf 3227993))) (node (node (lf 2214830093) (lf 125351036928040) (lf 2214830093) (lf 2214830093)) (node (lf 55531042086981) (lf 981884780365168694) (lf 55531042086981) (lf 55531042086981)) (node (lf 1974509) (lf 9372062998708729348180) (lf 1974509) (lf 1974509)) (node (lf 3441023) (lf 74773099495432) (lf 3441023) (lf 3441023))) (node (node (lf 88255274414894044026257412) (lf 7084369473998944649260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430134467) (lf 116553870278714) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 137997836697608) (lf 2007261) (lf 2007261)) (node (lf 136347495383047) (lf 855785094202769428) (lf 136347495383047) (lf 136347495383047)))) (node (node (node (lf 81000833945388945089052676) (lf 963856087936090140) (lf 90164920107044) (lf 81000833945388945089052676)) (node (lf 26941055115281) (lf 9372026947921477763116) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832853149) (lf 9371864829330008408128) (lf 14832853149) (lf 14832853149)) (node (lf 3211569) (lf 1130500274499485732) (lf 3211569) (lf 3211569))) (node (node (lf 10134659209) (lf 9371981903129110954012) (lf 107764488454212) (lf 10134659209)) (node (lf 434221) (lf 1008922871206674484) (lf 434221) (lf 434221)) (node (lf 16711999717) (lf 1144040757645852744) (lf 16711999717) (lf 16711999717)) (node (lf 3375461) (lf 5682227753418909384712) (lf 3375461) (lf 3375461))) (node (node (lf 2214846491) (lf 116553870278696) (lf 2214846491) (lf 2214846491)) (node (lf 12027664485213765386246) (lf 8855301946572114755638) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2023635) (lf 8412724223781565628506) (lf 2023635) (lf 2023635)) (node (lf 136347495235595) (lf 7969660049559096819724) (lf 136347495235595) (lf 136347495235595))) (node (node (lf 127005875298467) (lf 981879282807029804) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510599237829) (lf 1080976068271767610) (lf 121510599237829) (lf 121510599237829)) (node (lf 3252619) (lf 1130500272888872972) (lf 3252619) (lf 3252619)) (node (lf 1144039658134208523) (lf 855766397270605846) (lf 1144039658134208523) (lf 1144039658134208523)))))) (node (node (node (node (node (lf 90117) (lf 85765799608348) (lf 828750302701420570) (lf 90117)) (node (lf 126456052375714) (lf 1080958476085575724) (lf 126456052375714) (lf 126456052375714)) (node (lf 9002984002601856041108) (lf 1008922871206674490) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3449251) (lf 137998105133068) (lf 3449251) (lf 3449251))) (node (node (lf 112711552835717) (lf 1053928081825677340) (lf 972867685774458916) (lf 112711552835717)) (node (lf 62126769446953) (lf 918834384642424884) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832803997) (lf 8634031095177303195712) (lf 14832803997) (lf 14832803997)) (node (lf 3506485) (lf 137999715713060) (lf 3506485) (lf 3506485))) (node (node (lf 14563942551) (lf 9372062967922403770396) (lf 118759604551754) (lf 14563942551)) (node (lf 69823350956091) (lf 1117009263874179124) (lf 69823350956091) (lf 69823350956091)) (node (lf 16644882660) (lf 1144050653250650184) (lf 16644882660) (lf 16644882660)) (node (lf 3539301) (lf 5903624711100845686792) (lf 3539301) (lf 3539301))) (node (node (lf 4228112411) (lf 1026932871938015272) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 981884780365283382) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859795) (lf 8634112174264247173210) (lf 1859795) (lf 1859795)) (node (lf 918828887084204043) (lf 693631313126834188) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 1597603) (lf 7527046286976412385308) (lf 828752502127362080) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 963864884029227052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1108004270019068054) (lf 1035947767908483130) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3244303) (lf 1130491477466808342) (lf 3244303) (lf 3244303))) (node (node (lf 2214731785) (lf 918820090991411228) (lf 882796791127900198) (lf 2214731785)) (node (lf 3691405331) (lf 119852807700532) (lf 3691405331) (lf 3691405331)) (node (lf 1585320401457315872) (lf 8412724209487914467392) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211591) (lf 1130507971483648042) (lf 3211591) (lf 3211591))) (node (node (lf 972878685320429716) (lf 1144008871808172072) (lf 118753564753990) (lf 972878685320429716)) (node (lf 4362477601) (lf 1144034160575987764) (lf 4362477601) (lf 4362477601)) (node (lf 15906726093) (lf 9150611993433217990732) (lf 15906726093) (lf 15906726093)) (node (lf 3309935) (lf 738665110377365512) (lf 3309935) (lf 3309935))) (node (node (lf 15100813469) (lf 1035951066443415592) (lf 15100813469) (lf 15100813469)) (node (lf 182524098199620) (lf 8486466144289054965814) (lf 182524098199620) (lf 182524098199620)) (node (lf 7986798647) (lf 9150639026026098540640) (lf 7986798647) (lf 7986798647)) (node (lf 128649974415371) (lf 882806691430170636) (lf 128649974415371) (lf 128649974415371)))) (node (node (node (lf 10000375941) (lf 963856087936040988) (lf 7969876233336327274528) (lf 10000375941)) (node (lf 97318390292645) (lf 8265105209906579554348) (lf 97318390292645) (lf 97318390292645)) (node (lf 12691900407449987498068) (lf 1080990361923141690) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3277083) (lf 1130494776270176282) (lf 3277083) (lf 3277083))) (node (node (lf 14161240211) (lf 9371864809538799108124) (lf 855785096081817648) (lf 14161240211)) (node (lf 105015777091735) (lf 1053947873035026484) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007363) (lf 963886874261880904) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 16845832262) (lf 3490125) (lf 3490125))) (node (node (lf 14631010459) (lf 100059450884136) (lf 14631010459) (lf 14631010459)) (node (lf 15235326147) (lf 1080992560946430004) (lf 15235326147) (lf 15235326147)) (node (lf 69826438324271) (lf 9371954912317672259668) (lf 69826438324271) (lf 69826438324271)) (node (lf 3424633) (lf 101164197134344) (lf 3424633) (lf 3424633))) (node (node (lf 15235080355) (lf 954857684640104492) (lf 15235080355) (lf 15235080355)) (node (lf 1728595) (lf 954868679756480570) (lf 1728595) (lf 1728595)) (node (lf 25233924184) (lf 1130494775062216712) (lf 25233924184) (lf 25233924184)) (node (lf 117653516009483) (lf 7969687075554907602964) (lf 117653516009483) (lf 117653516009483)))) (node (node (node (lf 79791760605864921497911300) (lf 8264961085922410414108) (lf 855785095276511268) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 8486529189186280128556) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224275530) (lf 1053947873035092032) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522857) (lf 134702523744288) (lf 3522857) (lf 3522857))) (node (node (lf 47832446984211) (lf 8486484144393913319452) (lf 972874282844225584) (lf 47832446984211)) (node (lf 4228341803) (lf 963882476215304244) (lf 4228341803) (lf 4228341803)) (node (lf 130307497435301) (lf 1080983764853276744) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473755) (lf 134704670638150) (lf 3473755) (lf 3473755))) (node (node (lf 86322065875085) (lf 139646432919592) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377247941) (lf 1080963973643714614) (lf 125908377247941) (lf 125908377247941)) (node (lf 974899) (lf 9371927891819419615318) (lf 974899) (lf 974899)) (node (lf 85765396856839) (lf 5682263784414951669772) (lf 85765396856839) (lf 85765396856839))) (node (node (lf 1026915284114751620) (lf 8412535047308448284716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1744981) (lf 126450682888250) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640414) (lf 134699302109192) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 918839882200645639) (lf 882786897133862932) (lf 918839882200645639) (lf 918839882200645639))))) (node (node (node (node (lf 155659) (lf 954848888546983964) (lf 828753601236353050) (lf 155659)) (node (lf 26940786647049) (lf 7527136367765052981292) (lf 26940786647049) (lf 26940786647049)) (node (lf 52232775721031) (lf 1117009263874179130) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 1130485979774369812) (lf 3383707) (lf 3383707))) (node (node (lf 112161729912964) (lf 864776895194464284) (lf 7231916401692590342182) (lf 112161729912964)) (node (lf 91882494649641645491191824) (lf 1008906378532012084) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 69825498701915) (lf 8043744292016778559552) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424567) (lf 137999716040740) (lf 3424567) (lf 3424567))) (node (node (lf 10805747849) (lf 864785690750451752) (lf 972881979022819390) (lf 10805747849)) (node (lf 96114251527134608856825886) (lf 1026938369496236084) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61030076801099) (lf 8855392030659290234956) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457383) (lf 5903651732698609958920) (lf 3457383) (lf 3457383))) (node (node (lf 6375858207) (lf 1035944469373550632) (lf 6375858207) (lf 6375858207)) (node (lf 1477220814650114056) (lf 1116992771199664182) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2040053) (lf 9150639022727563657306) (lf 2040053) (lf 2040053)) (node (lf 100059182432267) (lf 720652910891106316) (lf 100059182432267) (lf 100059182432267)))) (node (node (node (lf 1409359877) (lf 8264916049926136627228) (lf 828753601639006240) (lf 1409359877)) (node (lf 15704883371) (lf 1116987273641525292) (lf 15704883371) (lf 15704883371)) (node (lf 1777753) (lf 1144034160575987770) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 1130496975025029142) (lf 3178773) (lf 3178773))) (node (node (lf 1543675923) (lf 1008892084880998428) (lf 972868784883286054) (lf 1543675923)) (node (lf 3557187621) (lf 128649974464564) (lf 3557187621) (lf 3557187621)) (node (lf 15101272225) (lf 9371954901322555981888) (lf 15101272225) (lf 15101272225)) (node (lf 3342663) (lf 138000118562858) (lf 3342663) (lf 3342663))) (node (node (lf 1269787) (lf 4832264232) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 1080987063388209204) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175177901) (lf 9372062994310682837068) (lf 16175177901) (lf 16175177901)) (node (lf 3441009) (lf 7010510420318724866056) (lf 3441009) (lf 3441009))) (node (node (lf 1335331) (lf 1053968763756265512) (lf 1335331) (lf 1335331)) (node (lf 14832738501) (lf 9150593966940080570422) (lf 14832738501) (lf 14832738501)) (node (lf 16712130775) (lf 9371981942711529554020) (lf 16712130775) (lf 16712130775)) (node (lf 139646432870407) (lf 101164465897484) (lf 139646432870407) (lf 139646432870407)))) (node (node (node (lf 13221666949) (lf 1035913683047710748) (lf 972865486751203360) (lf 13221666949)) (node (lf 97318390243469) (lf 9371909854331165917228) (lf 97318390243469) (lf 97318390243469)) (node (lf 136903762043093) (lf 1117021358502264890) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244321) (lf 1130507970409906202) (lf 3244321) (lf 3244321))) (node (node (lf 46732801122309) (lf 8412670146501176623132) (lf 101166881685552) (lf 46732801122309)) (node (lf 135802505322647) (lf 112155286896692) (lf 135802505322647) (lf 135802505322647)) (node (lf 1876069) (lf 1053958868151468104) (lf 1876069) (lf 1876069)) (node (lf 3473749) (lf 16845832286) (lf 3473749) (lf 3473749))) (node (node (lf 18143888236565) (lf 1144014369366392872) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734143692867) (lf 1144046255204073524) (lf 46734143692867) (lf 46734143692867)) (node (lf 13503584177088541540398) (lf 8855473099850629562452) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3539321) (lf 101164197462024) (lf 3539321) (lf 3539321))) (node (node (lf 1351717) (lf 1026915279751774252) (lf 1351717) (lf 1351717)) (node (lf 5704933395) (lf 1026926274868150330) (lf 5704933395) (lf 5704933395)) (node (lf 1121531563521802424) (lf 134702523547656) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 125351036928011) (lf 7969714097152671875092) (lf 125351036928011) (lf 125351036928011)))) (node (node (node (lf 106507) (lf 8855256896282189807644) (lf 101166076379172) (lf 106507)) (node (lf 7449468967) (lf 8855473077860397006892) (lf 7449468967) (lf 7449468967)) (node (lf 12765570287405265141786) (lf 7822338327135587500096) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260715) (lf 137999447310368) (lf 3260715) (lf 3260715))) (node (node (lf 84023517546408279781031942) (lf 8486511165991677591580) (lf 972881985465417790) (lf 84023517546408279781031942)) (node (lf 532539) (lf 1035940071326974004) (lf 532539) (lf 532539)) (node (lf 13208400242012121219142) (lf 1053965465221333064) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342687) (lf 134704670638154) (lf 3342687) (lf 3342687))) (node (node (lf 121506840682637) (lf 963875879145439272) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276964839618) (lf 7822284278442500816950) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1666396739890462770) (lf 8486529212276024311894) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 94560953106439) (lf 6272559594774731063308) (lf 94560953106439) (lf 94560953106439))) (node (node (lf 30239321546787) (lf 9150404810258172526636) (lf 30239321546787) (lf 30239321546787)) (node (lf 1531272257522516036) (lf 139646433034298) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114808566) (lf 1130485979237498892) (lf 17114808566) (lf 17114808566)) (node (lf 963875879145439243) (lf 738672806958759958) (lf 963875879145439243) (lf 963875879145439243))))) (node (node (node (node (lf 548883) (lf 1026906483658653724) (lf 882806692369694746) (lf 548883)) (node (lf 1333091880732491784) (lf 8265006130714777223212) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 47834326425623) (lf 1026938369496236090) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260681) (lf 1130493676355878932) (lf 3260681) (lf 3260681))) (node (node (lf 253969) (lf 8043645193033766928412) (lf 882806693175001126) (lf 253969)) (node (lf 16107577516) (lf 1080963973643681844) (lf 16107577516) (lf 16107577516)) (node (lf 69825364451415) (lf 8855401031261475225664) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244351) (lf 138001058676774) (lf 3244351) (lf 3244351))) (node (node (lf 14563844233) (lf 963864884028997672) (lf 107757106151492) (lf 14563844233)) (node (lf 139650863194294) (lf 1117010363385823284) (lf 139650863194294) (lf 139650863194294)) (node (lf 1630363545428901930) (lf 9150548943038434689100) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441003) (lf 6125039683181291503624) (lf 3441003) (lf 3441003))) (node (node (lf 53330676293661) (lf 1035945568885194792) (lf 53330676293661) (lf 53330676293661)) (node (lf 50032947060803) (lf 7896161326730020814902) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523817079) (lf 8486529217773582450784) (lf 8523817079) (lf 8523817079)) (node (lf 112155286732811) (lf 828753600296828940) (lf 112155286732811) (lf 112155286732811)))) (node (node (node (lf 2483134469) (lf 9150359765465805717532) (lf 792721500045443104) (lf 2483134469)) (node (lf 26941055131685) (lf 8412634126500250615852) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287348809) (lf 1080987063388209210) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162391) (lf 137998776188950) (lf 3162391) (lf 3162391))) (node (node (lf 5570224147) (lf 1144000075715379228) (lf 828759099868315690) (lf 5570224147)) (node (lf 1499191) (lf 105557948629044) (lf 1499191) (lf 1499191)) (node (lf 7181475939) (lf 9371972915721065496640) (lf 7181475939) (lf 7181475939)) (node (lf 3162443) (lf 138000521019440) (lf 3162443) (lf 3162443))) (node (node (lf 50031738707987) (lf 119852807651368) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115624272032) (lf 1053967664244621364) (lf 106115624272032) (lf 106115624272032)) (node (lf 62129856929895) (lf 9150548947436481200212) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539313) (lf 828755799051681800) (lf 3539313) (lf 3539313))) (node (node (lf 3422871587) (lf 1117021358502264872) (lf 3422871587) (lf 3422871587)) (node (lf 15906480269) (lf 9371972910223507357750) (lf 15906480269) (lf 15906480269)) (node (lf 17114783927) (lf 1103463281693196296) (lf 17114783927) (lf 17114783927)) (node (lf 1026920777309929483) (lf 972854491232124940) (lf 1026920777309929483) (lf 1026920777309929483)))) (node (node (node (lf 188423) (lf 1144000075715215388) (lf 7969741127546529169444) (lf 188423)) (node (lf 1062946280693907620) (lf 8855419034664868462636) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16711885015) (lf 1144050653250650170) (lf 16711885015) (lf 16711885015)) (node (lf 3162407) (lf 1130522264061280282) (lf 3162407) (lf 3162407))) (node (node (lf 14295408787) (lf 9150539909450900865052) (lf 855780692532379696) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 123151745351732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1603336999258325028) (lf 981902372551442504) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408215) (lf 1130522266477199422) (lf 3408215) (lf 3408215))) (node (node (lf 1946378261) (lf 117653516009512) (lf 1946378261) (lf 1946378261)) (node (lf 42336097181701) (lf 918834384642457654) (lf 42336097181701) (lf 42336097181701)) (node (lf 202317723713584) (lf 9150639019429028773972) (lf 202317723713584) (lf 202317723713584)) (node (lf 3359103) (lf 882780298453483528) (lf 3359103) (lf 3359103))) (node (node (lf 55528894308389) (lf 1116987273641361452) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295916739) (lf 1116998268757737530) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 1130511267736879112) (lf 2056429) (lf 2056429)) (node (lf 128649974464523) (lf 7231871355800711905300) (lf 128649974464523) (lf 128649974464523)))) (node (node (node (lf 1155085) (lf 85766739279900) (lf 882795691616272420) (lf 1155085)) (node (lf 35737416622121) (lf 9150638997438796218412) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101305051) (lf 8486421113790339317824) (lf 15101305051) (lf 15101305051)) (node (lf 3440941) (lf 1130494776941264932) (lf 3440941) (lf 3440941))) (node (node (lf 118209782145171) (lf 8634103132980131954716) (lf 107764488159300) (lf 118209782145171)) (node (lf 532533) (lf 1144026463994478644) (lf 532533) (lf 532533)) (node (lf 15504007335) (lf 1117018059967332424) (lf 15504007335) (lf 15504007335)) (node (lf 3473761) (lf 138003205701720) (lf 3473761) (lf 3473761))) (node (node (lf 990879889489084556) (lf 1053947873035026472) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1026937276964839556) (lf 8412580088802280210486) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2007251) (lf 9371981935014948159574) (lf 2007251) (lf 2007251)) (node (lf 3892641799) (lf 7231790286609372577804) (lf 3892641799) (lf 3892641799))) (node (node (lf 88859811084653856798556166) (lf 918828887084318764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1531272257522401300) (lf 1008918473160097850) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3187075) (lf 1130493675819008012) (lf 3187075) (lf 3187075)) (node (lf 1053962166686400519) (lf 792716002487304214) (lf 1053962166686400519) (lf 1053962166686400519))))) (node (node (node (node (lf 1335429) (lf 6715389547731715719196) (lf 7969849208440028119066) (lf 1335429)) (node (lf 58827831894059) (lf 8855301941074556616748) (lf 58827831894059) (lf 58827831894059)) (node (lf 103367511432038939215151126) (lf 1117010363385823290) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 1130507970007253012) (lf 3244301) (lf 3244301))) (node (node (lf 9961448981879765155846) (lf 8633941003393546321948) (lf 101166210596902) (lf 9961448981879765155846)) (node (lf 3691421747) (lf 4832313396) (lf 3691421747) (lf 3691421747)) (node (lf 12913288357382577635358) (lf 8412697187890150195264) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3440961) (lf 137999850127398) (lf 3440961) (lf 3440961))) (node (node (lf 14564139169) (lf 1035922479140667432) (lf 972885277960503364) (lf 14564139169)) (node (lf 1581121) (lf 1035947767908483124) (lf 1581121) (lf 1581121)) (node (lf 1126029664987136170) (lf 9371927886321861476428) (lf 1126029664987136170) (lf 1126029664987136170)) (node (lf 3162479) (lf 7969714090555602108424) (lf 3162479) (lf 3162479))) (node (node (lf 10625756967207516225564) (lf 1053962166686400552) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12175328519691929477130) (lf 9150539923744552026166) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 8523800679) (lf 8855473106447699329120) (lf 8523800679) (lf 8523800679)) (node (lf 125351036878855) (lf 828755799320117260) (lf 125351036878855) (lf 125351036878855)))) (node (node (node (lf 9463472261) (lf 864776894657495068) (lf 101165807747104) (lf 9463472261)) (node (lf 24741897609229) (lf 8486457131592242069548) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769429) (lf 1080989262411497530) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326231) (lf 137998776385558) (lf 3326231) (lf 3326231))) (node (node (lf 14161191059) (lf 8412634117704157593628) (lf 101166479032362) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 981890277923356724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15772459235) (lf 9371999937318829768768) (lf 15772459235) (lf 15772459235)) (node (lf 3342667) (lf 138000521347120) (lf 3342667) (lf 3342667))) (node (node (lf 85232590957989897410068490) (lf 128649974415400) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 1053968763756265524) (lf 5033730115) (lf 5033730115)) (node (lf 62129856897071) (lf 9150566961834990714964) (lf 62129856897071) (lf 62129856897071)) (node (lf 3506547) (lf 792708305905909768) (lf 3506547) (lf 3506547))) (node (node (lf 12013838499) (lf 94561892728876) (lf 12013838499) (lf 12013838499)) (node (lf 1974477) (lf 9371999931821271629878) (lf 1974477) (lf 1974477)) (node (lf 2039929) (lf 1130488177992351752) (lf 2039929) (lf 2039929)) (node (lf 4832313355) (lf 6493947549655459119124) (lf 4832313355) (lf 4832313355)))) (node (node (node (lf 40134925950981) (lf 7527091322972686172188) (lf 7231916400593078714404) (lf 40134925950981)) (node (lf 3288719403) (lf 8486511174787770613804) (lf 3288719403) (lf 3288719403)) (node (lf 16711950553) (lf 981890277923422272) (lf 16711950553) (lf 16711950553)) (node (lf 3326247) (lf 1130493677161185312) (lf 3326247) (lf 3326247))) (node (node (lf 14295408773) (lf 8412679153700431380508) (lf 972874282441424944) (lf 14295408773)) (node (lf 136902151184567) (lf 131948912115764) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789605) (lf 1144031961552699464) (lf 15369789605) (lf 15369789605)) (node (lf 3277145) (lf 1103500669115629636) (lf 3277145) (lf 3277145))) (node (node (lf 1946329101) (lf 126450682773544) (lf 1946329101) (lf 1946329101)) (node (lf 97926090784102505085681668) (lf 1008906378532044854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175177905) (lf 8412697199984778100822) (lf 16175177905) (lf 16175177905)) (node (lf 3473791) (lf 74774173237256) (lf 3473791) (lf 3473791))) (node (node (lf 125905692565667) (lf 819749695013699628) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430134419) (lf 117653516124218) (lf 14430134419) (lf 14430134419)) (node (lf 1941725) (lf 1103500665089097736) (lf 1941725) (lf 1941725)) (node (lf 136347495383051) (lf 882806691967041556) (lf 136347495383051) (lf 136347495383051)))) (node (node (node (lf 81000834017446539126980612) (lf 981870486714007580) (lf 972867685371658276) (lf 81000834017446539126980612)) (node (lf 62125695672361) (lf 9372062976718496792620) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101305045) (lf 7896161332227578953792) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 134702523777060) (lf 3244337) (lf 3244337))) (node (node (lf 12416376981) (lf 8855491083462813499420) (lf 12348637254) (lf 12416376981)) (node (lf 434205) (lf 1026937269984591924) (lf 434205) (lf 434205)) (node (lf 16712081639) (lf 1080992560946430024) (lf 16712081639) (lf 16712081639)) (node (lf 3391845) (lf 5903588682303826657288) (lf 3391845) (lf 3391845))) (node (node (lf 2214846487) (lf 125351037042728) (lf 2214846487) (lf 2214846487)) (node (lf 12027736542807803314182) (lf 9371810780636921724982) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2023603) (lf 8634085152666482901082) (lf 2023603) (lf 2023603)) (node (lf 94561490010123) (lf 666609716973174796) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 12215181474) (lf 1008900880973905964) (lf 12215181474) (lf 12215181474)) (node (lf 119311307415701) (lf 1117004865827602490) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260675) (lf 134702523580428) (lf 3260675) (lf 3260675)) (node (lf 1117021358502264839) (lf 7969849206241004863510) (lf 1117021358502264839) (lf 1117021358502264839)))))) (node (node (node (node (node (lf 286725) (lf 864776894657396764) (lf 7231844337501482516506) (lf 286725)) (node (lf 26940786663461) (lf 1116987273641410604) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002017000365523092) (lf 1035944469373550650) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3482023) (lf 1103500665357533196) (lf 3482023) (lf 3482023))) (node (node (lf 112711552966797) (lf 1080949679992553500) (lf 972867686848200740) (lf 112711552966797)) (node (lf 62125695639569) (lf 954863182198259764) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832738461) (lf 8855392024062220468288) (lf 14832738461) (lf 14832738461)) (node (lf 3522869) (lf 137999715745828) (lf 3522869) (lf 3522869))) (node (node (lf 12416376969) (lf 94561490010152) (lf 12348932190) (lf 12416376969)) (node (lf 69823350956087) (lf 1144030862041055284) (lf 69823350956087) (lf 69823350956087)) (node (lf 16644964582) (lf 8043735291414593568844) (lf 16644964582) (lf 16644964582)) (node (lf 3359079) (lf 828743704423596040) (lf 3359079) (lf 3359079))) (node (node (lf 6375596059) (lf 1117004865827602472) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 1008906378532159542) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859763) (lf 8855473103149164445786) (lf 1859763) (lf 1859763)) (node (lf 1026915279751708683) (lf 7969687071156861091852) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 106663500726404) (lf 7822194192156302082076) (lf 7231862355198526914592) (lf 106663500726404)) (node (lf 129204227498147) (lf 1008900880974020652) (lf 129204227498147) (lf 129204227498147)) (node (lf 1108004270019068054) (lf 1053962166686400570) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260687) (lf 1103472078725873686) (lf 3260687) (lf 3260687))) (node (node (lf 3288473609) (lf 954848888547246108) (lf 882796791396335654) (lf 3288473609)) (node (lf 12282388643) (lf 123151745237044) (lf 12282388643) (lf 12282388643)) (node (lf 193520556769312) (lf 8486511185782886891584) (lf 193520556769312) (lf 193520556769312)) (node (lf 3227975) (lf 138000118366250) (lf 3227975) (lf 3227975))) (node (node (lf 972878684649324680) (lf 100059182432296) (lf 118754638495814) (lf 972878684649324680)) (node (lf 1441187619047604256) (lf 1026943867054456884) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15906726061) (lf 9371972922318135263308) (lf 15906726061) (lf 15906726061)) (node (lf 3342703) (lf 7969732104954111623176) (lf 3342703) (lf 3342703))) (node (node (lf 123708011454621) (lf 1035953265466703912) (lf 123708011454621) (lf 123708011454621)) (node (lf 182524098199564) (lf 9150548930943806783542) (lf 182524098199564) (lf 182524098199564)) (node (lf 7986667575) (lf 9150666047623862812768) (lf 7986667575) (lf 7986667575)) (node (lf 131948911951883) (lf 101164465569804) (lf 131948911951883) (lf 131948911951883)))) (node (node (node (lf 11074117765) (lf 981870486713958428) (lf 87965896851488) (lf 11074117765)) (node (lf 97318390292621) (lf 8412679162496524402732) (lf 97318390292621) (lf 97318390292621)) (node (lf 12691900403601495457864) (lf 1117019159478976570) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293467) (lf 1130496975293464602) (lf 3293467) (lf 3293467))) (node (node (lf 7748434236364146507923) (lf 7896161312436369653788) (lf 882806693846089776) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 1080969471201902644) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007331) (lf 981901273039798344) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 16845832266) (lf 3375445) (lf 3375445))) (node (node (lf 119857237680274) (lf 864791188308672552) (lf 119857237680274) (lf 119857237680274)) (node (lf 124258908405955) (lf 1117021358502264884) (lf 124258908405955) (lf 124258908405955)) (node (lf 69826438291503) (lf 8486529211176512684116) (lf 69826438291503) (lf 69826438291503)) (node (lf 3449251) (lf 101164197167112) (lf 3449251) (lf 3449251))) (node (node (lf 12013887651) (lf 963864884029063212) (lf 12013887651) (lf 12013887651)) (node (lf 5839167571) (lf 963875879145439290) (lf 5839167571) (lf 5839167571)) (node (lf 16712130777) (lf 1130496974085505032) (lf 16712130777) (lf 16712130777)) (node (lf 119852807700491) (lf 828750302298767380) (lf 119852807700491) (lf 119852807700491)))) (node (node (node (lf 9740205152082650513412) (lf 8412535038512355262492) (lf 882806693040783396) (lf 9740205152082650513412)) (node (lf 4228243499) (lf 9150611975841031946284) (lf 4228243499) (lf 4228243499)) (node (lf 1558297154224275482) (lf 1080969471201968192) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162411) (lf 138001058627616) (lf 3162411) (lf 3162411))) (node (node (lf 10256632915856606773254) (lf 9150566931048665137180) (lf 882809992917844030) (lf 10256632915856606773254)) (node (lf 4228341787) (lf 981896874993221684) (lf 4228341787) (lf 4228341787)) (node (lf 9003074083391570215076) (lf 1117012562409111624) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490139) (lf 16442441798) (lf 3490139) (lf 3490139))) (node (node (lf 121506572230805) (lf 105557948629032) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111747289221) (lf 1116992771199549494) (lf 117111747289221) (lf 117111747289221)) (node (lf 811091) (lf 8412724221582542372950) (lf 811091) (lf 811091)) (node (lf 85765396856843) (lf 5903624713299868942348) (lf 85765396856843) (lf 85765396856843))) (node (node (lf 125355399856260) (lf 8486322023603420708908) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933972369477) (lf 128649974579258) (lf 48933972369477) (lf 48933972369477)) (node (lf 1720444884563640382) (lf 137997836992520) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 918839882200645643) (lf 720658408449245206) (lf 918839882200645643) (lf 918839882200645643))))) (node (node (node (node (lf 286731) (lf 963856087935942684) (lf 7010555466210603302938) (lf 286731)) (node (lf 1333091880732508196) (lf 7822284272944942678060) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 52232775720983) (lf 1144030862041055290) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 1130488178797658132) (lf 3178761) (lf 3178761))) (node (node (lf 112161730035853) (lf 7527136358968959959068) (lf 792724798580326438) (lf 112161730035853)) (node (lf 91882494649641645491159056) (lf 1026920777309929524) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 69825498701911) (lf 8265105220901695832128) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473719) (lf 1130496976098770982) (lf 3473719) (lf 3473719))) (node (node (lf 12416458901) (lf 94562832187432) (lf 104459913445438) (lf 12416458901)) (node (lf 96114251527134608588390430) (lf 1035945568885194804) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61030076604459) (lf 9150539935839179931724) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539303) (lf 828747002958528520) (lf 3539303) (lf 3539303))) (node (node (lf 1318945) (lf 1117009263874179112) (lf 1318945) (lf 1318945)) (node (lf 12101460469257547055112) (lf 1144014369366540342) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2007269) (lf 9371999951612480929882) (lf 2007269) (lf 2007269)) (node (lf 3892740107) (lf 7969714092754625363980) (lf 3892740107) (lf 3892740107)))) (node (node (node (lf 2483101701) (lf 8412490002516081475612) (lf 7231871362397781671968) (lf 2483101701)) (node (lf 128654404575394) (lf 1144008871808401452) (lf 128654404575394) (lf 128654404575394)) (node (lf 53332287348821) (lf 1026943867054456890) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195157) (lf 138001058545686) (lf 3195157) (lf 3195157))) (node (node (lf 1812111379) (lf 1035913683047874588) (lf 91265773912102) (lf 1812111379)) (node (lf 3557187605) (lf 131948912001076) (lf 3557187605) (lf 3557187605)) (node (lf 123709823844512) (lf 8486529200181396406336) (lf 123709823844512) (lf 123709823844512)) (node (lf 3408201) (lf 138000118693930) (lf 3408201) (lf 3408201))) (node (node (lf 50029725442067) (lf 112155286732840) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115288670369) (lf 1117015860944044084) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676941) (lf 8043744303011894837332) (lf 15906676941) (lf 15906676941)) (node (lf 3457393) (lf 7231871349203642138632) (lf 3457393) (lf 3457393))) (node (node (lf 2617548835) (lf 1080990361923141672) (lf 2617548835) (lf 2617548835)) (node (lf 15906480325) (lf 9371954895824997842998) (lf 15906480325) (lf 15906480325)) (node (lf 16712130743) (lf 9372063008604333998182) (lf 16712130743) (lf 16712130743)) (node (lf 139646432870411) (lf 882782497476739084) (lf 139646432870411) (lf 139646432870411)))) (node (node (node (lf 13221798021) (lf 1053928081825628188) (lf 828753601907441700) (lf 13221798021)) (node (lf 130304007577765) (lf 8265123224305089069100) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564384981) (lf 1144042956669141050) (lf 14564384981) (lf 14564384981)) (node (lf 3277089) (lf 1130511268944838682) (lf 3277089) (lf 3277089))) (node (node (lf 10182836931262867980292) (lf 8486457122796149047324) (lf 101166881816624) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 116553870278708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 55531981545509) (lf 1080980466318344264) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490133) (lf 16845832302) (lf 3490133) (lf 3490133))) (node (node (lf 18143888236557) (lf 105557411708968) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021443) (lf 1144050653250650164) (lf 55531042021443) (lf 55531042021443)) (node (lf 13503584176538450182190) (lf 9150621005030519259220) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3187075) (lf 7231979435594699227144) (lf 3187075) (lf 3187075))) (node (node (lf 29139809902627) (lf 1035922479140732972) (lf 29139809902627) (lf 29139809902627)) (node (lf 6107619411) (lf 1035933474257109050) (lf 6107619411) (lf 6107619411)) (node (lf 2089211) (lf 138001058430984) (lf 2089211) (lf 2089211)) (node (lf 126450682773511) (lf 828752501322055700) (lf 126450682773511) (lf 126450682773511)))) (node (node (node (lf 221195) (lf 9150404801462079504412) (lf 101166076510244) (lf 221195)) (node (lf 7449600047) (lf 9150620983040286703660) (lf 7449600047) (lf 7449600047)) (node (lf 137453719216338) (lf 7896125303430559924288) (lf 137453719216338) (lf 137453719216338)) (node (lf 3309867) (lf 1103500666699710496) (lf 3309867) (lf 3309867))) (node (node (lf 12282159251) (lf 8634085118581622439964) (lf 104465953439806) (lf 12282159251)) (node (lf 483381) (lf 1053954470104891444) (lf 483381) (lf 483381)) (node (lf 13208400242012121219110) (lf 1080987063388209224) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375457) (lf 16845094986) (lf 3375457) (lf 3375457))) (node (node (lf 121506572181645) (lf 1008911876090232872) (lf 121506572181645) (lf 121506572181645)) (node (lf 954875284410613892) (lf 7896071254737473241142) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2023669) (lf 9150611998930776129622) (lf 2023669) (lf 2023669)) (node (lf 94560953106443) (lf 6493920523659648335884) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 30239724216359) (lf 9371765739143089799212) (lf 30239724216359) (lf 30239724216359)) (node (lf 1531272257522515988) (lf 954875276826345530) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140204511772862) (lf 1130488178260787212) (lf 140204511772862) (lf 140204511772862)) (node (lf 1026932871938015243) (lf 7969732112650693017622) (lf 1026932871938015243) (lf 1026932871938015243))))) (node (node (node (node (lf 548899) (lf 1053928081825529884) (lf 101165405093914) (lf 548899)) (node (lf 1400875) (lf 8412580083304722071596) (lf 1400875) (lf 1400875)) (node (lf 52232641372183) (lf 1035945568885194810) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 1130494775867523092) (lf 3326217) (lf 3326217))) (node (node (lf 385041) (lf 8265006121918684200988) (lf 101166210400294) (lf 385041)) (node (lf 16107700401) (lf 1116992771199516724) (lf 16107700401) (lf 16107700401)) (node (lf 69825364451359) (lf 9150548936441364922432) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277119) (lf 1130507971215212582) (lf 3277119) (lf 3277119))) (node (node (lf 14564139157) (lf 981879282806915112) (lf 972885277557702724) (lf 14564139157)) (node (lf 17047224511) (lf 1144031961552699444) (lf 17047224511) (lf 17047224511)) (node (lf 1630361895557480490) (lf 8634058123372137234508) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3457387) (lf 6493974564656153624584) (lf 3457387) (lf 3457387))) (node (node (lf 53330676293649) (lf 1080981565829988392) (lf 53330676293649) (lf 53330676293649)) (node (lf 58829979623499) (lf 8265096208204882935862) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147495) (lf 9150612004428334268512) (lf 8121147495) (lf 8121147495)) (node (lf 116553870114827) (lf 7231871351402665394188) (lf 116553870114827) (lf 116553870114827)))) (node (node (node (lf 4630618117) (lf 9371720694350722990108) (lf 7969786161343779700768) (lf 4630618117)) (node (lf 3288703019) (lf 9150503889449974857772) (lf 3288703019) (lf 3288703019)) (node (lf 66526963769431) (lf 1117015860944044090) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211543) (lf 137998776221718) (lf 3211543) (lf 3211543))) (node (node (lf 10134659219) (lf 7822338307344378200092) (lf 792726997603581994) (lf 10134659219)) (node (lf 30239992635415) (lf 918839882200645684) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181492323) (lf 8855473088855513284672) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 138000521052208) (lf 3195211) (lf 3195211))) (node (node (lf 85231410240267290920763402) (lf 123151745187880) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115624206496) (lf 1080989262411497524) (lf 106115624206496) (lf 106115624206496)) (node (lf 69826572574827) (lf 8265123246295321624660) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359091) (lf 765686708141637640) (lf 3359091) (lf 3359091))) (node (node (lf 6644097059) (lf 1144042956669141032) (lf 6644097059) (lf 6644097059)) (node (lf 130305886822541) (lf 9150620988537844842550) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781975) (lf 1130484879457419272) (lf 16577781975) (lf 16577781975)) (node (lf 1144014369366392839) (lf 7231799298206673846292) (lf 1144014369366392839) (lf 1144014369366392839)))) (node (node (node (lf 319495) (lf 819740897981153308) (lf 828755800930730020) (lf 319495)) (node (lf 1062946280693907596) (lf 9150566939844758159404) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136904298930389) (lf 918839882200711232) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211559) (lf 137999044821018) (lf 3211559) (lf 3211559))) (node (node (lf 117108525670547) (lf 9371900838335818137628) (lf 882802288686039088) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 125351037042740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1603336999258325028) (lf 1008923970718318664) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424599) (lf 138001460740158) (lf 3424599) (lf 3424599))) (node (node (lf 18143888187405) (lf 119852807700520) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 954863182198292534) (lf 55531042054213) (lf 55531042054213)) (node (lf 202317723713584) (lf 9371999948313946046548) (lf 202317723713584) (lf 202317723713584)) (node (lf 3383707) (lf 74771757318152) (lf 3383707) (lf 3383707))) (node (node (lf 55528894341157) (lf 1144008871808237612) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916691) (lf 1144019866924613690) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 134699301781512) (lf 2056413) (lf 2056413)) (node (lf 131948912001031) (lf 828759098391920660) (lf 131948912001031) (lf 131948912001031)))) (node (node (node (lf 42334217805837) (lf 918820090991296540) (lf 7969876235535350530084) (lf 42334217805837)) (node (lf 62125695688745) (lf 9371999926323713490988) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832853205) (lf 8633995066380284166208) (lf 14832853205) (lf 14832853205)) (node (lf 3522861) (lf 1130496975964553252) (lf 3522861) (lf 3522861))) (node (node (lf 117659959222418) (lf 8855464061865049227292) (lf 972885284000301124) (lf 117659959222418)) (node (lf 532525) (lf 963886874261880884) (lf 532525) (lf 532525)) (node (lf 135255434215590) (lf 1053968763756265544) (lf 135255434215590) (lf 135255434215590)) (node (lf 3490145) (lf 16845226078) (lf 3490145) (lf 3490145))) (node (node (lf 990878240020267148) (lf 1144019866924613672) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 47833655337027) (lf 8486367065097252634678) (lf 47833655337027) (lf 47833655337027)) (node (lf 2056439) (lf 9150639020528540401750) (lf 2056439) (lf 2056439)) (node (lf 3892641803) (lf 666609715362562060) (lf 3892641803) (lf 3892641803))) (node (node (lf 88859811120685952419553286) (lf 954857684640153644) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510599237843) (lf 1035940071326974010) (lf 121510599237843) (lf 121510599237843)) (node (lf 3195139) (lf 1130494775330652172) (lf 3195139) (lf 3195139)) (node (lf 1117015860944044043) (lf 7969786155846221561878) (lf 1117015860944044043) (lf 1117015860944044043))))) (node (node (node (node (lf 1597573) (lf 774704901707366428) (lf 84667361968154) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 9150449846254446313516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 103367511405016791359471638) (lf 1144031961552699450) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260685) (lf 1103500665894404116) (lf 3260685) (lf 3260685))) (node (node (lf 1140957193) (lf 8855301932278463594524) (lf 101166210727974) (lf 1140957193)) (node (lf 3959857203) (lf 112155286782004) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 8634058116775067467840) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 137999850258470) (lf 3547567) (lf 3547567))) (node (node (lf 14564139145) (lf 1053936877918584872) (lf 972885279034245188) (lf 14564139145)) (node (lf 4362592305) (lf 1053962166686400564) (lf 4362592305) (lf 4362592305)) (node (lf 137454725906602) (lf 8412724216084984234060) (lf 137454725906602) (lf 137454725906602)) (node (lf 3244399) (lf 6125057697579801018376) (lf 3244399) (lf 3244399))) (node (node (lf 87046201075363972919820304) (lf 1117012562409111592) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12175328519691862294538) (lf 9371900852629469298742) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8523800663) (lf 9150621011627589025888) (lf 8523800663) (lf 8523800663)) (node (lf 125351036878859) (lf 7969759128750899150860) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 10000343173) (lf 85766739230748) (lf 972878685319921696) (lf 10000343173)) (node (lf 3288703013) (lf 9150539918246993887276) (lf 3288703013) (lf 3288703013)) (node (lf 66526426865737) (lf 1117018059967332410) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162395) (lf 137998776516630) (lf 3162395) (lf 3162395))) (node (node (lf 10403111059) (lf 8486421093999130017820) (lf 7969849217236121141290) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 1008911876090232884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789635) (lf 9372026958916594040896) (lf 15369789635) (lf 15369789635)) (node (lf 3375437) (lf 138001461477438) (lf 3375437) (lf 3375437))) (node (node (lf 120407060603027) (lf 131948911951912) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 1080990361923141684) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574767) (lf 8634085149367948017748) (lf 69826572574767) (lf 69826572574767)) (node (lf 3252619) (lf 7969786148149640167432) (lf 3252619) (lf 3252619))) (node (node (lf 15235063971) (lf 864785690750517292) (lf 15235063971) (lf 15235063971)) (node (lf 1974497) (lf 9372062982216054931510) (lf 1974497) (lf 1974497)) (node (lf 206716307161176) (lf 1103469878763061256) (lf 206716307161176) (lf 206716307161176)) (node (lf 112155286781963) (lf 828747003763834900) (lf 112155286781963) (lf 112155286781963)))) (node (node (node (lf 40134926016521) (lf 7822239228152575868956) (lf 792723699068698660) (lf 40134926016521)) (node (lf 3288719399) (lf 8855446056262632734764) (lf 3288719399) (lf 3288719399)) (node (lf 1117015867454570708) (lf 1008911876090298432) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3408169) (lf 1130494776672829472) (lf 3408169) (lf 3408169))) (node (node (lf 117108525670533) (lf 9150548916650155622428) (lf 96763332050992) (lf 117108525670533)) (node (lf 16711622839) (lf 136347495497780) (lf 16711622839) (lf 16711622839)) (node (lf 15906676933) (lf 1008926169741606984) (lf 15906676933) (lf 15906676933)) (node (lf 3359067) (lf 134703328510020) (lf 3359067) (lf 3359067))) (node (node (lf 88521223397525) (lf 128649974464552) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289283) (lf 1026920777309962294) (lf 117111747289283) (lf 117111747289283)) (node (lf 1974449) (lf 8486484176279750525014) (lf 1974449) (lf 1974449)) (node (lf 3506559) (lf 972852292208902152) (lf 3506559) (lf 3506559))) (node (node (lf 125905692565637) (lf 7527091331768779194412) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569923) (lf 119852807815226) (lf 14698569923) (lf 14698569923)) (node (lf 137455329968348) (lf 1130522262853320712) (lf 137455329968348) (lf 137455329968348)) (node (lf 139646432919563) (lf 101165002440724) (lf 139646432919563) (lf 139646432919563)))) (node (node (node (lf 81000834017453136196747268) (lf 1008892084880883740) (lf 90166262284324) (lf 81000834017453136196747268)) (node (lf 62126769446957) (lf 100059450884148) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101305037) (lf 8043735284817523802176) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 138001058660388) (lf 3309873) (lf 3309873))) (node (node (lf 14563860629) (lf 9150638988642703196188) (lf 118759604551750) (lf 14563860629)) (node (lf 368669) (lf 1035944469373550644) (lf 368669) (lf 368669)) (node (lf 16712081637) (lf 1117021358502264904) (lf 16712081637) (lf 16712081637)) (node (lf 3424613) (lf 828739306377019400) (lf 3424613) (lf 3424613))) (node (node (lf 4228128799) (lf 126450682888232) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821732469624815622) (lf 918834384642572342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056419) (lf 8855446081551400173658) (lf 2056419) (lf 2056419)) (node (lf 94561892663307) (lf 666609718046916620) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 15436406946) (lf 1026915279751823404) (lf 15436406946) (lf 15436406946)) (node (lf 121510330671253) (lf 1144026463994478650) (lf 121510330671253) (lf 121510330671253)) (node (lf 3285391) (lf 138001058463756) (lf 3285391) (lf 3285391)) (node (lf 1144042956669140999) (lf 855766398881218582) (lf 1144042956669140999) (lf 1144042956669140999)))))) (node (node (node (node (node (lf 548869) (lf 85766739132444) (lf 720660607472500762) (lf 548869)) (node (lf 22542605918217) (lf 1144008871808286764) (lf 22542605918217) (lf 22542605918217)) (node (lf 9003002018649834291348) (lf 1053958868151468090) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3514795) (lf 137998105296908) (lf 3514795) (lf 3514795))) (node (node (lf 94568470126724) (lf 1116978477548388380) (lf 828755801064947750) (lf 94568470126724)) (node (lf 91880723694654925561987088) (lf 963870381587218484) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8265136760400524181660) (lf 9150539929242110165056) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3359031) (lf 1103500666968145956) (lf 3359031) (lf 3359031))) (node (node (lf 14563860617) (lf 819749693805658152) (lf 882809985267433534) (lf 14563860617)) (node (lf 69823216705591) (lf 981902372551442484) (lf 69823216705591) (lf 69823216705591)) (node (lf 16644964580) (lf 8265096220299510841420) (lf 16644964580) (lf 16644964580)) (node (lf 3408231) (lf 666607516339306504) (lf 3408231) (lf 3408231))) (node (node (lf 4228112407) (lf 963886874261880872) (lf 4228112407) (lf 4228112407)) (node (lf 48933166948361) (lf 1035927976699035702) (lf 48933166948361) (lf 48933166948361)) (node (lf 1728691) (lf 9371981937213971415130) (lf 1728691) (lf 1728691)) (node (lf 1053936877918584843) (lf 828750301761896460) (lf 1053936877918584843) (lf 1053936877918584843)))) (node (node (node (lf 1089541) (lf 7895981168451274506268) (lf 738678304516898848) (lf 1089541)) (node (lf 11544125602) (lf 1035922479140896812) (lf 11544125602) (lf 11544125602)) (node (lf 135254427492502) (lf 1080983764853276730) (lf 135254427492502) (lf 135254427492502)) (node (lf 3293455) (lf 1130493676490096662) (lf 3293455) (lf 3293455))) (node (node (lf 3288604689) (lf 963856087936204828) (lf 7969876236634862157862) (lf 3288604689)) (node (lf 12282388627) (lf 125351036928052) (lf 12282388627) (lf 12282388627)) (node (lf 15101305049) (lf 8855446067257749012544) (lf 15101305049) (lf 15101305049)) (node (lf 3260743) (lf 138000118399018) (lf 3260743) (lf 3260743))) (node (node (lf 972878685320429704) (lf 3892740136) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691389105) (lf 1035951066443415604) (lf 106115691389105) (lf 106115691389105)) (node (lf 16175177957) (lf 9150621000632472748108) (lf 16175177957) (lf 16175177957)) (node (lf 3375473) (lf 738665111987978248) (lf 3375473) (lf 3375473))) (node (node (lf 15101075617) (lf 1117018059967332392) (lf 15101075617) (lf 15101075617)) (node (lf 1495237412451287052) (lf 9371909859828724056118) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17114800375) (lf 9372026976508780085344) (lf 17114800375) (lf 17114800375)) (node (lf 136347495333895) (lf 101164465602572) (lf 136347495333895) (lf 136347495333895)))) (node (node (node (lf 13221601413) (lf 1008892084880834588) (lf 972865486348402720) (lf 13221601413)) (node (lf 130304007577771) (lf 8855401020266358947884) (lf 130304007577771) (lf 130304007577771)) (node (lf 12691900407449987498056) (lf 1144040757645852730) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178785) (lf 1130500273828397082) (lf 3178785) (lf 3178785))) (node (node (lf 1220629) (lf 8043735265026314502172) (lf 101166881488944) (lf 1220629)) (node (lf 105015642841239) (lf 1116998268757737524) (lf 105015642841239) (lf 105015642841239)) (node (lf 15772442819) (lf 1008922871206674504) (lf 15772442819) (lf 15772442819)) (node (lf 3391829) (lf 134704671424600) (lf 3391829) (lf 3391829))) (node (node (lf 14631002258) (lf 1026920777309929512) (lf 14631002258) (lf 14631002258)) (node (lf 1613893) (lf 1144042956669141044) (lf 1613893) (lf 1613893)) (node (lf 13503521126143666995246) (lf 9150611997831264501844) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3473785) (lf 972878683709308936) (lf 3473785) (lf 3473785))) (node (node (lf 15235113123) (lf 981879282806980652) (lf 15235113123) (lf 15235113123)) (node (lf 6107603027) (lf 981890277923356730) (lf 6107603027) (lf 6107603027)) (node (lf 16712130745) (lf 1103478674856214536) (lf 16712130745) (lf 16712130745)) (node (lf 123151745236999) (lf 7231844334202947633172) (lf 123151745236999) (lf 123151745236999)))) (node (node (node (lf 9740205152083120300038) (lf 8486322014807327686684) (lf 101166076182564) (lf 9740205152083120300038)) (node (lf 7449468971) (lf 9371972904725949218860) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224209946) (lf 1116998268757803072) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195179) (lf 1130507970812559392) (lf 3195179) (lf 3195179))) (node (node (lf 10256777031044682629126) (lf 9371927859933582409756) (lf 104465953243198) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 1008918473160097844) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 1144034160575987784) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 16845094982) (lf 3277151) (lf 3277151))) (node (node (lf 121506572230797) (lf 918839882200645672) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840311429) (lf 1144014369366425654) (lf 125907840311429) (lf 125907840311429)) (node (lf 811059) (lf 8634085150467459645526) (lf 811059) (lf 811059)) (node (lf 85765799510027) (lf 6051198665889813790732) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 125355869642884) (lf 8633895976193365557292) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933972369429) (lf 131948912115770) (lf 48933972369429) (lf 48933972369429)) (node (lf 1720444884563509310) (lf 1103463281961631756) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 954868679756480519) (lf 828752501456273430) (lf 954868679756480519) (lf 954868679756480519))))) (node (node (node (node (lf 548875) (lf 981870486713860124) (lf 792718201510559770) (lf 548875)) (node (lf 1333088032240467976) (lf 7896071249239915102252) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 48934106488855) (lf 981902372551442490) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 1130491477332590612) (lf 3211529) (lf 3211529))) (node (node (lf 918828892453707908) (lf 7822284264148849655836) (lf 7969786164642314584102) (lf 918828892453707908)) (node (lf 132504104607917) (lf 1035927976698888244) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690001951) (lf 8412679173491640680512) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522871) (lf 1130500274633703462) (lf 3522871) (lf 3522871))) (node (node (lf 14563942549) (lf 918828887084204072) (lf 972881979022852158) (lf 14563942549)) (node (lf 140200686117047) (lf 1053959967663112244) (lf 140200686117047) (lf 140200686117047)) (node (lf 1630363545429098570) (lf 9371900864724097204300) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359083) (lf 693629114103578632) (lf 3359083) (lf 3359083))) (node (node (lf 53328528793629) (lf 1008923970718318632) (lf 53328528793629) (lf 53328528793629)) (node (lf 1477229061188665352) (lf 8412634131997808754742) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 2007253) (lf 9372026973210245202010) (lf 2007253) (lf 2007253)) (node (lf 105557411659787) (lf 828752500785184780) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 4630585349) (lf 8486276978811053899804) (lf 747685503771656224) (lf 4630585349)) (node (lf 15704875170) (lf 7896125292435443646508) (lf 15704875170) (lf 15704875170)) (node (lf 48934106603593) (lf 1035951066443415610) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227925) (lf 1130507970141470742) (lf 3227925) (lf 3227925))) (node (node (lf 1812127763) (lf 1053928081825792028) (lf 91266847653926) (lf 1812127763)) (node (lf 3557072917) (lf 136347495383092) (lf 3557072917) (lf 3557072917)) (node (lf 1859683) (lf 8634103152771341254720) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 138001058758704) (lf 3457353) (lf 3457353))) (node (node (lf 50031738724379) (lf 116553870114856) (lf 50031738724379) (lf 50031738724379)) (node (lf 869299194036617376) (lf 1144037459110920244) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906676909) (lf 8265105231896812109908) (lf 15906676909) (lf 15906676909)) (node (lf 3482023) (lf 747672309632122888) (lf 3482023) (lf 3482023))) (node (node (lf 2885984291) (lf 1144040757645852712) (lf 2885984291) (lf 2885984291)) (node (lf 13758931085) (lf 8486529194683838267446) (lf 13758931085) (lf 13758931085)) (node (lf 17114783975) (lf 9372063010803357253738) (lf 17114783975) (lf 17114783975)) (node (lf 100059450884103) (lf 7969876222341210996748) (lf 100059450884103) (lf 100059450884103)))) (node (node (node (lf 7231862348606289805445) (lf 1080949679992504348) (lf 7231871364596804927524) (lf 7231862348606289805445)) (node (lf 130304007577741) (lf 8486484153190006341676) (lf 130304007577741) (lf 130304007577741)) (node (lf 136904298930391) (lf 1117024657037197370) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293473) (lf 137999044624410) (lf 3293473) (lf 3293473))) (node (node (lf 10182981046450943836164) (lf 8634031075386093895708) (lf 855780691190202416) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 117653516124212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 195719848542276) (lf 1117009263874179144) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539285) (lf 138001460543550) (lf 3539285) (lf 3539285))) (node (node (lf 2214830107) (lf 4832313384) (lf 2214830107) (lf 2214830107)) (node (lf 46734412161093) (lf 864791188308705334) (lf 46734412161093) (lf 46734412161093)) (node (lf 1974385) (lf 9371981933915436531796) (lf 1974385) (lf 1974385)) (node (lf 3219847) (lf 855758700689211400) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 1053936877918650412) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430150867) (lf 1053947873035026490) (lf 14430150867) (lf 14430150867)) (node (lf 2056427) (lf 1130507969201946632) (lf 2056427) (lf 2056427)) (node (lf 126450682773515) (lf 7231862348601457147924) (lf 126450682773515) (lf 126450682773515)))) (node (node (node (lf 352267) (lf 9371765730346996776988) (lf 855774093852000292) (lf 352267)) (node (lf 1450033) (lf 9371981911925203976236) (lf 1450033) (lf 1450033)) (node (lf 137453719216282) (lf 8265060184905422045248) (lf 137453719216282) (lf 137453719216282)) (node (lf 3326251) (lf 137999447474208) (lf 3326251) (lf 3326251))) (node (node (lf 14429642899) (lf 9150593952646429409308) (lf 104465953570878) (lf 14429642899)) (node (lf 483373) (lf 1080976068271767604) (lf 483373) (lf 483373)) (node (lf 13208400238163494748198) (lf 1117015860944044104) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408225) (lf 16845226058) (lf 3408225) (lf 3408225))) (node (node (lf 720662262378037388) (lf 1026926274868150312) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026932878448541828) (lf 8043645207327418089526) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056437) (lf 9371972927815693402198) (lf 2056437) (lf 2056437)) (node (lf 3489988615) (lf 828743704692031500) (lf 3489988615) (lf 3489988615))) (node (node (lf 56628540153895) (lf 864785690750566444) (lf 56628540153895) (lf 56628540153895)) (node (lf 12544182333624451366932) (lf 963882476215304250) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140204511772862) (lf 1130491476795719692) (lf 140204511772862) (lf 140204511772862)) (node (lf 1053954470104891403) (lf 828753600967917590) (lf 1053954470104891403) (lf 1053954470104891403))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144000075715117084) (lf 972878684917268506) (lf 77978150488493595035746308)) (node (lf 58826892337187) (lf 8486367059599694495788) (lf 58826892337187) (lf 58826892337187)) (node (lf 65426780905495) (lf 1053959967663112250) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178765) (lf 134702523645972) (lf 3178765) (lf 3178765))) (node (node (lf 253963) (lf 8412580074508629049372) (lf 101166210433062) (lf 253963)) (node (lf 131954281685164) (lf 1144014369366392884) (lf 131954281685164) (lf 131954281685164)) (node (lf 12913288357932669026334) (lf 9371909865326282195008) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3309887) (lf 137999849930790) (lf 3309887) (lf 3309887))) (node (node (lf 12416458889) (lf 1008900880973791272) (lf 107758448328772) (lf 12416458889)) (node (lf 139650863194294) (lf 1008926169741606964) (lf 139650863194294) (lf 139650863194294)) (node (lf 13355938164155175485482) (lf 8855419052257054507084) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3506539) (lf 828750301493461000) (lf 3506539) (lf 3506539))) (node (node (lf 10625612834976808796176) (lf 1117010363385823272) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12175256454401242972170) (lf 8412670160794827784246) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 8121147479) (lf 9371972933313251541088) (lf 8121147479) (lf 8121147479)) (node (lf 117653515960331) (lf 747674508655378444) (lf 117653515960331) (lf 117653515960331)))) (node (node (node (lf 4630683653) (lf 819740897712701468) (lf 855785095008075808) (lf 4630683653)) (node (lf 26941055131661) (lf 7896161321232462676012) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882121) (lf 1144037459110920250) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227927) (lf 1130522263792844822) (lf 3227927) (lf 3227927))) (node (node (lf 10403094675) (lf 7896125283639350624284) (lf 7969786166841337839658) (lf 10403094675)) (node (lf 34638307581975) (lf 954868679756480564) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913024035) (lf 9371981922920320254016) (lf 6913024035) (lf 6913024035)) (node (lf 3260747) (lf 1130522265537675312) (lf 3260747) (lf 3260747))) (node (node (lf 85232590831888008332066826) (lf 125351036878888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115221553312) (lf 1117018059967332404) (lf 106115221553312) (lf 106115221553312)) (node (lf 62129856929839) (lf 8634058127770183745620) (lf 62129856929839) (lf 62129856929839)) (node (lf 3391859) (lf 828759097586614280) (lf 3391859) (lf 3391859))) (node (node (lf 11208532131) (lf 1144046255204073512) (lf 11208532131) (lf 11208532131)) (node (lf 1062970472097415308) (lf 9371981917422762115126) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577781943) (lf 1103464381204840456) (lf 16577781943) (lf 16577781943)) (node (lf 105557411708939) (lf 6051225691885624573972) (lf 105557411708939) (lf 105557411708939)))) (node (node (node (lf 581639) (lf 7084369465202851627036) (lf 7969759141945038684196) (lf 581639)) (node (lf 1062944631225090188) (lf 9371927868729675431980) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101272277) (lf 954868679756546112) (lf 15101272277) (lf 15101272277)) (node (lf 3227943) (lf 137999044952090) (lf 3227943) (lf 3227943))) (node (node (lf 10537312389) (lf 8043744272225569259548) (lf 7969876242132420296752) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 126450682888244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 195719848296484) (lf 1026938369496236104) (lf 195719848296484) (lf 195719848296484)) (node (lf 3178841) (lf 138001460871230) (lf 3178841) (lf 3178841))) (node (node (lf 2214830101) (lf 123151745237032) (lf 2214830101) (lf 2214830101)) (node (lf 46734143692805) (lf 963870381587251254) (lf 46734143692805) (lf 46734143692805)) (node (lf 24696987696) (lf 9372026969911710318676) (lf 24696987696) (lf 24696987696)) (node (lf 3408255) (lf 972852292208869384) (lf 3408255) (lf 3408255))) (node (node (lf 88255274378863047984037892) (lf 819749694074175532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698602707) (lf 112155286896698) (lf 14698602707) (lf 14698602707)) (node (lf 2007277) (lf 137997836664840) (lf 2007277) (lf 2007277)) (node (lf 131948912001035) (lf 792714902975676436) (lf 131948912001035) (lf 131948912001035)))) (node (node (node (lf 80999653353768227677749252) (lf 954848888547131420) (lf 882795694300626980) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 9150666019036560490540) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853197) (lf 8855355995265201438784) (lf 14832853197) (lf 14832853197)) (node (lf 3178801) (lf 1103478676735262756) (lf 3178801) (lf 3178801))) (node (node (lf 10805764245) (lf 9371972895929856196636) (lf 107764488323140) (lf 10805764245)) (node (lf 532509) (lf 981901273039798324) (lf 532509) (lf 532509)) (node (lf 16175128805) (lf 1080990361923141704) (lf 16175128805) (lf 16175128805)) (node (lf 3514795) (lf 5460866824533992112136) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489035404) (lf 112155286896680) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687899719) (lf 8633941017687197483062) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023651) (lf 9372062999808240975958) (lf 2023651) (lf 2023651)) (node (lf 112155286634507) (lf 666609715630997516) (lf 112155286634507) (lf 112155286634507))) (node (node (lf 88859811120685952352403462) (lf 963864884029112364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510330785989) (lf 1053954470104891450) (lf 121510330785989) (lf 121510330785989)) (node (lf 3219847) (lf 1130496974353940492) (lf 3219847) (lf 3219847)) (node (lf 1053967664244621323) (lf 101165136855062) (lf 1053967664244621323) (lf 1053967664244621323))))) (node (node (node (node (lf 1335443) (lf 7084324429206577840156) (lf 6125057710773940551712) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 9371810775139363586092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135254427492562) (lf 1008926169741606970) (lf 135254427492562) (lf 135254427492562)) (node (lf 3162383) (lf 137998642298900) (lf 3162383) (lf 3162383))) (node (node (lf 2214731789) (lf 9150449837458353291292) (lf 7969849215037097885734) (lf 2214731789)) (node (lf 3959873587) (lf 116553870164020) (lf 3959873587) (lf 3959873587)) (node (lf 53332690018337) (lf 8855419045659984740416) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195205) (lf 1130500274902138922) (lf 3195205) (lf 3195205))) (node (node (lf 828750302433935496) (lf 1080958476085461032) (lf 6308839494) (lf 828750302433935496)) (node (lf 4362592289) (lf 1080983764853276724) (lf 4362592289) (lf 4362592289)) (node (lf 16175177963) (lf 9150593979034708475980) (lf 16175177963) (lf 16175177963)) (node (lf 3260783) (lf 828752500516749320) (lf 3260783) (lf 3260783))) (node (node (lf 10625756967207516225552) (lf 1144034160575987752) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1679437) (lf 8265105215404137693238) (lf 1679437) (lf 1679437)) (node (lf 8523800631) (lf 9371981940512506298464) (lf 8523800631) (lf 8523800631)) (node (lf 126450682724363) (lf 828759097855049740) (lf 126450682724363) (lf 126450682724363)))) (node (node (node (lf 11074084997) (lf 918820090991247388) (lf 7969849211738563002400) (lf 11074084997)) (node (lf 26941055082509) (lf 9371900847131911159852) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769417) (lf 1144039658134208570) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195163) (lf 1130491477735243802) (lf 3195163) (lf 3195163))) (node (node (lf 12013723795) (lf 8633995046589074866204) (lf 93463454990378) (lf 12013723795)) (node (lf 105015777091763) (lf 1026926274868150324) (lf 105015777091763) (lf 105015777091763)) (node (lf 15369789603) (lf 1035940071326974024) (lf 15369789603) (lf 15369789603)) (node (lf 3391821) (lf 134703329247300) (lf 3391821) (lf 3391821))) (node (node (lf 10470252690) (lf 136347495333928) (lf 10470252690) (lf 10470252690)) (node (lf 5570617411) (lf 1117019159478976564) (lf 5570617411) (lf 5570617411)) (node (lf 69826438324327) (lf 8855446078252865290324) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375481) (lf 855785093397463048) (lf 3375481) (lf 3375481))) (node (node (lf 11476983971) (lf 94562832252972) (lf 11476983971) (lf 11476983971)) (node (lf 16175079629) (lf 105557948629050) (lf 16175079629) (lf 16175079629)) (node (lf 25233924214) (lf 1130491476527284232) (lf 25233924214) (lf 25233924214)) (node (lf 116553870163979) (lf 7231817312605183361044) (lf 116553870163979) (lf 116553870163979)))) (node (node (node (lf 9740061023700435124228) (lf 7896026204447548293148) (lf 792723699337134116) (lf 9740061023700435124228)) (node (lf 4228259887) (lf 9150593961442522431532) (lf 4228259887) (lf 4228259887)) (node (lf 1794139) (lf 1026926274868215872) (lf 1794139) (lf 1794139)) (node (lf 3424553) (lf 1130496975696117792) (lf 3424553) (lf 3424553))) (node (node (lf 954848892909928580) (lf 9371909845535072895004) (lf 96764405792816) (lf 954848892909928580)) (node (lf 16711688377) (lf 139646433034292) (lf 16711688377) (lf 16711688377)) (node (lf 15906676901) (lf 1035947767908483144) (lf 15906676901) (lf 15906676901)) (node (lf 3391835) (lf 138001863524420) (lf 3391835) (lf 3391835))) (node (node (lf 88521223397517) (lf 131948912001064) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311491) (lf 1035927976698921014) (lf 125907840311491) (lf 125907840311491)) (node (lf 974947) (lf 8634058128869695373398) (lf 974947) (lf 974947)) (node (lf 3539327) (lf 972852292611670024) (lf 3539327) (lf 3539327))) (node (node (lf 94569074278532) (lf 7896026213243641315372) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569875) (lf 123151745351738) (lf 14698569875) (lf 14698569875)) (node (lf 2089087) (lf 134699301978120) (lf 2089087) (lf 2089087)) (node (lf 105557948628999) (lf 101165002637332) (lf 105557948628999) (lf 105557948628999)))) (node (node (node (lf 95118293049477) (lf 1026906483658801180) (lf 90167336026148) (lf 95118293049477)) (node (lf 62125695672337) (lf 864791188308672564) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101304989) (lf 8265096213702441074752) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 1130507971080994852) (lf 3391797) (lf 3391797))) (node (node (lf 10805764233) (lf 9371999917527620468764) (lf 12348801094) (lf 10805764233)) (node (lf 1564735) (lf 1053958868151468084) (lf 1564735) (lf 1564735)) (node (lf 136355549855972) (lf 1144042956669141064) (lf 136355549855972) (lf 136355549855972)) (node (lf 3457381) (lf 630578719320277000) (lf 3457381) (lf 3457381))) (node (node (lf 6375612447) (lf 136347495497768) (lf 6375612447) (lf 6375612447)) (node (lf 12027736550504384708614) (lf 954863182198407222) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2056403) (lf 9150593986731289870426) (lf 2056403) (lf 2056403)) (node (lf 864785690750451719) (lf 828747003226963980) (lf 864785690750451719) (lf 864785690750451719))) (node (node (lf 126456052375714) (lf 1035922479140782124) (lf 126456052375714) (lf 126456052375714)) (node (lf 9003002018649834406084) (lf 963886874261880890) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3318163) (lf 1130507969470382092) (lf 3318163) (lf 3318163)) (node (lf 774704900767809564) (lf 7969876227838769135638) (lf 774704900767809564) (lf 774704900767809564)))))))
set_option maxRecDepth 524288 in
private def p35780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ea04bc5d30b9e025c8d891c5239e094c8fdc1bf045d47ce2e6832723a70b0418951c5a3623a2c8f98e9d238a081c8fd51c5a3623a2c74e81ad00aa025c11885cd23a6024c04c91c51ce20cac75d8319062a47fe159831b22c5474e8d88e8b1d3a06b402a91f3012e17348e98ebb048a3ab4037826323fe0c641599205a39607c2901c623013547fe8f991d31d760cac73880a323f737948fbc03b00d117f62fe863901c9474e8d88e8b1d3a06b404b82310ba6173c1378253045e007c8da8e5700da46dc0538e7123ba3b328dbc25d00aa173404d91bf0c460c6c2fc83130cae0acc0f851b1a3e6025c1258ebb23f637948e991b7041246c474e51b7a3e647dc73891fd1cae474c15991fb1bca014404b824b1d760924756825b23fe17cc319865323863a741648e3d236e48060c080e4a3ff47cc04b824b1d7647ec6f280a504923ab412d82310b9a19dc143831b062947f60af91e4a3a747dc73885cd23a60c4a8fdd1f3008a01a28b1c28722c607c28fcc74d0ca547de0c691f3012e092c2e68319062a0b6419b51cf8b9a473c18a51f58e9e18fa8f9c5cd062a025c8e791f18ba6173c12a91ef84b247b60dc822e8d431d3435051eb8e9e1882195c5cd06560c5204bc0971d9947a63238198a3cf029c8ed51e58ba2050a04bc5cd23ba025c75d91e3864e0c528f0c5f30c1a017a8eec5cd06520c5204bd1c71d5a025c1198e8b046e38240228e7123ba052404351dd84b601bc2e68319062a0b0418d91dd1d39477e02285d503be021c00f8111236a05c28eec0a7238a01548edc1970c8e47662f9861f013518b632480f38e9e18b204bd1d51d9a0c9c75d809701e617340f08e8b040a3a748ebc2c1063147562e68314a3a70ca476651d18eaa1cd28e7c3271d9946de05480af236d47362ff8658812f173404b83148ed7045c6f247118eae086e3a88710812f3b3418d85cf123a24248e38ead04361dac3b6809706520c9c7388ebb014e46fa8e5c659013617fc31351c98ba247028e3c5cf0455025e8e28e71012e395c0c08e3d03c63b320f0c1e10036079a0f1c5cd05860ca41894097a38a39c404b809301e6465c2e88143028e05740a4815f0032007c0548e1f1c1200c403b86190c3617dc2fc86790c5e471c0f18e8b03a603328e3d1c51ce2026404985cd062a0c6c19582871d7547162e8817902f6395c8e08e3ca38706c40f851c1817a051a8dfc287237b026c33b91bb8e9a187a536c043010d03ce0798a4b8b9a0c62301c1b703f503ce30180f30b923b32396c1b703f9182e3ad85530c0b181439646038c16173453d85cf14e60bfc5168de51242292c27b8a6d096a166c8dd87090c061d642f251bba37a13b2525c92114ee292c1498eba94970a0c50e82d91d9928b68dd80688c1703cc21585cd05fe3bcc30585950b2e29bc52584f70b9a29e4516845114c2154439586030e8644ea8ddc5d30afa15bc01f804109c9182e17f80f308563bcc2e68a2d0b9e29d42de873f0e8e182c30287050d5e46ec53c84f7124629bc25a84ed237a37942e9857d0ade0e441a38069007e13928dec2090aba3aea8ddc0f3085646e62de91b38e86180c39585509de7164c8ce85e481e746cc2e78ef301e629ca779c5750ade0b742e545e9803a008c0ef40f3a3663bcc2e68a2b14f603cc53b84f714da166c25a85e90eb2180c38484eb070a0e046f28edf1493010403445e98b9a29ec17f85e481e717448d98a550b9a29ec17f857f0aea1544393860b0e1e1d4c2f485e50926157c524850f0846118407991b79cae46d62e88146a3670bfc2e69141145a17342e88a57140e3bcc2ea857f0ade10dc21e8a4b147e10048c280d3028a20d40978e56a283164c8a051b185823b328d7c5930b7d46b621f91728c13182434751ab8b1e112c2e541c18382070c2c451a987da469e36685c10c0f181c3a4519da33a1d4a8d2c0f105a5468e2ca85bca343164c2f3519f8e8219fe3a8867ea33b182c39f85c0a33716841bb8418a33316b42c582db0b95465e4fe82ed139546562c985c0a3270a0c2a95191837600928c7c4a3078a1bc436483eca31b167c2f3518b8eaa1a1a8c4c4a10d8e1d44377518781b205c28c2c58f079e113424180d90801460e17989caa3030f1c1f6517f88ee1772892c43306ee44928bec29b03de0ae239cc7390ad51b263a286c88bdb17342d385ec8dbb1d5436e517b88321b14368c7550da145e62be8571229945de2f1855122eb1d4c3aa8726a2e716f48b8c4a122df1d0c3a286f0a2db167c18282b8a2d710bc8b4c3c507d5459e00c802106d93ebe7d7823f21ad459614491638ca61d3433b51618b9a17728afc6a722bb1c8431c41bb837606f42c4515b8aee160c21151598a6217728abc5cd0b9e31328aac5070a0216a42e5514f865a0a52213c5750846453a210c4270af210828a9c4a90bb945466ec84611bc1453e2e78c16a29b12142ee514b837e089a8a4c5bf09a2451e3a086fb8ea21bea8a2c47d0bb9450e1ca8468a28316fc2f2913f8e7e44f63aa87528187030c0a0513b887e170a89cc5990b8144de89a82eb05ee221289ac89d05e22f42899c3d307aa0092101c1bf040544c6244912f879a118a896c433224d44ae8958435086e3172895cc59087e32325c0d12b170210fc5cf512b886a10dc5c2512983de0832893c3770711) (ReplayFast.packedGroup 6 0x124c2458b0f24d62ca2938c59f053e49742be85750b9e0bb42df873f0eaa1a1c15c81e903de13d459d526f8b9e1734936c2ed168d49ae22784228e871d143a152698c4e026a717ce4b239238ba933c32b23e149967169263a3923922930c7510d8d497e22884aca4bb173c91dc95d05da24ea91cc31b0b9e48ec91c9156a4b3173c92c525b8b9a173c5008a750606286292cd23b179d495e7218e4b0b0215d42e78e2105ae0adc91d8b60a4870c9c724523b8b9a173c91d8301060e32ea91dc5cd0b9e2eec1818b76a4730c145b05211834a0cd2906c59d091a179a8efc0b7028d47762e880b702c60512705c7550ea646820f3c1e71c154546722850d1ca1079e1378a6d03ce3a4c10282091cfa48746e64495a2a236ea098c131092a39528dbc415015e491272dc25b04ba3a32718c0531d563a9490881892419384e2498e3a9c1f02dc8da4e0b92120bb448241e784de079c0f14df385da20726f7cdef1be637a40a58dec9be705540a68e0c9bdf383c71f81511bdd17f62e6831905b20c520f3c5fd022e079c2fe8df3239237ac04b91c703d707ac2868e6b02f638d26f9c117020a17da6f5c5cf123b280417689ce8bfb079c04b81e90afa15d48ee92370bee46d400f801903be491c48e45f7a47238840bc8e2283d7397c0bc817b1c8a472471541e7812e097402a91c7246e07ac6f9820903ce045c0868db91b8a36d403781b10156039431c87210cd6490c91d821e83cf37cc1048205238e46dc0f385f71b89079e6f98205236e07ac91b825d00aa471c08881e71cea389c709806f015617f492141e7a38e079c037806b23be37da0f3c03f023a15bc2ea857f0222100472d8df3040a46dc0f5923704ba01542e891df03ce077c0bb801f028a490c390863924aa38dc70584e11c620fa46f581551049495607280af01563832921c055247f189404d4e5b9be608148db820903d609bc91b8055238e17542e88e231cbe36fc91f8e5b00de044470780ab01ca18cc8ef81df0e9a37bc0bb801f0c2e00c40a2807702a238fa8dbd23d014e487472d4df3812e07a42be8575123907ae6f9809703d215f42ba81eb123b13d448e41eb8b9a0acc18983290636471c102820903d646dc9218dc5243a39d2921c25d00aa01bc921853524a7087c924c09b23d6199a921c06f04ba015433e46658e9a19928dbc0a1247a029c6f791df1cb537ce2e68a0712b70bb44ea45f9a48637cc6fb45f780aa025c130806f013618842fb86670362492410f45f380aa098404d86230bf2195c30f85f30cee173c2e681b12442470c8db84e70566256c18989b5063614e414652518b9e08ac1178231035646da927c1b109d207da926c0e51c55492e05280a11b6148ee052923b249314346ec5247840a08246e05243847e08dc73a523f8baa006401d803f007a46d48f88def02e6396c7078e3f02a208fc10287fea46f173416183189cbb192c308c73d0c21385602a8209246d078e04b826114da17349219247247e472416181e31c860c4c72e831b02f2041407d8dc31c2a01440a591daa47f29b492392431c5248fc0c48e9aa48f173c036806f1c86475c7465243814e490c72e523f94da38a4029809704c2026c31185f90c6e48fc02980e71d36105474b524580a6026c90b80eaa4870294920c1171b8548fe05480af236a390a91ec0a7014a36fa91dd1c7014e029472f81171b8948e60bd81811c7d37ce1198df2a46f00ac02f51bd8b9a16042ba91dd05a60c6230cc74f0c310a268de8288a46b44f437c51d18ad6474437c5233808a021a918c06f00aa06c4910821f0cab1954917c74f0ccd485690a8656a2cb3a646ec9221014a4592916c61f0e9a185a915c0a1047e0a22914c03b010d18062ea803b007a05d22ffc6ab0136180431440078ca619642f985ff0c1a1aa400346a58136187c31185f30bf218343528007800e018a913c73d0d49489632c86e90d51488e0d5822ea44306c40f9521f867a10541bf51d7a36a3abe00f822e9cc347f47304a6d94da47c48e391d71d5e3a82908c0a9015e46d47224eafa3ae1734757833706293abe757809714da475c2e6831506320acc16492111bf9487601f80688cfb19f404d52119c5a48740c080af00a60284133806f2421487672481a123c9482630c874f0cf13abe75791d78b9a475a536ca6d036e482c904521ba42e026a907d20f0135486639e8636a42f18dc90ac73d0c45483e2fe8624a41329b402291b1012e173418a8319066e0acc16491fd239e48247248eaf04c201a47168053015e483c052921181363b0c31185f90c6e03ac20a8ecaa41f17442e7857f0aea375c6e291511bb210a46f0850d082a357a33ec627051617fc33e52099c5a06047244007800e0dea8e7c06d00de3912536d1b1012e174c2e685810afe094c904831506320c6c16082c9066e47f48e78a6d018a483c7508e2d1d5e392413381812421484e29f89cca42301b42bf857d00a646fc0528dcd0076022c01283af0689483e757920f1cf929b60b48a6ca41f08cc75052078e9a18ca8e7c5cd06320b04903803b239d46ee02f809b23761832906c41501d5482e16081faa413006c90346438e42190a903c5d32362094c2e6831506320b0419b81a1010d473e73e8eaf041637324adc5cd0432258c29f895a923b173c2e6891d124614fc48d51b18b9e)) (q (ReplayFast.packedGroup 6 0x5240a68e271bf949e62e78243045949d672e8196a4e706dc905526f80a2027403b806124db184430d5267815e0392932c2e70439497656f82ed17d5496e61582ed1645394e1e6848908c939362448d9699770f1c1f54325a4ba109c65d8e4d0c66394c92a832500b21a4416c8cb924af173c73fc2f305d62aaa73acb4305da312265cc5cf0d3749bc5e74325a39216042ba85d30b9e06348fe926705a20b5c0f491b104aa09bc196829503fa13ec10686630cbe1a743a2874b0d3646bc65c8c4b06060c92729ccbb0c66109c02c8e5324ae1a4416c85fd238e39d473f925b052208d473c5259a36a02dc0bb52578c6632ec72991c724ba109c2e8814323fa39f40d092571cfe496c2fc82911cf1495e19582c11cf208247394e538c66394c0ef9255803e46d2729c5d10032051a726c5cd0b9e2d1c2e685cf1bd70bb46264cbb8c66109c02c85cf1bd632ec34882d91c1b38345554deba4ba173c6f581cf1c430bbc5554deb8c66072c8fe91b5003e38846f54e4985da2802710c5d30b9e383e11782569c1b0bac5614cbb884e18cc02c869105b2173c648c2ed05e62f3a641c2eb19751a468e48e0f023d1a1e3a886908cd70144051817b032e039490c864a8c6719ac7068633021a3922319c66b1c1a18cc92b8dba8c674974213866b1c1a1a1c3198e3f1c8e173c1048e491c860b6408a80fb05823884725925506423242319ce47056610240788e210bee014c07486330e9a183492b8dbb041608247248e411c86045402481b71ca6079464184e1005e393292bc1111c91359e2ea85750b9e15fc6b34687a466490c91984270b0215d434382d905a11a1e919866b0d0e383292ace53081a395236fc0e50022087a335c427056649740638e4905b219ac0808117023638846dd8e5300a600ac36f8e4b030e4954319874d0c1a320c72392338aba0a52641c0a500c20e1472746df85820cac36f466b9c92109c71f866b02fa17dc1618e4a8cd7320c72385d5018e05c4724842705b248cc6f78e271c820acc92c8e4b24ae0b1471091b10522014c92a8e45239e08c431c8265035e1c843355257884e392416c925d1c86495c10381051b7549666418e470baa031c0b88e49084e0b649198def1c4e390415982c10586390c710829100aa06b492a8231048a18e472291cf0e42098c335c66b043d48ce2e7889b05d6220a641c5d5018e05c42e78c8322af213464ec2ed1105320e71f85d5018e109c72482d924ba15bc2e7857f193a100464183211c960b041618e430242081490e8e409907320c5614c9d818e38fc05384271c920b7416c82b324ba17442e685cf0212047471085f71b76014c92a802b041218cc721874d058218343238e4b00c20c8464e8cbb1972067c71bc593091646b2641c0c91905389e12592329c270cac7234753834205c236fce430412391a330c72f0cc11b1e2ba857f0852040c20f468f803200ec0bb8144884f109c2e79275084e1a3c2e685cf060e49b2343c0fb01ee0cca213c4271caa109c8ab868f0bc2395a213c5d10286383c21391c90b9e2d848ab859f0baa15bc2bf868708021b1c93c8c4a8d8f17442e78c2522ae112c7098c168d0f472421385cf0d1e48e492c82ff24ba1754603868724ca2aac0d082df066a05dc625927b0b9e38dc08e8db9040e389c12582f914011a1e2e78c071556109c2e78b6122ae167c347923924b20a6c15e92650d0e0b7c3aa8c4b0e7e49fc2e044278b9e2d848ab859f0ba23094347923924b20bfc2bf80e10d8e1d4c16f8c4b24e6479493c8c07078e49fc2e087410ea21b7c2138464a4f3455c2e885cf184a17542b7857f080246142158c170b820f3424987410ebe1192939c68f2472496417f86c70b9e2d843a9927315560adc92e85d50ade15fc7218e0d02e2180c44181fb1c8237bc064801b03a6301c61c808906c61012939c5cf05be312c2ea856f0ba215fc0d081a70236050c618840124f2394a3a9c5d11c9249cc19946c78b9e1a3c91c92590ba21b1c62582df23be3922363c5cf16c2455c2cf86c724fe1d4c603527f8b9e49ee21e8be48d8f031c2e885cf184a17043a087510d8e1d4c8c08c068ea7173c06c8aab05f6220a303c6070d991a3e3478a4b1c5e392c2e885cf01c2383c0a38019028617542b7857f0ea63b4c2008c0724f630c40d1927d80d2048293dc5cf08722f923a9c5d10b9e3af40708c2522ae1d4c618848b1da91d4e22d82e10ba2173c61291570afe0b7c3a98c4aa4f310ec60352778b9a0c9c1894753a35e1cfc3aa87532342109e249848b182e109c2288c308d1f173c347927585da2a42347c2eb0b9e49bc3478a4b1d791a3e2e683190d1e392c93a8eb1065a49c62e881470286175400f8019016e49c40ef52758ba209bc19a92738342050a6b3c49f081a108c2568d66a4e3092c0bb41e383c63a3a347c2eb0b9e1a3c937c2ed158549ae3ab875f8ea21b7a347c2ed24de49c42e78b4524d617442e78b1d0b3e1754347869d0ebe179c1788493091621345878b29034a113c256526b853e49cc3aa86f90ba2173c58e859f24ba174c15d82b901c207bc59d84f916662b64935918d0eae1d4434886df05d20bbc178821508ca273c42682570aca0214267835115d949ae2e885cf163a15d42bf926aa4e717442e78b1d0b3e15d42bf86870ea60aec2f380e124d7) (q (ReplayFast.packedGroup 6 0x8248df81f105664a42922c7370e0d458e2ba857d09ea17442e68eb11d1e3aec75c8ee78bc213a46c34e738ba217342e78d8f1b1214fc6c24e5b9d620e4c75d4677a54619dc8e24e338b9e08bc11581ab0462458a0fbce5b04c63a3a098c1f70262060c739832b1cf904c60fb91b10b9a04c4773831905660b2403680511d4a3ba4133809b0c461cf431b8e329dcf04c40fb91b1025a357e75285439dd23b3c77383938ba2173417385e1185504c61c981f70b9a0c6416482b3236204b404b8d5f026215d42bf84290a85357e1c981f70b9a0c6416491b1025a01b40288e2b04ce38d404d927b254218822a1c06d0ba217342e780af082a357c6b1854324890e4e0fb91b100da01441c992bb013618843a786b503ee46c4933439383ee46c4096806d00a24aec04d86210e9e1ad41c98ea30ca73b5c93d8ed0872701b4028809b0c421d3c333863f025a0e4c1738652872704b42e885cd25320e4a933c12d00da3bd4755927b1dd938ce9338e32a4f70cf4957413182623aaa6c6cd8d1af612346af52238ba217346158c1f091a303a761c41501cd194e09c813b0022194a73ec183030a3b520fbc1f70656488c0fb85cd062a0c9c73e8ec28447088c7554e658b9a0c54193832b1cc939f60fb80970b9a0c541938e930b9a07dc18c82b3062a0c9c18d832b00da014413584e90136485430f82070e9a399473e864724f6065a90ad2150135488e0c281791cdd07de0fb8e95025a17442be85750b9a173c76784f51dae13a46c18d870a6a15746c24e9b829a4ab20fbd2a31d06060c03680510136189439086e7025a17442be85750b9a13d40fb8e9b1d3a17848f98d8706ee339a0fbc18300da014404d86230e7a195c09685d10b9a173c95e84e91846361c17383070bc23aac91181f6a57b060c0368051013618843a786670c7e04b41c982e70362194c09c52a98d464a863a786b4a533178495051f38bc2126a741c12d0ba217347738e971dd2178461582e71d4a49e47418207133d37d674692871be9470e6ff92871d453a2604d921701cd39ce09585cd02f217dc73389b185920c624d6c9ad136214fc4db49b59cd619ac71a467784c209ac74746599d5a4a1c704465385fa0872313c61f0e9a183402885cf045e06e49548e728be70144274820723950e4e30f874d0c1a3ab48d88e9d25364a62143c25f04d23a3a098cef50726099c036805103620a1c27491cb04123ae2096d1c3025a028c0528e6f1d7215748a78eca825b470c77a8eed025a3b541118eab0a1a04c41c9ce9b23e629b2098d1c31dea088c755806d025617342e782871d7208244da85f302622572143c5cd25920c52111c06d00a217342e791b1238e3a6c1178319062a08c413581ab03720acc18d8e89040e07c432c86530dd21d34313867701360a1c0bc8eb9065639ba096d1c31dea01b4028818304da026c310874f0c7e199c09691b11d56143417392bf0446004409a412da3863bd4036818300a209b404d86210e9e199c74d812d1d56143417381b1044504b68e18e9b1dea01b40c1805104da026c0968eb9041201442e7822f0356472c2748ee6825b18843a785f50c3e1d3430b91c300da01442e79287045608bc7038231035600a48f08077072604b400b52b783c63a4a76bc0971dad38c631b85cd06320acc7188e2b246e3a8276fc0511d3a3ba475d8edf041200bc1c18062a3c300a403d51c388c23bbc8f08ea704ce061403680512386026c05180a51cd63ad42ae8295065a3b128e1c4611dde47847538267030a01442e686230e7a18dc32b92b71da20c6418a82b323864af474c52b78c4a1c8434a8ee11dde099c0c282e70bc20c2c95b831b24663ad419092cb1cd5478623091e1014a027475a92871c05470e02891c304123b141938eb4a597040476251e188c23bbc0c2806d00a2173c8d8822f1d3206e41358e850136081c01691e0a5930c9c76552bd8592499c95e4df9814a02746fc52c5a58a026a953ce0304aa08dc95352c78466079a962c6230c22018a961cef5082a38f2960c57f0aea10a42e885cd1d4638ac7558ead082a17846b152b79dde3bb42f092b68c5318a404d52bf85ce143417e8220a57b38ec2308e34a5774a4c75182671dad4ae602880e6a56f15fc2ba84290ba217346158c1d08c2105471a52b5864a4ace8a88e56a563380c7048461255f14341ce52ad8ba217342f0846111cd4a4e1329292a5570acc0fd51f3a3e63b2a352c0510d494aa6016820b00bd4a9e19082e713dd4a9694b825f1d4547868f0861ea5474a8c135826d1d294a8e74e82691dad4a861728c2aa53f17442e68ea31d4e17842308d86a397472c0f947378ea21cdc2b549438606250a94ec73d0c6e499a948c5d10b9a4a44180830518552dbe2e885cd16de32841838bc6a5370144103802d00bd19ee308867aa5333ab493c8e8aa52f099412d8eb0a52b0bac615529384da3ab290ad21503e94a462e885cd17520c0c5ac528f8e421a52946c55d05254a2e057818100de0b9c15b813524ce48643205239a4722f3a8f5c017013647ac2fa466d8dd219b273cc5cf1cf247b474f5279837249e2322c18300da1912944c1b904a91aae34c86aaa50f173c122822a8c8b0c2409a86970dd21912942c2ed10e548b6916809aa507011412492818372077a93fc6210135474e2e691d2a4f7) (ReplayFast.packedGroup 6 0x3b9c6f04631a45a01ea311c855060a21c22f9c5e1175104ee09d854303d607c62ba857d09ea07c22a1d2b30c650c962308d5e83e31574516850083d700442e885cf1b9e37646f282e70a1a1254612413b9c8a024e756857d0aea3a942a18eab09ea4a7a008c0110c4604ea008c5d10b9e024c0a3801f045e174404981470032007c8e481f10276004419280970cd607ac8fe91f103ce077c2fc41f78e4218c20f5c1f7002207ac192409383e207dc04980990276004402885cd0b9e390c72382090be6471c1178231062a0c640d591fe83ef04ec0fb86238b9a0c641608315236217cc8f286230c7f068419b46238be604ec02c832b0d2107de09d85810aea07dc31191c90c7e189e8ea8a4b064e0b4a311c0a5014604ec0088e131c7d07de09d85d10b0215d42e685cf0c460c5418c831b0566194c8e491e5028e46f41698149003e02a4193822f03ee189a329c13b0b9a0c540088e4304ba490c72346238ca617440a380a9003e47940a491c9027601442e685cf062a0c648de822f06360acc313806f0136187c311874d0e7a191c31b819701ca388a329c1f10022391c721820900223944038813b24a217ca0f8c13b002216042ba85cd062a0c64193926305a504ee0f88ed1002207c4192813b1d2a46c4751850d1dad04ee00881f11c5e04ec0c48ed4827704ec0f88eb10022392c2e88147016e386c31f8e150c1a1d3430f825d00e2014404d41f18ca63b840f8865300220c948d88ee90a1a3a920f8c011025a4a8c09d865303e200447274653827600441928659236217cc8e4863f0cae4a4c32946778642065a329c5f30ba2051c05491c900220c94028867700e2026c311873d0c6e194c363850d2586039a363c0511d863aaa329c6531c7919de0288ea71c6a3bb403784151d1119ae75a8e9f0a1a3aea32cc011025a04ec951865903e317440a380a9003e472431f85cf045e07c232cc5750afa13d40088e571c8613a40088e470412173472a85e1135d18fe05180a51cc237e2144d297254a3a7a09dc011064a0a2476b813b0a1a3b4209dc13b05130a248d885f3239217440a3801f015247940a485810aea07ec15982d100220c942ae914f052a0c6c313863f0a1a26d231fce3d0cd639c2313ce2b0cd6397a2f9c01125690a2600883250ba2173c1448ee91c9e051c00f822f1d4a14347704289802204b495183250ba216042ba85cf0be647240a382d7003e02a411781f10146027414486270a1a39ac8fe8e02851315d42be84f51d56150c14445f380220c942e78e571c8639448a8807124f24a1c1178e411bda06ac04e85f283e30044192805103e201bc04d86230e7a18dc32c850d1d3218fc71a465980a238f431f8e9c83e301440f88e8d1c5601c415b809b242e493232bc1871c7a38d4329c50d1c5518fe15b80e48c4f39c48fe8e088a873ab42748e8c851317347568e8d1c56178415b8bb684471a84306413b802217442e78e4b02763a8a0f8c0110ba2173c7288ea702773abc0a3412d830e062c71d91c91ca900460968011014a04ec4cc813b0022028c732413b83e204b42e885cf02763b5c768850d133607c476b812d00223b4428685d10b9e0174670413b8ba204b409d81f0843b040416b41f1825a004405285d10b9a07c47588ebb043a3ae20f8c12d002202740518659238607c48d88e5f1d5617846af92c11d5617442e686c70206358c2058ea883e3004404e8df503e2196210ec5e1133e004409685d10b9a017467341f1825a17442be85750b9a173c27a8e8309d2360c6c385350aba39ca09dc2e712aa004409685d100ba2f7209cc321178d04c69488b6e802304c40968e5b0022025c536867702724abc02880590ba217342e78955133e266c29f82190a1a14d48b24139802204c45368677012e01b402881390136061411141398b9a004418c82b3062a0c6c72d813114da19dc311873d1c62189c02882091c65004609681f12362357c1448e7d00da014472d813103e246c4952809b0c421d3c35a812d0ca60a2473e806d00a2396c09881f123624a9404d86210e9e1ad4333863f025a0b9c09d8139002600440568149043a08c411b82330ba204b417385cd185601b493392b10bc2021c70f80491d150a260f891b1025a357c0f891b11d463ab473e806d00a2396c09892a5013618843a786b5025a17442e6929924cd07c614481f1025a150a0f8c2891d9e0a2474b8e7d254607c41448ea483e3396c2e781f0851339f403680512546026c311873d0cae18843a786670c7e187c3a6860d1cb60a2473c82e71d2a3b5c10484e9244139e62ba857d09ea04c4096806d0ba217342e78c25185604ec09c8c23002202b40a4853f043a387c76f8231046e012c0438e08851315d42be84f5254639f472d812d00da01442e885cd0b9e39e474a8ea31dae08242748d832396361c0d58535045a08c41444e799cfa01b402892a30136396c73c86271d1939e62ba857d09ea39f403680512546026c310874f0d6a396c2e78e7903e308bc0f8822a9cf33ab493384e9253d07c60d5823103e1396e098812d1cb626667598a6d1d1e3aec2e8857d0aea173c27484f51b0626641038e790a1a3ad272dc1311d6604c4758818300da014475d826d013618843a786b5025a458c8d88e9f1cb6499a957c209256d07c603680510136188c39e8657025a)))) (q (q (ReplayFast.packedGroup 6 0x36d22a4c0111b61109e0088dba865700446e742e7a4ea017a144c4c700490a1e29685dc843b1ba434b412d812216042ba812d2392189a096c091025a292a09dc48d148104b609d812d0ca6150a0f5c535228104b609d80910aea160409682d3065647dc0f585d502e6173c07c8def22ad07c634c86ba83d702440968ea10a1a471209dc325025b02442e691e281271d3431e409183e23b1404881f11d79024604891c903e216042ba82d10be6024a04dc01f03f5024e048812b0b0215d48e481f105a2087404981eb0ba2051c05491e523fa01c42b7857f026204ec1438119025a172c21181a31c5a039431c87210c4a026c14480a11bf90a2675c8eb7081a2e045d241f1843a02440088093022e37646e781eb80e247940ae814923fa47240088dc91b72492c6d88db504be014c0c3803103d648b403b41eb802208c411b91c71b89024e0498091002207aa049c0910126004417340938126024410e91b1051207c48e480111b9248f46dc8dbf030e0c8400891c91b72014c03891e50292476a0f5cdcf03d600440348dce85cf07c46ec421d85ce02448e485d10b0215d410e8147003e07ec168832d246508761738091043a3b4475e80111b9e46c47518e67025638bc8e4811d1da63b5c76a850d1acd08761738091239204ac2c085750a920b4421381fb0ca608722a4c2e7012215242f9d25503f5087617391b1043915262a481f10121152615982e7236202448e480111bb236fc6dc8dc500e205f402982651bca14346f085e105b20a4414a82310a9e152438e87250e7a1a6431b866f0dbd0b9e04885d1028e007c17385438b9e08ba173c091012647242c0857505ae17440a380190256109c173839380d20c9209dc13b1c590c960088dcc85cf045c10ec0111bb237142868de4812702448e485810aea0b5c04981f180d207ae01e85d50ba21a3a09dc2b71d2504e60e991488263014c02a8e28812704ac21380110b9e37646f2850d23ae3712048c0932362150c0988ebd026217cc0484131827202442c0857503d604c408b80ff05a204ec7664131812207ac0988a2c83d707ac049413b843a3b12098c093012246c40f581f10ba604c42c08575052201a4196801b027607ea0f5d1b1002207ac6f241f1822e16042ba8603027703fc16841398126024400891b11b8a045c7504091812646c400885d30b9e024409c8dcf1da23ac47518ed70a1a01a401e803f0076180412985f91bde20c209cc091066a024c8d880110272358c6ec41398126024419a813903e20b9c09d8068861b06dc0f2422181da03120f8c33523623a7c72f832123ee397c2ea81731bea37da09dc5d50ba2174c2e7803d007618040208def076e21ec441839510e904e68d88138826347dc12b4091812646c48e780110ba2173c73e80911b9e3b447518e671daa118476b92bb0a1a1fcc767927b0d6a1d3c310809b013e47dc6ff409181223bb477785e12466024c8d88ea71cd600446ec85d50b9a174c19991f70276380c0b982571d0a053411d8834812339f404991b1239e4a4c32c81f105220a541188393064a02440988ef51d561434173821d04420acc1628669253a38ea098d1b1072615d42bf846102620b1418682e7077a10a491143939d96118475083931d990c968d892931cfa473c2e783251dea3aac28682e70fa249241104325a3624a4c73e91cf08c204c415982c5061a0e4c71e91b706490c368d892c11abd07c68d885d3066604ec8fb8257251904ee16c8602812704ec04980111b760c342a1409381261b1c0f845f38022045c6e741f1812604ec768806d1cce05e475e8eb11cce029c74a805504ba026c310874f0cce3b5c0088dcf03e20c3475141f184ba00446e785d50362143410f8231046e37fc0f89228861b174c2e7921d00d2006c01d8259045908762e782e70d21024e30f80930022361a049c0930c3e04ec008821d16de378210ec5810aea11844cc821d026107ae0088dc5092a0e4c6f040938c3e04ec00883310126045c6ec409382760cc430f80110126490432b81eb063601541868117002212546f085e10ba217344cf9283248d0c360f58287030601b408b80111bc2492c2f0809b0c4a1c8434a830d056604042f941eb8022045c6e4409382760cc430f86570c3e17442e7809303d60b9c2868ba91849195e008876a8c3f04ec19a82870cae3a6475a8e6b00aa0c840538eed1cd63bbc0c1806d0ba217342f0809b19422f5430f812f0e9a191c0cb4657827626d409d83350cae47dc00885d10b9a37946df84951bc20c842f08ca08caf0cd42ea81730cae266c2ea81730cae39c47378461255a26640888dee93370c844cd8e071beb053417288708caf00446f28dbf0cae37824dac335002226d46e44ded8ba6173c8f7822a933716042ba899a9b0f376408b8ec49ac739ac8fb8ea71d6a174c9534ba988c22dbe08b8eca945b045c19849b58b0215d475c899b88c22664098810505ad04e600885d11b8a37246df849505ce04e24ccc5810aea0b3c19881308d8f00446e781171d791a4628692388cd7015494545f3802217442e68dc31b72379424a8de1056e17ca32cc0110baa379424a8de11b7e0e4c6e2928702e6195e74d8db083e304440b8413b8276173c117801103e2373c329c01b00d107c60f885750afa13d400885d10b9a370c6f28dd7092a) (ReplayFast.packedGroup 6 0xbfc906875b0eba181437591cd066e0634251843315354736137828f155a470e29c8552a37b12340d0833305fe48343ae86eb2399458e2d58aa1091a3b7c16f85a91d6216b42d385910ada15d42ee916313760bf475c88389dbf16a475885ad0b56169c2c8856d0aea46f476f82f505ee0bcc4dd8839154229f418291c3154a1234906875d0dd6458c2ee91cd8906472c54f51c39dbe0bcc17b8eed10713b7e2d391bd15323b7c8e18bc89dbf0be44f782fb10e216ac5e285a91d6216442b68575091a473c2f1875d0dd647342ee852b1dbe2f428e7c5770a7214fc5e88bcf0a5614628e6c4831786472e21684a0a387470c54c51c5a27a178a8e1c2fb1dda21c28decbd505e62ac28dbcab105f2281a8d5caa5231f0be44fd516585be16b42d39150a2c714ac76f8aaca2af13f41e05151834e3ab277ac03d00d13bbe55e8eed88b63ba623f8ee7834612b2770cac51dbf14e48bb4ed7885a463a76ac18d09453b4625884d09d9f0f1421683ec9d8b1b1c37c4ec389621bec2684ebd891a48342518ebb8dd61d7275cc1a11d593ade22d8eb29d6b0684759c47f09593ac62d685a715520bec1798881179a3abe0d082df1d5b0c641994eab88f61772754c47b07fd3a9e05b813e9d4b14d42f24ea38b163a52750c5750bb93a7e1e883fe9d3b147c2ee4e9b85be172a1b9c5d10bb90dae1b5801d06e53a6630285569d2f15f42ee4e958b9e1772747c48b09453a3623a83d108013a2e3a091949d0b498437d84cf0aca0faa741c359074d11ae249846a9cfb0f1493083ea9cf316342ee4e7387a21012738c6bf0ddd39be07885b9085139ae1e784029ccf0f3c2004e6586c61392730c5350a25397e25d85189cb706941994e5788ee11b272ad261091a394637784a09c9f16e4078844d0845119e24584669c971d042e04e4788ee16341434e4581ba1012721c4bf097a0092720c43b07da031c0bb8e3f831a129271ec3d108d938ee06c84009c6b0a3c19a47cf822a05c23cfc79f05da1f3a719c6c10dc538c6038806b074938be038806f1c4538b63a187129c57394c714c6e10e861702711c4b30a291aa614f830705d111a61e38468801b01543549227239a480c00681f29c3f01c48ec4e1b8032077a70ac47708e1384e92284ec9753065c5d480769c13011c0444e0780920792031c37b0446018a075c053082a487c8af80ea9c07055403b4dff898214626fec0a1074200d43184df988fe05da6fbc02f07060dec11180609beb37d486d838721a937d61c1838521ad37be01d80889bcb0f5c2364de1817a04fa6eec531076d0b9e190817d05cd37661eb8dd788e611b26e9c0b702ba04fa5c0c521170109a6036805504d2060c9024dcf894e17726e6c029029a01e2144c4c9051137262408dc58b1e17726e1c4830bb937062d985ea89331a7c24c4dbf864e48ca6ddc34106d936e6127874e9b6b49b403c4db18a46146a6c3d20723d119a619382c30621075e0d7821f0cd2075a6b3c33906f1358e05a80f49abf066403c8ba98c321922163c2cb058e16225c0c4bb0a35186e066862f0c352dbe72e81989483139c516c54f0a0126d6014805e802f457400b499f8ab217724cdc02306dd26662c585dc8ed747648f4475587d2033a0fbc1f7002d094612885dc8ea312042ee474f8766022a3a6c5230bb91cee03b873b0c351d161d7808a868705ac2ee434186860d042c4473d8b6217aa39dc61100bd19a632886688e731bac2504735878e0d3c1f5472f8b92141216ac66924321a42166c2cd0af60b52392d22506f518c603586308e4701548e5472180aa4852003c057000d1c7603792648e3701c493d471580ae493a387c06b24dd1c2e0bd92b88e1301ac8f0470584c648c224ac01109291bfe02481de83c729b40f1406380a2018a02fc05100bd0196028806480c30144030406780a2019a09ac06d026901ee035807a80fb01ac03e421f80de087a09bc06d026d0df602b837c86f7015c1bd407780d601da1ccc07107310de602b837886ff015c1bf41f380aa07ca0fac05503e903ae02980ea81cf014c07340e980a603a2072c05301c90e5e0388396873701c41cd407980d601e21cec07107391bf63a287388def1d1438446d58e8a1b52345c7450d15197e3a2865e8deb1d1437e46bf8ea21afa338c7510ce11b6639e86d88ca31cf4328462f8e7a18ba359c74d0e351a763a686b28d0b1a7434246758d3a19d2331c69d0cc51bae37b86f48dcb1bdc37246cd8dee1b32361c6f70d851ac637b86b08dd31cbc38a46e78e5e1c2a360c72f0d811abe39786ae8dbf1cbc37f45fb8eaa17ea36dc7550e1d1b1e3aa87048d331a6439246bb8d321baa35ac6e90e451a7e39086e68d2f1c8436d464d8e4219322fac74f0be91a563a7869e8ad71cec2b545fb8e6a15aa00bc5fb002d17d62fa801685cf028c02882e68d2302bc02992008d1f16ac8d545f18b9a17c22f5c5cd0bd517be2e685ee8803163c200451b8b9e146a237c5d108dd11c62e8847088db174423644e58b1a1392203c58f080d100e2c7840287ff163c1ff44058b1e101228ec5cf0a3914662e785188b97162c2e546678022379232cc0111bc1195e0088ddc8c7b00446ec46398022375a31bc0111ba5189e0088dc88c4b00446e246218022370a30fc0111b8117e60088dbe8be700446dc456f8022)) (q (ReplayFast.packedGroup 6 0x1c428f85250a420a5c3bd879d03c2074482f45558a5e14ac292879d0f4a1e8c717821b0aa94d060e88ed0a67f07441078ed10df6197299ec01f0032079299dc1b703fd4ce62ab91cb0b850df62c382d2800f0ce41be4005800a001a804c04901bd107621883c508393e1617d82fd13a526267c2898920114cde23d8400a66b16842cb859d1b594cce67a8cf90a6633fa67ac5390a6a33d24bbc35906aa25da39dc0290e754cc61e88470a65f131401252ff966e30f61768c3ca33b164c8ce473b813a1cea828d05104124bfa996c3151b820c42995c523098e1462409c813265620640e9882ca657073c0e8884890271ffc40981d510014ca6148852b05294c9e23f92e2a64b14e42f287590d161bdc15c856709d94c8e2bb85710afa160c0e0c1c103f94afe2ca84b1257e16fa7c5cf8b0b7d1c162748704a64312140bb531f8902101298ec5730ada10a298dc15f01114c66296858d262f11f48b0519da33a178a6afc0311abd07ce0d681f2a62b10a422e531382f6029c744531182aa2ea604f8ba89f3301ac0388f98a5db0f1c9764f8582aa052c7c2530f864a373a986c189082a039a072c18901c94c2e2ee93098ab60a4a983c2f3032d4c1697685bca6070c0c70553018762267a97fc20720b94bee0aa92faa5fb01bc0d885f4a5f7027c03c42d78b720b5a6afc1551abd4be62c1840480f708fc03d52f78e8e170a97ac53909d5181e30385c2a5e7161c2bd8428a5e34bc47a1838721e14bc61c283811e814bbe2cb85c0a5db181c1f552eb8c1a017a974d1cb235d4b9e0d88722a5cb0eb42ee4e0b9c1646ba971c52b0bb907ce10281f2a58f1abc1c8529ba58e18925b7c12d0c7906d65b7929a836706d40d985faa5c316f47c5c5fb0e7d002e353922722ba480c00580e69f07141c28284b909c93c2e7858207041615748474f0ba0a608242ae90609e073c0c80381511f153c0e0aa814b1f053c062e1860722d53bee2c985e28bff17fc1bf4397867a0e5a77cc4750bb9018e0318f031dee0534780406380c63bec0a88f0a80c705540a58ef8800b00540028062a5bf0c1487652dd8962133a8cdc3c523354b6e1478336a5b314bc8b052d385364b4a6fbc3391bed4146828820b21194b5e10282071e794b5617f82d6a5a712c476885a323a14b462f392cf8e721d72966c4790bb94b2e104820720b14ab69568e50a593128436886ec8ea314a43a8517f8a6245fa0f9c25d0e45001e00381f2a45b11e40bb4de586720e041bc470584d607ca34cc5b30bdd19be0e081fa84ff11dc6f2427980ae13a4038850d036209e439181f30e0a196c13f86990a8d09e613c821f0cde48bc34c927f050a151a13cc27b04f248b42a352c386d2012427252c185e62ab2928c17323be37e291cc449247212b407b92508dc71ba437152bf8e821bec26752bd8b5e17aa95dc5b90b114ae61e9836ea56f159c15852b586aa4ace25984cea56316cc18785eea55f0d44267519fa55e1b7c268855f0ace16fc8cf82b0a55f1a043a382b10ac616fa372c48b0dca15942b087118a1e1c442f146e589161b9494b52ad88724a9e1aa8e84a54b1ca42ab52a38bb64a7e0b981710086022a94ec6c30e014a662dc841ea52f122c23152938a6612d428752918a62021412a528b88ae3a32047c047011d4a1e1378552a4f73ca48498383212949e637a872a8aab1ca42aa5275818e0ac2937c4590b9549ae2d785ee9f3708fc7cd526783a2135a932c1ef1c25498e1548588a4a30f3c2d88422a49f069c19b524da27a17922b5c56b24971b341f54fc58a4e17727dec39522613eee7e28fbd029a3dba7dbcfbb040a3eda922c5bf1d333a643a352438bb60952920c5990b7d48e623d84491ccd48c62a5922d8d6a49a2912c3072281488e0e892218966134290dc39508c5485e07082baa40b16649025215834e12b2902c2bb0b8218243a55201891611928ffc1a1066547f62d585ca9f1b16ac22985ca931305447c64981837e07f24bcc0470115071e4c4898106a225e20e2c1c5038e16228f7c33d06fe4aa41ce51e9867a13a41bf51e38b3617928f0c1b9044d382e705873ea3af0f1c23251d589ae473e8a385bea39b154c8e5c6050e8d47163648712a37b49ac232516588c20e5a3aac0370ea93a260298e88a2c7013427081e4a2a31394296852f011d3bbe12d81af0466087a770c0bd01e93b7e0bd921b01d11b96372875d0dc61ba429a850f0abe178a75cc485010a05da758c5a70b5a3ac417882ed1d723b7c8a88eaf108d3b7e17682f105d63bbc41d4eb98b4e16b475882eb05e20bb41778edf0b5616a42c8856d0aea3ae45608ab9107629fc4de848d060e48343ae86eb22c617742958ee0a2c7120c8e58ab69d730bbc17682f105be458c75c8818a2c70b7c17582f105da3b7c757884b108620dc2468307241a1d6c3ae86050dd6458c19b818d094610cc41e516384de0a3c8e1884e9dbf2b2475788529d6316b42d38edf22ca0bec8b18eb11d5e22228b2c5a70b5a3b7c8a88ab11d622a928a8c2df22a1458e76f85ad0b4e0bec757916510f93ade0d38eb69d63458c17d8edf05be16a475885ad0b56169c7578879091a2154401820103de426a8b1cedf05be16a475885ab0b222a842469163237a20e417e89bb239e0cc414791cd155a1c9c29c91c4a39f20e417e89bb091a) (q (ReplayFast.packedGroup 6 0x510617c8a0c905b0be4416543f85fa273aa1ec2f9143150ee17e89bc874f1b0c1d3543986da1392a1bc045011150d61378252a86714fc560543185e6211aa17c2fb157950b636683f29d173a14745542b96060bec4695429907e0bdc55a542783a62012a12c35922d1508e21888d8a8430f1c7c5541f8f2a0bb43df541da832506e17d82ed0ecd50663b282f10f19505e07b8420a82b16d427a5413a5fa0bec94253d385e220f29e8d3d327a1356e2468d5aa647504c9914e4589020d947224dd39ba612b2a09c2f305da2efaa08c2ed17c9503e1768bd0a81b0694928540b8ebe3942a04c3c7280f0214720540585d62a92a01c2eb1551500655282eb15794ffe1768c0aa7fb0bcc5ea4bd385da2f4a5eac2ed17a94fee17993f985da2f1a9fbcaa305d62aea9fac2ed18494fce0d08334a7e30a6c15853ef85e63202720c43b1c82170a9f6c48513314fae2cf83050bc94fa621593de9c8312143a0874924c21bac72053e785e221127c5c4b50b2a3e2a9f2c5ab083d145e25a859b0a2d4f8e3668700a6ef2bdc9bb8afea7174e2c3ac53e188a2107a9efc0f108414f7621d843d19d533b621d843d19d94f6e29c8ef2a7b302f40a053d78ad20fb29eac34709c94f4e17d82f3113d4f4642882f7158d4f3e17d88d092030bec48053cd85f623f29bbd37716094f2e73085930d794f263a185c2a77f1d042e14e2d9c5a4a4a9c8d3bf27214f1e10d93c58e5215429e1c5c91e2d4f062cd85390bc54dde58086e515f123de17d88f69aa312cc2894d499a9235429acd35926ed352629c8d48a77f0bec17988a099ef14d429f8cf6a77b14d429f8d9a9a9714d429f8d4a9a5b122c2468d2ca7770bec46a53b98a6a14fc59e4cc3886a10fc6615297878e4a5a9bad375085e2c229dbc3db0b114ed62d385eaa76703bc2145125999e35348928d329b5b36446d68d031aee0ddc2449122a7630d549d7ce850e814eb617d8896a757122c70553a985c2047a9d3c01d03c94e968d383f2a74710ec1f953a185da312a9cfd39d05da0bcc5e1539d953e0bac55b539b894a45bc2e1538985d62ac228bd3890a2d4e662998d4e89d70ddc2754517896a14fc28b45158dfa1c4c28a539786aa45aa9aed35d269533ee23b837299eb33d467d53958a6a3bca9c9c84f05ee2b129c8c85305ee2b229c7c367271b0774272538b8e8646ba9c4c6fd0e254e1e29c91e2a70b0bec43e4edf80a63b7a716ce2d2345233e17d88ce8e331c643895383887210ec4585381887210ec679537f8b2645229a9d35b26a54df6178883aa6f72afc17b8848a6f34de417d82f3111d4de642082f7156d4dde42682f715854dd621c842d159d4dce1768c1aa6e32ab4178884ea6df02dc06f4cd9887210ec2168cd8a6db30bc29f8c36a6d74d9c9b4c2fb05da21f29b3caa526cb0bc442351258a7e44929b1d35f26c30bb417d8876a6bf21041788a9ea6bb0bec64e535b85e60bec1768870a6b30bcc17d889aa6af164c2cc8a96a6ab2a9c1788848a6a74d3c9a35351887610b4589534f85ee0bac41c534d887210ec56e534b95560bc4426534790760bc454c532395660bac54d52fd907a0bc454d427984b609e2928c47f24a1357e04f8d5ea5eb166c97a441d81460662075c18901d501ee2cb841c806700cc03d52fb80aa4bf2372c5350dc9487e23b83b69c0700c4701446b879a11aa38ec2650e3947ce0c591f28e2b099c38a505f80ae487a387c0290e1d38a601892fa8fef0b7c9374709813a1c223f7c5211cbd1fb627993228f4b0b7c7c64783896a14523bbc3d10edb0364202473385e60bb43db467385d219cc17687330a4a1f4a399c2ed05f21df237ac26f06691b6e36d87850a421e1a36dc52f0a4a1fda339c2ed05f219cc297877c8d7b1c4c33ac7430b7d19ce176867300e201ac03786750a2a1c5c36183a48ceb12cc3e546738ce614bc29686748ce719cc3f6853105f21e1233ac2f90f0519ce17c86730a4a14c43f78e2f09661c4c37a85130eed19ce3c185230f0e38bc25987130dea1db4289c1d309a10ba628987a505d219d43c985310ce519d633a879d0a261e94174807100d60e9435e86db1c5e1e8c29286728e331bd426846758a261e94174852f0ce71dec13d87708aab165c71491308a2701c4035851f0a52149c3d187930f3a38bc38b86c30e660e9a174c06b00de0ba43d2852b0a3e149c3bd87a30f3a38bc38c8675048207443b842e98ee20ba43d185250a42148c2aa877b0f3a1e4c33981d10dea1ccc26b42e98a261c6433a905f05d21e7a9a1c5350aa5417e289821b0e5214cc2a942e98a261c4c37a82e90ef614bc298879d0f2612cc267873386a21e42174c2e90f521dc4035806f048207449a1451385d24d1c3d442e98ee201b4038806f20be4d2c28987330f1616642df87410ce21a1c2aa87a30a6a14cc28a87ad0f3e159c2d785ef05fe0ba43c6455580d601bc9a7451380e201ac03785550aa6144c3bd87290f4619c4290934c8e674d2c038806b00de4ac43d68e610f461494290877b0f3a074412086750e66155a9a7c5250a421dec9a6c79d03a209029a5c7130e864d2c2df85990f15417e3c7905f0f464d3438987430b7e46bc2c885eb0f594d36717879d0a5e0bd43bd534b8e261d0c8d79349a5621eb29a3c071252638bc9a2c79f268713e43ce505f8ee2) (ReplayFast.packedGroup 6 0xc1c54c555d8a4a3a52aadc58d2aad4e2e9c58efaaab30bcc63d5295860a3bca650d2951941555e29295558b9e554e23f85dcaaa32c4421b8adaaa9f461458a554d98ae10dc63d554b9566552625992aeaa8f08fc39d441b8b3a106aaa2c3951a2554a62cc91cea9a35344a9451cd8a6a47348ca553f86b254fa997c0c7265d13ae29984eaaa8732241798b04a78b1bec9e24faf9f5e41d2aa0c59d0b3e2e92a9fc355198154f61a89266a9ef0f1c1e68d32a65f01cc0bb464584da02b432252d58b6a1624261932e88371b4489e83cd0926106c2f380e125a908d629a8234847308e426854bd878a4b82a40c435087628da715c4351c554f269e486e08dbb1b748eb52f78d3a185a11cc6df25ed08d611a87290df6086c91082392a5d4b862cc92e0a49b0f14a4051478b7a451c91051298e06198c8944727a49a1c9a8dec59d079a124c8de85e6a8fb52f455e408181024c829ded4bd28f9369e9de94f71b4d24560e98914a94b120ca52553b825605c2956c439255954d63588700a94b1fdc2bc9534a8eb51d417c94a4a8eb51d44ea4a53890a52d238cc2df23fd08f65298b1e846b12cc2a98235047a1c64a9754d185e65342a94d529158954e6659953785e62ce209dc48b027554d606c84590801322e2458c8aaa670be451455318a7e285aa97c4b30a2154b62998b40aa570bcc658552985f2286aa93d2790aad54961e3944eaa4712d42d185332a4307bc276551f81f604040b846e388d21b8c287551d80460f82a2ac3950745460e8c19455157d540e1799502a8a70d54565543da87a514aa20d441156d460e17a9182aa37282c17c8ab4aa330d6465d9517a7c6135aa8ac4b50ad538ae2cb8e2a8d7b165435e9292aa270a0c99c55118a724c92a87c27b0aa554361a38f82aa170f642c4550984f64ce2a83c5352989541607986a2a6ef2b8457b8aff072a4dda72ac4391caa45aaa81c2f5137d394621c8e50aa030d3c21c94ffa31232eaa7ec48d278153ee0238174a9f314d49f547cf82361f3aa7bc5331b3d472e13e827b12d90a8e1a7916a8543530c8e591a283ef0a8c15081f7019953d65d483a8a9e30a6c15d4e51878e0d3ca788cbb072a4984a6f8e50a9e70f1c1ca843929e30d3ca7554ef806253b60bf8ba8a9d70fac1d186c10d954a5e2488ba89c672bc45a68add16422d141ca834f252e38cc1d154e9811605d216bc0f105ad51fe1e39142a887006c011836ca4030f1c9004a118916284250eca1d28fd4c162b4856326094d36a21934ca933167c2f24d43a9322c0a668cd43087e3342992c27b29892eae2cf93248c0f2eac21c8b8a87df181c1f754e78536166415c4cef99de31faa72c59516814d364e182f5156d44966bf83c71a8135a66b48add165a10e45814d699ad24d3421f8acc9ad32b4c21e8af899df10fc62b4b95972a10f45c24cd988ba35046ac91251aa5330e6778cd919865392677d4e71ad233baa73cd2f1a8210dc6634d69886210f466a4cef99de10bc6b454e59a6610cc66754e38b2616642ca8bb6a9c30e54a3d54df968e122c58e54dd890603644bc8174a9b710d4567540b9ca61224a0554d985ea26e2a37d46f1381535e25a85330a2153564e282f51571534ea698b2309122c52a69c48d09162c1aa68c9d105ea2b120dad03f2222427c7a8817f0369533e1ca94cc8c5b033c31681989f8b16347e24a7785f229da372c3950dc952ee24194baa99b1224a059130a997120c215948ea99346cc8ca54c78a6a1542a45c0d92915294e17c8a529917123464546758cea1caaa62d1cd235d530e29c8550a983124c2f154bf8376077aa5ec2f905e6284aa5dc459291d52e6296914ca96f0be452853e5879e4f925ddc5930b322eeaa1ec2f32879523e06c8406a87f523ca1f54b58a522662a1fd43f1099356e2458d5aa9670c1490654b183aa074c48b53e588964f92a3fd47f158d13162db84c50b1152be0ea81d3124152b6249848b1ad11db6241876ca957074c48d54a985f2285a48ac1d51229529e2498d64a94b07444a054a3a28e16f2a50c5b50b1126860e789a083e7029c0f9549f8e261bdc276549d88ea0f44a4dc04d00921012a4cc2f91479525e259813912d152562c986bd2891524e8b89194a39f473c9595453a8a6273aa48c355256a492e925870090770f146b0481f903e20eaa1dc1d503a6242a41dd43b1075207e17982fb103d20b617d882ca91f0be4418c2fb1061523656082f51399522e0d08176a91310e41aa83ea943b0bcc50e462f85ea298a09ac1350c8218bc066548785f220a2a3ed47d1579521629f859b0bc54b8614d92e0a9070d64742548186b2513ea2786cb07d5287617c8a1ca8ff0bd44e9547d85ea2722a3dcabb05ea271aa3cd47905e60be450f547993aa0bd4564547793860bf4420542da85a1c02a3ac1d3124551ce00d81faa8e30bf441b546f85ea2ad2a36c48d0bc551ae17e8848a8d31b1c39f5467896a2c9aa32c4b10b2a4522a31c29b0b4617eaa30c1ef06ee4232a2fc43b164d51763759458a8b710f421d88aaa8b31234250545785e62122a2ac2f91429514e17a8ac2a8a32d3429f8b3ea86750cc5645213a426275240fc2f9103d20ee40c82f51075513e36f92b2a89b16542df544ba88a2102a24c4b50a7e143aa23c2fd138150ee17b943aa88b0be4412544385e6))))) (q (q (q (ReplayFast.packedGroup 6 0x294429f8a4e85af11fc16b95528bc70efc045437383fa46920dac1b51de6287209dc13b0a4e09e62c6883a83af0bcc552413b83ae04ec06885270b1a121413c831306e64fa46614373808a077c00f91f70bba0b5e19283730cad09e6048899e83af04ec02280d1011504ee3f7871502762af424281d684d3284450941d78b1a149c80c84e50afa267a09dc4cb0a4e406427b80d10fde139425f8715027615f473c41b585d60bd4acb413b8aee16142c18149090a05ac0b3855d045a47dc0458027062a07f432a8279027609a42f18e6f05c104ee2f081d705c256ac16b90d12b5e41c481f80a7027606d20ebd0e9217242ec96590630a1a099c0eb4279943a0c7c13c8ef32b564a646968c8b20860c8486b471581a251e232ac42b083e330a2f1d04b22220c8487142798b2646bc89f85e281a340648fb85270b1a08c406895530afa1394124824b0c7a024431286270cce0c4c536825b0a1a0acc310863903621c5432a821e81a3034426d80d1097612fc29395a1048a568a068d58d0a4e406427282490a36076c13c84f70b1a36b4068883b8ba24b321edc3df2add0346125807f010a03440428ca107b640f466c883b20364b7a41dd4f710750f6e0429305194103466508abd01a20f6c01240d181a2267c2ba8bc681a347dc2ea816b0b1216e418982e11a6a03440124dad8a4e406427282490a36076c13c807f010a13dc2c3956f0532328455e8dad25be42f49d9d4f7107634ea85ec31f05e634b4a6983c5161136b62bd8587178f4ecc0124279a3ee149c2c682792aa60c9423f8021034612b41b9d1b50f9d09e6ac6858d0a4e406427b84bd09ca0924125851b04f20dcc0428bc7068a0f649fe90bd1b594ff69fe9305957a0c7c887c2f329a650126d6cbd52b1e3644abc8d591b5253cc6d74bc7810a2f1a13cc08508f205ac0b38023068a0f0c1ec845d25be09e46d690bda07a406e14e957f2acd09e622e93fd157a0c7c6969305191645040fe83152216434484f901b221e42f481f817904f1322e6458303069e2fbc2468bf2a5bf328455e92df0b860bcca2885930e7e534c2fd946716515146179831f165e560caa152df85e640f25e3cca1157a2f1c96f959f05da51445a252df85e60c7cad28d41a9be122c29f8b1a978f35045e3959d2b012f1eab482ed2b0d2af655e82ed17862efc5e48bc7179e53cc5e04d41a5be56046d18d9d1a8244942cd9514ab0345041799580a5bf4b7caced141233a0bcc181848b154532865ea9583194256725bfcb7f170a10ec5c5559b8b6e3fdc2c4557f986a123460d40ef80560182068c45d01de0344acd80c49917322c181957e9297252c4b1830112e9250ead3894312894b2e85c90630466430a85dd0bb1e3e4b2c82655b587a255baad9cab705da2f0aad8c43f17b156be8689071046642f2ad6caf905da300aad5c2d708b956a62dc93b694af281c53d8a75147e295c53789ed053e5082510ca250876288250cca1923393fde1528ff6a03340643a2c0470e894c0e5158a5f087228f250cca192606565e4ff853f140154c617689fa943354c450c558981221772876c3d72add432e52f848b14a942eeacb90caa0331384ac44ff7854e0092335d0bb21363fdc80c866b21d9569e18283071299322e6458c5cab1f2f541798adeaa875674aa1958f22e615841f555a585d64db2697c48d1ac134b66968d2eab4708bc12955898a4e5624ad0c55d04a556263f78047010a149c2c69589045d0c7e8d7919d1c161d2418186eb26da0c7c2514b7796ee14fc5ba5433a8662b0a9b6d36d18610c7e18f8e0aab3f312c29f8c44ab3b0bac629559b82be02f408f5599986e0bb4597559784160814794558980460c540488dc306d9178e2f295890bc556562419133004a03542005561aac20bac1798926ab270bb44b15561aac224a281ecaf1165a2c0c5908add207a5402ac8cbe905da2b72ac7c6cd0e920bcc597913b15bd55f60a38174a5bf0bccab44cd1aafa4b7c668558d98ce562e1798d689b5b36b46d45587ab0e302aab4cb2d1642122cab45589a7d60c0c5ad848b16b1561e5fd834f17d156169ff8b02a34b16e48d25583aaf20bccaa1834f15bd55e61798af2a5db55e46064ca18b8632849769542ab030c0c55242cf8b0e0b3a737ce6f08b955fe5ee849317b532a6181830516ad181e3038b9a990f10ec5aa4c6799de319c6438439195133be677843d08763172abecd031ab210e46d452df887a10ec67850eb887a2f6a81ecb2109262c4a69ad0eb21920c8481e4d2f9a5e124c69a50cba1124b2c79b4c99991632621a0c2a9068109a696f826897a72f4c17982eb155d2f4e5e98ac684d33d24876909b2032432c83580a5259606b4134557b97860c1c5b5557985da2c12ab3cc0b18522fec61a950117d14ff69fe9566aaef0f146074bd597aa2b22abac68b0eb155ce23f8998817302e405d85889d47149475155418b265502ab3d567164555c62428ddcaadf11e4236556d853a0a6c5ad556b85da30d2ab4d5692ad64e2c56e8b0315e25404590556b95be2c8c5799501160955a6596919d165d326662e8c99194a3234249837721fd2af655e8ab315762ad455b848b2a01559e5978adf15e62c14a699500aaab1634aaa4d738b2a35caa72c5bf235e5392ab2c2ed189d558e1768960aac30bb44a6555f94fe) (ReplayFast.packedGroup 6 0x66c098958d29ba0da41b0842b2b2a007c0a342918afe1fb42008a49021a0c920f3c62703ce1522098c58d0a4e04c40cd829114be487416b42918a4e1634aa9857d09ca0a445e395528bc70364945413182622dfa134c2ed17f904c627b8131063e0344293826906c60eda134c19b143a0c7c32a8131033619243bb826905ea50f417c948d1a065252134c5e304d2286232ac19b143a04c41a38649033656d450482f50bc728642f183031de619542458a3c941346543a386af0e8228246508d03a87a546c17c94e099b3073c4ab4ca18d7e328435f82ed07462ad2650c3a3178128265048a17142644b48c28a0e8b6b16d49db4a578a4e295a64cd0b31f3641525e3ca49149d2af655e90b71f4208ec8304b7f833651e255ecabd046608fc7ce4abd9f2208dc82b46ff860a0c0c4eb45e38bc627ea098c31f01a21bfc09885270b1a0edc2708a49133e293e3138091149e187a098c58d03360c7c32481310ba2267a4a6c2ed1789242e4a682ef121528d688d85e122391f3e17982eb05ea26ea3a5c301152d1bfe0cd82908cfb0f5c95d46799cde4a62324c31f0b9e3f1218fc48308fe0c7c2b7c19b2b190c7e23f87ef033612142418479026313dc098419d85e65362098d479157a04c450e831f0bc2067228bc2ff22810a7613b821283370344293819b08fe069414e419b81a2066c293848303420a720f3d1c703ce08dc312429d8b1a0a2e3f685dc83370344293858d053a066c2ee828b051e47c2145c1a102e605dc92a86fe833706840cd419d8c9219e20cdc7cf03363344661842b053a03440ce8333243a049c0788318833b35a414582d908f235a452f81cb0e96031c0a3816e8337121423c829d16fe035c940851709ee066c19982ff0339066e242847905b215bc51a819a8adf121423c867d0add2dfe23c829d01a205bc0a38a5f803e386a3a5ca1105360ac4342874b235d29566b095451ae929368588f5d0412438214ec0d10a4e163414e8a318bba06843f6d25902e50a760d0829c8adf15bc33cc679235519268ce848b0c922dfc17789c68e2b1c545ef843d18051c5621d95b08cf346543a0926105de28e45188a250e6a293214ec48508f2149c068832909ee0a7419982ff0fde06746688d6919161924145419d8cf204c60ce87151b4630d452f813116591c5651e8ef2833b1fb40ce8715178d1fb68ca8ef30e7e44f48d0848b1a820be432a429d81a229546688d690a4e0ca423c848509ee1fbc3f68c8a8263449468f8d9d1afe086414e813099170be4a9847ed9ad219243f64a5581a22954293832908f212143f786798336170c3a092610cf2256e177895a833735640cd8da894ab0b6452a4bc79c662c0a52bc01b004650e233ec479090a19f252ac52701a20ca423c84850fde13dc33e856f14aa0bfc52b467d8cfa1fb60ce875396421c561768c288cfb2f1c52a45f78156039a28bc4bb0a4e146a194c28f04b1066e6d78d031a5653cc6c84131872a145a068c0d10b1a149c0cd84830bba1c5404891f702620ca4192413181a2163429384830bba15f427280471cca04c496d808a826303442c68527090617748fb863d00e2024430f84f70b9e0c6c2a783270c4e48f4527823104a62f544c09255246e18842fb813104ba19f238ac0d10b1a149c0cd84830bba47dc19287150652461c2bf848302c6138420247158b1a149c2419588833b1c5424582ef2acd066e06885270336067423f848502da05ac3a9804706da008c3a287ef17a91d4e29391f709ca16143a983330fda04a422e91a506312f5614795a28ea71d4c52bc55d066929568a08e0b147a19246a04a3da6da0bb417789c8946b538c2de874124c219e41778a568e2b28d452a8a3d21961c525e3c64916fe0c1c17789b896ff2a7c5518a9b1ca22a72324c2ed05f2178eacb89f909164e2a145c2f926050676293831b23ee05242c685dd0afa0c9430f84e501220c9c19486270bf248f41458171084e03ec0bc85f3015e178c24e819d0c9247d424a8136949f173c115929a8bc715d42bf811516fd0a2e04885cf236a49548b38085045a4a6a0cdc0d123ee149c0a4858d2506293c23f81a52aa613842fc83250c4a13dc1458163084e05e42fc849d008a0c6c16c819b2676192431085e3245e098c0d88667046218f45cac50d043d293e27091f70a4e1634527816d02c6177419285750afe0454a8f8b7f8cae108c6614a4f81a247dc145848502d606d43e7c28f066a4b6c3a9c2d9063119e66068c2b17d61cd45fe456faad62cb2145d283008a0c6c293854f0b1a177431b83250c4a15bc01b875303be08c41478627012218f412d927306520cec3108171247a46d414580a925f619e23a9d2550ea506d6022808a81a3034406c858d0a4e06d40688483203210142bf9552836b034480c81b50f9d28ae5ea82f327111f3e24185270b1a3a5c27241b5a03203440da81db008a120c06c866ba26610120dad283008a034480c852703be007c25f8a2b028e146c80c80d1145613dc3359185143a51e417f8e0b0906293c21587cf036a3262335c04503be28ac0db92830cd651e2528c57f0bb919ae8c284830292293c06c87cf02e2040c335910f1931293e241948e9457120c3bb4a11972a10fc5bf4715aa0228aa09dc34f0751034609d85270b1a406406885e3008a13942be95528cab)) (q (ReplayFast.packedGroup 6 0xbdc4214c95819e04040d381a30b1e32541f49378992b3afc2c6858b0b1e531428348ef926a2c940e889c8824310f456740cf88561764256858b019e163c6b440cf8856031c0678121192a23bc7c48ee114b310ac9c049a1a962268452c48ef9cd210aca7b88ee992b031c21580cf0252048407882d9192a0bcca1c4c95818e10ac067812905b204840788e690b16335c21d82f31929335e063842b019e04a416c812101e239a41f482af0bb205dc039858d0b1650f466b83bf0a0d335e2c6858b253a35b421e8cd6a53b3a041798c6c9d030ea494e84d69cd310ac06380cf024204a474093831cd2163c1768b549cd3163c0788e68a707163c57a80f115093a06215856d0b1e15cc740841f15e93a0621580c7019e0acc09481210bb215b42c7857305f6107c770951f118939a616c95589c03028c03040cf819e0fa473483e9018e17642c6858b0bae47dc90e850702ee29242ae8e812a163802663c155102523be2c5858f1ad203249c188ef087a331a734ca491cd1033e215856d0ae6033ca9095011cc6041421255218b1a163c4c38d3103a62bd2a80d501019e072c06385d90b1a162c2eb91f70a0e05dca9881052a4237eaa85c1552a1554c62c5858f198610ac2b68573084954860aa855d2a17096440940cfaa16487473d81051c4a02ac6d7863501e647dc6f8803102aa033aa8ac6a10dad542e90e8e58aa0310aca7bc5d9095953862ae8506a9bf07444e154dd825e2a7aa6cc04d03ca532e011837088cb0b9423254c5877e0daa111c2232239523e1579464a3a3474426754678c3238a2663ccc7019222aaa28c3af1c1151062589462a87b0bcc64653818ada15cc20f4d958b16163c6b4858d260607546a393811b2943a601b90e8a873163c63d8ab901922242a1ac5a32a4150162998550a7fb0854a1a46e984de1ba26e1c58f1b854fa67428e4a9337006c4cd53dd89020d8c1ff4d2b9a560092745c34f1d154f1e1c490cb197542de0f790b692f316341a183b50a5e25e29dbc051014a096c91f4ef98b1e174477c4efb89163bea9c7c597091245ca9b6c457080d18b6055817b0c59486e01d808aa2f727f44dd81d31211393e1e78e4ea00b4ad421e94a2a00745a41e2917a9f970f3490d4fc981e204927bfc5350a2132de65b90031efd3f1e24184049f8714e42cd91769f1317640b84cb782aa3dfa167c579059d2dd665b8bcd060e2dd27c0cf8102a2052c7c44f819f0205548024f879f0e3dd27e0cf791f8605347e54fbf9f7e05347e34f879f9205347e0472586720e043924f7f9f0e052c7bf500382a2400a490c9a7127e0754490534f839e074459b5337a66e2a340e789e2a66f074c0e889b8a59b00b49665335805a0182998c05723b102be05780e6a50b4a1441e53058376381a6e2c47b1b894bee2dd8506a5bf0adc07452cd8416017a965d1e5084d4b16207844086f70cf41bd52bb8052018294dc47b08ae12b294cc0c101e94a1e4e8928385da280a92cc2c9058a0cba1a0c02300420d0291ed1f7076e0f02475c863102207bc4754723837e07ea00ac00f002a1c8a305c539270e0a0c305523980a6015415e52158a56094a00bc2bd242a014c00b523788e611c2917c26f0aad48960788126a43f1224251521585720af40c380e6a41f174423c89988af7161c2bd8422a3eb14e491251c78b9e148c4cc51a18a6a4f14910519d86a2154493c84cea31b1b9c3ad517185b20684197516da35e406e3a3860529851ba625986df0dd2406c26845178a6a145c19a826f2989143e9e3850ea03310c480c514b8df6498426b82af07e1450633686b8a27f01449625125805602b40a580a3026e2f1c030511d867a0de2887c0ad02f204da877c49f02fe1072874c33907020fa41ad50e188ea4cc2278c1ef09e1432e93086aca17b4bbc2469170a17343bc27490e69c77120c71d50b7853e0ae2858c3c50831424630292868ceb19d42a95057a7d655d48b6504ba12a410e20a909aa07f3ca42748f429d8b3b14277503d8df6086c768901baa5e072c10a8252a033465473ece7d0e813e7629792f909c93e6e04295709f2317347e24f5d8a624e3a732c52d1cc93a7e179934e806702840194e978a46487a701c09f1c05394623a8e9e9c6711ec91c4e1b8b5a0b746b94e0b80a6483a005c05300151c9627487250e0936be0bd85f69b5b00fc8c84da38df6135a6cec283248935fe23f935c9a7b34f454846f58dea155a6b9c45b0b9535862e692e29ab3115c99b4d4188ae485269ec2ed16c134d69ee8ccb087e34f2697c48b231934b628d914b09e934ae7fb95a89a3f03b41694d0386062a6a650c5850aee0b425e3d1f50c1d28460d28df88f9f0f1c1f846079422181a098c3d107aa051a068c0d10a4e04c42ae825904aa06e43f787ce96ff52b46978d7e94af04042104a3da122081c79f4a1d85da2b4250cc4bf14ad2826175830514f91f3e11782548eef066c6b446498b72542a18fc4e11c1d0b5e99a8d7285232be465d8b1683370bb438a41318336287416b813108560c7c06885270b1a1924aa982910afe3aa2324c13103361f3c324465585d626ea324d323087a51022b7d54d086210f462c42d783360c7c09882d7085656341b1948e8a9324ac21f893485af0b5c2a481310856036474645498ade04c216bc19b02620b5ca65958c85af) (q (ReplayFast.packedGroup 6 0x146209bccbb01530d1c7cd406788625092020c56d1d4100561778aa4801f029c007400d8a4637fa005d22d028d001621a843b18f5000e7ba80411ed202a40058ef7026e082412e80032b2e00141c28f792b023d940818f6103123dea001c0411ed202a409b825d00163bdc1049597002a019c006840901ea0acc00140a989d23df2006c13700823da412e9597001a3df2033cf7d026e01047b48f6104ba565c00684151ef5010609b959700163bdc0288f7700e23dd4020820b1ece3dbc7be872d24e6180c162826109ce3dc47b081872406489c82f8f7a80833dec09b800b1dee019c1c28f791efa07d4130833d00e2565c0058ef700a2005490192270152417c020837e81530984acb800b1dee014470f860d09ce1c82033c071026e565c0058ef71efa098403386a5227e139c016872d1ecd019e0058ef703163dc40548066826f3db47ba81f1246604dc7b4800b1dee0cb47b280a300a200543928f7d1ef63ddc0bf80712406489c8f495a325d504de946828f0bb604dca9881bf044e07ec38242278e46180c12b41fb80163bdc05185db03f237dc7b983ab078211ec18f836a83e337a46f3930b00163bdc02880150462560c2ad9329048e09347b58f6700de06bc7b7914f064e3d940bb8f71014605f413292690cda1c740f841f582fe06247b281031ec104de09b8f6923f23df209bc4e70e5a26042ae829304ae14bc2804041ab1a4baa007c2612405002e16094732b2e3df4aba8f612b123d947bd817b1eea01a420a801b0082002c7b9957106723da41bf84e7026e003a0f8c13f1ec506fe26082931bfe091c28e418389761392054c1831ed602a47ba4183837e260411391fa81d7149412c40a985fe0cf402b86b30d3a1a8433280710e36143405495971dde47647b3872d0c06139c164854d06fe3d840c091bc81531a7419e850d0e36117c17f86b30d4202a4273854d06fe151c249859d0aae45d42f340a9a40e005410081470d223d8a04dc17f1c3d00567bd80151ed2007c04d80a909ce07f204dc01503063da200ac0151eda3dd47be84e901363d8405482b703e23dc200acf7d2b2e026c7b081891eea10540fd800d89d2561c006801506fd02a67ba809b1ec202a47bd80eb1eed060e00f92aa826f0acc0ff409b826e3dc404d8f690306561c7b786691ed9060e1cd81831ed6026c7b480bd1ec607ec7ba8f7d1ef613a40c281f487370e6c77b80a501463db4ad08f64873756247b280a70583196c7b641f19b7e3dba0c1c1832af23dba0c1c0bd1ec6026c7b4801f045e3ddc03681fb00aa18a40f885090fde060c2308f7a8307008400c839d07360cec1cf836f1ee504de05e8f630306026c7b481fb0152007c7be82c11eea3dec7bb84e90bc2118476f840b1ef204dc38f86b70a9a1c6c284822f1ed504de7bd8f7708c2190c34f8137092e06440818f649dbf47a476f91f285833df405e8f6300da07ec0c1809b1ed2015493486b51ef60b048fcc4e91ee90b062f081fb0a9a142405e8f630306026c7b4805503f6007c1178f6b03620b0438e8f6f0462041477b81f5040e297c7b342c180da07ec924409ba3f2026a113cdff0a4a089a0fdd2df003e07ec96f8f7d04da0b0296fcf690e4b09ac7be47218e5a563a382d2e71ec9196e7be8a491ee648747b387211ed206b47ba95891eca3dec0bf865b2aea3d8420a92de8cb71c943828f790cb6041c3558f61082a55c2390c55d052a1c84ad1c2d91edd56862ae92e6972b099c5ca559d838a08ba033c60d00cd565e05380a51eca562477b52cd814a4b32160c2c11ee13b7e34f86a6801f002c76f806f001e3dac1bf84e71301563e9668f66a5d7102420a92eaa5bf29247b9921d1ece3dd410295711ede3db43538dbf22ba4b7c7b8469185660b243488f60ab1b3dbc1628f60a8e709847be52eb81ea3d82973d14f1edd0cb61968f6ea3f30b147b74721a8e601a2160c2c11edd07d603792e6800707d439091f900064baaac4c1171edd561e10282091ece487477b55839bd2379c2ee5579aaf256060bf8f7aaaf304047b25575820a3dbaab8c4e906720dfaab5c24b0e893eee2978f829d4f100471d8ea6996f553417782f515312ede65b8fba96eb2dd46238301176d2ece5d98cb3060230faab4d56716e60c1c5e55567860a0c0c5ae49ef96ea0c141818b5e8dff1bfc4ec89ef060e287a37fc6ff13da0c045034b7196e20c1c5e44a61896213ba51fca7b14c210ec51f555985da27caaa6c2f305f20bb44f74e0b8156382aaa2c04301bd550e02580deaa6326043968256aa43004c1bc551f86060c145ad550b860e4b4264bcb9d181a0c046444ba7983a2e9c1808c9692df24a4a1d896e88330f3420c550198c20bcc56b54f78a3e2662a65c2dd0599531600d94caa9630bfca7354a3891a10627e0c3c508620fb24c4c9891f8150f623f91609f0f14c48a64f039e063e1a7f3cfe7056e4132a1cc14d03314e361fd8370a64b14d499253838a56266297cc48106c64be4732538187ba11b2948d4a3256537b60428531051e4a446f6914ca53b068406c8eb8984b1744612526d8a5e39e2914c52f06d24e327c4c4bf03b63992734c3592565335e1229228992b49b43844a598b1a162c28340cf819e162c2c78a591985033e64a80cf0346069c9ad4c95992a10ac2b685730846033c0d181a71572) (ReplayFast.packedGroup 6 0x48ae13091bea41300cc904922aa55710ec8c0523d949248f2946d0692192081484c528991aa10f445952538042007406f5249820212b2918cab11112032460646238c46215e9188857114148d68b3954290af0c1c42b49b5813a26d2754c3cf1d511d2e3a58ab0a40b4814553523186060c0443752158b0a3d92906c2fb111948161758abea3f3302444280c91559399e2d58e670d1d2eceab48bb2a3e74dc48f8c2ed05f622128dec43f150111c609f8470a3230c1c9064c1385da304a8c3d18715420bc4421518785f60bb443c517585da2fea8a6c4b323a11d462c78750a25b306c1768b12977b55042d28bbc9b232dfc6c8512581a6036c0124b0f82f22c3a276c59b09d9443e217945ca17b05e489250b78b3a51b2814c06f276d3df628f85189ef709141494cb7846232da0f3d1f103cd3b7e04e92ba9c7b0a3c90a4e2188163792706c14b221d0b5e2dd82d6865314ac1944ded88ea38f2673c169011130960ae814097ab173c6124b478a3e37fa5a2c52b17a92d0e2958e0e8cfb174433e42d78b260b5a262c2a509892cee6698ce7091a33720dcc1e103ca06e49214b2980924642587c09f287102be0c080ae86fb15e41be418b831617849184ad986b210ec9f4432386464e6a555d3af0b85180e3018e0c952354d4896484d891a4b423d1c52b1b851e8634582b88e7316941bb84b103de13ba319c483230d180e3018b2915222c3c39c84350c662d1239cc7a1168e18cc5a2860316522a4485e8b0e8c672a4458787a1168e180c594848d0c662d0c39c8ad88f43180c31983c10f422d142c585cd22ea21342428f7c8f43180c594863316862a4458784350b2e16f43a486eb0942123c25287470c0a0c6c3d087a30aa2155c13080a723b2191c55582f1032d2a467bd8a910c062ca421d91bc96670c1c9ed4b1d8b4642da548d1bd0c062ca48ac884d0b861d2437584a10e7a2d1c24590ed163918ce71086331c6a06849ae4633a6ba38842958633163a1bb62e884790bba15ccab746338c662c3c76f86031652122437684a08e8717346e146ed8c662c3c3018b2905fe3b7c71086f10dda1d0c89e920d168e0c3c54881a125b644e4814463395b218cc7bd4aff89164b424c1c52b051e260c1944633a37a47cc3198b33254e4efa576c30f066118ce8f986330e82468c27b8b3a8c6716ec8f98aff0c662bb257fd2610d7e0d3c1d483f31976056c58e90ed109918ce710852b0ebe49848f98ded15fe4a9c599858d0c662d1c2e6914d26b918ce2c686031652177c068884d0c6611dc58e920102a646026f6ce210b1e12046f68632a3e7180c594843f237b1e945a251a98a721c9a8acc14926b940a616f8b449efb45647104f798b2e10ec8b94edf8c062ca42198ad89cb714a477c47398c062ca439c875d29fa2cec4e784f908b22ccc9568afe8e73180c59484330e7107260fc81c889e316941bb84f09b3b0b6c72d4d6388f6115470d92991ac610026bfc4571c752b0e063953a927712e473246f59dbe1542301d1a90c062c3c2288f790959180e30186f520522d1237ac3bd1686180c56191bd0e8e18147be85568c0736745488d7f168e16748d483bd1686069c256842b08b62b645a285bd0e8e181449d86f50b3a0ef45a185bd0e7e462c89e87470c0a1abc17f85e715560a7c90282b9082a180c1c74d9d877a2d0c70d8b45237a1d1c3028d9d1586069c16c91e9a45e0cda6cece1b168a35fc5a3859d077a367449d51bd9afe2d1c2ce8ad9086e16f26cecd9d168546a623f934aa2eb0bc4555514f887a1cd24e7c5a91d3518ce319884d05fa177429889ce9eef12c4a1a4d7f9afe3ddc22d8b449eef0ef42dd92bd0a0935fe6bf84ad1eee069c5614f779afe12b418d8f76a27f157419b50299dda4d62810c4510841407e1ac942527c6133a7bec2831275350623d8d408c6721342e891e50c662aac0978b1c9ef72bfc8c2935c9ef3069c7bbc1a326b13a2e21e8e8a9c4338844e74f7581920fca276c4b50a7e13b27b9cc89019222827b8c535278a4aca393c7270aa13dbe24083fe9edb01bc9294f6b80964e327b4c4b929413d9e4df82ed13e13d960e082d29ec712c41604f618b4e1fda78ac75f0dde055c2514f13879e399e73380fb0849060e2908182940b0c1c5024f1185da281232ec65d041d3bde14f87369dbf1cac37b94349d431a141584e9d85da27d26f4d08d0702422a6f3c2dd1f1936fe21a914697cf10d4977498383c20794295928892bf0bb44af495985da25624bdd565169125de5f382ed15b51c961e2859723511c860bd81988e3f12ec6d8852d03063a5c0228249010d1ace35981c7130508de039823719311c7656a870595961ade1ac8acc838f071c359834f12f51ace4bb81c68d4b48d4959469f8a6a54ba348c2d923fd19a624f840b06f2545422046658d460de2173c20b05cd05d6024804502e9196e028820904ba46ea301c2090aad15562958ef8828302dc0a04089808602222a6cca916d914765bf8da889a3148c28c4497886a15521cdc39b092e3c541039028892f082c1028f12873740847888209203d0cb637d867f256e134218fc48129690b162e78e9c85830d6426742b78a620962132c5790b0e0b42123d449096a527a113c28f066107ee1e885931d1a10142158347252107d61e793dc83e314bc27241bf8a4a)))) (q (q (ReplayFast.packedGroup 6 0x570623985dc988f00640454a6f94de0bbc6234d9784ca07026bccd971af156fe09195bd9dea049a484d5bd05da0be448455bd924e0bbc48255bb922a24caadcc58f0ba20f442c454a1891a52820f3cb6f03cd561e2c791332b350b4e08d810305a54346136826121a156066488602aa2b2504179897486cb12041e99133224a0d9420344298b0610a2860c5932181527e1778c429ef312347bc51ff85b247faa14cb39265f0bb461f4d1f854e347a96ac2ed16694a1617b82fb157d0f661ec92d49d53031c7e34d2f86b2473a50ed18b29cd1dde36e95908893112475446dd8dd24a1417886dd0dd31ba49978777143a10ac06c8e3b285215fc3a84a1d99aa465439f913d2a2a527c18395871a5e28742aa953aa93f3354241858f058a2f845f284b30b26527aa8acb512a2a155417789daaa2b2e142c98b832183122c8b94777a65e1ddc997944119aa54548ca873f227a0c1cac38d2f143a43b4ac391912181545637493232a6a068418c9580a65f3b9c99186e92882335499794fb2a2a56de2158eb4aa2b16641df951505da392c565532fa65e2f82ac0ce351dad4cbe5ec95b7034a11fc8ca87410d7e49841df8bd706b20ea499783f299ab54d492e4b339676122c2498cd495ab021424281728dd35644a0994410dd254d4241953b15aa0bb456f8adb166610ac06c91d496670c1c2c793952aba180a56ad53b28821ba4a9a8be115362fac56a842b16664756a1480852b692b568d787490dd6166456a8bdd16660f447e383472b024752599c0c72b02467a56ad5b91dce2f7a374d5912a6a4c8cadd86e905da2b7c5668ad515b62a042c983072b7a392c599939515962b5c0068602ab7b10ac75a8d68ab7754ec991953517c22f645a88a9b17d6167c17d91af10e61d04adb8e4b1d0a02a45eb45538a6a154aadcc48b094156de2158eb50e29229e45388a4944f0be4513549fa93e2a6a28ac2190a29510654082ed16a148de1e694409d1b176c12c4dd388f60f447468dd3246d56d62418e8d08020f54abe55afab5e24aaa14c4831d1a100420383d507a6051ca14557585da55d2ad8c0d90906068c22b81770e8a4f6aad7c1d5121950a6a14836e9dab3b5475c54dba9b62b4a9e9d3d3129d3b9e24184571dcd56ae17d8858ab530bec45555a7914a0bec566512985f6228a453c8b10862229a7f1cfe305f60bf44df4fe3907a0be44104fe183a24d0413b91289f6b3f847f184151f6956963839434ab47086c38355a18506155aacbd58f11160bec559558f85e60bdc41e558d95ae0bec456558998aa019c62c558785da2b4aac1c53122c1375e2f585791bad56060e9894eaaf31594160557585f227c2ab8c5311331492e1ac8ad90abe158492584cea1231d1c8488334aad315cc6eb4e4ba906392a969c1d325a555968f690ba9a5b1304696553f890a471aa9dcf151dad4f4e176892aa3af0bb45404f1585de0bb44df4ed793e20be454d46e985da4f4a36ec87305f62a6a0a9c48902a6460476b86c5029e1b720a9c1531e2a475a2a9c6050dd2154aa9ad3b52a634af4281552f85da180aa8ec01f2a394efea4193beaa2b0bb456644ffa4d613faa7dc2ed15a9334e2308cd2a5870da4961840499e7333ca9f8cf2a96b0f7423654a7889a3a32a50c43522e5527e09c894ea3ff0c3c8ff4f2d9e5a13a47a944eb896a13aa1adc33906b552562448f78a71f10d49c74bab83de2eaa850c1ef2141520613d9244a8e709bc9224e7388ea39ca888c52f1b853ff68888ffc856f021415b546d8a5e55caa2ed45d20cd51ae833904d28bb13a4836543989a2160c72b4f3184163cc27fdd1111ff550a602594fa905b20b4a3589ca81870f4406153e9a0b21724830438d89620e329edc483080d4f163739434a76f07bca7353af872a52529cdd481148610c451c49a18876270a477c9a111dd236647088d9092623c238ec71d15f60d3c57452eba9a64bac58b4f8f8a4a37fa6d2cda519da34fa119c2331f1d4e362f58318a1830bb4567425b84b6437c13390b484b7096c13090c09a57240c472849311b932f653c8277197919263248d2aa223444420a840d22154446886840f22214dc689284029b7f165c6df534b8ba216241eec3df07b94ca60d1847f02e10f761ee8024a5a3014c02b8ff2a41b4024aa184e4911f16b416e888f0856172a447ce1b112a379c448930b111e222c906889925a239549a552d186aa4b42906c5ad05ba379c448930b111e172c44585a106ee4ca444e84fd100a225c906835509a712c4365838d8dbe1abc37384d3071a081c27753299c3622546f388912616223c445932926974ed44505329a21e1d74a7e530b85ba16b493752d189f2225a906c88f08a6222c9cb88909b4316fc3a0821b0cea08cc2884d21808a0792131d42905e6483210fc2f105da21420d8c1b104c6087a5e3ce0d178e4b42264c52509923426112851a997f369c6d04857997e34241aa8d208c47188c42b8888a5d72cbc2498b089b2f529c6cb4cdb8916122466d52e7887a10ec5124df385f60be46f952df87ae108a7c2c2fb104d20ce7c2888705de20ca95dd2bb02dd002e005816ea2bf457c05752d18056028c02f52bba45a470295bc06f04b6480a954c397255244727fcc40b081a3fe2956c0851bb9432e217916b21960e22733c4b1255d112e1e7844b1ccd) (ReplayFast.packedGroup 6 0x18143a092610cfe031c7e093a518b22ae4649834f05f24fc46368a0f039648ba3bfc50b2b651ba618393948a1711fc0d180d908ae05c49ed8ee106d249f2247c5990b7e1d043af86fb03f6068c247850b0dd21dfc75c86548eff15bc93087e10fc51ba62cc85bf0e82498437d80c72c0e3f04959835918da02a4b18450b83f616642df87410df61d7c2478c810b3216fc3a086fb244249844b48ab6891f11fc0d18d7f01b2115c94583c302ee05c49ed812b068e4acc64d9143075e31c20fdc1fb000a16642de874124c2123c63f8c8d18ba0a8c6379169068e3e6ca3e448f8a1616640fd80050b7a1d24375873f23161d1c30281490b76123c37484852bce1dfc0428e410ad20f1491c87eb19261f7c2a8477f8b7a1d2437587470c0a0524a6885510aae242c2528537014e09ec3bf878123b51f7e2ab8537094a029c8ed46e98b3207ec00285bd0e8e18143a486eb0a16123c0a4894d0b3216f439f86d10e8e1b9c3a09261078a1ba415182b518e613dc1e046e98b3216f43a486eb0e8e18143ef8ab309ee0a6c7c58c60891f31ec3f387e9029216ec25284a1271e123c63e84792bce32142a896350aad142e0fd850b0dd11f8e6408c8f18be0a8c63847e1a4c21bec3f096152b111f86635954918ad1ba62cc80050b7a1d0463f8c8d19460f142598ef71791142e2cc81fb0a16001432a9303010a320464783c51c81142e0fd80052c1216642de874124c21bec910961b055e0bb45e185bd0e8249847258fc118d907ee89584830b3216ec0fd850b0fc2579c3748ca7237214d465547e189060d8c95693bc8dd3120c7c883c08a173174b198ca283f7120c2c785bb0fc207ec068850b06c614b4528876c83f71f842cc85bd0e921bac06c81fb0dd258cc64791831966123476a46e98b761ba20fdc5990b7a1d2437587410ebe120c06c81fb2c66323ca2c8cb283f7316462f8c5518d212340fd8fcb18b51f8624195351f22142c1b192ad0ca9142e2cc85bd0e921bac3a386050e821afc0a487df0a161f9463687e318ee46b42a88557094a123cb1a450b890603642cc84a5031a05dc03983a9074a0d1c1ca876d1ce62aec1e18c9f25c2142c8dc47df8fbe1f8463284a50aa212842ab817f2c6b14dc8f356338b3216f43a086fb090612cc8e79549068e1db41e1865525c24ab455a563195720be4507543188920d1c959961ea85f0bdca184895a85e2252b0bc29b2c2d58be17c8602ac5b1214af3562b85e624928edc4a522e605fc8ed4a4784ee291ab14c27b141d589e14a82b6912312d40f784ed09de22841bb873d1121589625a81ef06ee13ba9a3d35b268d035606e80d51c85588e0f78ac0ac430824861561f85e64deab0ecb3929662c92aa5ca9f1c962a72a13cad32a922b9a4b3c2fb284d25962cc84b312ca04e4aa58ab492cb259caa48964a87750ec4b781d11379586e55c8ab500ce2ada4b4c1d3055e25a47e0896aa45f48bc15b5619abf62b02b0bc29f15314eb617582f513e54e069d68abe856b0f142cc82b4a60702a494842b5896a3e2c1bb84ef056a01ea973c5cd0f4510a62bb8428a49710ec9254bbd8b2e2ef28f2c47727011fb62ea87ec8c03180400c91e50baa174401d803d2af946ee02891ba8cb7029432d42478a7e091a7ddc4f71f750b9e01682e6838f0e7c0e3423784de08da753c1311d4d2886510930289d7168427546dd8b761b7251ccaef156a2a0c94a8af294432884973843f1471508ea11843b086a2312b0ad0050ac25242b09c08300960edab08d1af0aa61d1ab07c35506a22fb26d2c5bb1b4958360e59146ac172c041768c08ab870bbc17c8aaca95352a44e182ef153d52a617c8e9ca91b570ca54948ca7df4fbc57d540fa582503c56252c185d64b02b04d5c517960bb455f5607991e3f0464056058a6a42da94ac5352529580e03983a8abe3092c0454839abe220e440c5601926a10ec497483985de20e2a22c2fb288957ae0d38128a8af10ec2188b08a50b0becaf5881a9af32cac21d8b00912f4a14a2b88969ab7356c6bc55ff964a57f621d8afaa807500c56055fb85da0bcc5e655c785da0bcc5e54b758a56571c71e49ef93de2dd2317c62f19592e8e2ca8ba2abf30be41778aa6abef57dc41782f113fd57de17e82ef110157d617d82f90ffd517ea2f8afcabe757cc3ff82f9100157ce17d82fd120946de17e8a0692b7256c8db55d9abb20bbc17689b8abb3275c17c8a7caa9b57644eccaa705de272a0cec19d169e0bbc4ec4655aa9a32dc32a89bcabe30bf4af7c2f1137557b61ac8c78a9470f14a5155eb85f251c228ac29f0a292e8e2cb8599174557a62bb85eaabcf3e4406855e5aba65752af1d5cf2bbd578654982ed16c5577e4e882ef155957764f482ef16c5576e65d8b1e80eb01d40648002abb30bb417c89fc9233246417c89368183030416855d7808a01240bb502181e2408280cc361203157564e682ef1551574e17c82ed13fd57465778603072a2c7aae7c2f925054f5e2e0874124c219fc9eb82b092bf257c49e501989720da4ac34da5887e36926aed1950e82498480c8cbb1ab9356689991251ab157364c0851aab970bb457e55c997fe10d4601494d929a2ae2002c005191a10c463f5423a8462322ae3d43704a9367e2448d9e932739544c941f5889a07d2ae2c2eb05e62a9aae1c2f32919)) (q (ReplayFast.packedGroup 6 0x503c3c08a2a832b00e409a859907ca0652224c0a9239d0f962cc85bf0e82585cb0484b3239e4c0c1f28736832b46140ca8c808647195419181350b7658b49a34323826a0efc2248039026a0c8c2cc889508c64e049bc843b228e259c54c4449807204d4191844d079e12041ff8347077e166444a93812b2e10fc94843238b3246141df827f0646328c64d940919010c8e2dd8c67260504d609a87eb103d04ee25a853f286904d62cc84490b7e1cfc89e8039026a04ec179939329f2229209dc13b089204d4191852f0b1a50f42cc85bf0e7e44f451594f9281d04d6191852f0b3211242df87410ebe498401c813b0b76224c6ec861b26f20bdc17982eb04c6211409a843d2b1d224621e9180864700e409d84490b3216fc3a088c511221cf419182f30b3216fc39f913d12ca2bcca7c8aee92cb16642df873f227a1d0437d8e6912ca53e459a48c58df64614a184891889204ec01c88c511224de413185990b7e1d0437d8e692c3d25962cc85bf0e821bec7349536918b14ac30d813a91271634a1e80d08eff513425a853f278a1d1a224c7eb089200e409d84510b324de413188932702565c21e834f0b7a1d043a392610c0a32ec3bf9135298e229639e93908eff16642de87470dce16ec1708ec909ee3f143bf847305f62aea449d3790b3234ba448c4511dd1201630294c68fd704ec23f81a324be00e23c0c5352365112609d803908920d1c8c29529270214bc30dcdc5056b0c44048413b856a04ec30d942f087e563a30dc2b50276225421f959688c70bb49be42b5827600e48c282b50b76562a191c2eb05e62a7a15ac13b007246146774195a92e2ada09dc655056a04ec89c87490dd61d0493086bf0072166411885bb05ee0bcca1782630fc24e4c1709597094a0c8c0ca8463089a4de41a793a307520fac01880770796186a231c55d219104d61e39181197651fc1ca8463006e02b40c28134856b0ad409d82f30f010ad63f5813b05d60bcc15a91390e8249844028a9d11222c5c39a8ad291232a8ca7993228fd704ec3f58038856b04ec01c87eb05d60bcc15a8a9c8fd70bac1799185153d0ad62cc8e4b2b8904ee32a85990b7a1d24375874124c21afc15a8231027600e41319597112a12944489379069e1fac1f94891889a1f940c682630b760b84adf93d92206405c1ca814f11251fae25084a50752055ca7747e58a5e3be215ac5990b7a1d04930813b00720ad413c87e319764c8c1a78ab505da2f023f1d3f9157509e62978278856b4614ad9413bac1216642de87410df6259201cc7e3056a00e409d83ef0fd604863f2843102410fbea6d843f086e2c221a6cbd9086e2ffa15ac13b1d3e224415a8039027616ec452834d29a24a5498c9478869b04ec01c834d056a22443f185bb114a23140d1852d08fa16340428eb9263205cc0638ee105c225a41e283ef068e1f7cadf921d261d25a6588929516292316580929526322c12452c47d2bcd22461a68599027616fc3a0926111221f8c452826305ee210c151883c914b0bdc4204891869a166409d85bf0e8249843f1889129aa540c9a682a328dd224609d8039069a0ad43f187e708fe16342cc85bf0e82498429791611472224494a8b1515be0a8c58248919622224458047e788fe16ecaf342b582760ad445287e30b321f9a452c8a5056a0d3409d85990fc6195446295130fc224d2485c7e115f123165958b1116020f14a0348a5856a0f02448c2a315b51fa646288cd06ee229215ac2b50072166409d85bf0e8e1b9c3f184f705ee1fa441e42b5807216ecb16834d007216642df874124c216ec3f1880509ee22442cc85bf0e7e1b443a386e715c22b8c56582b515d5224622e8891072a0b84881489195ee2c1c445c2a315a120162dd84792bcd0d3609d8039069a1fae2858e9e869b1f8c09d834d0f011f9e9c987e1285d1e062cc82eb25821f84552434d8fc600e409d85bb069a1e043f347e99086212cb1288008fcf120417b85990b7e1cfc89e8847108652cc7c888528f031204af3434d8072149c3f1813b069a0bdc2cc85bf0e821d7c4238843107e3be47de8844869b00e42dd81f78906579a01cc13b0f020d341798039161610c457d40398b3216fc3a0821b0df612cc8e791491c5e0d1c01c87e508620b0457181f71f3653523f2caf5086e2b323b1d45715ea10d457c434d8f0204ec1a687e326f616642df8741043612cc94891471c5e00e40fbc5990b7e1d04930873f05ee4de43b181f710850d363f2960883ef0f141a68fc103ee17ea3f2c7810b3204ec1799291068e0bac32a8f9b2a9507ee06c81fa8f031e0497d47e385e604ea3f0c32324891e0632a813b0f023a7c21585990b7e1cfc89e80d91dce4b9c9ed8347239e1f823c0c13b0f023b9c74f478182763a7c2cc85bf0e7e44f497387810fc30bccb0e8b0a8f034b9c06c85990b7e1d0437d930325220d1c1798e73284e4bac8b943659f120d949ee477f9116201444888988adf0d1c3ef413b82764d1a247c2af244107ee0d1847f02ee01fc75c8d7f08ae4ae49ed413b83f611fc2cc85bb0b7e1d04247850b0efe15bcaf3878102751f7e2968f82827711fc0d1817102ee142c2b786551dc201cc35f85990b7614bc75c87e10fbe316409d8c6c8fbf49841e291690fbe4f523f0d21d27511f7e25796170e6d1e062cc85bf0e8e) (q (ReplayFast.packedGroup 6 0xbec4754fb79daa10fcad54ed585f6218a762c5c30e921bac3a386af0e821afc51c84a107220ea40bf805b05f62ea23c1d4730b76405a0a7cd7f26a620647c8814f15062a2c540913b087e1d0435f839b065238f4147855523ee1c8c544867b271e1134543439b8a5e16ec549839b2671053e7c89353103216642df87410d7e086c0a78ef71f6e13dc1948e3d0aaa3b5410a8ec51f72180c1ca87829f7338240c14fb79dee14bc2dd8f25248a0e6e1379016829f35fc9a98819200a3efc1948e3d051e15548fb87230cf642ec226811502360e6c0a1814f108a4e3c421414f829e055c7db8fb8a07b16340c183f90589405e12c80732a1a0ea2802cf9126cd3ef61a38fba9aff35fc7de8fcb85da200a7dec2fb1afd39a617d88109aff3e4440c823126a60c6c2c68549126a1dbc3b88801124a170c2cc87490dd612940c781911cd224f471e8555126643049c7894112620f3c3f785b11afd39a699c922b2371206640c8f910aba0f02417c43f151520667c88ee910323f8a40dce69104520667df8fcb26a657cc40c8fbd0b861cfc8c584f71472063417d8335103620bc17f93b6903357bc40c4fcb85f220e27dfcf9107813ef67c882fb10553e7625d8f7c9f2335049a94df39be620e27c0c5bb0a093cc6a2294769e4b2cac78dc43f15b53bde573843f15953ba67f1843f1cd620ac17c88469cd70bf47354ed595ae10fc5934ec5962e10fc5684e6b85f62722734c2fd05f6270272accbb11cd39366f0811e992b32544da480f823242ea405c80f1976202a720c3f3197647e41768b1e9c5b042498a49ed9a9227b24a8c4e50a4e14124a7c951129e25546ecc43d197536966d291b71111369617782f1106928f651e906298532fec1ca8c289b2350dc9214d2f889a39aa643d0511e5e081479d4825904a208c41382a31041090613d8240885b30d4605842d183505d60ba94e896c30114af84b5396b22d4c6438d2f16c135ae25a8d6a9b03168c0f78ec5268135fe2e6959c9ae30a7c9324d6b8a660e542874d55872a352a6a6c18d23d1352e94995a32a4532366468b1c9a934904a3495229a6712cc81e95a49a5f0e547164bb5878e55da5d2cd2f174a16845da4d2f8b4616946b84d2384f619d2679c59d0b3635aa667cd331a9a0ddc6674c97992e33ca001cf811f7e000a685ccbb1a15341e1a783551175321e6438b5a9a0b5724218843b18212dc6291931686030c04a8f8b709a03521429f903d0ead33f668390c11a0933de67e8cc1072a339267ac34725b91d36242874c99e312043a64ced99ea33c46764cf5a20e3d341c2910899e30e1c1c08f4e99df13048f0851a96d32da4183830517812da65a9830316d132ae045957c9953567c6294ba799de352c6a44301986e32ac1808bac8a9b15345d347a1a75a546a2f2c59f0bca1e843ac454d8a9a0c1c6548bc499df355c9cc8d54992f33bc6788d4696ab325cabd8303060a2d52678c34f06aa348a677c35106aa34323a6c5cf0e9911c62e895c08043008423a847099db3d441c1910a99b739346c04b7f8b3646a228ecb7f0a3a36442448d76999b538c2df42478b3e07bc1234ca782f205ec21391c90be516d62d181ef0b69328e4ce89b28b6b0e5412343d98b6a0f64012437180420dc264fd15b03e1323e1aa8e54990b149c25f84e486df1c8c5c0404d809a0dba63ecc8f18f9264e9788c848cf719ec96b8f250412418233dd08f1e62414a146c9a31316264c4d7405f814a0824146867b00bd2cee6fa8209214e0e0c8554b3396662cec66d8cf0991f4ccc647419f8146067a64dc5350e4d26764c283951339321664290f48d8b1b1c3624c8f99ee3402646c2ff0be132167a3838321f932061aa9517272d31fea1692dc98fb33d467f4c7b869e432a637d3c31e3531a61a78377219531966768c648b7316e422880f125bd31966d28ccc98bf0da406e8e7298b34be41b184810a5a0edc022866b1f12021a55dd1e51fed17fe2cb85932a9d1046a9a8ade867f015c19f84110bfd2ade10591ba94a331bc1ac8c7e947310fc252916f2275142e8c2850a941f0be440d40d3a5f2399406980db1c8506560ca8f9c807300e45078a7f05da2d3a507c2f312cf0bac53e4965a3ee0962485c4e50807160c20148918aca0fc23f0c43b094900e601c95808c3755e48a543e58aa21294250855704c205fc8f343238862392a0fad2f906c63e240cac1dd0cd504d621e8e4a807319540fa8039026a0c8c1f28599032a16fc39f913d0c364c644b2461b8c36166417993930fc250ba0fac195026a00e419181f507ca09fc2cc85bf0e820bcc39f913d24c2242c0d193191d72031c4488b0529f22c02448c96729f22b7c4488b2292cf2c7c4488ada921716642df874105e649842dd890b12ce2c5c4b4cd69026d259e2cc82f312ce1f8621d87e092cf2caca048b1e921716ec5808d6912152596179939329f24e421f2c135032a0f942dd962d1d3d231614d9420914b47dc794461b83ea4de21f2c655064704d40ca8e9f0b321124b0441958caa4d1c09a81950646186c98c859907ca16fa30dc135090a065430d87eb8ba249b230dc599007204d419181950c3616fc3a386050fd648bc44ac4e11f351fae6539409193d186e0fa95b2832b04d401c81950b324e048e7834708c64de4802959688c711341e78f6e87cb) (ReplayFast.packedGroup 6 0x3ef4575482b8b7a1d0493086bf0a5e16ec7c183470f0620a6aed8b00904b2d2c09d8b3c904714bc7c19443068e580c70747ff8a5e180c2c681a52aa611c4a1e857d0ffe07c404885bf14920bfc39f863d227a57441ca8ea515e520663f786030efe166440c95df1a924af4aea48198c0616fc3a395e3100b20144ad481793820bbc54e4811938e0bbc551480ba8fe2b0c8c047ff963e145c591477f80ea16ec0fb87ef007228645a285bb00ea1af46b487ef09ee01d4293858d0ffe20ec405877e901b2be45738ad3069e0a42405c5990b7a1cfc8c5874124c21afc3ff8603068e3edcaea9455191a2a8a3ffc60329ca1d1c4ad95d50dce04ea35ec5271125005600a89c887374d5c54b87810b79053e50c8b4480eb1af41cd814f00ea28649a98b451e611af61cd814f00ea4d4c0c1876f1e6101d603a814f073628649a98b450ffe1af494240758ffe053c35e839b09ee4d4c0c18347246a1dbc047880b087a21645be807513b5202e40587410b7a165417d8866901749847ba8a0e8fff1af43ff839b029e28649a98b4512151ffe1cd86bd106e4d4c0c1876f13711af60a786bd0b320e6c27b93530ffe201c2de87410e8e1cfc3a492610dce462c375880b03060d1c3b783f322d20fac2b28569101a211c4258801108612840f794350e7a0ae42f08852901b3f8c73581571471202e9a9814f0736286435e8b451071201e2dd8d688fff0ef41cd477fabd213923b7d45106511af69a9831b0d7a1dfc3b782fb05da200c17c82ed03060d1c17d936910e63b1443a477f829e1af42cc839b09ee28640ff935306361dfc3b785bd0e821d2435f92610dd60bec3ff88091022201c1a783f3094a12841d482f9019653b23ffc31b0b761ffc147832923ee19ec39e845c8fff0be417d88211056208c1a7903c8eff053c35e85990736286427b935306361dbc2de87410e8e1afc37382fb0efe0be44058809100e1ffc1a796030651202e5a2943f0276574a3bfc2fb11e222cc40b88c305f220623b7c43d087656a235ec39b1f3a0e6c27b814f143207fc9a986bd0efe1dbc39e85cd0b3216f43a082fb24c2149c2c6880b05f22094147832923ee373c33d480b9012203415188068eff4d4c0a7839b0b3216f43a082fb0e7e462c93084f7143207fc293858d08e21dfc147832923ee202c33d84511052069c0f794b11c6920a645e88ad069e3572405c809100e0d3c405477f85f22084414834f10451dbe2cc85bd05f61cfc8c5881711f207bc17c94e7106a069c17f8e348d7b13dc2dd843d05f622b440388af114e1cf43bf9288873747cc720814f0ede0e6c40e886105f62a0c30182fb13721634297847115120f1c1ca885d0d7a2a3a42ec4b903e22174540486190d220dc42d92850b1a14bc2388861078e0e5443186bd10cd218e25c81f110b221761a3843d29d50e6e3b7814f0736207642e8a84873720743b782fb151635fc541843b0b861d0435f839a903b1dbc2dd885b10c610ec2e18d7f26721d04297826f0d7e405a3b7c76f05f6053c40e859920c120763b785990b7e1d0417d83c10e8e1b9c9308e410b1a207440488bf05f2548c41188bd0a5e12e423881f1114622e41a38dd8a0c7069c28b481d8ede166417682f905f63efc40e5061916a3efca25503d85f23b147f14fbf8b7e26ee3a086bf1f7d20661a78ec48ee30bb4440476f8b3216fc3a386051c824d4c18d8603207a26ec3b78d490ee2212ca6392bd10a51dc6720860326a60c6c2cc85bf207a26ec3b78d490b7e053c17e85bb1ad2418425c8771068e07c44df834f288d1dc63a486eb0e82498435f83f302ae056c1d484a515cd1dbe30187490dd61d1c302876f0ee2200440c82fd087615442ab84a50a6e06440c791be937740f472086030b3216fc3a386050e82498483189bb107e20f41a790f493770bf417885bb1f0614bc4dd5063a07a390430185990b7e1d1c302874124c20d1c831883d21eb45aca6388430e7a214a831c3470b7e053c17e874124c2163483189c1159614bc21e84711f6d418e2df82fd0e820bc435f8fbf137541862df87410d7e2bac7df89cca07b053c2cc85bf0e821afc5708f311f7f14bc3c1485d85f621724dcc2fd137120a679882fb05f211c44144e419f7e390442ac2fb05da21527dfce41106e0bc453e4e419c820f027dcc8011dab0bc44934e418306053c1a385210b1a39042388ed526c20bec176843d10e53b562cc85bf0e82498417d936105da32ec43d4829997620a2720c5990b7614141b785210976053c2c68ed508e23904a0a81209c83060c0a785990b7e1d0493083471f6e3ee47208b009f7316642df87410d7e14843c14fb795c232ec5724ed5829e060c1a385bf0e823b547c8cfe3087a3cc276ad2610a4216342388f31197639a64e382fd108935ae5498a83151e180c6b58a889aff4a14485d4711371206673489348e470bfc90b414f903214bc9a98f911afe053c7df84f706520a3c391842b12160cd417f8fb70b3216fc39f918b29ce07bc17d958d087e23aa485ce0919ce242a391d35310323efc71e8723065247dc6bf828f217615540a782311f2219ec226903d02360cd47dc8ed505f6217c9c788609f730bfc2e1873f231613dca7381ef1f720bec45e4fb98b861cfc8c582ff29ce07bc27b935306363ee4ac68ec5068e4016642822e9f73)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c13795e312b64734163c8190c050a960d2847f253d078e02787ef00ea078c25c8df303e2382452482a5038b14bc12b84b903e216dc2c68e0f23f62dbc2a481c4854b37cc29781e3097207c470482570fde510c117422d81724832091c1a701e2048c22895bc83c7013c2dd8df3051e14120e4c129023e03c422e408d8b6e47ec27a404f811a013c25c8df30a5e0964a2881f081db0a940e4404f81da16ec02781f70a0903b63f785bb01da053e282852f04a6078c80240ed829e01d45768723009e01d42dd814f06620cdc076822d058e2924085840312a10b1e5278fc5058e25446428583097a4dc2163c58d07ee13641fe82c7024908b62c681030232293c7e283f507f23d942c2895081db15d42bb82cb1f8a25441fe8a4907f20492047c7470c0a0c9caf1404f809e02360a7863e809f1fbc2dd804f0a5e094c2828a19045d013e2dd85050b7601d40a78a1915da0234047858d12a2160c2be85850aee12f47b280ed066e03fc07b804f0049023e3f785bb00ea053c50c822d0c0e0dcc22e808f157a136491a83470b1a0b5c52485bd024a1d0493083310cae26c4163867b07860fac48843738c0e01d42dd850505b20dca391d1f31b4a0a84afb43739432149c1b985870b0a0a9c272920d01e2292473781248c0f01d42fcc2d9249d048e0d3845101e2048a2a4c3f70bb9142e7e2850486db10ac66181a106d90e6e2158cc3246a0b647e4436d85b2489215dd42305e234120f9d2352bd5078e7048258829f0b6403a40c5a30a0fba03ac0750b1a16ec06281e3090607cc0fb814f0a5e45842858d3d2bc20aec1768b6706834ba4a6342bb873646f454541f38b9e01d40f185211b85078e06280750b761fbc0f181f3029e0aec13c95e1068235ac1768b5316bd0d062e6852f0b1a16bc7dd94430682383c03f836c857703143f781e303e634f4af0807500720c6c0a485bb0c0e170c3a387490c0a1bac1cd82ed0f5e2d6c3d883e483e71fbc01c8a19168a053a0f1c0750fde00e42c6847f100e06940a7852f0bba15f404881f114923ad4192863d0c3e17e493b872f00e2329c31381f303c5053eaec80c580ea16342dd80c505761c8c29787ef029e120c0fb91610a911dfe30183a905da2fda2a4c54912bd053e3bf87ef00721c8c062852f0b3216ec0a7854f1f0616fc3a092610d7e153c1a385bb129e0bb4411892c8a9316642df87470c0a15220a7c14f12bd1ba663283a9121515263ff82ed0c0625042a486e88fff2574a638962864f0c9c17682f92ba6501450043278c065014aea42bb80ea0aec21588051d6a00e215dc80700ea11fc2cc858d0b7a1cfc8c587230a5e201401c81a50bba15f404881f105fe1ffc5248eb50536539c192863d0c3e17e415d83270e5e01c40bd862703e7139c0f948058e46556c03a477f906a1c8e48480c58b3201d43bf80c510161c8c40285bf0e7e462c430480585f2322c21a843f230a288a391c0750e460314412877f0b3216f439f918b100a218645f9110900b0be440295e2901701d428580c48e47209403a882b078103163bf859900ea1634405852f018a16fc39f918b117e554c0cd40c59016031429785bb104a3e0a062c0c5101614bc3bf85990b7a1d0435f88250e460bb43c18bec8e471c8c1a388610b3216f43a0926122d232ec449873d1a21224e2cc85bd0e820314405852f0d7e20943c14723818a218403a87ef101614bc2c6877f0b3216f439f918b117e554c41285bd0e821afc29787230f0633f46874723868e16f43a0821b24c214bc1f58cbb0aca1c8c68a8d1b239a4ff47bf4723937616f2062c0750fde00e4405852f0b1a1dfc43085990b7a1cfc8c588bf2aa61d04930831b104a0a6c0a488a722c2224c1a381f10b0616142bb84bf1c1e059c0b68863018a1c8c2f748a78b3216f43a082310536229c1a381f1095e12e44788736914f16642de874124c2229c48548f18b3216f43a386e713720f1c4788d569373363c6c4813b1b09242e6858d16914f16642de874124c2229c3a486eb0d7e23c41f98cbb019635f467184a114724a5c1d448f19a7e430469c48bf8afa02440f882ff1492539c192924724ee189a457cc1f1976300a449c2ed1125229e6c78cbb1aad224e6138cbb1811218e29784bf1c8601fc7074861906a202a42ec2ed1a0920d613c807490171dfc3f7880b106a0bb417c8c8b13ea10ec4024835904a578a405c83500ea1fbc01c877f05f2069423f95b70b3216f43a092610ebe392474e9559101620e617689f8906b1dfc17c8835104a1fbc03a877f2bc62014876939a900b39246a48805257a574a402c5990b7a20143a348358efe0be43f78dd70efe20d401c82ed12b6418c5004835904a4a0c3bf482b8a425552412c0750b7607dc50c88250fde2d1401c48258b1a01d4293883b09ee1dfc412829b05f20bb4ae989f9284227d2412c7ef0efe206617c8e48900f1f9c03a477f8b3201d42c687ef0c061dfc4038483103214bc8b085bf0e8e18144128aef298e2bca412c5990efe01d440384830b1a1fbc01c88190a5e45843ff8603063605247df85990b7e1d2437587470dce1abc3a086bf04622cac5a58825097207c47928adb068e12841c88a390752124402d8ba8900f1fbc301877f00ea00e42cc88190ffe09e440385bd0e82498441585bb15de2b845728d491976) (ReplayFast.packedGroup 6 0x2016176851385f621d2213d1af0e821bec17d82ed26c2200c2898359084d1ffe176887e8fcf074c6d147af809e1e0e17682fb10fd17fe2cc8b9c842b08541b4804f16722bcc3c187af165e492c58281490f561eb418d81a10c6646142ff812b162a16fc71584350e8e1d2459186050dd615541f28b4a8f5f1e0c10a804f15e62ce47738b0506b256dc5554783842a1dfa2c2c58f0b091dfe42982f115611c8e2c784832ab9085610a862687eb0c64908421586d20fd410a85f3851e15260e285f2842b46bc3a386050a921e0c3918603042a1dfc3014215a35e1d0410d86fb1c7a155410a8e230f5e2b9c5728ef721811ebeaa4839515a11c8e3918525235e1d1c30291f3298637fc3cdcaa905e2212a391c3291bde1e6c3d7872310011ebe1788723124d1e6e2a4804f0dd246bc3a486eb0e8e1abc3a086bf0df64dac1b986dc8f071524374935f24964daa3bfd4c723e515262a48627809e4bea2a4c52b051e38f41948def0a9237148d886270c3e18841028fb88a930a3c2fc804f0a921ba641f82f1153915269af8e8b0db90fd61b4804f235e1d1c30285490dd2163c1fa84830efe180ca63872f16691dfe29282c5166a530c6ff8b308e470b6439146e9809e2bec1fa86e9164a57fc7bc8b0b218243b458c472f851e0712374c04f0b761ba428347239c7a0a3c85d898109e63df2374c28f0bf115262a491af0e7e44f40278a8d164a1ba41fa9185154e464458546e9809e152459283690f3a1e6c8d787490dd61d1c302831b2bfe0fd40a486b707ca2cd235bc28f0be70c649f94549809e152457445858b9e1494755454986d2013c8d787410d7e164c1fa8549166a418c30185250f062cd22a4c1a507ef0c6471a43f5809e4d521b4c36912b50e6e17c82ed140d0da635b836907360be4aac83f505f246bc3a486eb0e8e1abc3a086bf0df60fdc48b837312190fde17c91af0e821bec17681d309ae0d444f843f587ea0be440d95f505f246bc3a086fb03a6135c17d835110410e6e1b4858f235e1d0437d85930d6e013c2a483f71be6120c2c2892d2446180c162839a8b0b46bc3a486eb0e8e1abc3a086bf0df6161449a8373125516166f984830b1e46bc3a086fb2446180c16292fa87ef0fdc1b44549a35e1d2437587470d5e1d0435f86fb13820fdc4e489bf06e7399c31f4369a35e1d0435b804f06d20be42a482f9235e1d0437d82ed03a6135c4fa835913e50da68d787410df6164c1b483730b0a24b42f9892e8b0b46bc3a082ef0df6499c54f8359102d0dce1b491af0e820dcc2c24369a35e1d0437d89c113860da448246b7809e465c02795f88d330be432bc2ef156118fe21f84a106a25524245848d074647bc1c4461b83a627421b9c1d106e5181e13d85568be72b641ac88ef09ad16168d787412be624642a482f9125e24b4adb94828a931bec48789051222150e1ac861a884f15948a544038b7e0be49ab43738df60be41b984d687ef37cc1fac4571d690e6ea408aee86e70dcca298ae086e754f435b436d86b2135a1b4c3591d16135c0e989be869b10fc25043319492044420343279dce37ca129c8ef04a610ecb0082f91221094e47781d103a626820e1c1c30a3507262dd8502811b10f478040758b9e132480c404f839212e4193852f09ee013c03a87ef011a0a5412942bf82420916176834d086243aa110c5d107a2566a0e4c1c91f0108661b083691fee0f6c72195b883931fbc03a82450b9a0cc410c85bb0a4e0c9c3d1926d1432072427285830b0a12f45a1807f02ce05b41108024839317343d18a1924da16cc2c68b4300fe25e48fb816d1b76072415f869886633e043f38218864f013c32a4245843216ec068850484570bb41758ab48433013c9a941f39ee62b220f1d051190e3c8a0e2c2d90c7d03562c180d51f8d053e2c1857d2429013e03a804f23fe078a076c2d9044d013e027842b0fde01d42dd814f03c6034475a81f30a5e3e0c524836d06d20d840e282452b2a007c07641f3809e10ac0f185bb01a23ad43f78075045616ec6328d3519a2068428b41e3829e013c3f780750b76078c297828f1f06382452481f3038a0e6a0f9c075009e10ac0a781e3051e16ec2978f8314920b646a081f283c7013c7748d4103c5053e027842b0432053c24180d905970684753817084570b6406c81a105aa486c094414f8fde16ec115852f04b2053ca288fba845701d402785f91dd1086602780750b7608642978259045617e403f806906d908ae10c804f00ea16ec29782591bde10ac2fc8cc3073603c464f4219809e1fbc03a85bb03c617e469a8a210e2a0db416c8219243608ac64c41e39f22013e03a804f23fe078a027c1e30fde01d42dd80d1009e0b2c2978f8314920c9c19840ed90c600940768504838b14bc7c18a49038a1412198c2d901b2068431991c1023d0c9e2978f8306c20da42c685d107b60f44431959b0a090376241801901ba55f216ac483291506be623940c809f16ec0f180d1009e09bc3f7807505661634165852f1f0629241a3944322ce06bc707807310760b5416b832705da30346158c3717fa53cc5f54327a6ee2bcc5978b2329e62b7a16bcdeb0c050b568ca87410d7e498437491cd0efd06be29782310b1a554c30f85430c4a024431e8b6f035e46d44d884270cce17cc16a8b94859716ec0f180d10fde)) (q (ReplayFast.packedGroup 6 0x2d1c5c683bb01b22ea426591d50856170c3a086fb01ba0b4c1a38b9485a7120c202866b0b0e04c40fc82d302e12ea62658b9d83c207ec32a4b9589ae4acc0e5860303f62e3e17981d312e52e36020803896eb276cad74b6785e644aa5afcf451e9211847864a47948e356c6b7486d85f621b21aec1db0a5a12041ae912503e92d4e1a8855124f2135a5a2c3591ee12b662c68ad896872d941768a949647481c35084152a424c3257cd51d03752bb66928b8f060a31c2523cd5b19b52656855820520f5252e7fc8ffc9287250c4a5496b948e244c4b5827d1329291e523962919252b86189809086e300641b84ad98a5a4512523c283148d2b0e17a8912957b014402b8f4295772a140cac48301b20652553c531010a12141454989800626241c08f0291af122c46b4a918a5e006c0ee83670106060c7074a858a5e12fc0ed84e49507160c91491329503122c8c4918094fb174423b9570818303042c44a69869e449a527c47b08ae3564899836107fd28fe23f80d906c64db2069c0d3009d288e1e885d10b1e5274a5f4a0f8916283a50ec48d141f128475d93c08ebb443c3ae40d589b20352010c3d108ea148425d95b900424b0c7fb49f9a3320ccc08194ca93eb01cc91649db83a607444df49cd83a6537a054c0a91ee1270e0e98c8093771ca46a684a4923f52ac4e644d386ee134c9cb461b9376186c48f49bb83a2075449e4915ab7624540e889c6937316b42c58d97059926c655d934a92a311548cc48ab86aa2b82443c3511522399a352c6a51d4921861e2842f2921215e10f8aaf05f6221a41ac83513a60bbc557483585f23c42040c1a1010115ae1e285a10ad51d46596935116051ade265885706b22182336c12f17d1192668983771a4d052e0a58e5289ff132ca1d44c7a772180a06ec07f01b9100e1aa835118d50d7624084c706ba09241db43b58e0e1d5c41a42b78b0e192206bc291076a2434020803909960214242855d09920adca1c933d03ca035cabe43f7abf6500a1dac0410ca90b5623c94b4847331041778a6880830a4435b8041253a0a440d0804105223b9c11c4253875a0ebc3f6955284731adc4dd82d500821adc11c80910ea108e6129823905aa0b1c4ad88ab250e14d484842d58632094e14881a10522010435b8743090a036416a8171076a04c498f41eb8a6225e2020c2910d6e07ac24280410d6e132c29492fa808301049c641eb85221adc2dd81eb09961214129852909fd094e02085ee83d70a440d081ea847346bc2e185bf0b3219b20f5c1eb0b760fdc4a741eb937226c44e182c72bc608e417f81eb12b508e64a889b11386578c16385bb0472094c3a091af080628fa129c4cb0df6094c91042398966170c11c90910a6a51d24e4c1d30c05270e1dd86b69377148c14891791375020606b808090bb21743b149bb89a21ada4dcc1a1052126c635b82911343148c4bcd1790a311ebe3d78ee292a324341df86b6929f132c283492b80464e9a35bc4cb0d6e4bea152c7490dd61d1c30287410d7e38c41f241af854a06bc0a346b78b76132ca98829109961adc48c4215899616ec10a491983c207ea485c3471d0919b65d6843f171906c633681b08aa7189c3bf42918aa62324148862691c30bec43745538aa6232626595348aa71dfc148c2911be646bc3a3882f0a62154c8f983bb105d0a46148935c915746bc3a086fb05f2180c25992212bbe164c29a8da085232464485882f0a46173c6e491af0e82498414882fb05da2384455871521810a468d7874124c216ec6b488c921820a44569835515f1232656892a715ed22ae46488f11155238647088a9118e10fc9534919a87220ba487ce6905f6521c734490b9216243626592fa92170efc417c4cb105d235e24688d691e30d546ec482f91e220bc402487585da21d2478c82f0dd122fe17f8a1c905f23c417d890b11e2224c0e582f1117e10441a884d70dbe1d1c2df85c30b3220ba45fc893039624348a485bf09661d0430186fb09ae0d6445f490d8b3229f245fc8bf26bd23c644981cb121a21542cc88f0921b20dc2cc8893039623c647885be9217224c0e591af11e31d0437d84d706a21b7245fc58503c1229e2cb832287e30d641f8489383f64d4a43fc4e70a05218e47482fb164921861a88cc8909b0d540464835a782102c97a4825938a0bf4421482399160052410c4b11b0100861e880209037163c678481988122ef2263c4c71b61062e136818a90170a3c5ba48078b3a21323d7c3831db51e0ea06824f2aa517ce2dd95308ac71e0c9aa442785ae3ee21b4c2f1100107ee0fd85bb009e54c216bc2fb1f9509a60978aac842b2d1c28141fb842a013c213880703f61ebc134932f2b26074c17682d7186e36fc8c28c1c84d307ec2138215101617ca0fdc7af04d2013c0fd836884d3109c10a95930f5e17cc213821504d2074c1768c0d06b2150c26b87410e0616fc342856305623a0406380731421201e21385f3042a201c1b487af0e46202e13482ed186e492c60648078be6109c10a83690b0a1ebcaab82ed17fa258c60681d3277e10c4067919e8f5f109c10a862785f60bb444445f3884e0854027932e884f189c1b485f3084e08543d791af0e921bac3a386af0e821afc37d82fb05da4dac43a837310e51ebe3d782148a871bec2a14427842a013c6a08783084e) (q (ReplayFast.packedGroup 6 0x359c95486a708be45740578140816f02dc80441418282402a074c0792132010c84a94511f26425c07481639e52341468b40e981d2425403c909901f205367f7840f08422b3a074d09500f242641c2810a816b05345324079a12a001c0218113095640ac84d80b521260fec07e845b1fde105403c9234816b001c255902b2136044c79480a3212a0e0c01780610cb21832021c043212602d47c981692056058c8058179000e052424e80e91e5200bc05181990c960576308810fa4f60182074c1132132010c84980b51f26058c805800708fe42541c0909701f2426c23784210816334a021c0b51f2605a48158163201605e40218149000e03a4085ca491e5103a684a849d1d223a4c05181990c96193430880e9209a4cd49668385211242646dc8dce81d31d14ab58249211240a484340b5821640ac0748f29016a424c0038e911d26043c84c83fb1b9e0eb426e836a821f052484a83851dbe184c84d864d21dd042e0d1800681d302d426c9092817742741309088816b02d404e809f19fa3ca205ac0070176426405a8fef02260d1c0a4849d1e5212ac815872101d2192a05ac0b50177043c7f78149212a0e0405d803502160f7a087c10f081e4252087c10f0d4e379484a410f8292001c24e915d0c9a02bc390900b02ba40aa085cedf013a36d2073c7630ea102d607e9098816302d4aa240138d42481c1bc801301cd012e0448f92800f001c089804b0162114c07e8fef212a49ec8218ace81d3184493d8ede81770e8484b40b1800e012c849833b08ba043c089902b1e5202ec0038113016102ee01780a30812018430686a11ace4252058c04b24f5001e025909321323bd47948387000e0cec0588cc30eee03c42bd91a4800f012c84990991dea3ca41c3833b016235a417982f905f6001c6338a2125b60684ad3945b1161001e19d804b01623bd484990991e520e1c0178cc308120be417d8a210e1e14bc7c98f830496422405280610c1a1a8428284e7000e4252058d09b23fa16ec84c804b212602ec058902a8177042c07b8f291fde0e1c2068ace8163012c849849f088e4252025c04b212a02c405d90992136102c1fe40bb81760eb41d58cf081770cec058845d0167455c1b540b181760cec334811301620dac22983c10e7a0344aa140b18cd2102484a833b08a603f47f78079021e40aa03ccf29075e3e4c84b833d013a3e641cf807906fe139c35189b502f6183499892070d3a1c2c0748399016202cc2d184b50a82384a351c5050a0615745b740799e520274014839f00961a8c30c8079029205349b7900a8cd3102484a909909b23ca433483af1f26345c84b4669a12a0e1484b8d17223a3e4c3538ce71c121934815814921de426a26cc04b00d102ee84a833b017602d405b91671fde402c0c084d9081202bc90c915d0c9619a484c84250b5635a46818f29021640ac1d78f93029a027c9834d038c260e1476f83af1f2519a605a8fef016e402c26c8409015e18d430c833b22ce0e7c087811320563ca405183af1b9a3e4a26cc33b06e202d47f7909500963a447498669213211742e284d90171309663e909c8cd3103c1fecacf070a340a1efc0f91e510cee1fe9093212e0cec84a909b0cd2044c93d844d159e10541ef4669a13642541f190990702102c3348acf282e40aa1fecc2507fa3a447498d0b933e0f02681c0691e51309684a8d03213230948498f6f079e342a612cc252056340c84c83e3212e0cf468980f91e520e14334909a9a2f0e146874d13984a340c5248126984b340c7498c25075a3722688c385081e343e1118ede984b42648498e51184a03dc84d900b1fde10348af8e209a070e7c1fd909302263ca41f1810f205649ec6814d0ba12a0e045678d058816426a681c0a3005e0184307869506b6425267ec10b205533c67488e930bb92dbe27090ba94db05546c38dae8d73041c7f7465996460f7e07e8fee87bb1634a5c43678b92436a09ec13d07be3852112c71f097636c41128e5706ce0f72312c42f2335095e0d88ad883cf02440f39273064906c62ea81b104ae13841248ddc84af173c0d891fb0b0215f42ba857f0a5e329c52483af16de09620d8c57d1eba225429781b104ae0ebc8a841b18baa13846ee84e1112a0e7c1188e27243a024431b92cb0c4a18f432c8a6d0676459404b86210d7214340d84ce3890a4e0cb1648959462338c44a84fd2c4d338e518962d112a589a518c4850b1a02142978a30988b11ec9b64b3f967e3112448c4d50d9a224266dc1a508fe0ca4aeb8982967f0bb459f4cc98b3a14d4a604cab81461daa285c50b0a05329e2c684e50ba6162264fd2610f9d324e270836a991b34ec68c834f19c9252e4a58ffa888f102c2234c8b891a4b3c85b4447870238843538697088d187630e82f91c05299619d83a122ca4bdc03c49d3995605124d3d06d219a08fc7d54921934e24820efd5d703bd269e4d3934f295e274a4d3c9a7269e2992643d4110c0503162dd80c4990b16342e694b899031fbc30140c5818a35a2623c1cb03f52f6e1838b1c959f2b3c1768bda988313e4a9a4c2b88b256d49a94c039a062aca5f4c1dd03b60092072c0ab01c9281650289ea977b149c90e8a4909c92eb656b82ed17c52ea60f79440972b015c038920292df13fc4b78abf039e2852169cb47171a16dc1dd8ba90aaa) (ReplayFast.packedGroup 6 0x2c4595843525de1d2437587470d5e1d0435f86fb01362bbc95f8b3d15b618fc95e8b4a819b473c30140b1816255448c291f2816302c458f84571ba502c623d809b0b1e02c45a58593019a2cd4a0795c313a255740fd960d0c05033604d804f23e60334a6880e983b6077452740cd8136013caef81a508f6575c05ec1db149d02c60589137013602c44278e3316220f3423d858f017a2cd49e48aef019a180c1349142819b14848b040bda56220ba058d40f01622cd405dd2b1008102c623d940f034a1d0c7198b11079a173404d8aef105649b430185c30e821d7c8a1812b2545026e8f9809b0a461d0c04d91f3169602c45958f1b015a430458f40b1a3e6026c2e785230b1e554a056c3d1027a13447228288813747cc056809b169502b68f9858f0b9a3e1caef409d912a577a043c087076d026e8d787410df6164c301809b166a4884224861a81372254af140958a6a5322049c8dd06ee22c2015c02b1359023e81f8f4a80fb0b7c0034065926207444e2404b88fa11fc44940479cfa2f9a021cfcd1faa082c782403b85260cda018c595011e16fa015c5390a6a26aa009c875107d001e025902b002603fc7488e931e52001c93d81411d263a44025902b00763ca4003927b212a0e1484c84ab00563e4c0a483c10ab215746e18c9301f100ae255816b075e342a003c0071fa200ac01d81490062425c84a833d00ae012c81580711d223a4c687911d0cca3e4c35580f302be1854805806501de02b405285f5019a42240e68343209a01146dc403b8062012c8158013212e425419e80071fa203fc79481032132345c1c28f93223a1994a2886a70d2a424c34b90e907d20e7c02184448063012c81580130206425468290988027004c0038fd11fde02ac84b9095067a015c025902b00e200ec31a92a10c320e5c1cc845f0a12426c230900b028605240af8f93006201f42fa82310356085c1149086807742547f780071fa202ac986909a8027001c7e88fef0156425c84a839f008e424c1d08f93002649ec0b1909a8027001c7e880ab009640ac01d8def263604640a4900b213206041c0840f0eaa004c31540479fde0e7c84a80471f26042c84b80931a224262049c09d000e3f440559097009640ac03884ab0782412c84d818901363a22023cfef073e4254025902b000e3f447488e9328a2057c0b5900b0302011c8448a491e5200ac0528093213212ac6854093870a103c03080130c19011ea2880471b720d0a03cc3a11abd012e02580071fa2024c8498037212e426c0bf807100f23e4c05880951e5201440ae92028163028c452407980f2012c0499093212e426c0bf8071000e3f4404f83a102f2092204ac07923ee3e4c08380e880f3426403c86d7000e3f4484d809321260fa424f809508820e0484a40958816425203cc0932126426c3508e212129012e03c80951e524254025909a812b0164049927b0126424c84a80951bee427429d809b12ed01e604a80071fa2024c8498037212e01e4794909524f6053203cc0b11fde024c84980071fa201e4056900b2382378484a90ed159e0e0407b407980f2421c133909c80f302c47f780bb2112024c849909b000e3f4484a80bd00f203de0839098817b001c7e8814902aa335c7c940bb84c24272058c0071fa236bc05d8f290162088a05dd15d0c2602540038fd10126424c01b8059021d026e2ae80ba8127063400380931492047a049ca490126402c04d845f2381026e04d8a491e52024c80580a300a20cec84b909b02fe0634038909501ee0ddc05e8cab24fe49a424e848d25421ad41cb839f0782153c2a5909c81ef2924049900b031a02f484b833d14923ca40518051213605fc0388b9524fe18a491392a10d760dfc1ce849b0a7e427205ec0bd000e427413082672112421c2ae813f1ef64aea049cf290146001c7e880510676425c84d817f00e211845e38e0d0c86024c91f8647032e0c6c13992332111026e19d835b213203dc0b49097213605fc0038fd100a200ac05180610c1a184c350869d013619340cc909d212a0cf488e837b091215041ce40f786f2402c1ad909901d23e4ca2883af02ce03dc567844d08a2114c1b595e707810de61ad90992136425c0038fd1015a118485e8e0d1e52190490c81071fde4c3484a435b8676426c0bf80071fa2127c085802b1c02397420e433b800e3f440a4815528a23e4a124d46724fd088e8fb8f9282f3014c0288fef02d3041c7944163a61a105431d86ab1acd0536111806082830eac97240f99e52413484490bb2a8d03a60748fee81ef412c7f740e9a09602c60038fd1015605540188daf0c6a4574079861d019902be2ae90ba8113029c33b40799c4254143aa404b8816105435c9098808750dc4494007a12a03a484980792132001c24e838101120f8c0218fef258a1b5c591909a8087001c04480e900f239441f1909321320e04021849d01ee4f64815900b01f23ca401780a300c2183c30986950c9a0d6c587839f0095022602180891f2602bc0588fee815f01e484c80e921260e042078acf00f20384210408980f24264074909307020534044800701d201cc1df847d00f24264849838101f23ca41db809d0a5a148c6fb953509ce3092044c0792132010c0448f93212e02bc7f780f902c502be84b804301123e4c0749093074201e484c8381081e)))) (q (q (ReplayFast.packedGroup 6 0xefc0178029049213dc01a805f01323704051843d016a22f4433834f0b32469c04940b589ee00bc1df804f006a017c124802909c202646e080a3267612d405a8801108a20fc41b8395069e07bc85240b5805e017c1df8595087a16f4176887b0e82498439f83c71976518c1a7885a814722a4456883d118a216202fc5cd09ee13f402f40998e7a1fa201ac02f049213dc27e83bf01a200d445a88cd118e4ebc46a403589fa03441df802f0052092427b80350d9a1d248d788f92512468a01ac03501320d3c45988a9275e22b204cc8c31146202445e843d06ee468c45b87470dce04ec810885a806b024c04c8035117237644514099a5123952049c8ad1bb2238a01ac4b50a7e00d4454843d23463bcc3a0821b0a220b8c43d4035872a024a017c24909ee13f41df8f9d167e00bc2ef80d1006a23f446088b111a623940a2834f0127512438b86c328a900d67ce84fd005e0efc27b8249167e00d404c9159012634ec4c685b51735024e0498c8d069e0e544bf82471715024e114853f096a0e54a2486e301261c5c0a883a6813313f427b8029049202648108cce81333e7427e84f7167e00bc1df80790a7e12d404c8ce519ee19b4371409989fa13dc0148b3f06ee40848964093872a1f3c8e2944880f34e8430140618a7e04ec8c693ea806b09241df84fd1a1a34641e384f7167e00bc7ce8d290a7e12d44c2859b15e200d45c881ef0536384a01ac4fd077e00a427b8cc120421922017c02f09fa034448182fb169900be27e84f7167e00a401783770b9a00d439e88dd00bf11fc285403589fa13dc59f8029005e0ddc17d873d162500be27e9590805313f427b8029167e092404983bf03023e7424e855d00be00d4028802f21b2437481990df00e233dc651819f00c22604846905103de09ac27090c7240637d40849219022a3fcc0728fd680c301c486f90dd00a2096c85a8cab0a1a05246948d8b1aa611841a790cb278e0184807402f806a06047ce802909ee13f41df802f208a328c1058209204e1cb4817402f806a3e7401484f709fa0efc03c911f1946082c104802f20f901e601a80510302024c2ae805f1f3a09241df84fd005213dc59f849d033e01e48908261013242a4104898d0ef225fc4d98985069e432c91f853f093102660288981217e4adc30892cd0e5a41e203cc051093a01c4651820b041201e483f872d215d01e61308e1f016a32aa01ac1810126157402f8f9d0052092427b84fd077e127478c8f591eb63d5479d819f04c201c467b8079133a143479a898103c63cbc27080551ea61dac0a4803480f301c47ac8d290ff6362c6a9876b08c20d3c86581491e1e4f1c030ca5527b210ac210405f80be3c640538f3a8053060403c855d0052017e05280a3206500a61df804f09ee00a405b802f8e5a42b2014c58d077e024c31c804f036a01e424e818109c21574014802f1f3a153c0308099033e412486e817d02f6017c87f910d20020c6c1618038836b01ac038806d1f624074a1b81b502ce0942030c65b00c209ac86f419f830205fc0c28189200e47047f2406180a2476432d860d0c8e40cc030819f218e37d418d8115021200e47eb8ff30566382a05bc49d03020efc02784e100f2157401484f70e5a00bc02890a9205e4234857807102fe098470f8cab2376191c0a4819f286e09dc6fe8f9680530144889911721aa410488c8071014e05fc1308e1f1956191c0a4819f286e0c847d6910721e200a4939865b214502d632382f7033d01e62ae80931e760efc02780931eaa060478c80a700f218e427b84fd094e142a01ac17f006901e60c080931e323d640bf84e11ea609241df849d095a11fc01ad4371dfe00d403c80b51e0e02dc787424983024a6a114c2fb1641051647e88e5072a2302049d21d09fa2ef42bb85eb01a213dc2c193e1149201a401e8c4500320efc0278b3f23ee0604114811d028a56444c4809284530efc0278b3f1f3a06040a28229176e34ac882422999520bb4301853f1699088e1bb8b3b1ead06061df822309fa060435e9436844716340c0921d0a4e079c8a94217836249b20cccc291895060627e818083273ccc859820b20a906061df81a3034e013c9e84179897a13920b5d0cd20da082c7a5409391a62374460809318f505a6b108f3e82c72cfc4cb837712fd057e146897c82bb16347b4414d840e51720a0d485231a13b209ed337124a241c0ea8946824751d44d48a67039e2ce2087c81311de064c4b7410b80e63a0207cc75d296502c654981ef1279026e08580b1021e14842e6858d01f2042c058809b190a47ca04dc09b1af202745808aef0b861d049308829069e25da087c10b0136027458f80b10b1a570c8f989d1190a14bcae8943d165635e42e187410ebe44c439e8b108217577c5a591af0e824984058809b1602027456d843d10520d3c57780ff912a47ca07cd55323e50276058809d009e577c0ed81dd05aa47ca07bc4770a5a174473c409da3e60274058cb3501622c4404d8b0108624bbc3a09261272e2b6a058cb3501622caca07804101df0b6409140b181362c0459a80b106aa25da058c09b160210ec5558b34813747cc04d8b3501de02c45a540f38a42173c6e140ef8906173493695e2816346bc3a486eb01de02c4595843528b1026e04d80efa30a2c4204dc09b15de03bc1a8897681df) (ReplayFast.packedGroup 6 0x37221adc82306ae2c942978ef9162e0e541ab8b25151613e45938d4b12690d5e545940100822cb41ab8b0906b60de47b08b2e86f3162c2d2837915ce12cc29a837ba33a2b4a1bcc8230902560c5978075060e326a1adcb092b5a21845694357a80201043d28b2c826f498409b434b89ee2c92191d5ad06aa2c249ba84d2858712c495786f90d8e028c39c95ad26162a2a03ec1ef00f909261248040851b22549b3428980ea09a49b2426ba98e180a134c8950781093e03a85bf0e7e44f45958b2725622cbc9c3853905fe19d413782f122e2211a124d2b1164e53943a3860500ea4d94a3281cb0b76091c1248085245e0ca45954249899623ba00ac015235e1d0493085930b76132c22486030b9e0924260824f162e09a406e932b0992561a134c5bb12d256b2123cb2d05122cac1468b2f0b2646bc12387410c061d7c411826900ea0bc48b68847164e4614127826b162d0a368ff936a85134ac4144860309662cb45978c4726fd0a26265824884d32cb45848597048e09a430142479656091c29a92b1165d09a65968b090b2e16fc39f913d16562b9c19195ad2562208c03a8b2f04d22c5c97583cd08ca179a135d261165a56b44788ad2849f2cb48d78741165609a4ad6800d049e2b9a134c5250b1e11d48b08b2f22da2c9c26084d10b1e0f442e784cb098a07eca4e81e484932cb49588b2f235e1d0459288230a3e2cb403a85cf15a6092458b94390aaa2b9cad6824f9ad2520a124d26105e223c44238dc32b59091e8d985be84530824003419f8b1a4b620c0c5c32a764ec4a544125997a26da03dc27b04fa25d203ac19f00ea30cc55282fb10fa208c44a82b880eb255c1448c3500ea1c545ef8229185e16542de873f0da21d1c37386af0cc21d0493081812b5a1f1c3e48249182211747e083770c4a45ac03d834b06ae02ac0c4824f071e2d6c07080c700b2049416c8246849f0ddc0f784f1041e0834277826100ba12dc8f54249851230d403a8715045230bc2ca85bd0e82498455282fb10fa092487688ae849301d4ad68bdf069e0eec5f9422989ee067a0fac89526d506060fa8aa50492072c0c0819f112a013c27e8c3483eb2a9412481cb033e30cc0fa8c2f12ae073c4fd84f9112a013c61a41f5954a09244ab81cb00ea56b40cf858d17be073c4fd852f112a2fcc027834f186a0bcc5e4883b183e07d461b94c3055e327c39441f58b4e093a0c0ccd913f501d68d5936b033e14bc2c6848322c2060461a822900ea30bc2ca85bd0e8e18140cf8c3701a2530c6194075830230d411485c30e8219fc5528181186a08a42e1807526d5075e24081f480eb1d1c3028483030230d40cf84b901ca072c0eb85b70b1a208caf3922925b2076c6199133186e531c61885cf00ea1624335829924e9075e0c08c3512ae067c0eb8c2f154a0b0c27b8c3283af09a40c0c22917be075c5e4818104d61e9416f8c2f18220ddc87e418183ae06045e442738b923cda114caa5045230d41799369294a2f22135c9cf048d08a65ef843704523042134caa5051a255a114d18526d5067e6168aa5033e09ac61a827326d609a4063822903423ae48c7426985e62f248ff8c37235e1d04134832c84d7067c123826b0b16060416f9154867702a49b5426b985a09ac2d6824e84b754fc9b5419f92ae2a941ad825b186e0cec61a8bdf185a2fcc1a881d31b461ca41bc819f18650d6e19d8c35154a16b41ad43798aae530ca63827b185e30c47c789fa84b70cec61a85a704b50d6e179824f17910cee616827306762a949588228867730b45ef8bf306a22a9461b91af0e821bec13484d6858708a42dd828d185e2d6c920874124c20be44fd852f09721d1c30286bf05864da43a18c370a32531c61842c397be56b438a82fb10fa06845188bf3069e0fcc45783a9018e27d215cc54f07810a3611482b9051a30ca15ccc3516b607bc4119369289a0a3c39f88bf27e50a3661a84e70a9e3e02144c2471d62093a139caa5008208a2135caa512ae035c61a819f833e13ec617426983a6255a12dc247049f060474d4249a70a2a9210bc481042d091e552822985e62f220cfcb5b0b4607bcab681d328ca30d40da868905720bfc2f6819e836b074c761419f85fe0c0441182df044d06063d28c110b1610ac22c8bdf2b5a17140cf81b5185e1b2c2d083770d5e1b9c4ab8181045230b427e8c3309d630c42e78521097602e4906953f14d22fca114c355071906d621595ad078a0fb40638180833f2a945ef95ad0452255a0c0c95705be1e940da8c1108b22f7cad68aa5045230bc0cf818116b5067e0cf830f186e1e9460881b517be255c16f84592b5a2a941148c2f06ee162c12381a1038a43fc2498c1f107648b41279308848f30445ef8c2f06ee091a0cfc7a5182206d45ef895705be1164ad68aa5045230bc1bb819f0d22091e43e80c91fb908a627c89c31859067e4ab8b5b05be067a0dac2df12ae46644e78b5b033f30bc0c0c1ef0402001a0a8c1a51be5051629a8c8a81cb399402740b7988e488205ad38d0be1028e9cb93e31ccd026623d844a81270d6425892dd203e1bec1da405f9056069428b8602806b1ffc424402f89fa0342014c58d0a4e11c47ce803526ba00d41df802f049213dc01482f105f6017c55487412899017e35f936325fa1ba4551834f28a900d627e86bc8053)) (q (ReplayFast.packedGroup 6 0x189403a83a5087618443de462585da555c2b884d10a861ef21eac7410436073c71786130ebe01b403883d50f2a11a43cc86252ad2555a312c07100da1d7c3ca84690f3211e435f835b00d607d41d2843b0f2618467428085068e37721eac5250e821cfc89e86bf00e201ac3a191850b0a1eb43cb81f5074a53f43c9800d0f3d08963be82ed0ef5073e30681cf0f1a0894120c2ef0ef508969a487410c22180c3af86bf00da01c4035824103ea0e942338793044a1e62120c78d0b1a555c1ea41cf8e82183417686710eea18843be81cf0481188617686bf0c36187617d87668c37225471887bc8c23184495883de8c2b0bb43ee424180d601bc120461186b601c403793ca86b70d6c3084613aa5e1f4a308c7330f1e183e175878c8c1b1f2c176879c87bf0f7c3ee43738f6e0bb43c7435b86b60dcc300c45b088117d617d876086b70d6c2fa83730c021e6417687c48c03110422c87a50c020bb430646018c021b8436a86c90f2e1e443ca83cd0912522431293448c1b180437086d50d921efc3e187bb078e1224a4486250f9613e43cf460180da01c423491310fe117d63fa824700f9100e41d83d487bf0bb43d643d585e21d921adc35b06e71ea417687da86b7162c1ad82e9107650621adc6730b1620eca0d40dd85222e3411a858f0906557406e809d00820a4411a835b14262784512859906a216fc95f874714b618141698a5d0aae0a0c1ef435b81ba01040ce85990082132c46486dd0b7e1d043a387490df61afc35786eb06e651e206ec04101ae1e8414882350906163caae8b8c804b0f541e883d3099203740124235846a035c5c68041013a16ec63385f5080631ac5068b6b18ae14942cc85c106b61d1a201c0d70082492c62a8403155517d602085bb18ce035c5288aab2b5908d617582f301ae07d454e823505da17d49258041178517d617982358082492c9ce4181956a0bac54e40bb85da0bcc5e0409d817632dc04e81fb0462132c0f0409d813a08c46f9409d85f208c4411809d05de2a8c2458593235a2a6a04ec2f90302396c056809d046a180a0c0c231104652a421d818081771a6405d8cb68bcf11dcac145b588fa471a2d2c47b0a96393c39e8ae124d9152e72791850a9516562cf8c9a8af715540a3454ba7a20a4444b41bd8a4a07940de8d088a83526c0f2453b851e141a288c02f26a5142e16c93528a1311049a9414da18e439c190903a811f053404744f1912a4d4a275ce171c32177226cd541103235da0dbc1b71a41134e0e991a0898710547ff43fb8812236424683fa88830b7c22042c1858215941f844bd82f629b2058c0b1167912de1838baa895f074c1ac82b10d021a0c36f8890883b0bb460a4065883a0194585441d83a61072253c29b0b46462ca3182bd0786109607084248373096401f81b8893f188424cc60100d111961838a9a889b0eb41e0444b8866201a223c58b25c612a496d444585f61dc2220ceb10b950b2e54680c910c90afe15f80db1a82036c15f8ee726a5036e165885c800b0bcc0024087890231641b1852d01b6021a21ac82505f23e1220ec1cf14890b2e215841d088210d424182ca8883036421ad36b086a461a20ecb6707dd0ff617682f317890fee24488e687d3082c83343dfa396245a1dad2c70d950e9e2e490ba87434884301439d9b4e36620a5c14b243d089644a8224872f0b6c192438f8506541a1c6c30729310dee2a68ced159d0de623f926c86af124c7e1434b8b3253c2044c17d01110d162618344829f15dc0a7433197462e92191c09b169100b60168ab6863f10c439242c3823a0cc20a7c571029d08862c78220851b12c41ac91d0851353ec5f0425b85b61a3a127c7a5159d09260fa824785da01d20fac07d165a500400a8b2b03ea091c020834a848f005459583bb048d07d60fa807d165a2c9c2ca824728020104592936b00fa2cb400a8b2b1046579c2418279018a469c406424780fa2cb44119401002a2cac14781c5048e07ec4058b2503b6136c7be822e83eb07d403e8b2d0492500203ed401002a2cac49a807d165e2b4c1278b270b361e9458484fd164a0c8c16187f715ce15d418f4203a676080c71e424f802a13ec595407da8021e9400a8b2b280213ec593893515a64ac454584fd164a168c2e68b0906460b0c18f8ae6802b0054593828d0c0613040df8822802b290427380150eb6208c14686030a4a500425d824f165a01f416d92b1165e573429c91e305fe27e203ec28d0c06093c596893528022a2c1b7807c849f00543a3944c802b096c00a41f5964a07d44114015851a180c5968015280201043f78b24802b2cb42a79401104601d41278b2725622cbc1448b25048e0bc400a8846849f50042738595049d096e146860304b60de41ab8b2486f32b9c411828d0c061494569835b8dbe4abc19dc4af0a310a36a00828d25622cbc29a8357164a12cc19d837b15cd0ceea008823051a4ac4597835706762c921abc54f0512208a146c35b165a2a2c92087410e8e49843028ad3071a56b41468ae7298e0d3c597873d06f10a364118357051a2c921c6c357164a208c1ad8b2d151649043a386050a5e531c597874326d50de6ad68b090ec645a21adc2b906b656b41ab8b251516208c53e8b17126a0f1c27c8b27096a14cc2d18d7100e90d6e4118357164a14bc1ad8ae70362) (q (ReplayFast.packedGroup 6 0x2acc21b95091251008601084f7013604844de89c5137e10dc07740218076008425c80e5245202f2010c3ef03ea13dc04d8127024200ec2db806f0e921bac3a3860502520d841e9876d0c7e190401094d282530fbc0fa8127097200ec072806f0e921bac099949d025104ce25c806f0e921bac01d812707de07d41108129a9a61902090c121024e12e401d80e50396163403787470cc21d043af873f025211ec0ca852f0b0a49b410b860308e200448318b150f56250456f925b15622bcc2cb820f04260f341ca914304ba06cc14281330ebe1afc89783a3030a0d241a98628832b0afc094803b08f6049c25c80e50b1a137c18785dd012a173c30141298a9e0f041f781f5024e12e401d806f0e921bac0ca92291f1206c4ac391e50251065601d83ef03ea049c25c80e50b6e01bc3a486eb144604a6a6984a0824f4ac409085cd097200ec072806f0e8e181465b8129024e4d4a094c9bd2b422412093c1db20320652077d513120900ee01d80ef2562017e27886548077017c2dd8cc3097201bc3a486eb044a13dc3218229031a00ec03787490dd6017c2dd8cc304520634321845d0252049a114c4a503e904a62db84b900be03bc2dd8cc308ba089427b86431e8e3b242968129045a225414990c924b208a4484464385b20896077858d0c86007c0118649098a08941f0464983621952321c0ef00be16ec66184b90b6e19540fa858d00de1d24375862b0c8226c4a694641894207d221ac9272b422a62077c0ef0b6e17aa077c06f0e82498432180ef024313dc04d40ef8e8e18143f7826a80bf03bc090895b07720484027805f0b1a137c238405f8052026c037873f227a1904324843500be5352320c029013651ec02f890e82430ee4014809b01de01bc39f913d0e824984320864302422b8c3248ae4824301bc3a0926101de0ee432086430052026c39f913d0c962bd458381210e6a2b3a325c64911162bda324ccc91901190e58a8b0515e60a8c56f464188e61faa31fc603298e28aa31dc5d115b10c3e32b89d481df49ac2e6830f26a60de432a406f80de393c077463988764e7a077c73d01dd18d621f95ac8c5707747ae804e81df18ac07785c3235e16ec9588cd08c5746bc51541df834a554c0b8925503bd08b62c6822c88cb119456f406b80d6382a016c06b00590f9603583e4867f01ac19f418b80d6062a007c06b001d005e03580168c5301ac8f5462580d64c4a310c06b0c511876035923e8c3701ac93f461580d64762309c06b2405159e0359268824b01ac8df407b824a01ec50f8283124513565eb854317b112be6e782510e9d0fc61ac81d3095e159c2b484d527c60fc2308ca8503e3060c117403b8a0e292490e81f10075183e65995ed191118360d092ba8beb1ce436293968ae31c14251c351115511ae22c8440888f0b7c22341b9a3ee06e2234c5df07bd119e5448b1b12662c745514403840a431a1efd3b524b50f569fa8602874b09cc4084373963e0d6e1768c2685fb4fec9fb427385f220e2138cad105da2f720dac1ef036a074c32e423b84e63cf211bcc99046e08ec82c407780d605ec0558daf1d1218d490c86190c9601dc138819685d3169c480428785da10b2018c5af00625792120c5a71069089623b8286839f169c42b41c3810a28420c7c981038607fa038c6cd284901b60c78491094501ae03582f30c1e01ae1ad806b00da16643c582ed0f6101ae1ad806b235e073c03887ac839f4ac41b9407186b601ac8d7861480df0afc2e1406d80d616fc1ad406b86e61d040e7806f05d201b4035855507a901ae306941f043638bc309851f0d7e507441d857100d601c417684d10f7901c6268879280d701c40358e8280db1d04112874100da183410d8e2f0c2501b62c787410ebe01b403885cf0a3e370c17e92b11b8a09043e287dd08ce01d217ec35b00820f7a112c75f00da01c411283a505da0bf21d2c75f0f7e0bb411242e986b616ec3eb82ed064501be2c687410ebe01b4038806f05d21f5c293802900ea1e34958846b0fb90ba63a082ed00de16341ad85bb064600a495882418e820bb40fa82e90ebe01b403887ad08ce100c3cc406f8ebe1a1c1d2824108d20bb43c5806f0f5911a6297858d00da01c43eb84690fb911ae23387c510761872120c3a50b1a1d7c036807104821f5c3ee852708d300a403a84670f8a20eca0e43a5874a0f561ea824185da09021eac77d05f21e321d2d41d0a5e1d7c03680710e8609e411282ed0f7e0bf623487c4844b01b403883d4839f1d043af86bf06e60d6c0368071039e0104112823105fa1b6c1d2860d283a186c3a1827905da0f521d2c74106b6010434383a50f661fe43e5806f80da01bc35443df8ed20bec3ce43a5844a1d0434383a500da01bc3c587ad0d521e321d2c6210e810bf610d807100de3984a6b879f257a0f7a112c35b00821d0423582250f0a0bbc3e54225843601bc0388e61044a0bf43c4877b190a17d217ec2fd05f21d9464287ac844b089435f807100d60be41d2879288d711acb17878688d7089417c835b00821e7425d82e90a310f563ca84690f31073e0e782f905de1e320e7c373044a50743a081cf043638bc3af86bf00da01c403586130a4a0f5417686110e8646143ee87c308d60e943e280ad0f791846176835b0ebe1afc036807100d61efc23487c508f2) (ReplayFast.packedGroup 6 0x8cc009934c846708cc009939e846700142e6823306f2169ca154233800a375c2d385b30b5e16c41198b3f27662c0c5cd8d4725a62632119c233000a16cc0098039052211fc2b6955d269908ce00993ee83d300142b68b70800b16cc002823503d216cc00980390fde48120f4c0050b6608d400995c70b66004c3f78038800b169c0028b0303d20c8c120823304462cda119c5a7127e16cc2d78b3f0b622c4c54a85f515b907a62d385af0a9e14120ccd40b09420b94378868b1639001612385a7106a073c0ef823303d2001429782790b4e45d42d385af167e16c49b9819918d209c20ccc5a70aee53341768519033108de14d86fd0e6e1c4c38392932a462672119c5a7106a077c44a81ce83d3169c9ff41df83be169c61e41df83d2077c2d385af167e4b4c11983c527fd08ce2d385b126e507a62d385b31685077e2d39562800b16c42d381df0b62169c07380130009077e14380e6817b326411b82331f3d00c695d811e802700c49588013271900c62f7801383be004c09382a28027077c0098c851be5004e6f991ff03be013c26d801303be013c018858d0b9a07a46e1873d14be173405e425f815618920f4c25f03bd02f657c80bd24c50546306811e806300c46f9408ba502146a018c15103be0aec0278031002611fcaeb808b03d105460a880308577077c98c8030854716bc7c0403183be1fbc6f985b103be00c409085b30b5e004c64295d92bca208ca5482a30c06205c15d82ef1542525455142bb938e27141ca8496854709cc176829b05f20f1c7c58a0083d305cc8ef817683bf0a8c95880130be20bfc15d85910b6216bc15f85bd04921cfc8b981e92316077a15dd2b101690ac612581fa855b4cf40fd42a3a56202d415182ad1d6a004c0d2925100fe021423f85cd0ada12bc0fd42ad87722462151d2b10119034e1df8892811b01042b1401380264ac402085eb0af255bc2b1404780825532009c73d0b1a0a8c41d80d31bae16346f985e700260bc417d8a9f15422a6c0468a9c80270aec00982ad05da01d443b887910e60d3c02342ad907a2104421808d869e0232151c52d04bf137c027425594be04fc87040d381a6091423a819f1be509161e8858d1076138c3b6422f864a49dc048422d87f6236446b88de844b0bec9754223824e08943f780391b82088a112c4fd024e2f4a111c1270a2108660378ccc842f061449442039c9e19f424341278fde080c8f6812683e3238454b4127824e2a140f88202824f049c01784e10edd080e093828f0a5e38f412a802f286e14bc14782550b1a06c49804127845e1cf4093858d1ac214bc2e68dc3042e08b410187ef23d9080e19494510c21049e1478203024e08649f94203805216346b083bb090d049e2e68ce3044a13dc9588203051e00a471e8b81243a13f42708cc308ba2cfc0938a4d19ee088c52a4219845e0bfc01492b1049213dc0f48218845f16346b0855504f2179c11682258fde0892116c28f1b2238f2112c22f23da286210cc4f7256216ec2f882ff0052092419883ef0b821cfc8c587490dd6077c25041e98b760cc42df873f23160bb40f4938f0366254c8be8b5683d32d644aa917d1845077e0ef848908cd077e0d98aa112622c7454341b3883a2c320cad01b00dd0616b118a7e82c7209c17c8842811305f412f80890267193430e4129a5621952093d3d3131a265c4c2816318f5048629387431be502f62f48a5f07c100ee6e789928043008401d824500420bb401080bd024213dc01d806f0e8249843a48485112a14b42c685bb05f2017caba94a913ee32147e0916912b6031c1a3910f0fbe077c03a4121817a00ec010858d00de1d049308749009e0bb40908bd717da2fbc7e080c705f20bcc4f98bc10a5e06849588bfd221e01d4aa9932924e217e2090c02100de1d0433f804f03960bb405e803b097216dc930812905620bcc09384f70241049e037874124c20bb42c687490dd61d1c30281270b0204cca548bff273e14bcaa98075256212842468c0c82670be40a4858d030a0a8ca9d87b9026506160a4858d13ee1f04099c52f07ca554c03a412785f2013c1768127018e01bc3a0804f05da05243a486eb0e8e181493081330f722efc1f281a105b201d46fc8b61249d04ce2c682a3069e27dc1f5862b03b64d2c5da41278b1a01bc3a38605024d04a6010806f0e82013c17680bd007612e42c685b70e8e18149308569053213dc09082ad07da049ea548bff273e18ac0ed934b18024ac49c78c0d2b5a531c4158c068243302460c82a312ed02f601d802100de1d04930812105da144c9b19413069e02f2090c03b004201bc3a092610e920bb46f981b126b64d8ca09918715b23f0403a910f256248c205ed363282645ac8c3403b817a37cc01082ed017a00ec23d847500ea0bec8c3938f10f500ee25c80e503b602f40e580210b6e01bc3a0867f150600ec2e685810ba2004403782ed057e1d1c3308121041e07a403782ed0e7e0bec43c887b08362222090c2fb100502f605e84b901ca03be2708aba807712e42c685b7203200ec2c440bd817a12e4072852119dd02f6010806f0e8219fc25c80e5039616dc05e84832b72086401d40bd80de008425c80e509be0bb427b873f227a0be413989f71402280c664874312b500ee2c3829924ea1012010c4f70136048401082f51572))))) (q (q (q (ReplayFast.packedGroup 6 0x162c41d92fc812f13e40624093802a2e1c0308093002a33e42cf958d018a1104215801519d233e4038858b10761c6466f82ff15fd024e00a950080c300545d68c4101890056a09801500c254ec049932303424b6a049c2dd0189005603084e72a76005411a8c7d018a01c4049957304d21402049c2dd1d99018600a823509ce018463e80930932199a049c071018a4fb406280712ae6025c00a806112ee024c096813902820314220842b046a00542738c7d12ee024c0a28ce1141e33aa0a2c977096a1bd49e9414198c6316c62e86e518a904e60a28092825b01c490780c4812f08d400a84e700c231f44bb809300e203142c58b8902722df404b9573170a1b9441d8b82812f025c0484061812601c4062920f00c22e0c096848b1dda2e12096c0c500e254ec90780611706024c0cd853f09ce13f414484b10402166c3888d01072a04b45298b7c80c3024c0cd853f018a139ca9d93d309fa0a240388201241e07bc6998061093e05041478c5b2ae6122c62e419b818a139ca9d801527a613f414480710402483c5c48ce103de127c3d18ccb078e4b4c301413992ee024ca9d889501520a2200ac015012708d492e4015837225dc03880c50b16005499184410856024ca09883b141e2b42049d413018a4c8c220842b002a06e4038858b10760bb44bb8a0f17b900560dc8977002a024c0cd93d281270054a9d80c50b160bcc62e95572b2d00560dc8093027225dc123801482730314a9d82890b9e51b4a094093818a1104a9d85cf00e226640dc89770b1612c41278dc52aae16d4227847302722b3c894835701263312127c0c512ee01c42c58015049e337441d95a8849f25dc0628357049d06e62e7953b018a13f414481b903964c8c220842b267a111c76894130e021bac0de80450092002c0c684a5049106e69e985cf2a76139c99180c509fa01c42208999051e38f40dc8981074d090606285ad1bce0b746b98b3320d508d699192b1018a4f4c273820105be2ea4003419b9566300c3054145860a2eac9e94071a6460314220845b018a174c2ed8071270614c41e04139818a1104227845503362b3a038c13900e205142919532828b01c40628441028a28a428f83c108b603120a2c2f902733c5454d40718bb6174c062813900e225dc9c18f1480e304e42ed80712a6a067c78a4071827201c48eb813905da2b7c23285948273031409c897709f6031409c897709fa176c2e9938300e207849e9844105be08042ad880f066d04e62ed85d3027249b476b4139827254d45f5413982720a242e985db24da54ea09cc07116a24f4c09c85350a62276c91086fb0e52543c4f84139a7a604e414d8a9a8273167c2ed84d3027212cc29a850e82732b2c1ca8ad108da37b41e18571229901c69e9953b0a5e0a24a9a80c50ba6176c9c18531027201c46438977018a110421581e905da2b7c0fa8f71028a15c412d8ace83d325dc54d84d317d501c606284410856113c22a8acf190e12cc0cd8d5105da1c045ec807117ad066e062844108562b2c80f8acc82731494a9d40c5ab2204e4062851f0a424bea062d3232826031423f953b046204e42e7959124da0a2402082710a0d03169918139018a397c14440c5aa760a1c0f4823512ee504cac88041032a01bc120819b018909063a082870272090417684d5001a2f8a120d591050e07a42c98139159a2b5c725800d159508d6a0981392b22049c144804100de09043a0823505da07d4566924b15950a1e146828703e90a361768075050f504c8c28acf2b2207a42c994a083d34c8cac8801324b904e60f48139282507a6ac88287171a01bc3a086fb099654d42088cff03d2488209cc139050e56445c6806f0e821bec64392b3068e164c3a386052a7611242b894c712ee1db42bf87a282730a1cac88c870966164c09c93d2850f321cac8953b05124c8c009812712ee0d0492e427185b2069c96d8f668483147c4bc423589aa2a6a119c09106f107a60e993d2825308dc111812883bf004cb0441d5887a18d20e7d52b013506061249609273e492c05dc0bb030100162f5856d000a08d40ea8013039e555c9a941cf83aa004c00282350ada073c290943d103d073e0ea8013039e07a411985b1230651bc45394d483ab07a40e78233000a375c2d985af0b62169c2c88b3f276607545788b37152a2abc14f828c83ab169c00282351056215a0e7c235000a15b45b881cf002608cc0028dd70b6616bc2d8859103be075421e843104e206cc1e3824123060bcc5b68c6d05360a32120c1cf0466075421881df046a00142d985b10ada555c1488c1283ab077c0e78013046a00142d9856d03aa555c14895c683ab077c0e78013046616cc2d785b10b220904009918303aa392c5558a2f13ba1334a5e4241a7ae460ca47948c83bf08d4002856d0a4250f40e7801326b5073e002856d046a077c290943d039d07a60f482358b6608dc11a85af0b4e140a11bc013007108d611a85a7000a00a41918a770b4e00a419185cd06f20ba211ac2352632001211ac235000a169c2e682370c0629cc1bc93cc846f169c0028dd7046a16c49d985af167e16cc2c88237152a2c845788d55127d08de25a8dd7046e17344f5837910d908d60028dd70b4e16c49d985af167e16cc2c882f9152a2c8430184b526322bc41ca8515155d08ce2d382331a86) (ReplayFast.packedGroup 6 0x4cba038c01300824cba030c00f0026010459c8015235e1d0493092fb00c20234038860313b24c9c66d85d123ee021401f863d072a2ba2030c00f00262ce40fa843f01422124051852b218200fc2e885550bba2bec23b806115d1028e41680a183ea10fc0098b3913b201f6007852b218220ec01f4071801e173c28f82c51b8620ec2428afb007e453c574403f85fa00fc038807d08d23aba03ec071007e0bf40ad80a100fa0f74a3681ae80fb01f4123803f014201f4265812d02a2034c39894c30145054617e92b124b5034e375803f05fa110421584a505fa00fc16d818d06660bfc050807d099604b45bf80a385da034a03ec071007e0bf405084fd025a110421582db163e4ac492d8b7f29860bfc3988d9d06661bac71f807c814304b42738071007e0bf40ad80150a02294c0518b1915ca0d4473387010d9a054457b916b0141054600a80a3163204b401f807105fa056c273850114a62b9416d89510d1e09244438b06814700fc03882fd02b604b4273850114a60bb46108bf1014630043d18272814700fc17e812d002a028c3d28c0e825b00fc09684fb02a504b61b9803f025a13e40a9412d825a01c417e81a1001e01c401f82fd02a205642a7815b05b60cdc3c183c082b712641cb4159801e06845534151807e0f7c038891502a254fc13991a10c05054617e8071035e0ae206dc5350c0500fe06d803f0fc5036e17582f3154500fe3a9801324b6036c020803f032a0dcc3a980db00820544397807082a3003c02084cb00e224643a68158807f003c0c4815b00e2066c0dc803f090a0b141ad403f8ea6036c02084cb00e207ec0de8045009200fc0d082d902a106e60cd815b0ea6036c020806f0e821bec03881b903f6072c9108d891b06345416985431a6d06e60c4875301b6004c92d859300e211241ea419b8312056c3a980db008201c43978b1e8313003c0ad875301b6010426580711232056424282c50479056e2a7894f01b5056603787410df6245491094b70741054e58d82ed184505162c985bf0e7e1d24375918b0e8e18143a0867f087e4fc42a89245235a129429e85e1091a097c1a540db825a0e940a287ef02a60bb406d41538ea6004c92d91af0e8e181413540db8ea6004c92d81450a5e01c406d800f034a554c28b8bd481b71d4c009925b0fde46bc3a38605028a036ca638d7a81b71d4c009925b0fde46bc3a38605028a531c0a98d8d01b6524a0a9c7ef028a1d4c009925b235e1d1c30294c70fe61d243758071063605248c28d3507c90516093837282834c441d4412d98420bb458c4125814e0492070c3550029034e61084fd184d033e87b8f49070643fa062c1d1053902863d28b0680e301c417693e680e321ec17d8aa2801f29640a2800f0222050400a80e1085601c4034810523ee009c08b80c51cee37c40968e251c223964050849d019e055431640c5828a003c08880710bae47dc2ec811702ee050412c80e10b1a162c49080d30189051600a80e1001e3b041c08a491d7d0386007921d001e01c42ec858d0bae47dc0348259007a054c08e811701c23a1c70281451cd9054e2eb807104b2003c2ec858d1d8e39ec2758dfb0232398c0a2c177198d0386007811d01c1050690e800e81f7097490440e182223872049c3af06d5003e52c85d90b1a15b42c5858f0ae6003c00a80e101f6107c0a0834706d60ebc1cf83bf08da330c7718eeb1c0a0cf42f58093148e147404e806f0e121d0430b86fb0d3a4acc1cc41418f5e0e1c1c28ed8825b3a1c0a08e1081f729641de81450ada162c2c785731c5903860a2800f14b2038471c80fb02123bc207dc015001e0e1477240e1802a16342b6858b0b1e15cc070812d1de2108c1c380fb198504b60708ee5263a04b20a2c00f14b200542c6858f1d820e0c75f83bb06d505062c5858f0281033e21780ce825b16342c5858f002a11741c180fb877e0dac76e400f8bb215b42c5858f0ae6377c07d8db7001e376c211840d019e36cc661812d0959003e6ef80fb001e36dc2c5858f08ba375420a8144801f03ec6ef84091b6e372c0c4805300e2371c08d81151b7a36cc2fb9219001e378a0a2cdd500ae01c46e38a590b1a162c2c783bf09560dac6de8dd102fe0ce46f1800f244e21fc1bf40fb9b9617642c5858f0212040407d8ddb095a36cc0a0c0cf0812330a09cc2cb172d04b60868dca818b00542c781d51b29025e6298c4f0a6a312a049c58d0b16147406e8a4680e316342c594e080c30d3c03083f30d96498436086ef07520564252406182ae056c2528e710751005600a80c50c024c8a00ac015012e335200ac061012e0a24a9a8071002a0bb45f281e927a5005600a84fb018901c600a80711bfd01860308015012e0a2406284fb153625dc1e082f1107a54fc054860280c3025c0498061051254d40f08b750481005604b8061002a2b5c513801515ae0bec45682f318c207141478500812f025c00a8bac812701c4062858b1076504a030c071018a024c27d80610ba2266423b83c080c304b4062809326460b7c27c828900c24f4c23582fb05f2074c3d285a90b162ccc765906b267a24ac57c83e11b5a07947a480450e1e3ea2096c0c501264c8c16f84fb00c21e94567846b088210ac56f81f5159a12341e0812d15a23b2c09c848502a620f209cc07113320312096c0c500e2)) (q (ReplayFast.packedGroup 6 0xd4404c805d00a2132c0c590650b92140c28384e70a9e045408d810920ee3f3c8128fe904c205ec05586250ace01ac20984170d6a0a6c8a68546831709bc0c38059073e132c4cd818b0a0617240fe90ba8317132c1cf836b030e062c27d81e388aa0f020c5c18709960e7c1b583f9002204842834187802a02641c2805d00a201640e9839f06a2005c26581e902aa19ec834899b24164214868907103c6139c0c385070a9e062c841418789ce0dac00a838509f60f046b190811fda061c5ca922720be420a0f1c4cb0449026600a805903a60e7c1a884d70e021ac400b84cb20e6419c1c4899b0856055482e81e30132089628182dd03fd05562ae82950882141a04cc4e71336419c00a805d00a2016413781e3241641fc83780990a0e153c0c5907c813309841b583e30b7613ec1e08d63093a3fac0c386130db2110c206907c802f074c00a835109ae1c0c33187010d620e7c2658099023a005c1128f2104260e4478f836b04de10ac28185c7230a3c4ca288e8c823b292408e90648133074c00a835102aa419404c811d823a042e0828420813300540e98351073e132c00b80990a0e15642ae810b04b105560e9801506a20e7c2658a4906d6005c04c91850a9651441948506802f08a420481d3002a0d441cf84cb03c20264283855d002e419479081e920b6016c02e8115023604247e790251fd23a040aa8076802f132c0e981e1002a0e7c1a8822901320dac26581e11c9e461400b88328133026427d83c08133005404c844f06d607a2114c1d3002a0d441cf84cb03c20894790836b27ca140a112c5030a020054112838504521a3c1b59064845300542e48f0b03d2266c0fe42258b56187c839836b0a0215741e781c103c507a60f48f20840743dc8798461202507a6839838520e90736839823f1f59003e00782028183003c06041c1801e07020e1c00f25c506f6007955c8377003caab41b9801e0f620d7c00f264d066e00795828313003c5944175801e0b120abc00f2609054e0078f8682a3003c1a14145801e0a2a05cc00f017105060079552826b003c2624133801e19ba096c00f04a10486007899e81e7003c0dd40ef801e1622072c889290a220206ac00f22c1033e0078583056d023600785d122fd00ee007803a810f015c90e80e5010e015c046804706ba37ca043c0e5011a011c0678365010d033e00a804701ca0d8c0468c59022a118c11b8457019e37b406a40e9801e1772072c08d00ae011c07280e91be5039603083c081ab0894116408d808e03cc023805701de00e4046848300ae011c0d080d92bae05d452f824513a5023600780470a5a120c74a804700ae072c0308015147e08dc1b1889512b6576441195e3235e10fc8608741007e025433f8e730c06020606393f080af011c00b805701aa039202bc057008e013c00b889500c216ec00a80810ade0232050c95b2bc6530caf2408d83aa08dc2e1874129521d2437587470c0a1abc93083eb0ac2256c41195e3235a1f842a8855707120a84248853d014e0cfa040c00f0072013c2969553034a15fc2ba857d0b02094c653407d800a46bc2ff85be80af011c25d84d1009d005e0238015002e01f425d80e503060d1c0278df326c63a7c12b843d0b864dac3a087470e92498435786050dd61f842a8855707120fcc06984a102fe029c0cb826100ae04ca03ec06123e5005e023804f002e24ec03e4017808e013c00a8081087a01842dd852d1f060d1c11b80170b861d049308cbb007e1d24375808d07e647cc05080d385f6055c11440a18b861d1c30285510a6a189c429408d8c76013a040c015008e013c04081d504ae3cc2040c0610b7602049e783228103011c00a8061046e16ec027852d1f060d1c00b809527762c1200bc603119e08dc5dd85bf0e7e462c3a386af0e824984027843d05f623ec43488ff102a0be414d883104ae23b48b483eb07e605141e583c901960e440e68207002d01f60308f8080e311dc01f4061808e088c02385bb00c200140384061808e01842dd812100e303446f940618446011e038804700c2005403e800f01ba0a4401c9557033a166406b93ad026a4d3203ec061052201f406e85e3002a0184023939f06aa10f406e807d1bae020406b836b1c9631e4046884d18d902366eb845106262da488440818b2616645bd407d802a0184023803f00e200149cf843d11e21b343a4919522722dea038c04700c2003c06e82910072555cad84061ac12011e023806100820054038807d0102023421f8862811b004c02088f7008208c418d82fb232a1d2437587410d7e19fc44981cb10ca23a445d93f1069a129406390c10922123401f88db294e232c68380cb0281020603e80130082018447b8015011a0184038807d0102010471b803f0aaa005421f82fb11ea0254a1c88f2811b01c403e804110c50206020886303aa004c02088f70a620204860803e8103003c67d407d80c20104050801500e2020415685bb011a075403e408d834218cc2bd850680fb003c00a8071232a1d04930808100824bec295807d10763474ad6914f007d02062dd80850102260c2834071811a028c0d2801300e2031c6fc82b107e901c60468071235e1d0433f80a300c201041768b5d188e4fc2051c00f08fe0694aab853103863e1c0428ad52c2649540f28e0e80e301c403040a18026) (q (ReplayFast.packedGroup 6 0x33405b924b06da072c449807f049102de02580b70a4a03b404c85bb026e0bb419181951bfe2baa0c5d0ed007d04de002809905da2bca066c1090132132c06688a705d6003c4a640cd813208aa05bc10901da01bc39f913d0e82086c04c80b7026e164c066818b05d631dc75282e30d3d062e1758c74819b01bc3a083590a86033209bc0b7000a320c05b8099000a01bc3a086fb09964acc175860e816f54bc03787410df6026405b4109821203b403787470c0a0014025960b026e2c14a6381819f1e180a09bc06f0e8e1814076960b0096042400282ed181a531c7c78c0682130424ae58c04821303b4002960b032a4bb2076c09d273e03b403787410df604240e59221013a0264025836d026e098c92b81ae826f02640258ab519720bec0d7888c82130274037874124c20054084803f11e24e7a084c04b0132042444940ed81320274265818081af54bc5fb409d813a0052056cbf505da2baa04ec06f0e8202640fd81cb1b46128c176960e813304dc00a809901ae01bc3a080ad01da062c1768c17230a027460383551b45062e0cf80ed026e327404c40ed81320bec06b806f0e82012c37d92b3068e3e6c00a92b5015a03b443b8e4f10f103b61768098815b026406b806f0e821bec025819f03be02b495982f3068e3e6c1768889002621c2056c1370132035c0378741015a035c037874124c200549cb818b026e026406380ec83bf035c037874124c200549cb818b026e026437d81df018e123c076c2ed180e02740768e7283bf067c06b806f0e82498400a93970b2e062c09b80990e8e1814025832d05da027422494c7110a15549b0419f85f602620c5c09905da026406b806f0e82067c063832d03a6062c727895303be067c06380d7013201bc3a084b3065a00fc39f8597079a078a0efc09901ae01bc3a0819f018e0cb40e9813712b9067e06b806f0e82026409b86fb03be074c0cf809903be074c0c58137263e2574259809903a6035c72789530786026406b806f0e7e165c0f1c2ab0bf5077e02580d700de1d0404c81370316077c37d812283bf1204298808503be55f41db801f068e383c0e58da283bf021424086fb0a62031c19683b7068e4acc04e419f868e4acc4ae418b81ae01bc3a09261002a00fc47881370132012c0028c07181a164c224936082eb47dc3298e0e826f16ec26582150a0d048e910935c81db0d1c6d140ad865a0bb404ec1d312b9026604e809926a5027602581eb0245026609185cf01ae01bc3a086fb0096004c04c809d010a02b4076800d1d2e33d45a040ed809607d4009806f0e8200fc076929d160903b621d8136815b048c02585cf013207d42c980ed01ae048c025809d090a05d404d8195010a173c04c806f0e8200340568e9728be242c57e409d81ae048c009809d01361dfc0ca800d0f3503b601f848b235a005204ec0d70246173c025809903ea50e440d803f0316027417f80ec8317004c037874124c22c14478801482470eec09180d70c06012c298809b2c22004c037860300961d0437d92b3068e3e6c3bf412381ae01bc3a086fb0c06012c95983471f364d4a04ed3ab033d012e091890d0996062c04e82f903c2180c02581748317048c48e8655099624644d08df282471954020806f0e821bec00984cb2442048c32a804100de1d0437d9221039624340fd818b077e02720c5c18b007e1954020806f0e821bec910890d0e7e44f43af8013099645ec178881303be09241768efb2756241490982e505a648044e641df921a1954020806f0e821bec91081cb077e07ea0c5c90d0caa010403787410df648840e581fb0a521bb46f94121890a03a2078c46d007d003e00785bb0a960602007c6550b7216ec2d2800f00de1d0435f93532c124e7c92880bb00e60d641d4400f8316003c0d39352801f003c9ef8046801f04640ef804701e2062c9798429064a16ec28381210776003a0efc0470316142a0cfd439007d062e02381a1230a067c31c818a833f068c124418ba30a06849cf960900de1d049538014830f364c27e8d9a82e70d3c00a40a38b9a15242e8803f030e12540d080a323ee05ca0c3c0a3034205cc8fb91c923ba047c16c822e82e717542e985cf1c1e49540b940a38baa068405181a10b9a07140a2c3190669028e125927102e501fe0d2847f1d6e350403f80a3030e325c02381fb0bf20ac41268144830f01fc6a080a306d63adc0c3850680ff11fc936819f04f25034119807f06320b641c94187835e336c8fb8636823710bc00a411581e60792088c52901d1042629586ec812b01bc3a38605012a531c61f40959c9e0bb4afe82ed012a2ce2055cd6d057e02ac04a8d6e8157077c6b640998a6211f4074406b87560eb40744017802a074c1a884d70e06198c0358213041e097438086b107220e2c1cf80170d86132c05585030a0e15640848a4906d63be404c803f28aa2d1c15f8d74821341947908111020a3f3c08b8fe9204a103c12f40ab802a074c1a884d70e021ac4035839108560e2c00b84410156419479081051fd2103c1fe40ab802a074c1a884d70e021ac40358391085611041c5801714920ff404cc40b1e4d01ae0e98015073e0d442658099070a061c03580ab0b924fa4832855d03c60daa055c4cb03a600541cf8351030e01ac00885070aba416c1b583f9024101ae0c381d3002a) (ReplayFast.packedGroup 6 0x12e6f9804100de1cfc89e802f007200a40048013024e393c116938b098e0bb407288828083021c017c02900ce0bb403a8067004a004c0048029007200bc025806100a646bc3a38605298e00940098009005200e401780410096019c02982fb05da015c0ed81cb097218ac09380ff18ca005418d8bf9235e1d2437587410d7e19fc1188a39069a43040bf848d007e01f443588d127e2032c1a794f480fb17441ed8c19055206e2029c2ed024e0c6c62882fb05da16ec00a8cd1267244ec14282750e7e1d248c586eb094212940bf81970c9e191c10e86150616014c1a587b480cf00940098009005200e4017804b00c216ec093831b064607d4033843b0b861d043a3874924c2181437594c70f562a5c2cc8015235a154499c84a50a6e0a140bf86210c2a1aec323819701a60c7c955849a80cf00a4004804b0b7600e40938323002600bc0308b050f0201f2030cd35024e2eec2df87490dd61d1c302860306360bb417d8e7500ea1f441f2404b858e004c4ad83410012010427b95e2808300bc00980250082012c03082190e7e08e4537913d00ce527c5354067a64a14d44ff838d13c9012e020806700122254222879a8083019c009802f007200240128041024e22548f9804b26b90106a71806104321d1c39f86e7231602ac0568041013227a45ed8a78815b29c453a89e723ea2802055c0ab05de3124a888c4c815708643a386e729c60104aee82ef016d019e009802f005200e418d802500c2019a04cca070276275a033c2190e921bac3a3860501320bb403a806708760bec05d80ab0f9a02b205dcb630faa02ea055c7470c0a50140558bf6817708643a486eb0e8e181437380ad01760f9473a40bba80a02de09d8c50815b0f9462140998b7608643a38605013102ae3a386050aa20a9429c87fc809745b46a481f0808301048b689ec805f004c0258553005e012c03787470c0a47cca63935c809700e416c804a813701bc3a386050b76026619186030aa2531ca96404b8052012c0ea80148097004c014802f0072026401f814900de1d24375831b0492012c04d826f094a02860c6833681373a64037404b813609241768c510096302204cc013005200bc0048099004209fc1e040998132578c4ad916d2bc9026623c8895009e076c0ee94b480cf582c5d38550805f00e40048127002600bc6f9404b887601bc39f913d0e821d7c93082b323024eac77d8645240100e601c80090446195201cc013281e00e403787470c0a18fc01c806f0e8e181451594c7192100a6025802900ce0256009855280cf00a4009807f1455012e01480478026256a020c5331a4500a600480410052012c023935c809747c404d4047a0c64d4c020c0090052010403f940f00fe0d04ac04041808246bc3a38605004a011ca63891c808f4c94b174041801200a4ae7809a801f003c07b8008801f11d42e8800924da002402791af0e8e181400985bb001e07dc51180870b6e0282007c00904aa013a004c041001e158a000c191235e1d1c330800f05f60bc41848693251e194430e805500a2000400481d9041d010600780410c060bb461c4041804a01040258099008e019c8d7873f227a004c00785bb01560bb461d809500e902ae8d7873f227a003c2dd832303ea0256b0280950155019e00781a500fe019ca97851725a9026600780132851019e0078c3918764c944fe404b8026003ca9c80250082012c00781cf071e39fa025c041007201bc3a38605001e32bca638cb08083011c025872f0081012e007954c802708dc03787470c0a004c033804b05d60bcc21a940e80cf04a42f9404b8e7a004c11b85f30042503c11b806f0e8e1814009869b00960bb4a028ac0809750145e64041801e5822012c00f0082256402082d700960014012849d0b76005406881d512be001401280410b861d1c3a486050dd60bb43b9896305f215442ab84a50942124429e82f30249012e0a48041004a16ec00a8087087e01bc3a387490c0a1bac176877303ee257c17983e48083012c02085bb1f7207dc4af9561002625048d787470c0a531c3f7923a8097003c49b4041801e24dc76a8005004a1274b0089411002010402789092182076c0ee82d5007d010676a8801112a2422012d561004a07d4484892700fe0da2012d56105da242416b807f00e9003e05b8583009606fc033806f0e821bec04c800f1126072c091400f815a072c0668041016e003c02580250c0602dc007804b004a3242020c06700de1d0437d80412a920052056c06700de1d0437d80ad008102de26580470132035c449800f01b2037405d800f0132035c44980b700de1d0437d8fc7068e4acc5c7860281bb012c06b809911261c8c00740d7816e01bc3a086fb001e072c26b83470eda4d4a05dc06f0e821bec26b8347001e488405b83a1065a3aa49ac40b7813207ec020806f0e821bec0e580ad89ae0d4400a4041815a02ec020806f0e821bec04c81fb0396488406b40ad8176012c05b80a30082003c04c802501ba04d40fd81cb28ca02b206ec00f016e012c04c80bb004a120c265854103f502de04c880501321ba204ece73007d003e007806785222e3402581bb01b9003e04c84cb00de1d0437d9261021202dc04e80ed0582019c1b682af001e2a82076c09d0177026405d40cd813207ea05bc10900de1d0437d80990096)))) (q (q (ReplayFast.packedGroup 6 0x1962e8803e8083223c020403d824e036a015c5df005500e615380c0805b02940164025804a049c1914025808e009401f80cb019e01fc0fa8039091600a47e185251bfe034a012c025011a0252012c54f073e01dc01e8f8f004900f6032803d01d901de04a806501da011c0698539007b00f400a406580ee011c0448065024e032c06782f105d60c8c04580d300fe07d404f90ed03ea02640738a1c813f14e42cd9185013212348bb408b80fe07d404484b9013e01f41e8918518be02643b6808b06c20c1c1108086813f0c8c04a807f07c6027c35f9261002a35a41a783a907e601cc06381a12459027e39486ef07c607d40558d6907c9022e225801480cb049c01f852f008e0c8c03281f50196033c051814080ef095c03b8323008e07d4032803f0362391a03bc10901160bac044406580721fbc01440398dca0254032889501fe00e2032c0ed0dca025404482f1015200e201ec0470aa21ca435f83511ee200a45a981cb007a132c03b808b0a76019203bc30301110196b0180ea807b46742af8726803b24ec25c81b117d202e40eb401b8252292409b813b09f61574034921d002a47dc00d801d007a03e42208065188a52ec9b88d2f03524a6406183171312188c4a5816280cb292409b813b09f6157490e8069003603e422081ff004e47dc00a84fd00ca01dc06280fb251a041408b810b27d24b4481a90db211e3e847fa81ad027a027c1ba81ed02f6038c314410b88824e7c08582771f5e0d54656410b94c6247c1aa907481f703ec00a40c588820ddc062899501f710bc9cf40c586ee518499b905c80ef00542a7807706ee0314219842f122256b41df86b30241031683d91152156436c7d981c701f501de4d2891b13160d542178fae80cb292409b813b09f6157490e8069003603e40bc84fd026e04ec27d855d14924874034801b01f2061c1df844100ca56cc03b810b032101de51d8d4503a209dc35b905a80cb13f409b813b09f61574524921d00d2006c07c81ff00ca13f409b813b09f61574524921d00d2006c01e80f9030e0efc22081ff004e47dc00a80c50c5e047452289e3146628547c681ef069e041408b8de91fa63e547f8902d13960a040648076823b0054524819d03de37a413b896f18e20d3c82740c5893a292409b813b09f6157490e8069003603e422081ff002a13f41aa948d00d200f48fb921d149201640ca92dd0e06198c08e894d018a277a08ec13d0239065602c81ef036a001c99f908b1fa63e540828117137a0a047f884bd2059061e2208069003607fc00a818702f2042c0d9894d032210e46b28b9f1fc2290a0c8cd31146e3f845c941798882042c0bc4187a3ee005490e8a49030e042c489898713220d547d7410b82163e320c3d21d00cb4a3408284210366019483d908509d2414a07cc1ff23ee005427e80590856172408c810708b2114c22d8191000e03e40d9946b03de08145c98ba106aa431207cc00701f251ac1bb840281f313f4094854f032a2ebc0c38d451b56112c07c82ff065e32b20cac1951476353c5cc95ad03a23f9c2254195a72e0d541da419183fe005427e81290a9e001c0c88195135e26944c58c8f1345065600a946b06ee431c7d290f1220209840e39208832306cc48989871322269c1aa84e921e105e6561894c828b433c806846121a504ee295855d027504de09b8068827748744b2413789f6157416e85ad0b96041c08c801b03fa532c19b932c826b40ec2e4904682534ed4093c0cf024b04240664123824613ec0664123824613ec084412389f6033a090c1cd21a90426065828f038a4fcc0938503257a0c6207fc2f1011103de176803a80030004ac240ed80024bfa04bc001012d0396000957e81bb000426c40db800225ea06bc0011409034e0008b3e81a3000449040cf80022f4a066c0011069032e00088568177000421640b78002087a056c001295902ae00087a68137000460d409980022c4a04ac00115e1022e0008ac681130004557408780022a5203ec001160501e60008a7a80df0004629406d800235da033c0011b5101860008bfa80af0004627405380022d92027c0011815012e00087d8808f00045a640418002227a01dc00112c100e60008850805f000449f4029800201e2012c001169a036c19140218a5a0d7c0bc400587a200fa000c0010fde00140e44013814e0222007c00f14d60a0c50b400f84ee09ec65a400984ee2de2002c009000a3e3c0004005973a001401090210012013c00781dd0002148400285b71a59003e004804f0002148400284c10116013c2e780210b76393c0ed80cf0cf100260068000800b002400a8087000a0754000805709c2004c007871f007e4dac86085528027004c00484f704d1004e00085210b9e003c0908df2801f13dc1e080098002015c004801323c2003a009c243170100260438009034e00140a2400f97020002004c0010a42015c00a85bb05c213842e7921d007500060178009000201047278020800300bc00480010fca00bc000800f008d0006004802f000216ec0fb803f008200bc014824900264e3c04d82ed1c9e06cc60c916d18390006000802f00121f940008009004a03dc027402584aa00ba000c095007e012c020806f0e921bac39f913d056600bc01c831b005200946f982311c9e0afc12493ab1df63a3c036826d0001) (q (ReplayFast.packedGroup 6 0x36000860100ae3ab400083c100e20eac01d800d072e014a038c071001b0cdc90e83c100d20a4c2988a9102ea0034280407180020f0402b8337052614c40388ead072e2662038c3c10076018e03880a5004900fe012803e8007006409f80031e0603e4031407d8002169c9c685ec80f3419c83280f91e3d01d60708c7e8077068401d40678b3616740d9403b8076019c04383c080cf056419b82930077068489f402180021804010915700021804010807d0782000401d806700420dac30081f505be01d4094807915ea2c1424690f680f3000427d8129007618040fa8075088210ac03f807880ef167403b407f80020b7c30081f5004201d4220842b00fe2b8ca4186ef094a1574050407f800204a430081f505be0084220842b078a45a4a2786cb0c061b7c933808915e601fc4e040898a3e0cec80f407d800200ec033802100ea1104215892d126224bc49b91690d961b7c03e84fb1ec624e203ec00100ce24bc30081f505be01f44af403b8042019c2b8871c8043000401d802103420b7c19b854f02b20a4a01dc0010042056401d815b14a6578a01dc00100421c640ac8a4b14a6577a010c03b0042012c9aa40878c02000201dc00100ea11042158df3010e015c01d80890362095cab881f500e2022c58a8a0f0365022e00084410856022c093884b025e2aa2044c0010076015c0108075088210ac5858b3116722874044403b8002015c6f9802100ea00ec5858b351672180400081f505be01fa01dc00100ae021c6f98075088210ac27e81b104ae2c444278b3d169655c40fa85a1091a01c401d86d30daa49843af86f102963b3a045c4890b42036c96490b0810f00046f9802100ea019c4208af515f606c412b957103ea01c4a6e812680f32c2c5988b3919e601da010c001010e0384220842b004237cc75195710c0654940324021800218040fa82df010e038403c812900ea01c41d5802121ed021e0008079010e022630081f4810f00040338129160a01d457a82df1e6201fe000844108564b6c113818d05fe3af203cc00105be18040fa807900fa019c9b1407d8002110421580e11d0a1bbc4dd40798002019c03a844108562c4458083c501c2513c301800d0996140203bc48d028501d63d2800080df038407d8e850d59019e235800080c304a42804057a76a0002029d5711be500960128202809f1564226404b89f20002023c1ef02b9002613d8008807b00f40238f4f01ce442a023c0e301f23d4201ed1091e9a03ac883402f852e252c4b58144805302cc000402596be03e40c3401d89060072010c48909162c5200ec5090003033c000801d005212040cd80cc803b0334085800102c6009404c8025005e009400081630042019c00e80dd05da07d404380c52a15009600081630042007406e8125007a022403a809b00de03140568aff012e37fc17c852500f100860128000803b04941e0803d0b6e0004023893b06c64874010801d07a60d12010c2d9064a00041b1803d127616dc0b181470042012c03390ff21ee03e47a4404b800a062404e4047824a141a01ec0cd0212141201dc0db08310096002808a8003033400080250052066c24280ca8003032c00085cd0052054c066400185da0334067807f0002031c02781a11d720184025806f00ea033c0d08149007a0c6c0618173026e02340bb807307521b0436186f30e620f92000c0f7019e033403f82ed000201d4037803b0176039404d91891d9d00ee066803d0a9e0bb40378001008e141c067807f00ea028c01e889500c2014c01d80d280a7030c0b98a8107e601dc36782991d41011e066803d019e01fc176804b00ea00040a4831b01a2225403080c302e60fcc36592610c0a1bbc1f2403b8a72166c8bb848b031500be1768046805300ec05b80cd019e47fc04a8029037a3e3c04680d300a6015c06a84890812030401d807d26a200bc0cc8086812b015c06a840901821734029809500fa4d44a6781210a5e493407640d580761cf404c40c18076058c060809985da0262060c0c10e86036406a809d09ba54c206ac0c1019e015c24180d9034205c40958126818302dc01d4057819e0334029810b03e9014e176803b819a033c060812900ae00a406592bd01a612d4299812900ae47fc02986f500750306067810b0a4a065c03080cf033a03540608525033a069c0948057029201d418d804b034a1bc439583e4834f01d4061804e834b01d4292819d009e1b240b9819f818632ea0cec7430195065e29280d5011a032a0cac46b0b5249bc0c8c57d0b5202448e984f4830f43fc80a846121f505ee1b58e1b0756113491e82dd064a26620aec1b30926367a06bc0d71fb501de03b815c82f3439407c90e682c746149f280ca828f297c49d414381b6400a010c5e9004104de245817329fd049e062940a82430234074411d811a06f2085c07f0195041687c80f92201035e78280f91fb9022e04580f080f3035c03c40d181da074c01280d0815b0314645406d800a022c2004067815a019c244806c81ff4144075867a802b0e2400a40fb8722005207cc383002903ae1c2801480b7016c00a405d80ba0052073c3870029038e1c0801481b70ddc00a40c588660052061c4390029030622f84868157117c1f040a588be050a04fc45f028d00fe237803e811b11e401f408b88ea00fa03bc3d7007d) (ReplayFast.packedGroup 6 0x10ac03793628007032c03f8002804b00b403c40239f4603e47d2401f802203e47d183b1001f0ecc07440038196022c001800f003e07b41e081a1004600a48808f4b073e009407c83af21f100a60f6895f00a600ac29c8183068e057a012cfab134e3252011c1ed019600241e080a3073e068455e83250116062421590bb02d626040fe81c11702064c0d584bf0786021c5d3826709ca0d1c1d783eb017a1b2c93086af0dde03ec25084a500ba016c0bf8f6d0c6214347d3401f8012032c00785010aba0c94001808b031210ac1dd802900f2009485d816b130207f40e08193003e008c055802d006a3d0c7a281eb0a1a1c6c8a08eee806b03e410590c6805b3d0410590c4804b032c0078003011614041dd802900f21574359805302be3d0487b90c521e243e42a2802d01b612444c7400f8012032c0838189027e0b442c081d48007017c02080cb243a022ca6c800f01fa040c0238045004a000c01a40478012062490e832500ce0452020c009099601040238067861a04fc16740478196003c08180fd004a00ea020c0090996032c0c4921d064a022ca6c85010aba0454022800f020603f40128003008204fc0a681f701c21fa2012c0452575003e0048189243a0c9400780f303fa04fc166400f80121cb41be400980ce048c00480cb0402041c0eb80fd031a022c0f68007011e00940238077011a070c0f0800e808f032c2158f0501ae081c10480950aba06e2012c08f00ce048c00480cb00fe08040038ee1020603f4083818d011607b4094802502de01dc7ef804700e9023e213808f0012032c03f8ee1020603f40838067025204d40ed8f3f20223f645e39036811f032c03f818d00123b8408180fd020e022c0b78025804a0ebc0144067819601fc065808f01ce14040d0818b0012075c057929901ea02fc07784db097642ec05a895f00a6019c01581db0e4d039e00480f5011e04dc065808b015e012c1b8933d0be2068485d81db02f102be04780090402061c19292990265023e0048107019501a604681c2809b01a41e04009801200ec102812301960f040268069823247dc0899320809b0c94005c15303790026005803b040a00241e0804d121207b41928149046214ac3d181c306d61acc7a0806902da1cec7d140699e820c940a4873b023e05447d1404d840a00ec0058009078207b4192806903c224ac0e1808d03da0134012816102ca047a034c205001600241e08201015d0026004803b090a002c088400f8252023a004c03b00160c9403e8009034204d4100800702a6076c85c800f2185002601d800b04020c940a98007026a032c21580d302d242ec0d881ad0a0213840f7800903d6006686380f92189002e065803b02260464034801923ee002a047c135011d037e04580ca810f037cacc4075819610ac40e8855151e01d45464077800e021c065842b0a0204a4073881d02720384107821303ea2a1c03b8a968427038406487e711d6217c43786d301b61674a51420f951e032443340e783de1e6c17980e6840b0634065417982f23cfa009c0f900264312101cf091e923cdc7a18321082a052a007c00f1236033c13e895e81bf0e7429c8cbe811f001c51e808f036102e605c80de819706640654111864a04420fdc3e9218d07de87290c5064240e20f4c0890e9604820d9c11b018a56b2073c0210192056a071c1b301c607ac07c81e880bf07b402f83c081c7038c0738f3a83673ce486a80eb21ad028e294852d0a0100be0d280e10365003617680a280130034004401b801a00ba000c01b000105ee0bd8000832b065400041f3801a5862087c00d021d064600681910001003e006800e80bf003402f4185801a06120f8c00d042d07b627e800083d708ec00041e986ce00020f1c00d07ed06a600681a880f7003403d41df801a0dea0eec001001a30aa0edc00d128507660068aec83af003415a41d5937200020e7c00d09fd073600681f28393003418041c7801a15320e2c00d2c1106fe006940e837b003432a41b9a7d20002020c00d008106d60068622836700345d941b1801a27ba0d6c00d0dfd069e006896e834b00345aa41a1801a0a520cec00d2865066e0068b7683333ac400041979dda00020c6c45b0001062e2e28000831316b400041878b5200020bac00d128905760068ca482b7003444c4159801a2f020a7c00d1141052e006894c828f003455a4145801a31ca0a1c00d113904fe0068314826f00341884135801a0c5a097c00d158104ae0068ac4824f00344944125801a2afa090c00d1591042e0068bce821300344b940f7801a226a076c00d196903960068a7e81bb00345b940d5801a2de2069c00d052d0346006896c819f00344b840cd8b920002065c5cb0001030600689bc8177003450a40b7801a285a059c00d143502b60068a0a814b003443840a3801a2d3a050c00d153102760068bca813700345e8409985ba000204bc00d2ac1025627094d8811711640004089801a2824aaf40879f1a000203fc453000101c6000842b0b9204d463780f92071018ea7b800080a70034a8a403b801a4d4a010d39f001b000416f803b001a0b5c010400d8002110400680570076014c08c832500c613ec295828f044e0eec18c880b0206053c4c085192ac9018e0008441001a12ac01d83c12ae20eac031400da27e0032029c03b1be5))) (q (ReplayFast.packedGroup 6 0x5495280050a4a173c01086fb24c2133c2b2802f018607d40a0803a805f00141f580208037001409280150242008430180e125661bec394801b268604aa00dc603024604bc0ce801a805b0194034401b800a0494093802101c24acc37c86c7096650d401140158242006c016812f0016048c00a812a805b0494015c1270002002c0728f770e1a18245ed80a0803707b4095804b025e015c2a784e70016006a011c00b01c900560028097003a0a0c072859f04f60304010804b002a03840f486a50301006e04b801d03d2006c59e8a9301622ab4000829f0bc9006e141801a803b2d2c14181208037049c09780198c162eac0724015926e0a0c092401186b253fa002c0570016022c0028011093a013c00e81d701d1001600e8011026a058c1ff8407000a3bd401e81c7018a12247af911b01f2448a008c011002a0722008c135001e007400c8011080d006600a804f001e007409a8019065603a200acee70075004677a803c801b048c00081e28013259c072400385e60032000c00b002a14e4019853f002a002c273800909ce00042808011001e000c00e80628007005400580032c5605d2001c00b0002139c2808059001e177c01194d9003608242ae80028047139c00580010a02147c0c78059001e157407f401b80b24cec09a803d005e428c07590a6801339fc0cd40018a72008c00d85df0a7214fc00a800b0012008c000813509ce252409e81db09923d3c0ff802c800300044af40238012002c00a853f0a72139c011802b00021402015c1cb03da2ee452481828047002c00a853f0a72177c01181ed01aa2ee41b7813516c60c0c01840238012002c00a853f00460024005801509ce177c01580dd027a13240ff81352ace00c2015c009001600542ef81d3027a139c26481ff026a07a40184009805614e429f8015001648742ef95e11a7a07b40f084e72676003c2648e0722c604d401e8f2d001200ba019c1ed2bc100ae00580150a7e14e427380330a022ee41b78183149200aa019c00109ce080401540319e9e00b62748f2a80573c742748f22804727245d840158046005429c812b0a7e180c012c1ed024a0acc2cd84e70bbe049c0f88025018213240ff81350112028458e800f0d1a427c3738a6101d604ec795402583da0acc2738231267e20840e881e101b603e4075814b001e058c8299075298a07fa011c0150a7e14e417583050566139c2ef860324ae3a7c0de81bb03ea4b04031808d0402249c2458135214100561798023002a4b4c04b4015801e008c2658539078600540108163003a052c1ff83cd068e019496e8025037e070c0d340158332003c01184b10a7e0f140a5801509d2129c37c802b25b900561e2814b0786066400784b10536166c00a84ef0e1a182421282bc802b132c0f780e125ba1c0438186b10d0a00541f380c327e2069c08482d703760342015c16300530384010402781c212c408d856a804b1be438192370d0a020403640238a720bcc0e281ed003f0bb404d401b83da257a001c0e3000500661618002802717f4001400f819a000a003c123001e065400c80070026054c0d4401982460f04009c003001e04340cb8c4528a20772007c12300260f040d18003009603340918013022e05541b580e3078212a402b924901320c6401e9363001e05cc07081d8801f108400d800e8027000c0668a57002601ac001810d0202026408b804b019a006402b8135007a077c01781b503d206940648fb48037046c88a84c3223500660018099022e004c091804b019a061c0d18153034202d418c80e3007a077c03d802f036628d2009c1910005003e18e814a801702640014009803a101a003c327104637cc001800b0012001c0b1808b1c76001406c801d013206b409a81710202006a005c08b026238ea004c003011638ec2bc80990169001e17a8163011638ec00295e301a6052c244800704f62422003c16302960314871400380ae032c0c6800b084e002c0d48003019600a4025808b0246001c78b807129b2408c0d0820b2061001e0018009019600a4025808b00160c940918189001e004c0038d1f00aa06841e090bb1e6e0e7c7a481e129b24024053825d02fe08c47a08f05006e18c477e83b10259004e014800900063d2c55e84f303f2012c005812303420f0479b839f1e92029c130817f0c3618640098f1f036e07840f28efd0462009c3184013873e032c004808b064a062408780331dfa0ebc04183b10172393401f400f8006002406580290096022c00583250246062400984f3001e494c7b580b90092068403c80350049003e06580290006048c02580130116047c00780d729b2068402140138196022c0038209034242eca6c8018801f000c09181a100060024065802905920174028804b0116048c1e0839f02f604140bc817d04da186c30c8e290046007c0db81fa801704fc065802b001e03f400180090052012c03f8149064a048c0c4826502ae2af4005807102f201e40d0820300260b9c863400b819600a4001808b00960c94005836a8057000c00480cb0052012c045832502460624081813f04ca328401c817b07821214078809f007d003e00180cb0096022c007816f0126000c01481230782121401f400f8006048c1e080290056059c192800e805700c4014c0030246032c02680030096158c06f80590196) (q (ReplayFast.packedGroup 5 0x24179800900060014091801e800b00040f940038a9e000c2808007037a00140a980850fd9001600482fb05da0292001c005038a008400480030a9e03841b5809703a6002c06981e120b609ec00b80ac8017002c00482ed02b1002e00281c50006008402b80e10012002c04b81d31d0201cc1f880c705f6001c7c7800d0bb605dc07b8b4503990036002800b038a000c010805701c2002404b81d309ae1c0436187e70e523e3c2ab826f1d0201cc17d82ed04b248740f380e902162d14a2a808d029d002e516800380020024001800b01da003c00382fb1d66050a005c0010012048c008800b035e0be405b400b8002002417d815a80070f04000800302460572001c0050042030c00281c5004200040048123019e05140e9801705f654640f0802d02b50006005800100060024176809c80030004006926d0023004c048400d800200ec44a81ed08fe0f02005c2f300110006005807d12b62424000800b2bb1000600482f90012000c00082b30bbe06b2000c001053607bc82b8bab05f202ec0f680b2800700140108009001a002c001400d8012004407084e70996140400a800d0002168c14d84b10eae4fac0a591d10332003c1e1841e802b04a402992d3078e0e6c01686268023002414d80268013002404b400d8df64b72004c057001a00240e2400d802a4e2400581ed009600540068a93151e07a4305400d83da06fc00a8305009600640f14009837a00240df800d00360044054803a802300142b8801080370014008801524ae3a7c0a985708023003400a801b0c063a7c0dd801103e9006e29a92b324f2464a008c01505060034a938005002a0bac959860324ae04740a9848b00422a740618010801b001401480570012132c00e8553000a002c582800d0186065c0fa400d801e00340a981e9026a3b4a006c005001e0dac0d090d6801304a40049389002900260058005037a003400a812300124fac3ab87590df6498437b8f7715fa03849598603003607d40dd8e9e8037001457e8015033e0bdc08e884a802b015c00a80c1003604940f6812b024e09ec025812f0242470c395865f004a008c1084025802a030400d812503da04ac093804b025e09ec09091c30e56197c01281cb0dee003c0698059040e13b4005860306de03fa012c0150182049c00d812503da04ac13d804b041a008e00581848037001400d81270042038400a80c1039e135c37d87290246181c095401b899604bc01580610241005602b8121002a07b4093804b025e04ac05084b700450056090801b002a048c097800b004a039200ac0050036173c0928021002a0d640a3815300750056092812b0036) (ReplayFast.packedGroup 0 0x6012c00081e28007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35780 : (runProg 6 (evenMask 217) (s35780,get4 s35780 0) p35780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h84 h90 h93 h100 h103 h104 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s35780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4905 u84 84) u90 90),(R (R Z7275 u99 99) u111 111),(R u1 Z3 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5231 u93 93),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2185,(R Z5543 u93 93),Z2185,Z2185⟩,⟨Z3328,Z6070,Z3328,Z3328⟩⟩,⟨⟨Z291,(R Z4974 u93 93),(R Z7553 u101 101),Z291⟩,⟨Z1199,(R (R Z5315 u90 90) u100 100),Z1199,Z1199⟩,⟨(R u126 Z2391 126),Z5611,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3568,Z6370,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z578 76),Z5054,(R (R (R Z7753 u28 28) u99 99) u119 119),(R u76 Z578 76)⟩,⟨Z1554,(R Z5379 u90 90),Z1554,Z1554⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z5706 u100 100),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3782,Z6732,Z3782,Z3782⟩⟩,⟨⟨(R u7 Z716 7),(R Z5138 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,(R Z5445 u100 100),Z1820,Z1820⟩,⟨(R u121 Z2960 121),Z5827,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4203,Z6924,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4925 u100 100),Z7400,(R u65 Z32 65)⟩,⟨Z1047,(R Z5248 u100 100),Z1047,Z1047⟩,⟨(R (R Z2237 u99 99) u111 111),(R Z5560 u93 93),(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨Z3384,Z6172,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z337 7),Z4990,(R Z7602 u111 111),(R u7 Z337 7)⟩,⟨(R u57 Z1250 57),(R (R Z5331 u90 90) u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5631,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3642,(R Z6456 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z594 76),(R Z5071 u84 84),(R (R (R Z7822 u99 99) u101 101) u119 119),(R u76 Z594 76)⟩,⟨Z1614,(R Z5395 u90 90),Z1614,Z1614⟩,⟨(R u126 Z2803 126),Z5738,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3823,Z6798,Z3823,Z3823⟩⟩,⟨⟨(R u76 Z796 76),(R Z5172 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1931,Z5475,Z1931,Z1931⟩,⟨(R u57 Z3032 57),Z5847,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4297 u90 90),Z6988,(R Z4297 u90 90),(R Z4297 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4942 u90 90),(R Z7461 u99 99),(R u65 Z65 65)⟩,⟨(R Z1099 u54 54),Z5277,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2264 u12 12),(R Z5577 u93 93),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3445,Z6240,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z428 65),Z5010,(R (R Z7672 u99 99) u119 119),(R u65 Z428 65)⟩,⟨Z1372,(R Z5347 u90 90),Z1372,Z1372⟩,⟨(R u121 Z2544 121),(R Z5661 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3675,(R (R Z6542 u28 28) u99 99),Z3675,Z3675⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5087 u84 84) u90 90),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1694 65),(R Z5411 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2838,Z5772,Z2838,Z2838⟩,⟨Z3859,(R Z6840 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z851 65),(R Z5197 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),(R Z5510 u93 93),(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z5976,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4385 u93 93),(R Z7061 u99 99),(R Z4385 u93 93),(R Z4385 u93 93)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4958,Z7518,(R Z163 u12 12)⟩,⟨(R u7 Z1139 7),Z5297,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2310,(R Z5593 u100 100),Z2310,Z2310⟩,⟨Z3512,Z6308,Z3512,Z3512⟩⟩,⟨⟨Z493,Z5029,(R Z7719 u101 101),Z493⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5363 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u116 Z2602 116),(R Z5683 u100 100),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3737,(R (R Z6632 u99 99) u101 101),Z3737,Z3737⟩⟩,⟨⟨Z682,(R (R Z5113 u84 84) u93 93),Z682,Z682⟩,⟨Z1746,(R Z5427 u93 93),Z1746,Z1746⟩,⟨(R u57 Z2940 57),Z5794,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4055,Z6884,Z4055,Z4055⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5215,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2131,(R (R Z5526 u93 93) u100 100),Z2131,Z2131⟩,⟨Z3231,(R Z6020 u111 111),Z3231,Z3231⟩,⟨(R Z4423 u100 100),(R Z7145 u99 99),(R Z4423 u100 100),(R Z4423 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4910 u84 84),Z7303,(R u1 Z10 1)⟩,⟨Z976,(R Z5235 u100 100),Z976,Z976⟩,⟨Z2189,(R Z5548 u93 93),Z2189,Z2189⟩,⟨Z3339,(R Z6100 u119 119),Z3339,Z3339⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4978 u93 93),(R Z7578 u28 28),(R (R Z295 u69 69) u72 72)⟩,⟨Z1205,(R Z5319 u90 90),Z1205,Z1205⟩,⟨Z2402,Z5616,Z2402,Z2402⟩,⟨Z3574,(R Z6392 u111 111),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5059 u84 84) u93 93),Z7772,(R u76 Z582 76)⟩,⟨Z1574,(R Z5383 u90 90),Z1574,Z1574⟩,⟨Z2719,Z5712,Z2719,Z2719⟩,⟨Z3787,(R Z6754 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u7 Z723 7),(R Z5151 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5450 u100 100),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u121 Z2964 121),Z5832,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4251,Z6938,Z4251,Z4251⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4929,Z7412,(R u1 Z36 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5254 u100 100),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z2241 u99 99) u111 111),(R Z5564 u93 93),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3390,Z6184,Z3390,Z3390⟩⟩,⟨⟨Z387,(R Z4994 u100 100),(R (R Z7612 u99 99) u101 101),Z387⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5335 u90 90) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u104 Z2495 104),Z5636,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3649,Z6480,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5075 u84 84) u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1638,(R Z5399 u90 90),Z1638,Z1638⟩,⟨(R u126 Z2812 126),Z5748,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3827,(R Z6808 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5182 u84 84),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5487,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z5852,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4307 u90 90),(R (R Z6998 u28 28) u111 111),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4946 u90 90),(R (R Z7471 u99 99) u111 111),(R u65 Z69 65)⟩,⟨Z1108,Z5283,Z1108,Z1108⟩,⟨Z2269,(R Z5581 u93 93),Z2269,Z2269⟩,⟨Z3470,(R Z6256 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z459,Z5014,(R Z7693 u28 28),Z459⟩,⟨Z1384,(R Z5351 u90 90),Z1384,Z1384⟩,⟨(R u121 Z2551 121),(R Z5667 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3710,(R Z6556 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z652,(R Z5098 u84 84),Z652,Z652⟩,⟨Z1713,(R Z5415 u90 90),Z1713,Z1713⟩,⟨(R Z2849 u39 39),Z5779,(R Z2849 u39 39),(R Z2849 u39 39)⟩,⟨Z3863,(R (R Z6845 u28 28) u111 111),Z3863,Z3863⟩⟩,⟨⟨Z859,(R Z5201 u90 90),Z859,Z859⟩,⟨(R u57 Z2091 57),(R Z5514 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u116 Z3117 116),Z5988,(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R Z4395 u93 93),(R Z7075 u99 99),(R Z4395 u93 93),(R Z4395 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),Z4962,(R Z7527 u28 28),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R u7 Z1146 7),Z5303,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5597 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,Z6318,Z3521,Z3521⟩⟩,⟨⟨(R Z518 u12 12),Z5036,(R (R Z7735 u28 28) u101 101),(R Z518 u12 12)⟩,⟨(R Z1473 u61 61),(R Z5367 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2632,(R Z5688 u100 100),Z2632,Z2632⟩,⟨Z3756,(R (R Z6652 u99 99) u119 119),Z3756,Z3756⟩⟩,⟨⟨Z689,(R Z5117 u84 84),Z689,Z689⟩,⟨Z1758,Z5432,Z1758,Z1758⟩,⟨(R u57 Z2947 57),Z5800,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4099,Z6888,Z4099,Z4099⟩⟩,⟨⟨Z917,Z5219,Z917,Z917⟩,⟨Z2151,(R (R Z5530 u93 93) u100 100),Z2151,Z2151⟩,⟨(R (R Z3235 u61 61) u64 64),Z6032,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,⟨Z4431,Z7207,Z4431,Z4431⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4914 u84 84),(R Z7353 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z5239,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2200,(R Z5552 u93 93),Z2200,Z2200⟩,⟨Z3353,Z6114,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z303 7),Z4982,(R Z7588 u28 28),(R u7 Z303 7)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5323 u90 90),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2411,Z5621,Z2411,Z2411⟩,⟨Z3591,(R Z6410 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z586 76),(R Z5063 u84 84),(R Z7791 u111 111),(R u76 Z586 76)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R Z5387 u90 90),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5717,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3803,Z6779,Z3803,Z3803⟩⟩,⟨⟨Z773,(R Z5159 u84 84),Z773,Z773⟩,⟨(R (R Z1844 u40 40) u52 52),Z5462,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z3018,Z5837,Z3018,Z3018⟩,⟨(R (R Z4267 u90 90) u100 100),Z6955,(R (R Z4267 u90 90) u100 100),(R (R Z4267 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4933,(R Z7434 u28 28),(R u1 Z40 1)⟩,⟨Z1076,Z5261,Z1076,Z1076⟩,⟨Z2245,(R Z5568 u93 93),Z2245,Z2245⟩,⟨Z3417,Z6204,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z401 1),(R Z5000 u100 100),(R Z7619 u101 101),(R u1 Z401 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5339 u90 90) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2509 57),Z5640,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3658,Z6500,Z3658,Z3658⟩⟩,⟨⟨Z615,(R (R Z5079 u84 84) u90 90),Z615,Z615⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5403 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2818 126),Z5755,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3831,Z6814,Z3831,Z3831⟩⟩,⟨⟨(R u1 Z823 1),(R Z5187 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1965 104),Z5495,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z3056 121),Z5956,(R u121 Z3056 121),(R u121 Z3056 121)⟩,⟨(R Z4315 u93 93),(R (R Z7016 u99 99) u101 101),(R Z4315 u93 93),(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4950 u90 90),(R Z7494 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,Z5288,Z1121,Z1121⟩,⟨(R u76 Z2275 76),(R Z5585 u93 93),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3491,(R Z6272 u101 101),Z3491,Z3491⟩⟩,⟨⟨(R u76 Z467 76),Z5018,Z7701,(R u76 Z467 76)⟩,⟨Z1390,(R (R Z5355 u90 90) u100 100),Z1390,Z1390⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5671 u100 100),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3716,(R Z6580 u101 101),Z3716,Z3716⟩⟩,⟨⟨Z657,(R (R Z5105 u84 84) u93 93),Z657,Z657⟩,⟨Z1724,(R (R Z5419 u93 93) u100 100),Z1724,Z1724⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z5783,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨Z3875,Z6852,Z3875,Z3875⟩⟩,⟨⟨Z877,(R Z5205 u90 90),Z877,Z877⟩,⟨(R u121 Z2115 121),(R Z5518 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z5998,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4405 u93 93),(R Z7097 u28 28),(R Z4405 u93 93),(R Z4405 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4966 u93 93),Z7535,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1184,Z5307,Z1184,Z1184⟩,⟨(R Z2346 u101 101),Z5602,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3528,(R Z6348 u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z529 76),Z5041,(R (R Z7741 u28 28) u99 99),(R u76 Z529 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5371 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2638 u52 52),(R Z5692 u100 100),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3760,(R Z6690 u111 111),Z3760,Z3760⟩⟩,⟨⟨(R Z701 u94 94),(R Z5122 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1762 u100 100),Z5436,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2951 121),Z5809,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4127 u84 84) u90 90),Z6892,(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨Z938,(R (R Z5223 u93 93) u100 100),Z938,Z938⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5534 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3261 u111 111) u119 119) u128 128),Z6046,(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R (R Z3261 u111 111) u119 119) u128 128)⟩,⟨Z4555,Z7219,Z4555,Z4555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4921 u90 90),(R (R Z7359 u28 28) u111 111),(R u65 Z21 65)⟩,⟨Z1032,Z5243,Z1032,Z1032⟩,⟨Z2210,(R Z5556 u93 93),Z2210,Z2210⟩,⟨Z3373,(R Z6132 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z314 7),Z4986,(R Z7593 u28 28),(R u7 Z314 7)⟩,⟨Z1235,(R (R Z5327 u90 90) u93 93),Z1235,Z1235⟩,⟨(R Z2426 u39 39),Z5625,(R Z2426 u39 39),(R Z2426 u39 39)⟩,⟨Z3613,(R Z6428 u101 101),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z590 76),(R Z5067 u84 84),(R (R Z7802 u99 99) u119 119),(R u76 Z590 76)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),(R Z5391 u90 90),(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,⟨(R (R Z2766 u101 101) u119 119),Z5730,(R (R Z2766 u101 101) u119 119),(R (R Z2766 u101 101) u119 119)⟩,⟨Z3809,(R Z6786 u99 99),Z3809,Z3809⟩⟩,⟨⟨(R Z780 u12 12),(R Z5167 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1894 u39 39),Z5468,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u57 Z3022 57),Z5843,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4283 u90 90),(R Z6965 u101 101),(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4938 u90 90) u93 93),(R Z7445 u28 28),(R u1 Z45 1)⟩,⟨(R u30 Z1081 30),Z5270,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2253,(R Z5573 u93 93),Z2253,Z2253⟩,⟨Z3427,(R Z6222 u111 111),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z421 65),Z5004,(R Z7643 u28 28),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z5343 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2535 121),Z5648,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,(R Z6524 u111 111),Z3668,Z3668⟩⟩,⟨⟨Z623,(R (R Z5083 u84 84) u90 90),Z623,Z623⟩,⟨(R u1 Z1663 1),(R Z5407 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2830,Z5765,Z2830,Z2830⟩,⟨Z3837,Z6831,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z843 65),(R Z5193 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5503,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u121 Z3060 121),Z5964,(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R (R Z4373 u93 93) u100 100),Z7055,(R (R Z4373 u93 93) u100 100),(R (R Z4373 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨Z141,(R Z4954 u100 100),(R Z7512 u28 28),Z141⟩,⟨(R Z1128 u94 94),Z5292,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u76 Z2284 76),(R Z5589 u100 100),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3505,Z6294,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z479 76),Z5022,(R (R Z7712 u99 99) u101 101),(R u76 Z479 76)⟩,⟨(R u76 Z1426 76),(R (R Z5359 u90 90) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u116 Z2589 116),(R Z5678 u100 100),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3727,(R Z6602 u99 99),Z3727,Z3727⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z5109 u84 84) u93 93),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1729,(R Z5423 u93 93),Z1729,Z1729⟩,⟨(R u116 (R u104 Z2916 104) 116),Z5788,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,⟨Z3883,(R (R Z6866 u99 99) u111 111),Z3883,Z3883⟩⟩,⟨⟨Z889,Z5209,Z889,Z889⟩,⟨(R u121 Z2123 121),(R (R Z5522 u93 93) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),(R Z6008 u101 101),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R Z4413 u93 93),(R Z7128 u28 28),(R Z4413 u93 93),(R Z4413 u93 93)⟩⟩⟩,⟨⟨⟨Z269,(R Z4970 u93 93),(R (R Z7546 u99 99) u101 101),Z269⟩,⟨Z1194,Z5311,Z1194,Z1194⟩,⟨(R u126 Z2384 126),Z5607,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3546,Z6360,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z574 76),Z5050,(R (R Z7747 u28 28) u119 119),(R u76 Z574 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5375 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u116 Z2694 116),(R Z5701 u100 100),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3775,Z6715,Z3775,Z3775⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5128 u84 84) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1787 u39 39),Z5440,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 Z2956 121),Z5817,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4183 u84 84),Z6897,(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩,⟨⟨Z958,(R Z5227 u93 93),Z958,Z958⟩,⟨Z2173,(R Z5539 u93 93),Z2173,Z2173⟩,⟨Z3322,Z6060,Z3322,Z3322⟩,⟨Z4691,(R Z7258 u99 99),Z4691,Z4691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4907 u84 84) u93 93),(R Z7297 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5232 u93 93),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2186,(R Z5544 u93 93),Z2186,Z2186⟩,⟨Z3333,(R Z6080 u101 101),Z3333,Z3333⟩⟩,⟨⟨Z292,(R Z4975 u93 93),(R Z7561 u111 111),Z292⟩,⟨Z1200,(R Z5316 u90 90),Z1200,Z1200⟩,⟨(R u126 Z2393 126),Z5613,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3569,(R Z6376 u99 99),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z579 76),Z5056,(R (R Z7755 u28 28) u101 101),(R u76 Z579 76)⟩,⟨Z1557,(R Z5380 u90 90),Z1557,Z1557⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z5707 u100 100),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3783,Z6733,Z3783,Z3783⟩⟩,⟨⟨(R u7 Z719 7),(R Z5142 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R Z5446 u100 100),Z1822,Z1822⟩,⟨(R u121 Z2961 121),Z5828,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4211,(R Z6925 u99 99),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4926,(R Z7401 u28 28),(R u65 Z33 65)⟩,⟨Z1049,(R Z5249 u100 100),Z1049,Z1049⟩,⟨(R Z2238 u111 111),(R Z5561 u93 93),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3385,Z6176,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z339 7),(R Z4991 u100 100),(R Z7605 u99 99),(R u7 Z339 7)⟩,⟨(R u57 Z1251 57),(R (R Z5332 u90 90) u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5632,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3644,Z6460,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z595 76),(R Z5072 u84 84),(R (R Z7827 u99 99) u111 111),(R u76 Z595 76)⟩,⟨(R u30 Z1620 30),(R Z5396 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 Z2806 126),Z5741,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3824,(R Z6799 u99 99),Z3824,Z3824⟩⟩,⟨⟨(R u76 Z797 76),(R Z5173 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5476,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3033 57),Z5848,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4299 u90 90),(R Z6993 u28 28),(R Z4299 u90 90),(R Z4299 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4943 u90 90),Z7464,(R u65 Z66 65)⟩,⟨Z1103,Z5278,Z1103,Z1103⟩,⟨(R Z2265 u12 12),(R Z5578 u93 93),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3446,Z6244,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z431 65),Z5011,(R Z7688 u28 28),(R u65 Z431 65)⟩,⟨Z1373,(R Z5348 u90 90),Z1373,Z1373⟩,⟨(R u121 Z2547 121),(R Z5663 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,(R (R Z6544 u28 28) u99 99),Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z5088 u84 84) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u65 Z1695 65),(R Z5412 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2840,Z5773,Z2840,Z2840⟩,⟨Z3860,(R (R Z6841 u28 28) u99 99),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z853 65),(R Z5198 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2083,(R Z5511 u93 93),Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5980,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4387 u93 93),Z7064,(R Z4387 u93 93),(R Z4387 u93 93)⟩⟩⟩,⟨⟨⟨Z164,Z4959,(R Z7522 u28 28),Z164⟩,⟨(R u7 Z1141 7),Z5298,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5594 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3515,(R Z6310 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z509,Z5031,(R Z7727 u111 111),Z509⟩,⟨(R u30 Z1449 30),(R Z5364 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2605,(R Z5684 u100 100),Z2605,Z2605⟩,⟨Z3738,(R Z6638 u99 99),Z3738,Z3738⟩⟩,⟨⟨Z683,(R (R Z5114 u84 84) u93 93),Z683,Z683⟩,⟨Z1755,(R Z5428 u93 93),Z1755,Z1755⟩,⟨(R u57 Z2941 57),Z5795,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4057 u90 90),Z6885,(R Z4057 u90 90),(R Z4057 u90 90)⟩⟩,⟨⟨(R Z913 u84 84),Z5216,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2136,(R (R Z5527 u93 93) u100 100),Z2136,Z2136⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6026 u119 119),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨Z4425,(R Z7149 u111 111),Z4425,Z4425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4911 u84 84),(R Z7322 u28 28),(R u1 Z12 1)⟩,⟨Z982,Z5236,Z982,Z982⟩,⟨Z2194,(R Z5549 u93 93),Z2194,Z2194⟩,⟨Z3341,Z6104,Z3341,Z3341⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4979 u100 100),Z7580,(R (R Z296 u69 69) u72 72)⟩,⟨Z1206,(R Z5320 u90 90),Z1206,Z1206⟩,⟨Z2404,Z5617,Z2404,Z2404⟩,⟨Z3575,(R Z6400 u119 119),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z583 76),(R Z5060 u84 84),(R Z7778 u99 99),(R u76 Z583 76)⟩,⟨Z1577,(R Z5384 u90 90),Z1577,Z1577⟩,⟨Z2731,Z5714,Z2731,Z2731⟩,⟨Z3789,Z6764,Z3789,Z3789⟩⟩,⟨⟨(R u7 Z725 7),(R Z5152 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z5452 u100 100),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5833,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4255 u90 90),(R Z6939 u99 99),(R Z4255 u90 90),(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4930,(R Z7413 u28 28),(R u1 Z37 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z5256 u100 100),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨Z2242,(R Z5565 u93 93),Z2242,Z2242⟩,⟨Z3412,Z6188,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z389 1),(R Z4995 u100 100),(R Z7614 u99 99),(R u1 Z389 1)⟩,⟨(R u30 Z1293 30),(R (R Z5336 u90 90) u93 93),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u104 Z2498 104),Z5637,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3651,(R Z6484 u111 111),Z3651,Z3651⟩⟩,⟨⟨Z599,(R (R (R Z5076 u84 84) u90 90) u100 100),Z599,Z599⟩,⟨Z1640,(R Z5400 u90 90),Z1640,Z1640⟩,⟨(R u126 Z2813 126),Z5752,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3828,Z6809,Z3828,Z3828⟩⟩,⟨⟨Z811,(R Z5183 u84 84),Z811,Z811⟩,⟨(R u104 Z1961 104),Z5492,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z3047 121),Z5856,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4309 u90 90),(R (R Z7000 u28 28) u119 119),(R Z4309 u90 90),(R Z4309 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4947 u90 90),(R Z7483 u111 111),(R u65 Z70 65)⟩,⟨Z1114,Z5284,Z1114,Z1114⟩,⟨Z2271,(R Z5582 u93 93),Z2271,Z2271⟩,⟨Z3471,Z6260,Z3471,Z3471⟩⟩,⟨⟨Z460,Z5015,(R (R Z7694 u28 28) u111 111),Z460⟩,⟨Z1386,(R (R Z5352 u90 90) u100 100),Z1386,Z1386⟩,⟨Z2560,(R Z5668 u100 100),Z2560,Z2560⟩,⟨Z3712,(R (R Z6560 u28 28) u111 111),Z3712,Z3712⟩⟩,⟨⟨Z653,(R Z5101 u84 84),Z653,Z653⟩,⟨Z1714,(R Z5416 u90 90),Z1714,Z1714⟩,⟨(R Z2850 u39 39),Z5780,(R Z2850 u39 39),(R Z2850 u39 39)⟩,⟨Z3864,(R (R Z6847 u28 28) u119 119),Z3864,Z3864⟩⟩,⟨⟨Z864,(R Z5202 u90 90),Z864,Z864⟩,⟨(R u57 Z2093 57),(R Z5515 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3120 u128 128),(R Z5990 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R Z4399 u93 93),Z7078,(R Z4399 u93 93),(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4963,(R (R Z7528 u28 28) u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z5304,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2321 u61 61),Z5598,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3522,(R Z6328 u101 101),Z3522,Z3522⟩⟩,⟨⟨Z519,Z5037,(R Z7737 u28 28),Z519⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5368 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2634 u52 52),(R Z5689 u100 100),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3757,(R Z6658 u101 101),Z3757,Z3757⟩⟩,⟨⟨Z693,(R Z5118 u84 84),Z693,Z693⟩,⟨(R Z1759 u100 100),Z5433,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5802,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4121 u84 84),Z6889,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩,⟨⟨Z919,Z5220,Z919,Z919⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5531 u93 93) u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3258 u111 111) u119 119) u128 128),Z6036,(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R (R Z3258 u111 111) u119 119) u128 128)⟩,⟨Z4435,(R Z7208 u99 99),Z4435,Z4435⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4915 u84 84),(R Z7354 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5240,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2204,(R Z5553 u93 93),Z2204,Z2204⟩,⟨Z3355,Z6116,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z304 7),Z4983,(R Z7589 u28 28),(R u7 Z304 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z5324 u90 90),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2413,Z5622,Z2413,Z2413⟩,⟨Z3609,(R Z6412 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u76 Z587 76),(R Z5064 u84 84),(R (R Z7797 u99 99) u101 101),(R u76 Z587 76)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z5388 u90 90),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5723,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3805,Z6780,Z3805,Z3805⟩⟩,⟨⟨Z774,(R Z5160 u84 84),Z774,Z774⟩,⟨Z1876,Z5464,Z1876,Z1876⟩,⟨(R u57 Z3019 57),Z5838,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4271 u90 90),(R Z6961 u28 28),(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4935,(R Z7437 u99 99),(R u1 Z41 1)⟩,⟨Z1077,Z5262,Z1077,Z1077⟩,⟨Z2247,(R Z5569 u93 93),Z2247,Z2247⟩,⟨Z3422,(R Z6208 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z402 1),(R Z5001 u100 100),(R Z7633 u28 28),(R u1 Z402 1)⟩,⟨Z1341,(R (R Z5340 u90 90) u100 100),Z1341,Z1341⟩,⟨(R u57 Z2512 57),Z5642,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3661,(R Z6508 u99 99),Z3661,Z3661⟩⟩,⟨⟨Z618,(R (R Z5080 u84 84) u90 90),Z618,Z618⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5404 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2826,Z5759,Z2826,Z2826⟩,⟨Z3832,(R Z6819 u28 28),Z3832,Z3832⟩⟩,⟨⟨(R u1 Z825 1),(R Z5188 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1966 104),Z5498,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3057 121),Z5958,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨Z4347,(R Z7018 u99 99),Z4347,Z4347⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4951 u90 90),Z7497,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u94 94),Z5289,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u76 Z2278 76),(R Z5586 u93 93),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3498,Z6280,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z470 76),Z5019,(R Z7702 u111 111),(R u76 Z470 76)⟩,⟨Z1391,(R (R Z5356 u90 90) u100 100),Z1391,Z1391⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5672 u100 100),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3718,Z6588,Z3718,Z3718⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z5106 u84 84) u93 93),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1725,(R Z5420 u93 93),Z1725,Z1725⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5784,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3880,(R Z6856 u99 99),Z3880,Z3880⟩⟩,⟨⟨Z879,(R Z5206 u90 90),Z879,Z879⟩,⟨(R u121 Z2117 121),(R Z5519 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),Z6000,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4407 u93 93),Z7099,(R Z4407 u93 93),(R Z4407 u93 93)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4967 u93 93) u100 100),(R Z7539 u99 99),Z247⟩,⟨Z1187,Z5308,Z1187,Z1187⟩,⟨(R u126 Z2377 126),Z5603,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3530,Z6352,Z3530,Z3530⟩⟩,⟨⟨Z535,Z5043,(R (R Z7742 u28 28) u101 101),Z535⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5372 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u116 Z2643 116),(R Z5696 u100 100),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3761,(R Z6700 u119 119),Z3761,Z3761⟩⟩,⟨⟨(R Z702 u94 94),(R Z5123 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1764 u100 100),Z5437,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2952 121),Z5810,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4133 u84 84) u93 93),Z6893,(R (R Z4133 u84 84) u93 93),(R (R Z4133 u84 84) u93 93)⟩⟩,⟨⟨Z940,(R Z5224 u93 93),Z940,Z940⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5535 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3318,Z6048,Z3318,Z3318⟩,⟨Z4633,(R Z7241 u99 99),Z4633,Z4633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4922,Z7366,(R u65 Z22 65)⟩,⟨Z1038,Z5244,Z1038,Z1038⟩,⟨Z2212,(R Z5557 u93 93),Z2212,Z2212⟩,⟨Z3375,Z6136,Z3375,Z3375⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4987,(R (R Z7594 u28 28) u111 111),(R (R u7 Z317 7) u39 39)⟩,⟨(R u57 Z1239 57),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2427 u39 39),Z5626,(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3616,(R Z6440 u111 111),Z3616,Z3616⟩⟩,⟨⟨(R u76 Z591 76),(R Z5068 u84 84),(R Z7812 u111 111),(R u76 Z591 76)⟩,⟨Z1606,(R Z5392 u90 90),Z1606,Z1606⟩,⟨(R Z2770 u101 101),Z5731,(R Z2770 u101 101),(R Z2770 u101 101)⟩,⟨Z3818,Z6789,Z3818,Z3818⟩⟩,⟨⟨(R Z781 u12 12),(R Z5168 u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1895 u39 39),Z5471,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u57 Z3029 57),Z5844,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4289 u90 90),(R Z6972 u28 28),(R Z4289 u90 90),(R Z4289 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4939 u90 90),(R (R Z7446 u28 28) u99 99),(R u65 Z62 65)⟩,⟨Z1082,Z5272,Z1082,Z1082⟩,⟨Z2254,(R Z5574 u93 93),Z2254,Z2254⟩,⟨Z3430,(R Z6224 u111 111),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z422 65),Z5006,(R (R Z7649 u28 28) u111 111),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5344 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2538 121),Z5649,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3670,(R Z6532 u119 119),Z3670,Z3670⟩⟩,⟨⟨Z625,(R (R Z5084 u84 84) u90 90),Z625,Z625⟩,⟨(R u1 Z1666 1),(R Z5408 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2832,Z5766,Z2832,Z2832⟩,⟨Z3840,(R Z6832 u99 99),Z3840,Z3840⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5194 u90 90) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5505,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z3071,Z5968,Z3071,Z3071⟩,⟨(R (R Z4375 u93 93) u100 100),Z7057,(R (R Z4375 u93 93) u100 100),(R (R Z4375 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨Z157,Z4955,Z7514,Z157⟩,⟨(R u7 Z1132 7),Z5293,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2287 76),(R Z5590 u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3506,Z6296,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z481 76),Z5023,(R Z7714 u99 99),(R u76 Z481 76)⟩,⟨Z1427,(R (R Z5360 u90 90) u100 100),Z1427,Z1427⟩,⟨(R u116 Z2590 116),(R Z5679 u100 100),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3729,Z6614,Z3729,Z3729⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z5110 u84 84) u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1734,(R Z5424 u93 93),Z1734,Z1734⟩,⟨(R u116 Z2917 116),Z5790,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨Z3884,(R (R Z6868 u99 99) u119 119),Z3884,Z3884⟩⟩,⟨⟨Z897,(R Z5210 u100 100),Z897,Z897⟩,⟨(R u121 Z2125 121),(R (R Z5523 u93 93) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3207 126),Z6014,(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R Z4415 u93 93),(R Z7129 u28 28),(R Z4415 u93 93),(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨Z270,(R Z4971 u93 93),(R Z7548 u99 99),Z270⟩,⟨Z1195,Z5312,Z1195,Z1195⟩,⟨(R u126 Z2386 126),Z5608,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,(R Z6362 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z575 76),Z5051,(R (R (R Z7748 u28 28) u99 99) u101 101),(R u76 Z575 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5376 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u116 Z2697 116),(R Z5702 u100 100),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3776,Z6716,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5132 u84 84) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1788 u39 39),Z5442,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 Z2957 121),Z5819,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4191 u90 90),(R Z6898 u111 111),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5228 u93 93),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2177,(R Z5540 u93 93),Z2177,Z2177⟩,⟨Z3323,(R Z6062 u28 28),Z3323,Z3323⟩,⟨Z4713,Z7261,Z4713,Z4713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4908 u84 84),Z7299,(R u1 Z6 1)⟩,⟨Z971,(R Z5233 u93 93),Z971,Z971⟩,⟨Z2187,(R Z5546 u93 93),Z2187,Z2187⟩,⟨Z3335,Z6086,Z3335,Z3335⟩⟩,⟨⟨Z293,(R Z4976 u93 93),(R Z7563 u119 119),Z293⟩,⟨Z1201,(R Z5317 u90 90),Z1201,Z1201⟩,⟨(R u126 Z2394 126),Z5614,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3570,(R Z6380 u101 101),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5057 u84 84) u90 90),(R (R (R Z7767 u28 28) u111 111) u119 119),(R u76 Z580 76)⟩,⟨Z1560,(R Z5381 u90 90),Z1560,Z1560⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z5709,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3784,(R Z6738 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z720 7),(R Z5146 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,(R Z5447 u100 100),Z1827,Z1827⟩,⟨(R u121 Z2962 121),Z5829,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4231,Z6928,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4927,Z7403,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1056,(R Z5251 u100 100),Z1056,Z1056⟩,⟨(R Z2239 u99 99),(R Z5562 u93 93),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3386,Z6178,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z340 7),(R Z4992 u100 100),(R Z7606 u101 101),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R (R Z5333 u90 90) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5633,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3645,(R Z6468 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5073 u84 84) u90 90),(R (R Z7829 u99 99) u119 119),(R u76 Z596 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5397 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2807 126),Z5742,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3825,Z6802,Z3825,Z3825⟩⟩,⟨⟨Z800,(R Z5178 u84 84),Z800,Z800⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5479,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3034 57),Z5850,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4303 u90 90),(R (R Z6994 u28 28) u99 99),(R Z4303 u90 90),(R Z4303 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4944 u90 90),(R (R Z7468 u99 99) u101 101),(R u65 Z67 65)⟩,⟨Z1105,Z5279,Z1105,Z1105⟩,⟨(R Z2266 u12 12),(R Z5579 u93 93),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3447,Z6248,Z3447,Z3447⟩⟩,⟨⟨Z436,Z5012,(R Z7689 u28 28),Z436⟩,⟨Z1375,(R Z5349 u90 90),Z1375,Z1375⟩,⟨(R u121 Z2548 121),(R Z5664 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,(R (R Z6548 u28 28) u101 101),Z3707,Z3707⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5089 u84 84),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R Z1706 u99 99) u101 101),(R Z5413 u90 90),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,⟨Z2843,Z5774,Z2843,Z2843⟩,⟨Z3861,(R (R Z6842 u28 28) u101 101),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z854 65),(R Z5199 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2086 57),(R Z5512 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3105 116),Z5984,(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R Z4391 u93 93),(R Z7072 u28 28),(R Z4391 u93 93),(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4960,(R Z7523 u28 28),(R Z165 u12 12)⟩,⟨(R u7 Z1143 7),Z5301,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5595 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3517,(R Z6312 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z514 u12 12),Z5034,(R Z7733 u28 28),(R Z514 u12 12)⟩,⟨(R u30 Z1450 30),(R Z5365 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2611,(R Z5685 u100 100),Z2611,Z2611⟩,⟨Z3739,(R (R Z6642 u99 99) u111 111),Z3739,Z3739⟩⟩,⟨⟨Z685,(R (R Z5115 u84 84) u100 100),Z685,Z685⟩,⟨Z1756,(R Z5429 u93 93),Z1756,Z1756⟩,⟨(R u57 Z2945 57),Z5796,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4059 u90 90),Z6886,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5217,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2138,(R (R Z5528 u93 93) u100 100),Z2138,Z2138⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6028 u119 119),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨Z4427,(R Z7195 u99 99),Z4427,Z4427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4912 u84 84),Z7344,(R u1 Z13 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5237,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2196,(R Z5550 u93 93),Z2196,Z2196⟩,⟨Z3351,Z6108,Z3351,Z3351⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4980,(R Z7581 u99 99),(R (R Z297 u69 69) u72 72)⟩,⟨Z1207,(R Z5321 u90 90),Z1207,Z1207⟩,⟨Z2407,Z5618,Z2407,Z2407⟩,⟨Z3577,Z6404,Z3577,Z3577⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5061 u84 84) u100 100),(R (R Z7779 u99 99) u111 111),(R u76 Z584 76)⟩,⟨Z1578,(R Z5385 u90 90),Z1578,Z1578⟩,⟨Z2735,Z5715,Z2735,Z2735⟩,⟨Z3792,(R Z6769 u28 28),Z3792,Z3792⟩⟩,⟨⟨Z758,(R Z5155 u84 84),Z758,Z758⟩,⟨(R Z1842 u52 52),(R Z5453 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5834,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4259 u90 90) u93 93),Z6942,(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4931,Z7415,(R u1 Z38 1)⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z5257 u100 100),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z2243,(R Z5566 u93 93),Z2243,Z2243⟩,⟨Z3413,(R Z6196 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z392 1),(R Z4997 u100 100),(R (R Z7615 u99 99) u111 111),(R u1 Z392 1)⟩,⟨(R u30 Z1294 30),(R (R Z5337 u90 90) u93 93),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2503 u111 111) u128 128),Z5638,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3653,(R Z6492 u119 119),Z3653,Z3653⟩⟩,⟨⟨Z606,(R (R Z5077 u84 84) u90 90),Z606,Z606⟩,⟨Z1649,(R Z5401 u90 90),Z1649,Z1649⟩,⟨(R u126 Z2815 126),Z5753,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3829,Z6810,Z3829,Z3829⟩⟩,⟨⟨(R u1 Z814 1),(R Z5184 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1962 104),Z5493,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z3048 121),Z5868,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4311 u90 90),(R Z7009 u99 99),(R Z4311 u90 90),(R Z4311 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4948 u90 90),(R Z7491 u28 28),(R u65 Z71 65)⟩,⟨Z1115,Z5285,Z1115,Z1115⟩,⟨(R u76 Z2272 76),(R Z5583 u93 93),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3472,Z6264,Z3472,Z3472⟩⟩,⟨⟨(R Z461 u12 12),Z5016,(R (R Z7696 u28 28) u119 119),(R Z461 u12 12)⟩,⟨Z1388,(R (R Z5353 u90 90) u100 100),Z1388,Z1388⟩,⟨Z2570,(R Z5669 u100 100),Z2570,Z2570⟩,⟨Z3713,(R (R Z6568 u28 28) u119 119),Z3713,Z3713⟩⟩,⟨⟨Z654,(R (R Z5102 u84 84) u93 93),Z654,Z654⟩,⟨Z1720,(R Z5417 u90 90),Z1720,Z1720⟩,⟨(R Z2851 u39 39),Z5781,(R Z2851 u39 39),(R Z2851 u39 39)⟩,⟨Z3866,Z6848,Z3866,Z3866⟩⟩,⟨⟨Z866,(R Z5203 u90 90),Z866,Z866⟩,⟨(R u57 Z2095 57),(R Z5516 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z5992 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R Z4401 u93 93),(R Z7085 u28 28),(R Z4401 u93 93),(R Z4401 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4964,(R (R Z7530 u28 28) u119 119),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5305,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2342 u101 101) u111 111),Z5599,(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨Z3524,Z6334,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z522 76),Z5038,(R (R Z7738 u28 28) u111 111),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5369 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2635 u52 52),(R Z5690 u100 100),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3758,(R (R Z6664 u101 101) u111 111),Z3758,Z3758⟩⟩,⟨⟨Z696,(R Z5120 u84 84),Z696,Z696⟩,⟨(R Z1760 u100 100),Z5434,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2949 121),Z5805,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4123 u84 84),Z6890,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨Z922,Z5221,Z922,Z922⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5532 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3259 u119 119) u128 128),Z6040,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,⟨Z4531,Z7211,Z4531,Z4531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4917 u84 84),(R (R Z7355 u28 28) u99 99),(R u1 Z17 1)⟩,⟨Z1023,Z5241,Z1023,Z1023⟩,⟨Z2207,(R Z5554 u93 93),Z2207,Z2207⟩,⟨Z3359,Z6120,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z305 7),Z4984,(R (R Z7590 u28 28) u99 99),(R u7 Z305 7)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R Z5325 u90 90),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨Z2417,Z5623,Z2417,Z2417⟩,⟨Z3610,Z6416,Z3610,Z3610⟩⟩,⟨⟨(R u76 Z588 76),(R Z5065 u84 84),(R Z7799 u99 99),(R u76 Z588 76)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),(R Z5389 u90 90),(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5728,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3806,Z6782,Z3806,Z3806⟩⟩,⟨⟨Z778,(R Z5162 u84 84),Z778,Z778⟩,⟨Z1879,Z5466,Z1879,Z1879⟩,⟨(R u57 Z3020 57),Z5841,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4275 u90 90),Z6963,(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4936,Z7440,(R u1 Z42 1)⟩,⟨(R u30 Z1078 30),Z5266,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2248,(R Z5570 u93 93),Z2248,Z2248⟩,⟨Z3424,(R Z6212 u101 101),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z415 65),Z5002,(R Z7636 u99 99),(R u65 Z415 65)⟩,⟨Z1355,(R Z5341 u90 90),Z1355,Z1355⟩,⟨(R u57 Z2518 57),Z5644,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,(R Z6512 u101 101),Z3663,Z3663⟩⟩,⟨⟨Z620,(R (R Z5081 u84 84) u90 90),Z620,Z620⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5405 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2827,Z5761,Z2827,Z2827⟩,⟨Z3833,(R Z6822 u99 99),Z3833,Z3833⟩⟩,⟨⟨(R u1 Z827 1),(R Z5189 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1969,Z5501,Z1969,Z1969⟩,⟨(R u121 Z3058 121),Z5960,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨Z4365,Z7045,Z4365,Z4365⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4952 u93 93),(R Z7502 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u94 94),Z5290,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2280,(R Z5587 u100 100),Z2280,Z2280⟩,⟨Z3500,(R Z6284 u111 111),Z3500,Z3500⟩⟩,⟨⟨Z473,Z5020,(R Z7705 u99 99),Z473⟩,⟨Z1392,(R (R Z5357 u90 90) u100 100),Z1392,Z1392⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5673 u100 100),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3719,(R Z6592 u111 111),Z3719,Z3719⟩⟩,⟨⟨Z663,(R (R Z5107 u84 84) u93 93),Z663,Z663⟩,⟨Z1726,(R Z5421 u93 93),Z1726,Z1726⟩,⟨(R (R (R Z2901 u40 40) u52 52) u54 54),Z5785,(R (R (R Z2901 u40 40) u52 52) u54 54),(R (R (R Z2901 u40 40) u52 52) u54 54)⟩,⟨Z3881,(R (R Z6863 u99 99) u101 101),Z3881,Z3881⟩⟩,⟨⟨Z882,(R Z5207 u90 90),Z882,Z882⟩,⟨(R u121 Z2119 121),(R Z5520 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),(R Z6002 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R Z4409 u93 93),(R Z7118 u28 28),(R Z4409 u93 93),(R Z4409 u93 93)⟩⟩⟩,⟨⟨⟨Z267,(R Z4968 u93 93),Z7542,Z267⟩,⟨Z1189,Z5309,Z1189,Z1189⟩,⟨(R u126 Z2380 126),Z5604,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3534,Z6356,Z3534,Z3534⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5044,(R Z7744 u28 28),(R (R Z545 u67 67) u79 79)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5373 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2665 u99 99) u119 119),(R Z5698 u100 100),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3762,(R (R Z6708 u111 111) u119 119),Z3762,Z3762⟩⟩,⟨⟨(R Z703 u94 94),(R Z5126 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1767,Z5438,Z1767,Z1767⟩,⟨(R u121 Z2954 121),Z5812,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4135 u84 84) u93 93),(R Z6894 u99 99),(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨Z942,(R Z5225 u93 93),Z942,Z942⟩,⟨Z2163,(R Z5537 u93 93),Z2163,Z2163⟩,⟨Z3319,Z6052,Z3319,Z3319⟩,⟨Z4667,Z7244,Z4667,Z4667⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4923 u93 93),(R (R Z7377 u99 99) u101 101),(R u65 Z23 65)⟩,⟨Z1044,Z5245,Z1044,Z1044⟩,⟨Z2213,(R Z5558 u93 93),Z2213,Z2213⟩,⟨Z3376,Z6154,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z335 7),Z4988,(R (R Z7596 u28 28) u119 119),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R Z5329 u90 90) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,Z5628,Z2454,Z2454⟩,⟨Z3620,(R Z6448 u119 119),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z592 76),(R Z5069 u84 84),(R Z7814 u119 119),(R u76 Z592 76)⟩,⟨(R u30 Z1608 30),(R Z5393 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2771 u101 101) u119 119),Z5732,(R (R Z2771 u101 101) u119 119),(R (R Z2771 u101 101) u119 119)⟩,⟨Z3821,Z6793,Z3821,Z3821⟩⟩,⟨⟨Z782,(R Z5170 u84 84),Z782,Z782⟩,⟨(R Z1897 u39 39),Z5472,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u57 Z3030 57),Z5845,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4291 u90 90),Z6978,(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4940 u90 90) u100 100),(R Z7449 u28 28),(R u65 Z63 65)⟩,⟨(R u30 Z1087 30),Z5275,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2256,(R Z5575 u93 93),Z2256,Z2256⟩,⟨Z3441,(R Z6232 u119 119),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z424 65),Z5007,Z7656,(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z5345 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2541 121),Z5651,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3671,(R Z6536 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z632,(R (R Z5085 u84 84) u90 90),Z632,Z632⟩,⟨(R u1 Z1672 1),(R Z5409 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2834,Z5770,Z2834,Z2834⟩,⟨Z3854,Z6835,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z847 65),(R Z5195 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5508,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z5970,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R Z4379 u93 93),(R Z7058 u28 28),(R Z4379 u93 93),(R Z4379 u93 93)⟩⟩⟩,⟨⟨⟨Z160,Z4956,(R Z7515 u99 99),Z160⟩,⟨(R u7 Z1135 7),Z5295,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2289 u100 100),(R Z5591 u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3509,Z6300,Z3509,Z3509⟩⟩,⟨⟨Z484,Z5027,(R (R Z7715 u99 99) u111 111),Z484⟩,⟨(R u76 Z1430 76),(R (R Z5361 u90 90) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u116 Z2598 116),(R Z5680 u100 100),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3733,(R Z6618 u111 111),Z3733,Z3733⟩⟩,⟨⟨Z679,(R (R Z5111 u84 84) u93 93),Z679,Z679⟩,⟨Z1743,(R Z5425 u93 93),Z1743,Z1743⟩,⟨(R u116 (R u104 Z2923 104) 116),Z5791,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,⟨Z3885,(R Z6870 u101 101),Z3885,Z3885⟩⟩,⟨⟨Z909,Z5211,Z909,Z909⟩,⟨(R u121 Z2126 121),(R (R Z5524 u93 93) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6016,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨(R Z4419 u93 93),(R (R Z7130 u28 28) u99 99),(R Z4419 u93 93),(R Z4419 u93 93)⟩⟩⟩,⟨⟨⟨Z272,(R Z4972 u93 93),(R (R Z7549 u99 99) u111 111),Z272⟩,⟨Z1197,(R (R Z5313 u90 90) u93 93),Z1197,Z1197⟩,⟨(R u126 Z2388 126),Z5609,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,(R Z6364 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z576 76),Z5052,(R (R Z7750 u28 28) u99 99),(R u76 Z576 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5377 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u116 Z2703 116),(R Z5703 u100 100),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3778,(R Z6721 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5133 u84 84) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1789,(R Z5443 u100 100),Z1789,Z1789⟩,⟨(R u121 Z2958 121),Z5820,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4199 u93 93),(R Z6900 u119 119),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5229 u93 93),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2180,(R Z5541 u93 93),Z2180,Z2180⟩,⟨Z3324,(R Z6064 u28 28),Z3324,Z3324⟩,⟨Z4717,(R Z7262 u111 111),Z4717,Z4717⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4909 u84 84) u100 100),(R Z7300 u99 99),(R u1 Z7 1)⟩,⟨Z973,(R Z5234 u93 93),Z973,Z973⟩,⟨Z2188,(R Z5547 u93 93),Z2188,Z2188⟩,⟨Z3337,(R Z6092 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4977 u93 93),(R Z7568 u28 28),(R (R Z294 u69 69) u72 72)⟩,⟨Z1203,(R Z5318 u90 90),Z1203,Z1203⟩,⟨Z2396,Z5615,Z2396,Z2396⟩,⟨Z3572,Z6386,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z581 76),(R Z5058 u84 84),(R Z7769 u99 99),(R u76 Z581 76)⟩,⟨Z1566,(R Z5382 u90 90),Z1566,Z1566⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z5710,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3786,(R Z6741 u99 99),Z3786,Z3786⟩⟩,⟨⟨(R u7 Z722 7),(R Z5148 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1833,(R Z5449 u100 100),Z1833,Z1833⟩,⟨(R u121 Z2963 121),Z5831,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4239,(R Z6936 u28 28),Z4239,Z4239⟩⟩⟩,⟨⟨⟨Z35,Z4928,(R Z7404 u99 99),Z35⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5253 u100 100),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R (R Z2240 u99 99) u111 111),(R Z5563 u93 93),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨Z3388,Z6180,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z342 7),(R Z4993 u100 100),Z7608,(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R (R Z5334 u90 90) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2491 104),Z5635,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3647,(R Z6472 u101 101),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1637,(R Z5398 u90 90),Z1637,Z1637⟩,⟨(R u126 Z2809 126),Z5745,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3826,(R Z6803 u111 111),Z3826,Z3826⟩⟩,⟨⟨(R u76 Z803 76),(R Z5181 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5480,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3045 121),Z5851,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4305 u90 90),(R (R Z6995 u28 28) u101 101),(R Z4305 u90 90),(R Z4305 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4945 u90 90),(R Z7470 u99 99),(R u65 Z68 65)⟩,⟨Z1106,Z5282,Z1106,Z1106⟩,⟨(R Z2267 u12 12),(R Z5580 u93 93),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3469,Z6252,Z3469,Z3469⟩⟩,⟨⟨Z440,Z5013,(R (R Z7690 u28 28) u99 99),Z440⟩,⟨Z1379,(R Z5350 u90 90),Z1379,Z1379⟩,⟨(R u121 Z2550 121),(R Z5665 u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3708,(R Z6554 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5096 u84 84),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1712,(R Z5414 u90 90),Z1712,Z1712⟩,⟨(R Z2848 u39 39),Z5777,(R Z2848 u39 39),(R Z2848 u39 39)⟩,⟨Z3862,(R Z6844 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z856 65),(R Z5200 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2089 57),(R Z5513 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3106 116),Z5986,(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R Z4393 u93 93),Z7074,(R Z4393 u93 93),(R Z4393 u93 93)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4961,(R (R Z7524 u28 28) u99 99),(R Z166 u12 12)⟩,⟨(R u7 Z1145 7),Z5302,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5596 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3519,Z6316,Z3519,Z3519⟩⟩,⟨⟨(R Z515 u12 12),Z5035,(R (R Z7734 u28 28) u99 99),(R Z515 u12 12)⟩,⟨Z1461,(R Z5366 u90 90),Z1461,Z1461⟩,⟨Z2613,(R Z5686 u100 100),Z2613,Z2613⟩,⟨Z3754,(R (R Z6644 u99 99) u111 111),Z3754,Z3754⟩⟩,⟨⟨Z687,(R Z5116 u84 84),Z687,Z687⟩,⟨Z1757,(R Z5430 u93 93),Z1757,Z1757⟩,⟨(R u57 Z2946 57),Z5798,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4067 u93 93),Z6887,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5218,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2140,(R (R Z5529 u93 93) u100 100),Z2140,Z2140⟩,⟨(R (R Z3234 u61 61) u64 64),Z6030,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨Z4429,(R Z7205 u28 28),Z4429,Z4429⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4913 u84 84),(R Z7346 u99 99),(R u1 Z14 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5238,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2198,(R Z5551 u93 93),Z2198,Z2198⟩,⟨Z3352,Z6112,Z3352,Z3352⟩⟩,⟨⟨(R Z298 u69 69),Z4981,Z7584,(R Z298 u69 69)⟩,⟨Z1223,(R Z5322 u90 90),Z1223,Z1223⟩,⟨Z2408,Z5619,Z2408,Z2408⟩,⟨Z3579,Z6408,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z585 76),(R Z5062 u84 84),(R Z7783 u101 101),(R u76 Z585 76)⟩,⟨Z1586,(R Z5386 u90 90),Z1586,Z1586⟩,⟨(R (R Z2740 u54 54) u61 61),Z5716,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3801,(R Z6772 u99 99),Z3801,Z3801⟩⟩,⟨⟨Z762,(R Z5158 u84 84),Z762,Z762⟩,⟨(R (R Z1843 u40 40) u52 52),Z5458,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5836,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4263 u90 90),(R Z6949 u28 28),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4932,(R Z7416 u99 99),(R u1 Z39 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),Z5259,(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨Z2244,(R Z5567 u93 93),Z2244,Z2244⟩,⟨Z3415,Z6200,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z398 1),(R Z4998 u100 100),(R (R Z7617 u99 99) u119 119),(R u1 Z398 1)⟩,⟨(R u30 Z1305 30),(R (R Z5338 u90 90) u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2507,Z5639,Z2507,Z2507⟩,⟨Z3656,(R Z6496 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z609,(R (R Z5078 u84 84) u90 90),Z609,Z609⟩,⟨(R Z1653 u94 94),(R Z5402 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2816 126),Z5754,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3830,(R Z6811 u99 99),Z3830,Z3830⟩⟩,⟨⟨(R u1 Z817 1),(R Z5186 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1963 104),Z5494,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3055 121),Z5871,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4313 u93 93),Z7012,(R Z4313 u93 93),(R Z4313 u93 93)⟩⟩⟩,⟨⟨⟨Z87,(R Z4949 u90 90),Z7493,Z87⟩,⟨Z1118,Z5287,Z1118,Z1118⟩,⟨Z2274,(R Z5584 u93 93),Z2274,Z2274⟩,⟨Z3473,(R Z6268 u99 99),Z3473,Z3473⟩⟩,⟨⟨(R Z462 u12 12),Z5017,(R Z7699 u101 101),(R Z462 u12 12)⟩,⟨Z1389,(R (R Z5354 u90 90) u100 100),Z1389,Z1389⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5670 u100 100),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3715,(R Z6576 u99 99),Z3715,Z3715⟩⟩,⟨⟨(R u30 Z655 30),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1723,(R Z5418 u93 93),Z1723,Z1723⟩,⟨Z2878,Z5782,Z2878,Z2878⟩,⟨Z3868,(R Z6849 u99 99),Z3868,Z3868⟩⟩,⟨⟨Z875,(R Z5204 u90 90),Z875,Z875⟩,⟨(R u121 Z2112 121),(R Z5517 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z5996,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨(R Z4403 u93 93),Z7087,(R Z4403 u93 93),(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4965,(R Z7532 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z5306,Z1182,Z1182⟩,⟨(R (R Z2345 u101 101) u111 111),Z5601,(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,⟨Z3525,(R Z6340 u111 111),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z523 76),Z5040,(R (R Z7740 u28 28) u119 119),(R u76 Z523 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5370 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2637 u52 52),(R Z5691 u100 100),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3759,(R (R Z6672 u101 101) u119 119),Z3759,Z3759⟩⟩,⟨⟨(R Z699 u94 94),(R Z5121 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1761 u100 100),Z5435,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2950 121),Z5806,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4125 u84 84) u90 90),(R Z6891 u28 28),(R (R Z4125 u84 84) u90 90),(R (R Z4125 u84 84) u90 90)⟩⟩,⟨⟨Z926,(R Z5222 u93 93),Z926,Z926⟩,⟨(R Z2160 u58 58),(R Z5533 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3260 u111 111) u128 128),Z6044,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,⟨Z4539,(R Z7217 u28 28),Z4539,Z4539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4920 u84 84),(R Z7358 u28 28),(R u1 Z18 1)⟩,⟨Z1030,Z5242,Z1030,Z1030⟩,⟨Z2209,(R Z5555 u93 93),Z2209,Z2209⟩,⟨Z3372,(R Z6130 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z308 7),Z4985,(R (R Z7591 u28 28) u101 101),(R u7 Z308 7)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5326 u90 90),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R Z2425 u39 39),Z5624,(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3611,(R Z6424 u99 99),Z3611,Z3611⟩⟩,⟨⟨(R u76 Z589 76),(R Z5066 u84 84),(R (R Z7800 u99 99) u111 111),(R u76 Z589 76)⟩,⟨(R (R Z1604 u79 79) u87 87),(R Z5390 u90 90),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R Z2745 u61 61),Z5729,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3808,(R Z6783 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R Z779 u12 12),(R Z5163 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1893 u39 39),Z5467,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u57 Z3021 57),Z5842,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4279 u90 90),(R Z6964 u99 99),(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4937 u90 90),(R Z7444 u28 28),(R u1 Z44 1)⟩,⟨Z1079,Z5268,Z1079,Z1079⟩,⟨Z2250,(R Z5571 u93 93),Z2250,Z2250⟩,⟨Z3425,Z6220,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z418 65),Z5003,Z7639,(R u65 Z418 65)⟩,⟨Z1358,(R Z5342 u90 90),Z1358,Z1358⟩,⟨(R u57 Z2522 57),Z5646,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3666,Z6520,Z3666,Z3666⟩⟩,⟨⟨Z621,(R (R Z5082 u84 84) u90 90),Z621,Z621⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5406 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2829,Z5764,Z2829,Z2829⟩,⟨Z3835,(R Z6829 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z840 65),(R Z5191 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1975 u101 101),Z5502,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u121 Z3059 121),Z5962,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4371 u93 93),Z7054,(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4953,Z7508,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u94 94),Z5291,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u76 Z2281 76),(R Z5588 u100 100),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3501,(R Z6292 u119 119),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z477 76),Z5021,Z7708,(R u76 Z477 76)⟩,⟨Z1393,(R (R Z5358 u90 90) u100 100),Z1393,Z1393⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5674 u100 100),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3725,(R Z6600 u119 119),Z3725,Z3725⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z5108 u84 84) u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1727,(R Z5422 u93 93),Z1727,Z1727⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z5787,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨Z3882,(R Z6865 u99 99),Z3882,Z3882⟩⟩,⟨⟨Z887,(R Z5208 u93 93),Z887,Z887⟩,⟨(R u121 Z2121 121),(R (R Z5521 u93 93) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3204 126),(R Z6004 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4411 u93 93),(R Z7121 u99 99),(R Z4411 u93 93),(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨Z268,(R Z4969 u93 93),(R Z7545 u119 119),Z268⟩,⟨Z1193,Z5310,Z1193,Z1193⟩,⟨(R u126 Z2382 126),Z5605,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3545,Z6358,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z573 76),Z5046,(R (R Z7745 u28 28) u111 111),(R u76 Z573 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5374 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u116 Z2693 116),(R Z5699 u100 100),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3763,Z6713,Z3763,Z3763⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5127 u84 84) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1773,Z5439,Z1773,Z1773⟩,⟨(R u121 Z2955 121),Z5816,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4147 u84 84),(R Z6895 u101 101),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩,⟨⟨Z943,(R Z5226 u93 93),Z943,Z943⟩,⟨Z2167,(R Z5538 u93 93),Z2167,Z2167⟩,⟨Z3320,Z6056,Z3320,Z3320⟩,⟨Z4679,(R (R Z7254 u28 28) u111 111),Z4679,Z4679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4924,Z7398,(R u65 Z31 65)⟩,⟨Z1046,Z5246,Z1046,Z1046⟩,⟨(R (R Z2236 u99 99) u111 111),(R Z5559 u93 93),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨Z3382,(R Z6168 u119 119),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z336 7),Z4989,Z7601,(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R (R Z5330 u90 90) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2461,Z5629,Z2461,Z2461⟩,⟨Z3633,Z6452,Z3633,Z3633⟩⟩,⟨⟨(R u76 Z593 76),(R Z5070 u84 84),(R (R (R Z7820 u99 99) u101 101) u111 111),(R u76 Z593 76)⟩,⟨(R u30 Z1609 30),(R Z5394 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u126 Z2800 126),Z5736,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3822,(R Z6796 u28 28),Z3822,Z3822⟩⟩,⟨⟨(R Z783 u12 12),(R Z5171 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1924,Z5474,Z1924,Z1924⟩,⟨(R u57 Z3031 57),Z5846,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4295 u90 90),(R Z6982 u28 28),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4941 u90 90),Z7457,(R u65 Z64 65)⟩,⟨Z1088,Z5276,Z1088,Z1088⟩,⟨Z2259,(R Z5576 u93 93),Z2259,Z2259⟩,⟨Z3443,Z6236,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z427 65),Z5008,(R (R Z7667 u99 99) u101 101),(R u65 Z427 65)⟩,⟨Z1368,(R Z5346 u90 90),Z1368,Z1368⟩,⟨(R u121 Z2542 121),(R Z5658 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3672,(R Z6538 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z5086 u84 84) u90 90),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u1 Z1674 1),(R Z5410 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2836,Z5771,Z2836,Z2836⟩,⟨Z3858,(R Z6839 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5196 u90 90) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z2070 104),(R (R Z5509 u93 93) u100 100),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5972,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4383 u93 93),Z7060,(R Z4383 u93 93),(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4957,(R Z7516 u101 101),(R Z162 u12 12)⟩,⟨(R u7 Z1137 7),Z5296,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2295,(R Z5592 u100 100),Z2295,Z2295⟩,⟨Z3510,Z6304,Z3510,Z3510⟩⟩,⟨⟨(R Z491 u90 90),Z5028,(R (R Z7717 u99 99) u119 119),(R Z491 u90 90)⟩,⟨(R u76 Z1439 76),(R (R Z5362 u90 90) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u116 Z2599 116),(R Z5682 u100 100),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3735,(R Z6628 u119 119),Z3735,Z3735⟩⟩,⟨⟨Z680,(R (R Z5112 u84 84) u93 93),Z680,Z680⟩,⟨Z1744,(R Z5426 u93 93),Z1744,Z1744⟩,⟨(R u57 Z2939 57),Z5792,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3886,(R Z6878 u111 111),Z3886,Z3886⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5213,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),(R (R Z5525 u93 93) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3211,(R Z6018 u111 111),Z3211,Z3211⟩,⟨(R Z4421 u100 100),(R (R Z7134 u28 28) u111 111),(R Z4421 u100 100),(R Z4421 u100 100)⟩⟩⟩,⟨⟨⟨Z290,(R Z4973 u93 93),(R (R Z7551 u99 99) u119 119),Z290⟩,⟨Z1198,(R Z5314 u90 90),Z1198,Z1198⟩,⟨(R u126 Z2390 126),Z5610,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3564,Z6368,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z577 76),Z5053,(R (R (R Z7751 u28 28) u99 99) u111 111),(R u76 Z577 76)⟩,⟨Z1553,(R Z5378 u90 90),Z1553,Z1553⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z5704 u100 100),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3780,(R Z6724 u99 99),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5136 u84 84) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1791 u39 39),(R Z5444 u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u121 Z2959 121),Z5821,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4201,(R Z6922 u28 28),Z4201,Z4201⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5230 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2183,(R Z5542 u93 93),Z2183,Z2183⟩,⟨Z3326,Z6068,Z3326,Z3326⟩,⟨(R Z4904 u84 84),Z7268,(R Z4904 u84 84),(R Z4904 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35780 ok35780)
