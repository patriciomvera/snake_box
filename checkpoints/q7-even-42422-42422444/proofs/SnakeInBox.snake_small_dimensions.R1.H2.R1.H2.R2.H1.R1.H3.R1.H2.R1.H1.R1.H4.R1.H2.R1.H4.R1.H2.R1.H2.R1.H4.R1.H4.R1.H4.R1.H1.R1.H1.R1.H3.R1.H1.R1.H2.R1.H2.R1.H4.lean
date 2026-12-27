import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s29221 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 1008905280631341108) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405495) (lf 7453160227091591118868) (lf 106115691405495) (lf 106115691405495)) (lf 13651122103079349665842)) (node (node (lf 81000833945388945089052676) (lf 98962892029963) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10773132750418740527108) (lf 981896877006602316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291233317385788735498) (lf 8191102048734865047574) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3293449)) (node (node (lf 12013756563) (lf 8053882887) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 720652914045222924) (lf 11879702699) (lf 11879702699)) (node (lf 14295916693) (lf 7010555472807673069606) (lf 14295916693) (lf 14295916693)) (lf 3309873)) (node (node (lf 10268893333) (lf 810733701679185948) (lf 10268893333) (lf 10268893333)) (node (lf 101717107859607) (lf 12348604424) (lf 101717107859607) (lf 101717107859607)) (lf 1859683) (lf 3440987))) (node (node (node (lf 1204359) (lf 954846692946640920) (lf 1204359) (lf 1204359)) (node (lf 35736342700049) (lf 100062403936310) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581121) (lf 7010483405318030360596) (lf 1581121) (lf 1581121)) (lf 8121147447)) (node (node (lf 385035) (lf 100064618807350) (lf 385035) (lf 385035)) (node (lf 819750800901554310) (lf 119853479051350) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 1071939182068809750) (lf 44535388872717) (lf 44535388872717)) (lf 3277077)) (node (node (lf 46732801122309) (lf 702645111598841880) (lf 46732801122309) (lf 46732801122309)) (node (lf 62126769446929) (lf 130849736343632) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794139) (lf 828759099868315690) (lf 1794139) (lf 1794139)) (lf 3522875)) (node (node (lf 85232590957989897477251082) (lf 981870488190664732) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416639129) (lf 7010429357724455305228) (lf 12416639129) (lf 12416639129)) (lf 65427854647335) (lf 3391845))) (node (node (node (lf 2483200005) (lf 837755301658050588) (lf 2483200005) (lf 2483200005)) (node (lf 123705863905425) (lf 918836586618650682) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953460897) (lf 101165002424340) (lf 12953460897) (lf 12953460897)) (lf 1720444884563640414)) (node (node (lf 1433759) (lf 105559961894923) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 139646433427542) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989319) (lf 6494001599448057430048) (lf 6375989319) (lf 6375989319)) (lf 3326235)) (node (node (lf 7822230218758660702340) (lf 837753099346460696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 999880487445102600) (lf 12282405043) (lf 12282405043)) (node (lf 69825498701915) (lf 130854232637508) (lf 69825498701915) (lf 69825498701915)) (lf 3227973)) (node (node (lf 18143888187405) (lf 954857687056285740) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276715) (lf 6125012663782550487052) (lf 105015911276715) (lf 105015911276715)) (lf 62129856929895) (lf 3408241))) (node (node (node (lf 1188959098322862084) (lf 981879286095626284) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11476967587) (lf 981890277923536960) (lf 11476967587) (lf 11476967587)) (node (lf 11953868503918561476612) (lf 6125039690877872898070) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 3227907)) (node (node (lf 11879456909) (lf 9060532310) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 1144037459110969440) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933443) (lf 1071957877122252832) (lf 5704933443) (lf 5704933443)) (lf 3227943)) (node (node (lf 100615985488019) (lf 1143997876692238360) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622741) (lf 855771894291628040) (lf 12416622741) (lf 12416622741)) (lf 140202699612319) (lf 3211601)) (node (node (lf 2214846491) (lf 918833288083767348) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 8191102043237306908684) (lf 1564735) (lf 1564735)) (lf 139654017433774) (lf 3539321)))) (node (node (node (node (lf 155659) (lf 116557292929035) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 1053941276905127988) (lf 1318945) (lf 1318945)) (node (lf 140200686117047) (lf 6051225691885624573972) (lf 140200686117047) (lf 140200686117047)) (lf 1859795)) (node (node (lf 112710479093893) (lf 98965375615028) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611185285) (lf 1053954471044661324) (lf 11611185285) (lf 11611185285)) (node (lf 129206375243971) (lf 828759098526138390) (lf 129206375243971) (lf 129206375243971)) (lf 3244301)) (node (node (lf 15944596496403) (lf 7517028363) (lf 15944596496403) (lf 15944596496403)) (node (lf 11745452199) (lf 82471224475670) (lf 11745452199) (lf 11745452199)) (node (lf 65427317907527) (lf 101166210400294) (lf 65427317907527) (lf 65427317907527)) (lf 3473717)) (node (node (lf 101715631349909) (lf 819740900799725596) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802505322647) (lf 104458302767112) (lf 135802505322647) (lf 135802505322647)) (lf 6913024067) (lf 3162463))) (node (node (node (lf 1335435) (lf 83572212662296) (lf 1335435) (lf 1335435)) (node (lf 87045020344130017658339344) (lf 1008906378800791606) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926223028256) (lf 720657309608706068) (lf 175926223028256) (lf 175926223028256)) (lf 7986798679)) (node (node (lf 81605370723245044590002182) (lf 954865384912748602) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450151) (lf 123152013983830) (lf 1450151) (lf 1450151)) (node (lf 1679562) (lf 6493974574551758274586) (lf 1679562) (lf 1679562)) (lf 3277079)) (node (node (lf 117108525670547) (lf 774702706844860440) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460909) (lf 720652908340805640) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224275482) (lf 855785096081817648) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277119)) (node (node (lf 120407060603027) (lf 85769960849436) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526425) (lf 666609716033650700) (lf 12953526425) (lf 12953526425)) (lf 61030076604459) (lf 3539301))) (node (node (node (lf 11074117765) (lf 85771235917852) (lf 11074117765) (lf 11074117765)) (node (lf 8264866511433774596240) (lf 1008908579166224442) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5033730115) (lf 999900282278887444) (lf 5033730115) (lf 5033730115)) (lf 140204310388959)) (node (node (lf 1187857) (lf 105562445381696) (lf 1187857) (lf 1187857)) (node (lf 8633913991695816810634) (lf 1008926171352268890) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714443) (lf 8191102054232423186464) (lf 16040714443) (lf 16040714443)) (lf 3473693)) (node (node (lf 47830433718291) (lf 864774699392434200) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388643) (lf 765694402843820040) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701855) (lf 999910180299456586) (lf 69825498701855) (lf 69825498701855)) (lf 3227975)) (node (node (lf 1279039888305586188) (lf 1008900882584829996) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 855786745484361882) (lf 693631313126834188) (lf 855786745484361882) (lf 855786745484361882)) (lf 62129856897071) (lf 3391859))) (node (node (node (lf 221195) (lf 94566053412875) (lf 221195) (lf 221195)) (node (lf 12013854883) (lf 9371927879724791709760) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 720658408315027478) (lf 56630687948871) (lf 56630687948871)) (lf 3326211)) (node (node (lf 1543675923) (lf 9329115222) (lf 1543675923) (lf 1543675923)) (node (lf 792728653582860428) (lf 1144037459111116896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 8781505950983259668512) (lf 14698586323) (lf 14698586323)) (lf 3162411)) (node (node (lf 819742003801809030) (lf 1008889886126374936) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1499191) (lf 765702099425329160) (lf 1499191) (lf 1499191)) (lf 9371954918371161129118) (lf 3375445)) (node (node (lf 2080595991) (lf 954862085102796852) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956091) (lf 101164465553420) (lf 69823350956091) (lf 69823350956091)) (lf 202317723713584) (lf 3391869)))) (node (node (node (node (lf 548883) (lf 702645113813434392) (lf 548883) (lf 548883)) (node (lf 53328528793625) (lf 837769593094619190) (lf 53328528793625) (lf 53328528793625)) (node (lf 140200551833775) (lf 828747003763834900) (lf 140200551833775) (lf 140200551833775)) (lf 991349)) (node (node (lf 7527046280383705464964) (lf 864791193073483830) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 56628540203047) (lf 116556286312532) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 101165136658454) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3162383)) (node (node (lf 46732801122323) (lf 139646433280011) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 87968782614560) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672326) (lf 1071957877524906022) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3408183)) (node (node (lf 828750302635278484) (lf 864776898415689756) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361651925142) (lf 5534689831825006821388) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 128658095751330) (lf 3342687))) (node (node (node (lf 7158066364012550996100) (lf 83571944390680) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677910173) (lf 100063612026934) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575609) (lf 8191093040436098662420) (lf 12953575609) (lf 12953575609)) (lf 17047675062)) (node (node (lf 1433745) (lf 102263641915450) (lf 1433745) (lf 1433745)) (node (lf 1515685) (lf 6845923414) (lf 1515685) (lf 1515685)) (node (lf 1679500) (lf 8781370839695903424538) (lf 1679500) (lf 1679500)) (lf 3424537)) (node (node (lf 99516071190661) (lf 810731503327019032) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 693635708220506120) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 96762392526896) (lf 122610245001371) (lf 122610245001371)) (lf 3408193)) (node (node (lf 8043492070650799079562) (lf 85769960947740) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576050203) (lf 5903633720499123699724) (lf 34638576050203) (lf 34638576050203)) (lf 131407411962059) (lf 3359083))) (node (node (node (lf 73735) (lf 85770967646236) (lf 73735) (lf 73735)) (node (lf 8265006124671490523280) (lf 1144016568390041658) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14161633475) (lf 999880487445495828) (lf 14161633475) (lf 14161633475)) (lf 140204243271902)) (node (node (lf 5435957261) (lf 116557293076564) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131685) (lf 119854821326938) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 792721500045443104) (lf 62128917192781) (lf 62128917192781)) (lf 3211553)) (node (node (lf 47832446984211) (lf 954846690597830680) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387172460461703204) (lf 82468069883912) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 69825364418591) (lf 3162443)) (node (node (lf 86322065875085) (lf 94566053969964) (lf 86322065875085) (lf 86322065875085)) (node (lf 1532061) (lf 6272613637970259607564) (lf 1532061) (lf 1532061)) (lf 110621361578709332567638062) (lf 3539315))) (node (node (node (lf 1269899) (lf 837768496066019380) (lf 1269899) (lf 1269899)) (node (lf 8338730055520019054755) (lf 1144019866924908608) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 6125057705276382412822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3482023)) (node (node (lf 3422773267) (lf 119856096542810) (lf 3422773267) (lf 3422773267)) (node (lf 4228259887) (lf 139646433427556) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 999887084515360800) (lf 14698569875) (lf 14698569875)) (lf 3309867)) (node (node (lf 13745439023113) (lf 1143997876692353048) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437260579116744491030) (lf 91264163037192) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 53332689952801) (lf 3539285)) (node (node (lf 6375596055) (lf 1053941275965440052) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956079) (lf 999900281742016524) (lf 69823350956079) (lf 69823350956079)) (lf 958547) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 819738704125280280) (lf 1138821) (lf 1138821)) (node (lf 53328528777241) (lf 864791192066850870) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371810785588751548574) (lf 6125039689778361270292) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 2023543)) (node (node (lf 253969) (lf 981884783385329718) (lf 253969) (lf 253969)) (node (lf 10847144912193109417990) (lf 116556286443604) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1679437) (lf 8191210135125922136086) (lf 1679437) (lf 1679437)) (lf 3293455)) (node (node (lf 46730922074117) (lf 9329115248) (lf 46730922074117) (lf 46730922074117)) (node (lf 62125695688749) (lf 104461457031230) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101239449) (lf 91264834388006) (lf 15101239449) (lf 15101239449)) (lf 3391803)) (node (node (lf 50031738724379) (lf 954848890426392604) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 6124985642184786214924) (lf 12416639157) (lf 12416639157)) (lf 13134604253569890156580) (lf 3490145))) (node (node (node (lf 4630585349) (lf 774704907143184412) (lf 4630585349) (lf 4630585349)) (node (lf 123705863938201) (lf 1144014369366933558) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691389089) (lf 828755799856988180) (lf 106115691389089) (lf 106115691389089)) (lf 25233924212)) (node (node (lf 1695883) (lf 102263910498362) (lf 1695883) (lf 1695883)) (node (lf 58827831877675) (lf 139646433280086) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 8191102050933888303130) (lf 6376005711) (lf 6376005711)) (lf 3195163)) (node (node (lf 117110136283269) (lf 7084369463003828371480) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187603) (lf 101165002031112) (lf 3557187603) (lf 3557187603)) (node (lf 122060489179290) (lf 1071961177267748926) (lf 122060489179290) (lf 122060489179290)) (lf 3522881)) (node (node (lf 1286173) (lf 819749698234925100) (lf 1286173) (lf 1286173)) (node (lf 1414164371814563866) (lf 6493929530858903093260) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 130857656139946) (lf 3506539))) (node (node (node (lf 1237127) (lf 819749699241558060) (lf 1237127) (lf 1237127)) (node (lf 6644080675) (lf 1144016568390189114) (lf 6644080675) (lf 6644080675)) (node (lf 55531042021443) (lf 6125012669280108625942) (lf 55531042021443) (lf 55531042021443)) (lf 1148553160883421374)) (node (node (lf 3288604689) (lf 116556286296075) (lf 3288604689) (lf 3288604689)) (node (lf 1351106279510458404) (lf 1144034160576233562) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396716473473078771728) (lf 101165807730720) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3227941)) (node (node (lf 84023517546408279781031942) (lf 9371900836136794882072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416622771) (lf 101165404733448) (lf 12416622771) (lf 12416622771)) (lf 140202833862875) (lf 3391821)) (node (node (lf 10805813389) (lf 8264979113515059462196) (lf 10805813389) (lf 10805813389)) (node (lf 1482925) (lf 720652911562194956) (lf 1482925) (lf 1482925)) (lf 139654017663182) (lf 3424633))) (node (node (node (lf 42333143965709) (lf 98965106901044) (lf 42333143965709) (lf 42333143965709)) (node (lf 29140078338053) (lf 105561170247744) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829979623499) (lf 6494001593950499291158) (lf 58829979623499) (lf 58829979623499)) (lf 3178761)) (node (node (lf 14161191059) (lf 123153356161035) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 128650914431082) (lf 7449468971) (lf 7449468971)) (node (lf 1531287650685304900) (lf 855785095276511268) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3178801)) (node (node (lf 1261025489527685128) (lf 1143997876692516888) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11437512784544503480342) (lf 1071950177184858120) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1585320401457250336) (lf 3490135)) (node (node (lf 12819112095) (lf 8265123228703135580212) (lf 12819112095) (lf 12819112095)) (node (lf 96111964126363120197550110) (lf 6124994653782087483412) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 974899) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 83571943604235) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 9371954894725486215220) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117051) (lf 675621313334919188) (lf 140200686117051) (lf 140200686117051)) (lf 2023651)) (node (node (lf 81000834017446539126980612) (lf 98964099989511) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10773348923200854310916) (lf 1008918474770874444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416455883) (lf 6494019608349008805910) (lf 120410416455883) (lf 120410416455883)) (lf 3326217)) (node (node (lf 14161240211) (lf 9060679780) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 792710508083281932) (lf 11879702695) (lf 11879702695)) (node (lf 14295908500) (lf 792724798580326438) (lf 14295908500) (lf 14295908500)) (lf 3375413)) (node (node (lf 101715631349911) (lf 810733702350274588) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642841239) (lf 12348686344) (lf 105015642841239) (lf 105015642841239)) (lf 6913040483) (lf 3473755))) (node (node (node (lf 1335431) (lf 83571944112152) (lf 1335431) (lf 1335431)) (node (lf 53328528744465) (lf 1053942375477067830) (lf 53328528744465) (lf 53328528744465)) (node (lf 35738356162593) (lf 720657308803399700) (lf 35738356162593) (lf 35738356162593)) (lf 8523800679)) (node (node (lf 385031) (lf 100064887242806) (lf 385031) (lf 385031)) (node (lf 12416508069) (lf 119853613269078) (lf 12416508069) (lf 12416508069)) (node (lf 1495239061920104516) (lf 6051252716781923729434) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3162391)) (node (node (lf 83417800140907063963435012) (lf 702645112269930520) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11215908654132681342992) (lf 1071978764957499486) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 999900283755282474) (lf 52232909840411) (lf 52232909840411)) (lf 3162431)) (node (node (lf 85232590957989897410068490) (lf 981870488727535644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 666609715228344332) (lf 12953526453) (lf 12953526453)) (lf 13208400242012121219142) (lf 3424613))) (node (node (node (lf 4630683653) (lf 837755301926486044) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454617) (lf 954865383637680186) (lf 123708011454617) (lf 123708011454617)) (node (lf 869299194036617376) (lf 101165002440724) (lf 869299194036617376) (lf 869299194036617376)) (lf 1720444884563640382)) (node (node (lf 1695903) (lf 105561169854471) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 1008926170010091610) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449731143) (lf 828753601639006240) (lf 7449731143) (lf 7449731143)) (lf 3375389)) (node (node (lf 7822230220957683957892) (lf 837753101628162072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 1071938082556772360) (lf 12148170915) (lf 12148170915)) (node (lf 53332690001999) (lf 12348686406) (lf 53332690001999) (lf 53332690001999)) (lf 3342661)) (node (node (lf 1279039888305635348) (lf 94566053756972) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911276699) (lf 6272586616372495335436) (lf 105015911276699) (lf 105015911276699)) (lf 69826572574827) (lf 3457393))) (node (node (node (lf 1188963496369373188) (lf 94564845453323) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12013838499) (lf 105561170034752) (lf 12013838499) (lf 12013838499)) (node (lf 11953940561512599404548) (lf 6493974572352735019030) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 3260675)) (node (node (lf 11879587985) (lf 6845808651) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292621) (lf 1053965466160939104) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 855771894694527008) (lf 6107619411) (lf 6107619411)) (lf 3260711)) (node (node (lf 6715326495144419672198) (lf 8265123213309972791320) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973625493) (lf 87965628104712) (lf 101716973625493) (lf 101716973625493)) (lf 1144037465621479630) (lf 3244369)) (node (node (lf 2214846487) (lf 954862083760619572) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244535) (lf 828755799320117260) (lf 35738356244535) (lf 35738356244535)) (lf 1144045712696787118) (lf 3187075)))) (node (node (node (node (lf 286731) (lf 9060401163) (lf 286731) (lf 286731)) (node (lf 35736342749213) (lf 98964100481076) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200686117039) (lf 6125012668180596998164) (lf 140200686117039) (lf 140200686117039)) (lf 1859763)) (node (node (lf 112711552966797) (lf 1144013270459334708) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148056197) (lf 112158240014412) (lf 12148056197) (lf 12148056197)) (node (lf 129207314784459) (lf 792716003158392854) (lf 129207314784459) (lf 129207314784459)) (lf 3260685)) (node (node (lf 29138736029715) (lf 9060679782) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 84670247731226) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 909828290939273254) (lf 52232641372183) (lf 52232641372183)) (lf 3506485)) (node (node (lf 10805780629) (lf 819740902141902876) (lf 10805780629) (lf 10805780629)) (node (lf 135801968320663) (lf 999903577189629960) (lf 135801968320663) (lf 135801968320663)) (lf 6913024035) (lf 3244383))) (node (node (node (lf 1335443) (lf 83571944243224) (lf 1335443) (lf 1335443)) (node (lf 87046200935750735069642768) (lf 1008906380142968886) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1441187619047604256) (lf 8191075026037589147668) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 7986798647)) (node (node (lf 1187979) (lf 102263641784378) (lf 1187979) (lf 1187979)) (node (lf 1515687) (lf 123152148201558) (lf 1515687) (lf 1515687)) (node (lf 13758972044) (lf 828750302701420570) (lf 13758972044) (lf 13758972044)) (lf 3293463)) (node (node (lf 117110136283283) (lf 810731501582188568) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766673) (lf 738667307118723080) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558295504352788506) (lf 101166881570864) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309887)) (node (node (lf 120409073885339) (lf 1144000075715608604) (lf 120409073885339) (lf 120409073885339)) (node (lf 864792845495992472) (lf 8191020978444014092300) (lf 864792845495992472) (lf 864792845495992472)) (lf 1630363545429098570) (lf 3408231))) (node (node (node (lf 11074183301) (lf 85770967498780) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671624773784) (lf 102262635266106) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5033746499) (lf 1071957876316946452) (lf 5033746499) (lf 5033746499)) (lf 140204310388927)) (node (node (lf 1140957193) (lf 112159246712908) (lf 1140957193) (lf 1140957193)) (node (lf 8633913990596238000266) (lf 119853613351002) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040845519) (lf 7010528447911373914144) (lf 16040845519) (lf 16040845519)) (lf 3490077)) (node (node (lf 30238650343447) (lf 9371810764144247308312) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 792716001010696200) (lf 12282388627) (lf 12282388627)) (node (lf 52232909938767) (lf 122058139484240) (lf 52232909938767) (lf 52232909938767)) (lf 3260743)) (node (node (lf 88521223397525) (lf 94566053871660) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581243) (lf 7453178237092054122508) (lf 1581243) (lf 1581243)) (lf 69826572574799) (lf 3424627))) (node (node (node (lf 352267) (lf 94567329103916) (lf 352267) (lf 352267)) (node (lf 15235080355) (lf 1008911876358930496) (lf 15235080355) (lf 15235080355)) (node (lf 12027664488512300269574) (lf 720658408449245206) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 3350935)) (node (node (lf 1812111379) (lf 139647037456470) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 8053899364) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 87965628399648) (lf 14295916739) (lf 14295916739)) (lf 3195179)) (node (node (lf 819742003734659206) (lf 1008889887468552216) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307680295) (lf 792723697592205320) (lf 34638307680295) (lf 34638307680295)) (lf 1144037465621381278) (lf 3391829)) (node (node (lf 4228112411) (lf 9371900851529957670964) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211759) (lf 101164465569804) (lf 35738356211759) (lf 35738356211759)) (lf 1657386792661942320) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 774702708119928856) (lf 548899) (lf 548899)) (node (lf 53330676293663) (lf 837769594302578742) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200551833759) (lf 7010456383720266088468) (lf 140200551833759) (lf 140200551833759)) (lf 958565)) (node (node (lf 7527046286980976582794) (lf 954863185621057590) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10846928735012479320070) (lf 981901275053113428) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634004080183119200394) (lf 101165136740374) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3211535)) (node (node (lf 29139004497941) (lf 128652189565034) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 999887086058979360) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672278) (lf 855775193363628070) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3424567)) (node (node (lf 1269787) (lf 918820093944234012) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 5682263784414951669772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 55531981545509) (lf 3375457))) (node (node (node (lf 872488965) (lf 83570936971275) (lf 872488965) (lf 872488965)) (node (lf 123705863954589) (lf 1144014369366786102) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575601) (lf 828753600833699860) (lf 12953575601) (lf 12953575601)) (lf 206716307161204)) (node (node (lf 1695889) (lf 102261426962443) (lf 1695889) (lf 1695889)) (node (lf 1515697) (lf 8053882966) (lf 1515697) (lf 1515697)) (node (lf 1695823) (lf 828752501724708890) (lf 1695823) (lf 1695823)) (lf 3490073)) (node (node (lf 117110136316053) (lf 810731503863889944) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 720657306387382280) (lf 3691421747) (lf 3691421747)) (node (lf 120410684874907) (lf 999895880608383024) (lf 120410684874907) (lf 120410684874907)) (lf 3440961)) (node (node (lf 8043618172539944263818) (lf 1144000075715706908) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 32439015923739) (lf 6051207673089068548108) (lf 32439015923739) (lf 32439015923739)) (lf 131407411962027) (lf 3391851))) (node (node (node (lf 188423) (lf 85769960259595) (lf 188423) (lf 188423)) (node (lf 1335331) (lf 1053944575440011322) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 81369229738004) (lf 15235375299) (lf 15235375299)) (lf 140204243271870)) (node (node (lf 2214731785) (lf 116555078336523) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 1144034160576086106) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418129) (lf 792721500716531744) (lf 62127843418129) (lf 62127843418129)) (lf 3244321)) (node (node (lf 47832447049751) (lf 954846690732048408) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387172460461703188) (lf 82468740972552) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 105784551419033653416149022) (lf 3195211)) (node (node (lf 10537361549) (lf 1144008871808794668) (lf 10537361549) (lf 10537361549)) (node (lf 1581237) (lf 828750301761896460) (lf 1581237) (lf 1581237)) (lf 110621361574202983892762670) (lf 3252619))) (node (node (node (lf 1400971) (lf 864790093561856052) (lf 1400971) (lf 1400971)) (node (lf 1351717) (lf 105561170165824) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 6272631657866327261206) (lf 1663051) (lf 1663051)) (lf 3514795)) (node (node (lf 10134659219) (lf 123152148201483) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 128650914381926) (lf 7449485359) (lf 7449485359)) (node (lf 981901281160872082) (lf 8781650066171335786528) (lf 981901281160872082) (lf 981901281160872082)) (lf 3440941)) (node (node (lf 18143619768329) (lf 83570937610264) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578662) (lf 91264834125832) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 193520556818512) (lf 3359063)) (node (node (lf 6375858207) (lf 98963563397172) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956063) (lf 1071957875780075532) (lf 69823350956063) (lf 69823350956063)) (lf 958515) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 837753102634795032) (lf 1204357) (lf 1204357)) (node (lf 35736342732817) (lf 918834387595395126) (lf 35736342732817) (lf 35736342732817)) (node (lf 9371810785588751483038) (lf 6272613642368306118676) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8523817079)) (node (node (lf 385041) (lf 100064618643510) (lf 385041) (lf 385041)) (node (lf 88859811120685952352403462) (lf 1053958869091172436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 999881586957123606) (lf 44535388921925) (lf 44535388921925)) (lf 3326223)) (node (node (lf 46732801155093) (lf 139647037456504) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446959) (lf 7852392518) (lf 62126769446959) (lf 62126769446959)) (node (lf 1745049) (lf 999890383050162214) (lf 1745049) (lf 1745049)) (lf 3440955)) (node (node (lf 50031738740763) (lf 954848890963263516) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107974297) (lf 6272559594774731063308) (lf 101717107974297) (lf 101717107974297)) (lf 1603345245796859940) (lf 3514795))) (node (node (node (lf 1409392645) (lf 810733703893778460) (lf 1409392645) (lf 1409392645)) (node (lf 106113677893777) (lf 864793389747929146) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 828759098391920660) (lf 106115691323553) (lf 106115691323553)) (lf 3113076)) (node (node (lf 1302663) (lf 981890280943468608) (lf 1302663) (lf 1302663)) (node (lf 90067113590792198824411146) (lf 128650914381910) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 999900282681540634) (lf 7449747535) (lf 7449747535)) (lf 3244315)) (node (node (lf 6641530511650192507012) (lf 819738703118647320) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959873587) (lf 855765297221763080) (lf 3959873587) (lf 3959873587)) (node (lf 120410617757850) (lf 111063023042628) (lf 120410617757850) (lf 120410617757850)) (lf 3547567)) (node (node (lf 18143888236565) (lf 837764096744439852) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414162721943142426) (lf 828744804203675660) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 130857655943338) (lf 3285391))) (node (node (node (lf 1368199) (lf 819749699509993516) (lf 1368199) (lf 1368199)) (node (lf 2886000675) (lf 918839883811356736) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 828747003898052630) (lf 55531042086981) (lf 55531042086981)) (lf 3162371)) (node (node (lf 5436088337) (lf 116557561659476) (lf 5436088337) (lf 5436088337)) (node (lf 1351106279510458380) (lf 123153356193888) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1728595) (lf 101165807747104) (lf 1728595) (lf 1728595)) (lf 3309861)) (node (node (lf 87421443301523) (lf 981868287690981400) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170917) (lf 747685501624123400) (lf 12148170917) (lf 12148170917)) (lf 140202833862863) (lf 3457357)) (node (node (lf 10537312397) (lf 837768494790950964) (lf 10537312397) (lf 10537312397)) (node (lf 1482909) (lf 8191075021639542636556) (lf 1482909) (lf 1482909)) (lf 139654017663150) (lf 3449251))) (node (node (node (lf 42334217707533) (lf 981883683873701940) (lf 42334217707533) (lf 42334217707533)) (node (lf 55528894341157) (lf 1144019866925072448) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829174300739) (lf 828753600967917590) (lf 58829174300739) (lf 58829174300739)) (lf 3211529)) (node (node (lf 10403111059) (lf 123154631426144) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 1144042956669255786) (lf 4228243495) (lf 4228243495)) (node (lf 1531287650685304852) (lf 999900283352629284) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3211569)) (node (node (lf 1261025489527668744) (lf 774704905868115996) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015777091751) (lf 855780690384781320) (lf 105015777091751) (lf 105015777091751)) (lf 193520556703776) (lf 3539287)) (node (node (lf 14966595743) (lf 981883682330198068) (lf 14966595743) (lf 14966595743)) (node (lf 96114251527134608856825886) (lf 6272568606372032331796) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 811091) (lf 3441023))))) (node (node (node (node (node (lf 286725) (lf 85770966892555) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 98964100382772) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372719) (lf 8191029990041315360788) (lf 106115691372719) (lf 106115691372719)) (lf 2023635)) (node (node (lf 112710479126669) (lf 98965107179572) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611185315) (lf 112158239916108) (lf 11611185315) (lf 11611185315)) (node (lf 129206509478091) (lf 828755799991205910) (lf 129206509478091) (lf 129206509478091)) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 8053882891) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 101164465954828) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470535) (lf 855785095410728998) (lf 52232641470535) (lf 52232641470535)) (lf 3391797)) (node (node (lf 10805780631) (lf 810733702887145500) (lf 10805780631) (lf 10805780631)) (node (lf 100617327796375) (lf 122058139484168) (lf 100617327796375) (lf 100617327796375)) (lf 7181475939) (lf 3490139))) (node (node (node (lf 1597575) (lf 981868290710913048) (lf 1597575) (lf 1597575)) (node (lf 53330676293657) (lf 100063611895862) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187619047604256) (lf 720657308937617428) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 8523800663)) (node (node (lf 647199) (lf 864793392096739386) (lf 647199) (lf 647199)) (node (lf 1368229) (lf 119854284357718) (lf 1368229) (lf 1368229)) (node (lf 1495239061920104460) (lf 6125039693076896153626) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3211543)) (node (node (lf 83418980732527781374738436) (lf 702645112806801432) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333678096) (lf 666609712007053320) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 50033349713947) (lf 8781505956480817807402) (lf 50033349713947) (lf 50033349713947)) (lf 3211583)) (node (node (lf 120407194837147) (lf 1008892085149630492) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288703129) (lf 666609715362562060) (lf 106115288703129) (lf 106115288703129)) (lf 13208400242012121219110) (lf 3457381))) (node (node (node (lf 4630814725) (lf 954848891969896476) (lf 4630814725) (lf 4630814725)) (node (lf 123708011454609) (lf 102262635151418) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 909828289731313684) (lf 1597507) (lf 1597507)) (lf 1720444884563509310)) (node (node (lf 1695919) (lf 105562176946240) (lf 1695919) (lf 1695919)) (node (lf 6862972516324592599178) (lf 1008926170144309338) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 747685503771656224) (lf 7449862223) (lf 7449862223)) (lf 3391773)) (node (node (lf 7822230220957885309060) (lf 9371783742546483036184) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170899) (lf 720658405899026440) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701911) (lf 122058139484230) (lf 69825498701911) (lf 69825498701911)) (lf 3162439)) (node (node (lf 1279039888305635340) (lf 981879283612598316) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911211163) (lf 828747003226963980) (lf 105015911211163) (lf 105015911211163)) (lf 69826572574823) (lf 3482023))) (node (node (node (lf 1188963496839159814) (lf 94566053412871) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15235063971) (lf 981890279399964736) (lf 15235063971) (lf 15235063971)) (node (lf 11953940565910645915652) (lf 828750302432985110) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 3293443)) (node (node (lf 96767761850508) (lf 9060679766) (lf 96767761850508) (lf 96767761850508)) (node (lf 11611234469) (lf 123153356292192) (lf 11611234469) (lf 11611234469)) (node (lf 5839151171) (lf 855771894828744736) (lf 5839151171) (lf 5839151171)) (lf 3309863)) (node (node (lf 711652314142883974) (lf 981868289704280088) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148056213) (lf 87966299193352) (lf 12148056213) (lf 12148056213)) (lf 1008928926708908190) (lf 3293521)) (node (node (lf 4228128799) (lf 954862083894837300) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244527) (lf 828759097855049740) (lf 35738356244527) (lf 35738356244527)) (lf 62129856716849) (lf 3219847)))) (node (node (node (node (lf 548875) (lf 9060614155) (lf 548875) (lf 548875)) (node (lf 53328528793629) (lf 1144013269855305780) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200686117023) (lf 6272586620770541846548) (lf 140200686117023) (lf 140200686117023)) (lf 1728691)) (node (node (lf 6346382602072256233604) (lf 837769595309211702) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 810742502000967812) (lf 1144026463994839116) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129207314800843) (lf 855785094336987158) (lf 129207314800843) (lf 129207314800843)) (lf 3293453)) (node (node (lf 46730922074131) (lf 8053899275) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452267) (lf 792721503199559712) (lf 16040452267) (lf 16040452267)) (node (lf 65427317907479) (lf 101166210482214) (lf 65427317907479) (lf 65427317907479)) (lf 3522869)) (node (node (lf 12416393365) (lf 837755300651417628) (lf 12416393365) (lf 12416393365)) (node (lf 7010591510958326464662) (lf 5369282568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15772442819) (lf 3277151))) (node (node (node (lf 1597587) (lf 83569729011723) (lf 1597587) (lf 1597587)) (node (lf 87046201075363972919820304) (lf 100063612010550) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1441187619047604256) (lf 828752501322055700) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 7986667575)) (node (node (lf 1187975) (lf 102263910219834) (lf 1187975) (lf 1187975)) (node (lf 12416589989) (lf 123152819290198) (lf 12416589989) (lf 12416589989)) (node (lf 13758972044) (lf 7010483408616565243930) (lf 13758972044) (lf 13758972044)) (lf 3326231)) (node (node (lf 99516339658901) (lf 810731502521712664) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460881) (lf 765688905285599240) (lf 12953460881) (lf 12953460881)) (node (lf 122610245066955) (lf 999900284157935664) (lf 122610245066955) (lf 122610245066955)) (lf 3350935)) (node (node (lf 120409073868947) (lf 85769960865820) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 8781316788803793485836) (lf 1531963) (lf 1531963)) (lf 1630363545429098538) (lf 3424615))) (node (node (node (lf 90169886736517) (lf 85768752300043) (lf 90169886736517) (lf 90169886736517)) (node (lf 8265006124671624773776) (lf 1144016568390025274) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6644359235) (lf 8191210134026410508308) (lf 6644359235) (lf 6644359235)) (lf 140204310257855)) (node (node (lf 2214731789) (lf 112159515148364) (lf 2214731789) (lf 2214731789)) (node (lf 8633913991695749628042) (lf 119854821310554) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434573) (lf 765699902281170976) (lf 62127843434573) (lf 62127843434573)) (lf 3522845)) (node (node (lf 47830836387863) (lf 918817892639277080) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482805) (lf 101165136265224) (lf 1482805) (lf 1482805)) (node (lf 69825364451415) (lf 1071978769453793374) (lf 69825364451415) (lf 69825364451415)) (lf 3293511)) (node (node (lf 88521223397517) (lf 94566053888044) (lf 88521223397517) (lf 88521223397517)) (node (lf 1532085) (lf 6051252709085342334988) (lf 1532085) (lf 1532085)) (lf 69826572574767) (lf 3473779))) (node (node (node (lf 614411) (lf 819754097288069172) (lf 614411) (lf 614411)) (node (lf 12013887651) (lf 1008911877701107776) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 720658409120333846) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3416479)) (node (node (lf 1812127763) (lf 119853613269003) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 128650914381924) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 999887084515262496) (lf 14295916691) (lf 14295916691)) (lf 3244331)) (node (node (lf 1253401) (lf 9371954879332323426328) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 792724797103849480) (lf 34638307581975) (lf 34638307581975)) (lf 1144036915530023070) (lf 3424597)) (node (node (lf 6375596059) (lf 981883680853770292) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211743) (lf 909828289194442764) (lf 35738356211743) (lf 35738356211743)) (lf 202317723467824) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810731504870522904) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 18143888220177) (lf 864791190724673590) (lf 18143888220177) (lf 18143888220177)) (node (lf 7084410014100092207262) (lf 693635711173345300) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 958549)) (node (node (lf 7527046286980775231620) (lf 100064618528822) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10847144907794593103878) (lf 1008922872817385556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478226456714) (lf 999900282413105174) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3244303)) (node (node (lf 46731190542357) (lf 8053981191) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 101166210785318) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 8191210143922015158310) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3522871)) (node (node (lf 50029859676187) (lf 954848889621086236) (lf 50029859676187) (lf 50029859676187)) (node (lf 9076653869361651826838) (lf 5903624713299868942348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1603345245797105732) (lf 3408225))) (node (node (node (lf 1409359877) (lf 83572212826136) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454623) (lf 1053942376416755766) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575585) (lf 747678906701889556) (lf 12953575585) (lf 12953575585)) (lf 206716307161204)) (node (node (lf 1302667) (lf 102263642062906) (lf 1302667) (lf 1302667)) (node (lf 101166882275492) (lf 139646433263702) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436465227) (lf 828753601236353050) (lf 5436465227) (lf 5436465227)) (lf 3522841)) (node (node (lf 117108525670533) (lf 9371756720948718764056) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959857203) (lf 747678904554258440) (lf 3959857203) (lf 3959857203)) (node (lf 122060489244874) (lf 104465953243198) (lf 122060489244874) (lf 122060489244874)) (lf 3473729)) (node (node (lf 8043618171440365453450) (lf 1144000075715772444) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414164371814629418) (lf 6124994649384040972300) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 131407411765419) (lf 3441003))) (node (node (node (lf 319495) (lf 85771236081692) (lf 319495) (lf 319495)) (node (lf 2617548835) (lf 102262635364410) (lf 2617548835) (lf 2617548835)) (node (lf 124258908455107) (lf 999880487445512212) (lf 124258908455107) (lf 124258908455107)) (lf 140204243140798)) (node (node (lf 3288473609) (lf 116556286296071) (lf 3288473609) (lf 3288473609)) (node (lf 24741897609229) (lf 119854821408858) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 8191147090228696973344) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3277089)) (node (node (lf 84022336846697872777953286) (lf 954846691403137048) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11363716796102272647188) (lf 999881586956746760) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 105785658228184424664121374) (lf 3244363)) (node (node (lf 88521223348365) (lf 819754096281436212) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581229) (lf 7010483400919983849484) (lf 1581229) (lf 1581229)) (lf 140203773485263) (lf 3375481))) (node (node (node (lf 1663115) (lf 918833289358835764) (lf 1663115) (lf 1663115)) (node (lf 29140078338083) (lf 1144019866924924992) (lf 29140078338083) (lf 29140078338083)) (node (lf 50033081294923) (lf 6493992586751244533782) (lf 50033081294923) (lf 50033081294923)) (lf 3547567)) (node (node (lf 10403094675) (lf 123153356161031) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 8053981286) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 828753601907441700) (lf 1744981) (lf 1744981)) (lf 3457325)) (node (node (lf 18143619751945) (lf 1053925883742339096) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578646) (lf 999890383049900040) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 193520556818464) (lf 3408215)) (node (node (lf 10805829787) (lf 98964100268084) (lf 10805829787) (lf 10805829787)) (node (lf 69823216705591) (lf 5682272796012252938260) (lf 69823216705591) (lf 69823216705591)) (lf 974947) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 837753102903230488) (lf 1335429) (lf 1335429)) (node (lf 53328528777233) (lf 954863184614424630) (lf 53328528777233) (lf 53328528777233)) (node (lf 9371810785588483047582) (lf 6493974571253223391252) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 8121147495)) (node (node (lf 647185) (lf 100064618659894) (lf 647185) (lf 647185)) (node (lf 12282290339) (lf 116556286525524) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921869) (lf 82468741365782) (lf 44535388921869) (lf 44535388921869)) (lf 3178773)) (node (node (lf 29139004465157) (lf 139647305891960) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737416605713) (lf 111058526797898) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843353) (lf 8191264187117543702566) (lf 1843353) (lf 1843353)) (lf 3473723)) (node (node (lf 85231410240267290920763402) (lf 9371900838335818137628) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 6493920523659648335884) (lf 12953526455) (lf 12953526455)) (lf 56631493189671) (lf 3539297))) (node (node (node (lf 2483134469) (lf 810733704162213916) (lf 2483134469) (lf 2483134469)) (node (lf 123705863938193) (lf 864793389882146874) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953526449) (lf 8191147083631627206676) (lf 12953526449) (lf 12953526449)) (lf 2089087)) (node (node (lf 1433735) (lf 1008911876090232843) (lf 1433735) (lf 1433735)) (node (lf 90068884478223274941366282) (lf 8053981270) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 8191210137324945391642) (lf 5302214727) (lf 5302214727)) (lf 3277083)) (node (node (lf 7822122132367603810436) (lf 9371765728147973521432) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691405347) (lf 81368558239752) (lf 3691405347) (lf 3691405347)) (node (lf 1826911) (lf 12348686404) (lf 1826911) (lf 1826911)) (lf 3178821)) (node (node (lf 18143888236557) (lf 864785694508711980) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325099) (lf 5903651734897633214476) (lf 12819325099) (lf 12819325099)) (lf 129207784521898) (lf 3309935))) (node (node (node (lf 9739988966106397196292) (lf 954857688331354156) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3422871587) (lf 918839885153534016) (lf 3422871587) (lf 3422871587)) (node (lf 46734412128261) (lf 7010456384819777716246) (lf 46734412128261) (lf 46734412128261)) (lf 3187075)) (node (node (lf 5436219409) (lf 1144030862645379156) (lf 5436219409) (lf 5436219409)) (node (lf 1351104630041640972) (lf 1144037459110953056) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839167571) (lf 101165807829024) (lf 5839167571) (lf 5839167571)) (lf 3162407)) (node (node (lf 100615582834835) (lf 1008889885857857560) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170901) (lf 792721498568917000) (lf 12148170901) (lf 12148170901)) (lf 140202833862815) (lf 3490125)) (node (node (lf 720662262378037388) (lf 864790090273521716) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1417373) (lf 828753600296828940) (lf 1417373) (lf 1417373)) (lf 131407344681134) (lf 3473785))) (node (node (node (lf 42334217805837) (lf 98965107015732) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528357404677) (lf 954875279242330188) (lf 55528357404677) (lf 55528357404677)) (node (lf 99739700883462732043010058) (lf 747680006213517334) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3227913)) (node (node (lf 12013723795) (lf 6845923339) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 139646433427568) (lf 7449468967) (lf 7449468967)) (node (lf 12544308434414017740820) (lf 828755801064947750) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3244337)) (node (node (lf 88520954929301) (lf 8043591149838238384156) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091735) (lf 104465953177608) (lf 105015777091735) (lf 105015777091735)) (lf 15101321377) (lf 3359067)) (node (node (lf 10671579287) (lf 981883682867068980) (lf 10671579287) (lf 10671579287)) (node (lf 96114251527134608588390430) (lf 6493929535256949604372) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 811059) (lf 3473791))))) (node (node (node (node (node (lf 548869) (lf 98965106622475) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 98964100399156) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372703) (lf 5903651739295679725588) (lf 106115691372703) (lf 106115691372703)) (lf 2023603)) (node (node (lf 112711552868493) (lf 98964099989515) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148056227) (lf 112158239932492) (lf 12148056227) (lf 12148056227)) (node (lf 120410282221763) (lf 8781415873493153955862) (lf 120410282221763) (lf 120410282221763)) (lf 3195149)) (node (node (lf 1220629) (lf 9329115236) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 720658411603361814) (lf 16040468655) (lf 16040468655)) (node (lf 47834326425623) (lf 101166210383910) (lf 47834326425623) (lf 47834326425623)) (lf 3424565)) (node (node (lf 12416393367) (lf 9371756723147742019612) (lf 12416393367) (lf 12416393367)) (node (lf 105015642742935) (lf 130854232637448) (lf 105015642742935) (lf 105015642742935)) (lf 7181492323) (lf 3539291))) (node (node (node (lf 1204363) (lf 83571944226840) (lf 1204363) (lf 1204363)) (node (lf 53330676293649) (lf 981884782378696758) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926223028272) (lf 7453205263087864905748) (lf 175926223028272) (lf 175926223028272)) (lf 8523800631)) (node (node (lf 647215) (lf 954865384644313146) (lf 647215) (lf 647215)) (node (lf 12416589991) (lf 119854821228630) (lf 12416589991) (lf 12416589991)) (node (lf 1495237412451287052) (lf 6272613645666841002010) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3227927)) (node (node (lf 99516071190675) (lf 9371648634557661675544) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460911) (lf 693631310173929480) (lf 12953460911) (lf 12953460911)) (node (lf 1558297154224275530) (lf 8781650071668893925418) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244351)) (node (node (lf 102814874558611) (lf 1008892086491807772) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416622745) (lf 7453151215494289850380) (lf 12416622745) (lf 12416622745)) (lf 1925227) (lf 3506533))) (node (node (node (lf 10000375941) (lf 85770967367708) (lf 10000375941) (lf 10000375941)) (node (lf 7084274890716363292816) (lf 981886981401952314) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4765294659) (lf 101165002522644) (lf 4765294659) (lf 4765294659)) (lf 1720444884026638398)) (node (node (lf 7600842271574581133446) (lf 105561169854475) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633859947400709554314) (lf 1008926170815397978) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 747685504442744864) (lf 14966972619) (lf 14966972619)) (lf 3440925)) (node (node (lf 1237015) (lf 864774698050256920) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 747680004065902600) (lf 12550856883) (lf 12550856883)) (node (lf 53332690001951) (lf 111063023091786) (lf 53332690001951) (lf 53332690001951)) (lf 3211591)) (node (node (lf 1279038238836817932) (lf 981879284820557868) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 102816351084699) (lf 7010456379322219577356) (lf 102816351084699) (lf 102816351084699)) (lf 62129856897103) (lf 3359091))) (node (node (node (lf 106507) (lf 94567060668460) (lf 106507) (lf 106507)) (node (lf 11476983971) (lf 981890279936835648) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 7010483406417541988374) (lf 56630687883331) (lf 56630687883331)) (lf 3318163)) (node (node (lf 1204243) (lf 8053768203) (lf 1204243) (lf 1204243)) (node (lf 95119232770189) (lf 1144037459111051360) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 8191210140623480274976) (lf 5839151123) (lf 5839151123)) (lf 3326247)) (node (node (lf 819738705199775878) (lf 9371927857734559154200) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 828761849185206420) (lf 999887084514967560) (lf 828761849185206420) (lf 828761849185206420)) (lf 1144037465621479582) (lf 3342673)) (node (node (lf 6375612447) (lf 954862084565925940) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244511) (lf 855785093665898508) (lf 35738356244511) (lf 35738356244511)) (lf 202317723713616) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 9060679691) (lf 286739) (lf 286739)) (node (lf 35736342749209) (lf 837769592960401462) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200551866551) (lf 6493947549655459119124) (lf 140200551866551) (lf 140200551866551)) (lf 135255098540210)) (node (node (lf 7526974222789667537028) (lf 837769595577647158) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 56628540137507) (lf 1008922871206690900) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314768067) (lf 101165136642070) (lf 129207314768067) (lf 129207314768067)) (lf 3326221)) (node (node (lf 29139004465171) (lf 9329115238) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226791) (lf 855771897982861344) (lf 12819226791) (lf 12819226791)) (node (lf 65426780905495) (lf 999900283486847014) (lf 65426780905495) (lf 65426780905495)) (lf 3359031)) (node (node (lf 12416458905) (lf 864776897073512476) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651925158) (lf 122052099489800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15772442787) (lf 3318163))) (node (node (node (lf 1597603) (lf 83571944325144) (lf 1597603) (lf 1597603)) (node (lf 87046201075363972919787536) (lf 1144014369366769718) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 175926222913568) (lf 738671707447132180) (lf 175926222913568) (lf 175926222913568)) (lf 17114783927)) (node (node (lf 1302673) (lf 981886982677020730) (lf 1302673) (lf 1302673)) (node (lf 1450149) (lf 123153356161110) (lf 1450149) (lf 1450149)) (node (lf 13758972044) (lf 720660607472500762) (lf 13758972044) (lf 13758972044)) (lf 3408153)) (node (node (lf 117108525703317) (lf 810731502655930392) (lf 117108525703317) (lf 117108525703317)) (node (lf 864788446912544912) (lf 792710503452475400) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245066907) (lf 855780690921766960) (lf 122610245066907) (lf 122610245066907)) (lf 3375425)) (node (node (lf 6862900449933387776138) (lf 1053928082765594652) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576115739) (lf 5682272791614206427148) (lf 34638576115739) (lf 34638576115739)) (lf 1630361895557480490) (lf 3457383))) (node (node (node (lf 1105927) (lf 85769960259591) (lf 1105927) (lf 1105927)) (node (lf 8265006124671624741008) (lf 102262635282490) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 6644392003) (lf 81368558632980) (lf 6644392003) (lf 6644392003)) (lf 140203773386943)) (node (node (lf 3288473613) (lf 116557292945492) (lf 3288473613) (lf 3288473613)) (node (lf 1417261) (lf 1144034160576069722) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 8781415878990712094752) (lf 62128917192783) (lf 62128917192783)) (lf 3178785)) (node (node (lf 47832447000599) (lf 918817894920978456) (lf 47832447000599) (lf 47832447000599)) (node (lf 29140480991253) (lf 855766396733407240) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825364418639) (lf 999903577189695550) (lf 69825364418639) (lf 69825364418639)) (lf 3342663)) (node (node (lf 10805813403) (lf 1053936878858616876) (lf 10805813403) (lf 10805813403)) (node (lf 1532077) (lf 6125039685380314759180) (lf 1532077) (lf 1532077)) (lf 69826438324327) (lf 3506547))) (node (node (node (lf 1155211) (lf 837768495797583924) (lf 1155211) (lf 1155211)) (node (lf 15235113123) (lf 105561170149440) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504854511622) (lf 8191075027137100775446) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 3449251)) (node (node (lf 5570224147) (lf 119855828107354) (lf 5570224147) (lf 5570224147)) (node (lf 3288719399) (lf 8053981284) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 999887084515278880) (lf 14698569923) (lf 14698569923)) (lf 3260715)) (node (node (lf 18143619768341) (lf 83570937593880) (lf 18143619768341) (lf 18143619768341)) (node (lf 65425170161703) (lf 101166210138120) (lf 65425170161703) (lf 65425170161703)) (lf 1843297) (lf 3490133)) (node (node (lf 4228112407) (lf 1008905279020646452) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956087) (lf 101164465651724) (lf 69823350956087) (lf 69823350956087)) (lf 974965) (lf 3473789)))) (node (node (node (node (lf 1106053) (lf 810731505138958360) (lf 1106053) (lf 1106053)) (node (lf 35736342732825) (lf 864791190858891318) (lf 35736342732825) (lf 35736342732825)) (node (lf 9371810785588751548590) (lf 6051252713483388846100) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 958517)) (node (node (lf 139275) (lf 100064886964278) (lf 139275) (lf 139275)) (node (lf 10847144912192639614982) (lf 116556286427220) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058124478159274122) (lf 1071957876451164182) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3260687)) (node (node (lf 29138736029701) (lf 9060679792) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737416622125) (lf 130854232694894) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843413) (lf 909818389160575014) (lf 1843413) (lf 1843413)) (lf 3359035)) (node (node (lf 50029725442067) (lf 954848889755303964) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076653868811560468630) (lf 6051198665889813790732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1603345245797105700) (lf 3440993))) (node (node (node (lf 2483101701) (lf 1143997877296545816) (lf 2483101701) (lf 2483101701)) (node (lf 106113677893785) (lf 100063612108854) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691389105) (lf 8191102047635353419796) (lf 106115691389105) (lf 106115691389105)) (lf 206716307161204)) (node (node (lf 1433739) (lf 102262634921995) (lf 1433739) (lf 1433739)) (node (lf 1400875) (lf 8053899350) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 747682205236772890) (lf 5436465223) (lf 5436465223)) (lf 3162395)) (node (node (lf 117110136348821) (lf 6863008534118911098904) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187619) (lf 792714901499052040) (lf 3557187619) (lf 3557187619)) (node (lf 122060489244826) (lf 999903583229689918) (lf 122060489244826) (lf 122060489244826)) (lf 3506497)) (node (node (lf 8043618172539877081226) (lf 810742498980167724) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629402) (lf 6272568601973985820684) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 130857656139978) (lf 3457387))) (node (node (node (lf 581639) (lf 810742500255236140) (lf 581639) (lf 581639)) (node (lf 2885984291) (lf 1144016568390123578) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128323) (lf 5903651740395191353366) (lf 46734412128323) (lf 46734412128323)) (lf 140203706269886)) (node (node (lf 5435957257) (lf 116557293224020) (lf 5435957257) (lf 5435957257)) (node (lf 26941055082509) (lf 1144034160576168026) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220432) (lf 855785095008075808) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3195173)) (node (node (lf 84023517438318590189256710) (lf 954846691940007960) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1387172460461588500) (lf 720660604922314760) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 105785658223678075989245982) (lf 3342667)) (node (node (lf 10805813397) (lf 8043618184630142189620) (lf 10805813397) (lf 10805813397)) (node (lf 1581213) (lf 720652910891106316) (lf 1581213) (lf 1581213)) (lf 140203773485231) (lf 3408249))) (node (node (node (lf 1155085) (lf 954862086109429812) (lf 1155085) (lf 1155085)) (node (lf 55528894275619) (lf 1053947873974894656) (lf 55528894275619) (lf 55528894275619)) (node (lf 50032947060803) (lf 828752501456273430) (lf 50032947060803) (lf 50032947060803)) (lf 3383707)) (node (node (lf 12013707411) (lf 123154362990688) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 139646433427558) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 828755800930730020) (lf 46734814781461) (lf 46734814781461)) (lf 3522861)) (node (node (lf 1261025489527685140) (lf 83570937692184) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11437512780695877238806) (lf 792726996127137800) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1585320401457250336) (lf 3424599)) (node (node (lf 10805829783) (lf 1144013269855027252) (lf 10805829783) (lf 10805829783)) (node (lf 69823216705567) (lf 5903633724897170210836) (lf 69823216705567) (lf 69823216705567)) (lf 974931) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 864774700399067160) (lf 1597573) (lf 1597573)) (node (lf 53330676293661) (lf 100062269718582) (lf 53330676293661) (lf 53330676293661)) (node (lf 9371806279240076607646) (lf 828750302298767380) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 8121147479)) (node (node (lf 253963) (lf 100063611633671) (lf 253963) (lf 253963)) (node (lf 12282355879) (lf 1144030862041350228) (lf 12282355879) (lf 12282355879)) (node (lf 42336231399437) (lf 999881586957139990) (lf 42336231399437) (lf 42336231399437)) (lf 3195157)) (node (node (lf 46732801187861) (lf 702645111464624152) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446957) (lf 122053643190352) (lf 62126769446957) (lf 62126769446957)) (node (lf 15034122392) (lf 999890383050244134) (lf 15034122392) (lf 15034122392)) (lf 3506491)) (node (node (lf 85232590831888008332066826) (lf 85769960734748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719513) (lf 828743704692031500) (lf 106115288719513) (lf 106115288719513)) (lf 61029808136231) (lf 3375461))) (node (node (node (lf 4630618117) (lf 819740903148535836) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454621) (lf 864793391090106426) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953526433) (lf 855785094202769428) (lf 12953526433) (lf 12953526433)) (lf 69826438225983)) (node (node (lf 1695879) (lf 105562176798784) (lf 1695879) (lf 1695879)) (node (lf 90068884532267569981440010) (lf 139646433362006) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 7010501426313609642016) (lf 6375989323) (lf 6375989323)) (lf 3293467)) (node (node (lf 7822230220957885309074) (lf 7084387477402337886232) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691405331) (lf 81369229328392) (lf 3691405331) (lf 3691405331)) (node (lf 53332690034775) (lf 122058139484228) (lf 53332690034775) (lf 53332690034775)) (lf 3195205)) (node (node (lf 15944730714125) (lf 918828890037256236) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325083) (lf 6051225687487578062860) (lf 12819325083) (lf 12819325083)) (lf 1957999) (lf 3375473))) (node (node (node (lf 9739988966106397196292) (lf 94567328825388) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6644097059) (lf 954868682172563520) (lf 6644097059) (lf 6644097059)) (node (lf 55531042021381) (lf 6051252714582900473878) (lf 55531042021381) (lf 55531042021381)) (lf 3195139)) (node (node (lf 10805715085) (lf 123154362794070) (lf 10805715085) (lf 10805715085)) (node (lf 1351106279510409228) (lf 123153356210272) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107603027) (lf 999900283084193824) (lf 6107603027) (lf 6107603027)) (lf 3211559)) (node (node (lf 100615985504407) (lf 83570937479192) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517816152213) (lf 101165807435784) (lf 99517816152213) (lf 99517816152213)) (lf 140202699612367) (lf 3178833)) (node (node (lf 1302559) (lf 864790092555223092) (lf 1302559) (lf 1302559)) (node (lf 864793395117523100) (lf 747674508655378444) (lf 864793395117523100) (lf 864793395117523100)) (lf 1144045712696787118) (lf 3506553))) (node (node (node (lf 80999653353768227677749252) (lf 98965107032116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55528894275589) (lf 112158239801420) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291179273090748661770) (lf 747680006884605974) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3260681)) (node (node (lf 14161207443) (lf 9060614244) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 666609718516678668) (lf 7449600047) (lf 7449600047)) (node (lf 1531287650685190164) (lf 828759099599880230) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3260721)) (node (node (lf 101715094462613) (lf 810733701544968220) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505339063) (lf 12348588040) (lf 135802505339063) (lf 135802505339063)) (lf 15101313184) (lf 3391835)) (node (node (lf 12819095707) (lf 9371927873127721943092) (lf 12819095707) (lf 12819095707)) (node (lf 96114251522628260181950494) (lf 828744804740546580) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 679987) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p29221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x55274ec3351ae13a6e0fb80c69c7b38f415f4d6f80e635ba725c5251ae10a5602a8294815315540548e4b0f191a5e34b80a89d3319ac0414e97864e031a350c7bb0d413a562f284d69d2701ac7194e918e8a19e2747c3a1071d394e729822e9cf3112c73c46dd8dba02a2746c2f51be13a262ce8d708ea71f943a9449580ea1252348c05101521a443f1867900c200146f94e1b81c609223a4c0a91c36055a34ac0a90d221a543f187d30cf21d24744846a9d170e1c20f449780ea125a742c1eb00d23a12744c00700c13a1e1b686aa9d0b03b41b68e329d0700cc0414e8180a211b273fc75f09ad1a6e34d80a89cfb02a434887e30cf2018273dc05102e6055a73cc5a9090139de33e87629ceb1a440544a698c7e108c2918a689ce714146b84df39be60a52735ce6b01511f263f587c90c0139b60288e6c9ce30ec41fc46fd8cfa1bf2737c0d300cb01440324e6d806e017270ec17301a60bbc3554e018ae21362355c0510d561e3c3728293001e001470046ab80a21a043558e1c8dbb1b7414c4e6b8d2e1ca63dd87289c0702a4701822e9c1300540548e090cbd1bc63c786f09cd3080c1c74e6781e6399602c820502c91d063e987408e9f1cb43a7466b8cd602a2349c6930151382e1d880a91c16067234fc03500a2034c0dd805f0d3e048a731ce4f085d38de71b82289cc30144065807f00be397e33e86889cbb138c29f85289cb714fc56e4e59860a106a15dc06b0575395e1f484269cab1fe438cc7eb0e31394e35386d28ddf1eec3774e518ece1cb4347468d8de21e3c3464e4f8fb21cca726c78f0cc918d631a87e98c761f5c3f587e89c971eec34b46378c22137c31b4e319b3215d26e8c6171c611dfe3f5877e8e2f374438b47d98fb61f6234cc699015139263bc879b0ffd1dae3f5876a9b270cd41a946e98dd2364c1914dd99bb21c5a723c33506a3185c1a84e458c4a15143224e438c22186c31a4e4186760fd41db4dc381be370a34fc69f0fca19ea38ac715138d38c619a8e309c7f0af471ec0a91c121baa71dc7e30dd138e63e986e09c6f1b4c33ec7d30cf938d60b982289c67014c0548e1b02b138c61a8826b076d38be3fb87168d0f1f943434d718c0218ec6b887c69c5b37843224d798c2235e2715cd630f3d38a66c385969c331b7c70ac7e50dd51b7670c86e08cd71a443f186848ccf1d3c054866b0d35197636e86e50cba199c33c874d1c29389e34a80a89c2b38540304e258fa61d22711c20300b20df40b44e218dca1e3c3a64e1f81da385a70ec05d0006055237dc7e50df5385e70b80a88d4f1f4c3534e1b8d4e38663e986949c2f1a5c6c681548e03199c3804e15800e11b26e1c06f03aa370a351c7e30d45384e029803701a605cc6f7c05d015237bc33c4e118f761af26fecdfd0db9383e0f481549c1b1f8c36e46b98fca1ae23a2c7e30e89382e35c8e098fca1a4a703c43b08353816367822a9c0737bc36741b380e206ca354c6a90f761b8a700c15500ba37fe3518dfd8fc619e26fdc7e50d3d360e03a8d829bf3199c3724df78b0a16ac6efcddf0f6137d63fc87b38fd61eca6f9c6e50152199c34c4df184b60a4a37cc32301521be46f7c7e30d21370e023808c8f8717a4338c6710f851fd630d86770c851c562a689c28833378432141b780e206da20bc4190182105a33ac6750e2909ae6e1871684d309a4135860e8ce737742b9463789f61dbc31b86730fbd19de3fa86770faa18ca6f6c2190ae935e66f08d789bd702142584de98c3a18ca6f3c199038535e630d86448cdb1f5c33687e91af11c163f587048cdf1f643378733084d1fb63f68d789bcb185426e84fa9bc7081c20d80c50ad5372631d85771b921fa26f0c7f51bbf19dc3f3c7e70c7537766dc87949bb709940184dd98cee1cba6ebc6270c8937563978dd3844a10a26e8c6770e5e10a26e7c42906ea3736397870f8fee1c3a3b6c76d0cde372e3f6863a9b931fac3ca4dc789c614a2383c707085219bc3994dc58fea370e3fb87029b830d4c6c2c63b1b0a1c1a6dfc21f1b7b10a46ddc7311b7319b43f4863a9b6f053c1ba47cb8f961802363c6c71b6b1f6c3b6477d8efa1fdc36146b38ce61aca6d9c7850f361c7a6d8c7f70ef936be337871306e936b630087810fb61f2a6d5c7690ee71fdc3b94da98d8e369e3ed87069b4b00ac01685909b4718b46d0c14f0a25367e18582c49b3b122c25447bf8c82179c3fa87f70f7d366e31985731b331f643ed87969b2f189c1f783729b2b185426e84f885cb098417282c486bf0d7c07b813a9b271f8c37c4d91815e02cc2b247238fc61c8a6c7c0b3018609226c6c7bb0d51362e05c80bf00613626309859b8b36361e31d87a31b0b1f6c3f6426584c609943074d83898e125a6c0c4cb018d13ce07c84f29aff07ec2b247898fc61e22128c0ad01760932125c251015e092a6bec0c10499159e071832e8ac7159c06185629af718ec21387e90fd61cc26bcc6110c7535de23c8d758a4e35ce31d877d1ae31fdc3f34d6f861a0b22133c267058935b630886350b2e35ae3eb87a18fd61e826b4c2d91acf18ec37a87c50fdd359623c852a9ac71fdc3fa4d618c22187c31b4d5f8c22188431b4d5d89d613b40184d5b863e17b26acc33b07c60ed26abc26706120a826aac53f1aa7138c2934d51863e0b62319c6110c65) (ReplayFast.packedGroup 6 0x18ca460c2250af5218e09a85028f0f13a429a46c98d921e0c48487870e421bd4034806700d623f443182db063e3c3c46048fd80d201ac1e783d91e1923ce30f88ed8c66234e7278428846708f411980c6909b08242bf482d863e0b6a364c8fd11da3bf446986150d9223cc2ac882d0caa0f8442648e3823e071a426c06900ce1f4431d86cb0e423c44426857f04120712416c6c911e6156430286190a6e238c48684dd0c661f5c3b584fb0afe14744168115039e213277ec6c90a2e23ca47ec06900da14ac27188e2916738bc36142c1858216e2364cf1711823c6436488b291031b3431d46c980ce01ac77e83cf079a1b2443188810dea0b7413d88fc9e3301a40358f190be6185c1dd88810e3e0f6c3658eff10993c66034806b0fce18ec71786cd07763bfc19a884d07b6220278bc06900d60f2c45983d311023c5630b87e7066a38bc1dd4f138c3e18d2788c06900d60f441dc88b29e1f0f2c1e98f0d91662204785c33507753c2630987e69e0f09841634f0580da019c2524f038c223c0630c8634894b13442524eff80d2019c77d4efd80d2019c1e8884d1df7087c0e24ef98b0a16ba77bc4c90bb93bd626f852a9de701543a68e251bf2389c00582949de301bc06f80c68f8f16943d787c69ddf0ec41ff4eed88da3bae74880609dd30bc421186990e560fe2773c03908da3b96748805e9dc707f407d81ae9dc3108c0f2805c9dbf07bc1b681549dbb03d40fa81cb035d3b6e068803f0942020a081c1af0366040c29a4ed98cf2018276bc20302c93a9e2c78ea69dab18bc3284e0b80d60bdc7054e3d80d60bdc1d88e3c9bfb37f414a4ed38f5a1e04293446f88de0a5a768c0590406031a767c0330942017c72f808082ff05fc09d4ecd8306091a74dc0591d350be617c8e269d970ec40f5819c9b03081c6c046ed84ae0af437682829d93111c23546d18456020434386d09d8f111c32f4e2189963b1a6c0c3131b0111be710846e9d8f193c759468d85aa1a32762c33507693b0e25080809d83060c0b44ebf86a21c1439884269d7b36343314ebb86763ae61db8eb79c5e1f9a75ac50b02b138163a88e049cff1d4473f4eb386261782758c41f079610722e8c78f0ba13a5674a84149d5f36141a84ead875a0672132c26505193a7e33e80609d3319a43814e9586261942742c44708d93a0e07981629d03193c189841c9cf7361c2cc4e79875a108420a4e7583c206ec01a805c8d1b00f412b807f0d1a0af2374c06b05a2095c3744e6183da1d42376c6d90dd939363cc85729c3b1d743e84e1381e605921cac1731c1d0e361c6860707293806710846c8dd30bb43744df380ce3a623fbc0551be51b7602a86dc8fe7037474a465d80ae19723f8c1e31c251fbe02a8e4c8fd7035c26a47e5897238023f1c06d1cf11f6e17d8e848d3f03ac34f47d380ce39823e5c1e31d3d1f160f18e7a8f7b078c70e47bb896e3a023dbc0671d050186028806080c70144031405f80a2017a2ccc6130b310676034819c85270154149408380ce020a15ec06b0579067e034819e834701a40d1446d80ae11b203fc06700fd11fe036847e88d7015c235447180ae11c2237c05708dd068603481a0852f015414b429b80aa0a6a14cc05505310566029815882af014c0ab415580a6055223ec06d08f9020603380808947134425143558c2e0d521a9c61706a50d5e30b835689ff185427f44fd8c2a13f227dc61509f50afe03582be890301b424046398c2218e227cc61509f1165630985948b2f184c2cb47ad8fb61f2a3d1c7db0f591dde3ed87768e271f6c38946b18fb61ac23cdc7db0f451d663f587588d8b1fac36246618fa6198236cc7d30db11d463f18e748cb71f8c32d473b8fc61d4239cc73b0e711c8639d87208e1b1cec38646f78e761bda366c73b0d991ad639d86b48f331e6c3cc47858f361e123bcc79b0ef11dbe3cd876e8ebb1e6c3ae46cb8f361b2a3d8c7c50f6d1ebe3e287ae8eb71f143ad47a58f8a1e92334c7f70cd11e463fb87b08e5b1cb43c847678e5a1d9a3a1c72d0e851e3e3c787bc8db71e3c36d478d8f761e3236ac7bb0da9197e3f2865e8e7f1f9439f46d78fca1b5a31dc7f30c751f463f8863a8f9f1fbc31d46018fa218023e6c7cf0c011f1e3e686008cd31f1c30040158cd20052332c6650029198e33180148cc3198400a465f8cbe005232dc65b00290176069805100b93aae1d881eb05ee0fe2746c0551d19383e07680531c1d3aa60f08ea89b27185c6c94d9f80e6367a1afc04b06bd0b9603982e4892301d4248409580de0252048c06f0121124e03a84928543016c15042cd80e60b32162c07305890b1e03982c6859301cc164426780e6099a165c0730595058e02c816282d701640b5408f80de023a046c06f0119024e037809282cb01640b241b180e206c20d7c071035d06d603881b49aaf016c6ab46e98dd20af271bc16d0df5017671b805c9d5301a407581bb03393a9e2c680308df703cc0b3c05902cd1bd63e286f482d301640b446eb8df61baa752c3d5048d39ae2a6854b1cd60ffa751c57d04953a862be8e7183f615aa6f8cd8f0ad51bbe2de86030ca91af637786bc8e571e3c39546e185f601540f58e710dc237c2726c2fb03d60ec46f883ff0dc31b843e987268eaf1cb43ab46b78fc61ada372c0151c9a1b9274fc0e902de)) (q (ReplayFast.packedGroup 6 0x3f7602d805908120e326d5c4dd1fb636ac6d14fdb823637927ecc67f0e9611ac003805e9faf0bbc3fb465d8cba0a526e6cdcd08513f5616683cf058d3f4e17e82949fa3135474f87628e8312d424d847d08c21d043aa4e8b861e3a2a7e7c0b30162193c2f14fcd8c5e194a7e5c52303453f16229860e82fb05f40b24fb781fe05aa7d8c1d102893eb646986389e6336d439949e3848a15fa4cac4c90b62114c249471f9e621c7a3c1c7b10f0525fe0cc8fa892a31e44381492d925a254448f811b13292546089811f12a124b6496897f022a278a7cdc8111042047c40a4f859f0a20ec08d88449f0b045408988769e631e142944f298efa0712607c07d181d17de2fb85f91f6d387631784090ca937f62d58df50c8112be24584ae9bd3161479885aa9ad7150429344a39c3a128a659c5c10b0e16aa654c0850959303e0e486c709f9300630b8fc4911f3ca43d44029805222e47af888e97eb37f40304be38a7a15da42fcde91ad63cfa42ec1151bc900a642e802910be20e46db88f110d63ec4466806f00e201f40cc8bc490bf217442f833b11b618545f18bf51226243c5fdc62b0b0e35c25fac07500e616f42c08d710c56243a5f1c07500e2136c26f853b11e12f0e16b8be2977b160c3098d7091fb053c64a48af89a219ca44bc61710c337742ba476d8eda379242fc8a310bb18447af8f13112d216e75e87ca90af2f1416a8cb2907301d403784ae9053116c2ca47cd8f9a1dbc27c481d8ede1f32409c5bf0c850e967c187d680533e3c1d28029103a0f5442d83a310ae0ea4409833b0c4220a442e811b115920a61eb8db710c20e8c42b83a9102601c441c8829022606645fa814f10bd22b67c3835291532f0c7cd83b11f5921c62cb88438f4a1c2240ec3a5111e188447e888f07ae210c38283a90746207443888498666044c1a9483d86660d4a414c02700320ea41d1813a80530e947c78029111e188403a8027003201cc1d483a3103a21c419983d70276210c08983530e061c2c3b9876f105222a46db88af115a053c271851317f630042918c0e90533794456402987ae10fc01448179b4e391a014c3a3074a1844014883d109209ec7e24029804e0ea400c83a302760b3c7c7806f005201c45e18f85181e32a45d78bbd02de205c146882904f62efa7c2c3a90746009c00c813b178601bc1d884311f093f2660b81bd172d3f1e23a84771c1132a616982d5038232a41568ca2981f01bc0388b9305a60b5460782ad18112f1e5d78bc106da2f1a7d6c06f00e23eb47cd4fc59b0a391a7e1c7d70e0a391a5e8c07500e2156429c4bc380e62f0c5e881bd037e306a5e8cbc300de01cc5cd81bb17a13f0623c85aa9f7f11e42934fbd89be13ea6dbc07500e23eba606c62d1b6d0e9645c8c0d07ae21540cc88f111460cec03a80710a7214ec474853d09b613a446d8fb9106a0e94444811f06a63eee385876f1bc93ee6316814f022a144c6d584fa8b5f161415c84790b5d3ede27d8fb586a63ece3868770981b30347d8c3d710a93ebe274853a981b3ebc7d881b900de009c00c807300e20ea41d18835027622240898b9318120b546064fb1837201bc013801900e601c41d482ad074620d409d888902262e4c60782d318193ebe1ea886a9f5b3eb41b68bf518ae07045d74fad80de01c46528c0b03822f027d5c7cf0ce2179a7d4c2b9077616b47d3c7b10e393e963e187ce994f1f3c3d28594978701bc03980711786329c0e08c0c9f471ec42d64fa19bbe16b275cc33b1d713e7e3e786710bd53e762c285969f3701bc0388c139f0a304a1bac62106e93e167c28c21037e2f526d7cdaf0ff5304e6098cac9f3335cc2944f878e1a3e1a1bac3750c6619d43f04eb983323ae27cbc3351b813e562a085289f2700cc02f8e5f0f6d373e310833b07c6373a7c8c3e31b793e3e01380b502d53e3633887ce9f17137c77ecefd1b953e263b684f89f0f1f843194c13982607045e34f85837606f45d046678cce11aa6ffcdff02a93e0e30b8db89f030ae43f38e2f07693dfe136826f0c1d3df66aa8f7b8a7e1dfc3ca85749ef3015412a865a9eef03b43a44f7585f607cc7134f73808e3dc607082e301213dbe0ff83c5035d3db631186429ed7038c7b4c1f9018d3d9e0718f6583f6031a7b1c1f9060a10ec20a4f618b0a16627afc6111ebb1fa46af4f5b863e35ea7acc8d31abd3d5e30b8e2c9dcb3b94235437981be2ea21b8c3710bf20de27aac52308f93d4e02581409ea301cc18580c69e9f03a40768b929e9b04040db4f4b8cbe19ea3a4c0530e911bae17683230dd60aea7a4c2ed04ae0b4415e43258bca0c927a3c1fd01f605aa7a2c1ff078a0c2c20a4f439b4e1cca692c2b90b8634927a0cd630c813cfe2c185969e7b160c3344f3789ba3cda79dc5451c8a15d479cc7990ffd3cde72284fb1b6a1fea0a2c0f5035d04fe0a2801b027d3cd63628794921b185c3f346c98d922432799c6150f9d3cc62ca879b0f693cbe3b684fe9e5b185c3e745ed8f9e19c42f64f2b86663ca638683509e4f13743b584f89e4b13a42814f238f9e1ec42d74f2186820d9a78fc71b1e3b369c6c949118a7a14da364c6c912223c6e30d8f198c2218d2786cf0d09f53c5e6da871a9e23122c29a4f0f835614da6cccd990c653c363b787df0c653bf66da84fa92130c2c20d48fd8fae) (ReplayFast.packedGroup 6 0x44c60838502a25f1ed43d185a4a25b012c28150f18c2e43c2895c3ef1af537d62e790f31bea3db2894c66f0c65449e1a383c8a24b138c548512389be448626e8aa6a23f18546dc511d88b63e2288dc5cf0c461902810c33320412aa62a68aa8a233046c2fb511780fa072288ac0df011924d608a8934a227185c75751118f363cfa876c27b21111e9e87687a6a21f1514320510d8c0a1952885c7a51e7d4426199862b0cd1441e37b870d085e441c16f4d6d8c661f5c38283510bfa35b2883c1c106ad44164218356a20708946ee50b3a16620f2880c0c1048d3e2630a8f88a1fb185487e87d096532ca46af50ff80ee072287ec76f1fb543ee0c983c8a1f309ec438c58310e243d2024c049012943de13d90f586660d427e2c4511f8943ce2c385cf0b55329e2c28ca6894f116c03e84a6a1e33cac31d50ef8992031a876c76f09fd43ae2a28d78a1d3114c2c850e789e206b429b50e59102070a871c40f0c6b18bc32a45f78c2e17dc31a50e188b6365286fc54510c1437630d862315d5436e2c28e2896530ccc5944969843e085c4b450d9a03218ca86bc21f21614356312854d1c59434e10c8ddca1a308644304947928e263a6cccd990ae92a862a28aa0a19f0e741c650cd8c22184c50242e785ce0b8c15a50cb8c22185c44250c98a06146c09d4db39b660eea863c1ff08351cde39b842ea18b00b400f8140a187041c1a950c18c4e0fbc321426b84d63b127cbc6171f2d3c7678e87b4a17f1dbc3d350bd89920c3485e50598b7e416285ec2cd005e125a85dc3331d3220f285cc5c50fe942de0fe80fb036142d62ff84faa1673ecc27d50b18a7e2182857c583208d42b608f90ab843e0722854c8810391429e2c18ca6a14b188c2e28640924f047c08d8926a03340643eb50a389e6183a555c54d155542867a1842ea13f087c430509d81ba39fa84dc42f1c9e18ca84ccdbb0855425e1f48a4aa12b18543b64f3d8c523cf2786c61f1e19424e30b811f1df9406e08f901a9e633cc46f250919362047c54e508f8c2218544f4508d8b8a3db2845c1f5018d422630a811f2101421e38c8d58a10b0e7c1c650838c3a18d2840cd8506ad251e10c8946a0ff087c0e1507d843e29e283dc1f50499395672a86429e47184c2c28f22a0a313745fd4fd181ae3f42705c1eb1c1538f60f58e3c8da3033436845a38c46168a7ecc0d71fb11d062248740864b03741924f7580aa3dd2777c2f71ddd1fce25d87f2a063187c828403d807a40c27e5c1ed1f953b0e0688ec29ed70c147b54fb989ba3ee2767c0d11d9d39d60ba8e748fcb036c3f247e3897a1f8a34fc1750d3d176e25a85daa0f3080481f5033807640ca0bec1f702f93a2e1018e8aa0ef0fbc6eb4e81840e3a023e5c0530f951ede06587b685cb0c2c17242678612099a83ac59f0cb941ce0d58538a0e301a40358f0aa0df132c18680c6a0db161c791506b9b520d4a834c4d10ae5419e13d82dca0cb187c78c5063847e15fa830c1ab20910b6e6b382daa0bf1bdc30b863aa0bb0d1c1c7505b88123f3282cc3e11f99415e06a865ca0ab18341c9505389920c342da85dc8cbb3bb432e45698996081c3278568a0a3137428a504f8c52187c3128af6a09b2a6422d8a868fa700cc3e9504b84aa0bec149504989d214da76ac201028919de30d86768bb7112424d847c8717106c76a8414870b163424485b684d301d402c838b070a09a43078453006117662ec80c50bb5411e1998d709fa7167c7e95045839a023a821c4df09f119de33b86408da300ec36850418dbe0a4a6eecddd0af540fe29881b085cb0ef4172503d86d23d1281dc3a1114140e61e7808c8e6f1e6439b46db8db60a0a6a4cd4d1a9216a4691415783e2142c0ab5037906218447898822a06b0c7c21750338382033404043bf817600840e783bf035d1b460e086d0a0630b5c041502f87a21052816c3690db940ae0e782469a4b0fa46925029857235622d1c5c50b45202e260804f03e2142c40580d505de1d443a486790006017a813c25b0fed245e48b831f11893f8e3178fe29f0f3e1c6c9502584be097433450238b3a408631986690fa9407e010801707a60f5c09d501d90a2087c4624e8785f63a1a80dcd85107940663828356a01b02ec056900ca02f323c0b98cd897932f2465781bf17ad2f260e081bb1791405630d8640a027122c2db5011811612c2807c2551fad40360c7824ea017112c23e4f7783d23dda804c3d1036d2d5e30887e98fd218e2598c867110a09ec4814b298fae1c141a843a5874a18e2593cb2716662c940de8b30964f2c9c59481bf16ad2c9e0e081bb164d401e05d80ad02da093c7f947078e0e364a776c013000a3bb2802c03900be118c39f867a9fe701647f9500384122182800ce6d0cf20a443a84ebf86663afa773c4471dcd3ffe4478f3e9ffb0f841cb4ffb8e7e11827fcc3ef1a293fde2e287be9fe71aa47f98b3900b23fd60b78b4c9fe701643548b5e96a7008400b813d07b60502354c6a902e605d45ff46a9983e05c4632415985361aa40ac4b3f96a605bc59f4ff182e6337a7f7c05916aa2d9c0b78b409fdb19147f5ce4d0ffd3fa61f78dd71fcf109c7f2c7391001300e0b9817518053e6e40a8e4710353e167c28f9a9fc7016c02c840f068e0e5a7f0c05919222e040b98cda9fbf016c02c83410725))) (q (q (ReplayFast.packedGroup 6 0x11a4704524d9062237c05d80ad00b2008400b88510276092410c811317ed492e3028021002e0f5c8645249923615144725247823e370247bc11f09fd237e47b88dea48b016c684850b1a1d49063058603072523de47b861f2481490e19a8668a4833c6447b4ed9806e3de476c523f8982155291ecf4b00c148de2858173167943362858002a0970cec1f183728dcb0954372904a864b0bcc1924eef83d63bba85ec5b5217900f6067803ca08f185c866417d81e605f2800c617208d3f6602a90009f8f01b47e34e1780a6385a774c1e51dd138062cf8e011fa53b9601c805e800705cc7ec8d8d0f8a00440018ee4a14342846c951459b72372c3988da7228a10ba797c6151e5d288e91b8a229f6b3f6c19a8fb4a477045477e5239842e1b1a91bd065146948d608f8d92a467379c918cda91b2548be122840c88570c7c21550838c22420a916c4830a691b1e26f811509f61b1c6f3522b860e3d9a206c40d0816031a914c5590afd464e8c992048bbf030406185de9fcf0fa47f3522780e201d429d522587220a8c1cb522382ba0e4a5a5c17502de2d2a910c60b0c060e4290fc29d04e1487635c867aa3ab186c8ea493787d224da903c2070835476e27484ed036d413e9038a7a9feb413c8ed42d985720b62354c6a916be3fd459c495192a216b290dc4791be93486168842699ef0b447624bc39a422f0c67b521987d20eda90bc3010591485618083070b71484e18082c49a5307f40b24cf99a522f9c16b8cf89d8700fc761521184c20b2a907c1fd01f6058a906c1ff036d47e68fc89b688a311442484ed787263b5c1c7520ba26a2a9c2a28ac8a38b02bc8e2508f8c2e423a8ead04f23a9482618985e2a3ef47dc4e94f778a163dda903ca5907c628e2902c3e90851480e24384a8a243436c8908a92834b069429b51ed87d229028f3d1e723d948065248545148947fe52f83e9148547f61c991fb81fe183a8fcc9db057228228fbcafb057229628f9c34923e547d605880b30bc547ce1a58030a3e3340c2858c788c8f19043238623149e0fa453951ef9a1e2e146968c950f7a337a8f6ca3f07ea28628f4c39323d20e3a8f5c53d0a6947a618582030835259e52985cf149d022e04584ac92c718341c7495d87d20ed24a2c3e31289256e4ad89630a9a25724b0c9670a7e25828f3c3ef07d2284a8f2c0f701f2183a8f1c61b2391478605980c3049d477e1a5838e9c7b096c71e51dd87d242328edc61d157147662778492a3af041c84051d58c462ada8e9c9cd04f6281a8e8c2730569473e2c18e98a39b126c7e84ffd8c4a3ff26d0c54d1b41298626f8a609b43138c6d051cb93a209ec5054e498c4a392432051c98c4a189c51250638a7a418a8e3cfe50c851e7e2c286130f3d4716059856ca3870fbc6f0908ca3830fbc7ad51bf8a7a15fa74cc6131d3146f679f8a72a24b184c13d8e28a1b7137c8924d658b82436a3c1c7831ac946ee30988609d5f184c75751338c2644ca447c88f0b2d3ff63b98d6309c615342898645028e3ff2724ce490a2544c6309827b2262372a8b6c53d22d944c66d3913106ad3a6613d83331d3146e6112814f18c946de143828b0061394672884d4a3331cec34250db8c2636e43f390db0f821e442f482d1233146d62df8658a043188481051b384f6270a881c4d1220546c630987e89df311cc77c517ba2f61c0a8a1c4e3228614a28d7c6970f1a154a8d6c76b1bc946ae3098f5a9d3318b474c90f48f3f09ec19986690f3e3e728d3d1a71b9546a6199811b06a5469e199862d0f5937762688ddca16b046c6e58dc11b6a42d28d2c3e11eb5468e7c18730a34336e43989034954b15042a28aa4a33f170c8cc4dc5a0ee371487a519d8c2636e28cdc6132101256e2a0854512b546662c285aca32f185c71685f91b81465630b827b1b96369c3cd83510bfa165a8c1c31f1ab6460c2134fa38f9e16147d151939e860d4a8c8c7050d5d450e8a18512a31f131c2b2518d8f0616aa757c27b1d5d3ebe0d58faea3171dcc3f351898a7e15d23c0c4e30a7e1e0472e4fb582363ed28c3c0470281461630a8efc93ff27fc29d51838ce21cd2530c4dd14c146062658564a2ff03fc0b3517d88e612a27d2c31f1f493e7e18f8f9ea2f736c429451798a8a42928bbc4e30a7e368a8bac5c1229d45ce2e285e8a2e32bf479b8abca2df14f42b9516d8b7e19428b5c53d0ca93e5626f8f94a2d30ccc31083729faf167c7eb5167890612a28b2cf190c36188430e8a32a2c7161c2e085ac93ff131c2b549f7a2c627fc29f89f6a2c715142a089eca2c308246de515f8666370222ac455006145762018654a2b71f9c6d88d64a2b337141a94e1f80a6387a726c7d10a8a39328abcde10c8145562a286251fed430e26d85ff21853f9e7f38642a0bb10041a3839720ba0e7c0b250c3a186140a8a9c21f227e07228a8c5bf0bd1452e18f914aa29f0c7c2f4514d89a217b28a5c21f0c2e45266dd842ea28f15146f6514585ae0d5a3c0c7810eee368a7a0c7e70c4617142a28f40a2871ddc3c04ebf863e09ec75f488f8bf2223a8a0c21f0ae944fe30b8880a26709ec8994aa18a822a826e0c6171b8144f63098ca6a2770fbc722513984f643c289bc04701c2023289ac54d0a822aba7aec6111eba28ba899cdcb20d7369c8988354838f0ccc089906b038d) (ReplayFast.packedGroup 6 0x1074865891b110a0fcc450838d07260f8430683471c8a3cdc45a841b0ff2235c8428719025e14dc5a08851033223ba1f9c18d020e2e2448d83f31e6e34541b69244883b492446f437f906202fc05d856b11be344c0c780bd0176016c02c804f2196246c924880f110a189428d88d706fe34541d481e3118a089c64c903b06d20fbc6e28fe9083a3fb41778d4f10b62e2a64cc8c500b632645ba8c3706d200d402f81111bfd345626e862500b601642898e4916aa320464f87750986167c069876b1dce36521bfcb67185633246778c6f006a04441bf4d13906202fc05d856b11be01640c882092196492444283f31713146c46b43f392361894407805b00b2013c26e85750f2a1e5c3c9876b0eee358c6ca8de50a26144472280431f2a496c1f088c506fe0e3464c437f8a0e18942a285750f2a1e4c3b58d63204a365472284471d7a3b7a114cda9038503be7f2920480c708a446f8b57118a018c86588851ba203bc317837f07e6400c30c88df118a242c31788a10a36235c26e846708d2203c02d804f1712407410982271b721c443ba8d150a2605446894d158c5e228430c904b07a222d2689c33305220a3c2ce8e090c021f340228f2a9713137419985750f2a1e5c3ce87050ed61ddc39c90f506a63654289925b085e10a4022836d16b61f2406a8d1287e7228446f80bb015a01645c4437f96ae08a4077862f017602b41bf851b1062093c1d58fe086ff2d5c031888501de18bc4508229118a374446f861911ae137428887750eee1c143cb90f5228221441ee8b3081df37445ab806321961864077837f11ae13748c5851086ff03bc1148b5700c602fc05d856b118a237c1bf8cef044a146c418437f80c602fc05d856b01de08a48068d4481df08a45ab8063017e02ec2b588c511be02b402d80ef06fe146c418824f044a33221bfcdd100c62d5c11488c5017e02ec2b580ef1932242c234836900b60164640891b110a203c46f88d70a3e05b41bf83e107e20fcc1c6900d031a332461b82270222385a1bfcf3b1e6e3454104810706fe064264cc91b017a02ec02d88a1083a3fe2077c0bf1ba202ec2b5806316ae246c11488c5110a203c86588df0c3202f402c8e8911ae03bc450841d07de3fa46e28b8b19323cec7f682ef10b712dc3f840ef89ba203c30c804f06d2242c233859f0b3a190472487f90ffe1dac3e487991bca03bc19b85750242216a744c51b04522d5c0318dd1017e02ec2b5891b118a221440788df015a01640278831049e08945b38c6f19be05c4929814f02920eac3fc837f0e0a242c6738ced06ae119c01c86e49ba32d5c472406396ae23941148b57118a237c05d80ad00b2492431788a100c62e26418824f075646e2031cb5711be4924317888504522314485853f11de432c2a185470a7a18643028e891712142c282846702da2284199880f11be016c02c804f0a3640340c688d700c60ddc5fc8c61168e1c440888121044e1f24689c58b2479018e450880f00b2013c14782911a262d145fb811102423d2c0314d139142203c05e80bb00b2013c80e82271e1e1d4445a84150cf20f8c0328b4e971305b45ab88a1110a08a4462880f0c32181446f80590a36235c68984dd171214545a8900d0eea31ac38282271fb243d2689c51b11ae228446f80bd0176016c806818d24be3c3c45a841507c6344a5c4cb570a3622841b6829104522d5c442860511ae203c46f80bd017640340c6925f1e1e22d420a853719ca2e240c987f11ba1497e80e8851023e3092744c8a111be14fc477853d017a02ec02d80590a36235c7448c911a120db492f84151e1e40741288cda9d131374199805b00b2142c7448c7aa4bf0164646850b1a6949763f087390fbe1e64113857901ba10ba92dc0e909ce144a7f8cc951fe22e1292cc4c304aa380292bc05910e646e443642299e0608a292ac5b50925494638c8b40a10b02ec02c8021073e421420081af046e04bc0c8508580b60164842524b84f63cfa8d3c1991cb903be07780e909f535ae29f814f10492d0619a83b68cef167c33b4229910a2d0492582290c5e228428f816d11ca235c210861900b601648d38c7d02a635ac68451a789ba0ea47ca8de50ed21dc43b9870d0a2a0db469a8d93080622d27cac059020e047c0c8823710a135ae02d8b71031a063c61a8cc5023e048402e4b41a49623945a082290c5e228448588d70c32142c6b58f950b06240a7cac33309ba185c6d5c7c90e220dda6b5c90b0c5e228446b84dd0c2e16748d34b41a496239446f82290c5e228446b8d6b0f2a36ac19985751f2a1dc43868353041220c402c8b409f2b08246d5883100b237945a0c107168135ae6d5883100b21dac6f28107023e214411b8b4187520642114d24b11ca235c26e88df101e108430c80bf0176016c0278021002e15ac48d9249168223bc28f816d24a2191432082ff04521e543cb876b0efe1ddc6f28f951ad6144c288812103d212f49298b751a3e035c6f752538c323146320859f12152d0646f924b1236492405f80bb0ad6239446b880f084218643028059009e008400b851f02da4944322864104521e543b58de5020e047c42882371e1e22d40c883f5073e2282114c2ff0ae615d425d80db03ca1a5c3a886d50cf208a40dc811f02862d047728c50a4a31fe43b58de5023e0f5c428524f88ce)) (q (ReplayFast.packedGroup 6 0x18144b14a1794ea28f41fa8a169a2b130c83a4d1381960182675c5d90bba132c32a4cd5861a0b32668c40d0ca9305660a8ba49817302c5cc4c15984a06f460a4c0b981606f460c4bc597a606ec5e24cab837e32aa37fc6d50dfd3336015813a995f479409d4c9b81da067a64cc16d02c9323e7bf82c498df07fc1e2810298bb3dfc6cf46fd8dfa0c8a62ac2f11c0531460f28c5c82ff03cc0bf4c05889612f42364bfd8066017a5ebc33b076d2d2e10081ae966f08140b44297852e2d2c59b4387870e0e0422146eb84ae0b443754b5583c62d54729815496ab05bc5cf46f980d60bb416886f8960f34241b68d348d1f1d0c347491b81f634a247ecef308da003600680130fed174e26285d29177122c29d48a58ab214da447cd6d0bea223a44cc6172041224625a84d6911b184c78c85f51c5121ce2638490904b153c34b481f880e110a399d08d1c563cfa393c0dd09721be2361c33b1df60f8c3618e2f076d1ac63098fa28d430bbc82b45798c4e36bc6eb450d83ea06ba284c1f91c0d113e0288e7c883b067c90e805e873f12f4225846a859303ac0f0819e84df0b24162826f0b6d0dfe07d907886eb07c475a429782ea05cc5fe425999aa33442858c62831b0e7c7ee415189a23722092d2510e61025e04b8879074a2392085cfbb1b25025e04b862d06d2432c28f810b102a20c419981250756207c46f88ad020e35843ea87730fae1dfc38280bf0176016c861850309d21594412853f1aaa1f2492e8d3f0a222e1468784bd0b3a3b9a092c10b1062432c04b862d024a063404b815102a604bc46f8d610fbe1e643ea87730e1e1f5c3bf87190e0a205419988030c5a018c05f80bb009e15946b588250caa45742718d5507c2206c7cd85730aea1f2428884bd089e45a476283f304b2036c17a80411c11063640a818d0796206a092c12f021620c46b087d50ee61f5c3828097102a0ccc28f862d00c60dd41f086550a7a430c289410b812e04bc31e810b024a221446f814f1ac2018c3ef8799079621bc1eb833b10760dd46f6822387c245aa108c0d500c10496097863d012e042c0a7812507ae4932092c097066604bc28f814f00c635841ba87d70faa0f8438287730caa14f48618da28217053c1b488df017602b402d8059049e0eac7f9925718ca2d3463d8107066608941088223191e231401c837507e60bec1fd8e9f0e4d025e1bf80970a7a237c085812520ca2312092c22521962182085c12f2196042c1ce8fdc82173c4c4504097825e018c46f81250a7e025c8ae8e1d10da2264446810b1141025e097812506fe237c29f8063017602b4127841d012e089445d88911fc60a5c452409791be018c097812506fe02b405d824f083a025c4488fe3114a237c29f88bb052f2314085c61f0319025e09280ad0176093c2bc88df00c604bc1bf841d0a7e151c0108017012e1434285814916c63f840b88c25027633ac01c83ab1fc6042c06a909b214222d2085c1b916c602f401180610cf219ec35b8e0d0d0e067c7468caf199a07441628bd7059e01fa04bc125015a02ec127805918d614142848b4518ca237c031812f06fe10742bc8617009e1a846e987330e5e1ac48128177022e042c04b80610cf2383414982970142119c91e40978c2e01648128b4518d6013c04d809701aa0a4c63186df055a197c62f844d069e19a2350c12f00c619761f08654883b150c02d805910da21cc7f1822510de15e43508b0718d62d1420e85090a0a10a421783e107ca03541cb865d110a0cc481146a1844a201c2a18547009e142c5b1841d085210bc1f280d519d6389c01c8e9e8af3016c02c8c610a16331220ec7330fb2358444243f38c3e3e1a1bfd065106106367c3851f020e3c92092c12f11be02ec0568059031a20c440a88190c3e358470e8fe30fae1f543ef824f103e206c38287730f3249747c38e472282496c020851f09ea049434e86a10d4619fc02f8b670f962d5212fc3e5084d0636865812f11be02ec056805b00b2013c0c690651142203c70e8fe3118a093c20e88b5044a041c8508c6f16ce33246778ced1b26035428381490a1e00e42238703204a48f20c6c8df219602ec056805b00b2013c442880710da358430f8e1d1fc61f543ef87e110e6093c43787990e72089484d842918de15e45b38cc919de0bc406a83e70a0e052425b8ced0d26409401c8ec6825f04bc832812f1e3623aa097c8e5110a04bc0c6814f02da02fc05d856b11be246c924851f04be49320c6c3f3025e02fc05d856b00c6237c02c9249114210740c6837f073a32521bfc171073a2e120c6c85b1236189402d805918aa30dc0c6843906fe0e5a42dc0591fde216c61581731809216e0b8817518dd10760b688df017602b402c824f118a3fbc1128c2b02e231ba1f9c8df2492008400b812f02da050409d8107017e02ec2b5806311be246c442825f11420fcc45a8d930e06358c72283e9203e23121f9c0bb00b60164010906120ba0d1c47788c5072e3ff41f08dd486ff0d1c45a8d930e06358c628425f8c4a2214865805b00b20ccc0a78c81193e326c223837f07ea22d483088ef09c6368472487750986380412f87c886ff18946d78e44831b01640c688fd11410636442891b00b601641c6839307c20cc48ac8e44825f02fc05d856b00c6237c05e805b00b220c41bf8107031a) (ReplayFast.packedGroup 6 0xb401585d31c7a0dac5d389611faa360c5cd852102b10dae1bd8e3d174a0f1407d8b9300d2026c0f583751732015407e80ff0ba61a6c3ab863f0e523844073802b15fe112c4848fd50bc62e6c31e864907623bbc30781a306de0dac2c08e4a921301547a785a70902148480f860f0b66242280fc6490ad938f61bd83c501f62e4c034809b03d60dd45cc8055005a03fc2e9869b0eae18fc70880e700562eac71e8ba70a463f2c1d88b9b1faa3ff62d3848108962e9271ecb9312c22d5629b849692c301542d385b5121338f45cd478f896e2ea231fc3c501f62e4c0f5837517320154034809b0d2e174e80f8ba886f70dec1e2d16b17510ef62d38fd517350dee5d680fb172601a404d81eb06ea2e6402a91930d321e3c1de8bab06f6167c5d2437b8c7e026c2e985a706f50ef68c98ba5173e0ef40c38b36877b0dd45cc859f01f62e4c034809b03d640b21bdc0fb172607ac1ba8b99013600ac7ea8b9b23263fe21bacffd12c10cae59282fd85523e4a170c481075a409a051cf671f25026e175802b0136028c15041559e9e0dd40aa8bab0ad615f48ae8b948147026c8ac8b9d05e20dea050cfcb174d026e5cc82fb05ea2e845cd83bd17320bbc5ce8f4f004e0bac0508b2505f62e840108f6b172a031c5d482f517360bf45d680a7013600ac1668d9f06561054484834b0c9e471c5d580ff172243345d240a197322ea417a8b9b05de2e7417d8ba105fa2eb404d82eb01ce00ac7a784cb17560284051841f0a12106c166836906962e5421084370b6615c48fe838916aa2e42051c2f517360bec1de8ba081430bf45d684c9174e2e9422584cb17560bd45cd82ef173a0bec5d080a301420bac073802b0baa0b1c16682e1075a0f145cb8b9304aa3f2c35d8661006e2c928e3c64b0b66183a8dcc6510c0616da0c1c1f103da079c5c88b93172a03ec7a7818302c9464e25d8ba8a31b12ec17f8e26a2d7035c5924f4f974a2ea47a78b9103ee2e5406d84b703fa2e4c03481df1d822e641018ba105f62c94227803917453d3e5d484b71d822e640ef916b172a036c8c6850b1756081c1008ba117263d3c17d836d00d2457470b518d975245ac5ca84b701b6462e0018b24a2d72ea425b8ec1173207d40fd81f9164a2e4c5d58ba101ae142c3ed4f7f9efe0b328b4c0d516490dee1bd8ba0a2bb05cc5925159854e2e7a8a4c0d7089d4286101816aa13b05b40aa81e3031e2e5284bc3a1173d421625a844908fd41d61548b9c85372e741598b9e82b30ec40d1400f83de014c1b681591c4e38cc71c800f05350566004800b02b141761878fed1731415e2f2909ca09f39e4117504d81fa47ea81dc4371d0139e60b681730dfb058c5c842bb85da0b4437e8e7905754026285900885472e7c1518b96a04f169c166502383ca0bc43a8502180d60bdc713418383062e7a80fc4b71749405e0c28e64a01b0de45928037200540260b58b90a007035c0304ffd87022e7a1bdc37b173d3fe603590269fdf2e6c7a28b929fdb3f945924fe980263f4a7f2c0dd1f930bf468a4bf58002002c5fa437f83be38845d081eb03de2e4c5c8853106fe03ec8044fc194e22e7a7dfc2a3173d3e4e5ce82f301ba345478fcb991d830aac5cf4e3582d231d60c38b9e94e3077c5388ec1172929c60f08f47172529467e98ba494773c7c5a04a33877a0f746cf4a2f811a12c250bd09714dd284650b8a5107c628ca507ca2f14e20f8c526494b929628541fa8a3a92970fbc1f48a0e928b285c1f783e9142124f649a8945129524d649a893c983f479c8274bb981a638d25d9cbb305aa0b445dc4bb397660b4c63a4bc194be264408f89de92b3249c4ac4b7f98262dfc5e08c1e96ff108c5e08c3a932f405c5bf4987a09a2baa4c0c0e91c2d24e60658f929123126c448493783fe0412008c01108d5248649089970236260249ac9371271249e4938935130d3eee08081ae8e6f089439b85749f470f4c1eb813e9f37161c7e04f958e72395a7a5c33b07c63e0279dc4d10af53cde26f811509f53cae4408de69e2711e48c685269e1f03b47054e918c2637da6f0c6171bc1335e0198e911a25328e2f085ba982f335c0b98c8c982b05c461f4c09866a464a5e7cfc918112f365e68ca3037e305a212c21708492f2610f914896d706fc5e74b2f8c2e35ea596cbc918292cae5968b6b16560b445974b6b85a60b545b54029816e02d401484149dcb01cc038840f224d3a261fa8e2c96ef01d403985bc96d30f2c7444b2d965a2da416b8b769dbf00b42778b4b8a762d2c29a4ed587d2471c9024ec78672043c1a94ebd862616e275ac4c91d653a7e4b584d1129d39f673e89e89d130f540144e7d88b62782729c5311afd38ae12a825d06a1381e2fe83509c0709ec7ff4e0185420ad26ffc0d71dc937564d3811f15293746499827b12dd25b64cd811b1309258601582a092b7256c4b0896c9b8b0cd415c83ba9b5f189c1fa84189b530f8c6bd4da3882605926d0c38f0726080c8fe81649b0f184c6c34d6d8a763b5429a488f84f6223a6b5c0470129353e265922a9a7f00cc2274d3580a2014c02b8b50845b15c41164cd381ae034c6694d2980a2035417686968dfb1bf47364cab87ea0cec1da4bc589c63efa5e0cbc119562f1207cc0f501f214da5e0c1c1178929d60e081bb178128f6399897892c7)))) (q (q (q (ReplayFast.packedGroup 6 0xf140098b930136039c01581a7030e078c0f78b95174215f41b78bad014602cc1ba8563035a14247c94375801a2eac2be802b1e9e0a8482d9097049d028e5d2836f175a008401380a286df132c3278ea085c3131c72941a7801a2eac0098b93005a3d3c0368001174e017c263853109221a0c2b284990ece15bc26a41879c2e0da4150400d9e3e0f145d28187175a167c04c8b9103e2142c04d800c830f061c5ce8099172207c45d2850b00262e4c04d80e71e9e0c1c1e2819d0e9238cc170816d06d20db45ca8ba10876038c20a81a7048d06760098b93005a00ac035806d173606745d342e1878a02645c881f1174a142c04d80e722ba1d220c3c1871649068e2da8cd4830f45a404c8b9103e22e9428580131726026c016802b001a167c5d6818700d601b45cd8ba7061a067626485b5059a06b424b418781322e4404d81f1173e2e9428580e71e9e1d24719816d02e60da41b68b95174210e41d5831301430f3420a400d9de6003423840138142004c5d68ec1173202645c881e900d22e9404d80e70042009c7a78307078a061c06380e3164a2e545d48173096e2e7c7bb8e1717560da41b6903b1741061e0098bad01322e440f48069174a014c04d84b30992132c34d8ba717561d3c0c340a180262eb404c8b9103d201a45d2805301362e748b481a30d361d3c05084c909962e9c5d581878896142c23540a1973a45a404c8b9103d2026c034805303461a6c39686931c2a3b045cc819d173e0db45d08369030e004c5d68f4f05c22eac0508b9b1d623b045cc825b174a02645c8850b03d2026c0168f4f0c7a155c2908523174e125c2d382bf075a10c420a40a1974a02645c88f4f00262eb45ce8187033a0da47608b9906da2e845cf82e11756142c0138021018e45a40f4809b00d2014c0d1869b0e5a1a4c35c80e7005a028431e85570a42148c5d385b5092d02867a791f5083e16d41d680a085c310c474041a381322e447608b99033a0db45d08369173a061c0098bad174a3d3c2608bab0c9e3ac20cecb9d030e3b045cc8ba501322e4401080271e9e067425984b7018e0de459287bd172906765ce819d174245a40098bad01322e440f48069174a026c0738021004e38cc2858bab099636043278ea101c906760c3916900262eb47608b9901322e440f48069174a014c04d8021004e00ac7a785d30d261a643ed836f033a1ae43a9872b0a162e6c1d68bab05c20b3406385a70b6a2e9c22584810a4247142b2863d0afa0ff42118b94830f45a40098bad1d822e6404c8b9103d22e9404d80e7005a3d3c0628313061a2e845cd836d0762061c1b781a3098212f42908bab174e125c2eb856c80270f145d284c31d822e642cf8099172207a4034805301361a6434d8df90e9e0dd47e98b2500260014238814f1bdd0dd65d284c301322e440f4809b00d23b045cc859f0db906765d28099172201a40f480e7013638cc2858bab1c2e05b402986990e561a4c35c8ee907f206745ca842103723a8a1b7cba501322e4403481e901ce026c719850b1756385c0b680530d321cac34986b91d960ec475581b91dd210847518b9486d72fd434842a385460182180c2110547001414941878d7638e412d815986da0a4a04ccba5173e061c0ac82a3175a0c445cc8099061a2e6c74683691e9e05a204cc15905462eb41888b9900aa03ec5c9831317420c345cd83b104b60c1c5ce916901320314034809b01ce00b436f8e391c2a1ae471382bf034612f42d3836a85470dbc36f815905462e741818b9906022e6c12d8a5086df03ec5c9815905462e741828ba106022e6c1d883031732096c04c80c50136039c0168e150d720afc0d185a70b520dae2908497174d0a8e5d2836b17322c9402880fb172605641878ba106122e6c1d891690162039c7a784c31c1606e4151842108462e547668b9e854745a437582a286d7464c8b4809901f62e4c034809b1e9e2e942cf86dd06d238d204cc159016203ec5c9809b0042009c04c81ed03d62eac5d08d81061e2eb45928b991a2a2e920accba502b22eb401380211e9e0dac06383751732026c064819b9a2a2c920acc02700423d3c1b580c7019205645d083751732015407d8b9300d203fc07e809b06f60e242d383b3174e0dbc2e9860f0b663ac45cd836904b63a3436f8e391c2a1d4c71382bf03363ff21b7cf4f02b20dbc5d043b38b620dbc307438986f60dac0ac920917410dee01380211e9e0dac06380c902b22e841ba8b9900aa03ec5c9806901fe03f404d802d0c96193c3078bab03da0dec5d384bf0a461a6c3ab8ffd0bb90dee2d88b5486df192c1c48eb086d72e941ba8b99078a0dbc5cd825b0966015407d8b9300d2026c0738aff06d62eb426584c917562e9c0f686971c4e1fdc7088e250b3a16847e5839f076639ca1b5c25b096603ec5c9809b1fa6167c3738ff90e9e07b41b58bab0896131c5d3436f82b22e841b78b9f06fa29c21b7c4b306ea2e6402a80fb172601a404d86970d32389c34d8e111bf238943ab82e1175a2e942cf8fe906d712cc23642e18966039c01584cb09922e945d58ba70a463f2c22582e082b30dd45cc805501f62e4c034809b01ce00ac0f5837b078a18fc70881590966132c264869b174a2eac5d387570a463f2c22583b1077a12020acc63f1c220dec1e280fb172607ac1ba8b9901ce) (ReplayFast.packedGroup 6 0xa6e551854515890a565638aa515ad0a4e100918e835b18143068390834f43cc2c3912e83372c04854418785ea3fe20c1c2b919550556103856a8147122c2de409fa416190204cc60b0c060e3a029c4b903e61d42007c3131ed1003606c8154801324d449e83ef07ea24fa003c4b901a21274291819f0d8238443ab868b08fa001c04040058bb2178426485bc80033c7c5cf800105de0acc5ce40018ba63c7c00080a31722001406480b1164a00347a78183172e09540c386790cfe38ec70686d505260da45cf809900122e7415d8b9b001e108421c8b9503c62ee43f881b900d2014a007cb251e9e060c5cb8255000a03240588001030e19e4706829306d2026471d8009173a0aec5cd829501462e440078f451fb207a45c9409981462e440c18b9704aa061c33c8e0d05262e7c000800501922c94028817301322e543a88439013d061e0c18b97164a00dc0518b91000a032402f8173172a0de40a58ba283070ac45cf409f80d601a40058b9b172640f4149400f81462e4400280c9164a01ac034809f17362e4c81e86aa801300040518b91000a032459280e3172a078c3558b9f06d210dc004806b00d23fba004c0a3172200140718b9503c6032459280510ea219e4032400181462e4400280c9164a2e840f78001173a038c5ca8173001e41d4000c00501922c9402880a317222e840f780010ea219e40cd8ba3164a00e40c1400183362e840518b910002002c0048b971746060c33c8e0d02b23efc5cc4183800a0324592800d1e9e052c02f8379030500260cd80a317222e840f7800501922c940048b9506f23b045cc836d030d00265928069172601b45d380090002028c5c881ef000a03240068f4f02e6108c7708e6d037219e433f81af20f21c8c35186d5075a2eac3e2904f0a8a0fea0cdc19b1e3d06762be82e08337028c5c88ba103de00140648b251d0e0da40518b91174207bc00280c9164a05cc5ca8379030f2e8c01c814b089e19e40058e0d052500160028ba4829700e480140a3801a3d3c63a816481330da40068f4f02da052c37e400597520a6c7608b9905de2c948b48f4f1fca028c25b8bad01322e6c039830d018e01645c88187000a01b48298ba6800b01443a88e27089e1a5433c8e39000a01940a78292830f07bc0cd8ba081333b045cc8b2505363f945d680a3001a061c5d083130132066c5c88ed100e22e4c0f681e11756405c5ca419b86263d3c0f481e317262e5403883bf018d02667608b9904b601ac25b8b2505360bbc8b48051001a3d3c3a88e270d2a19e471c8065052605b40a78098830f3b045cc825b00d612dc592829b05de45a4028800d1e9e061c3a88e270cf238e4032829302da0db404c4187964a0a6c7608b9905de45a40068f4f03de2e440c382931c1a19e464c8064830f07bc5c883691f81060e73c8b9482ab0bcc7134153896e3a12051cba517320bbc02b916b096600347a78fed175a13242658ba7175601b422581830d321d447138df90cf23894235900906d206b204dc3a1088502660b28b9080a73dbc5c94013830a0592007ce87173100365d2878f17520f140098ba501322e44006918b172900360078153175a06740068bab078a004c0518b99174a02645c88053013600840138d4f164a2e7434a81550e9a1d3c6fc86830602052c0324155974a054c5d6800d17562c9404c8b910136014c009800f078a067434a839f06fe2e9a0a9cba501462e641e2809b0335003e00980a317322e9404c8b9101360f140a98bad0b3e003c5d08305173a41745d441538026028c5cc80991722026c0738313061a2e845cd81ef06da3a4a009c3c5174a02645c880a3173200345d580131726039c010802702aa078c0f78153172a2e842be836f164a0b845d68ba70b3e112c0c38ba91fca1eec5ce874b1ece10ec6c691e1213a2e7a0c3c57d016203147508d7f081606a483d415581462e645d282a317420554182830b06262e745cd8bad00d6096c7eb415582aa06740c38bac82ab02645c88155029e014c04d8e270cfa0194592415585462e840068bab02aa069c5d684cb0c9e1782151c0991722028c5cc805301360db40aa81a7175a0674713867d1c7206b61518b24834f028c5cc8ba50136167c36e8187974a028c0c38b9882ab028c5cc8ba502aa01ac5cd830d175a061e2cf86c882ab028c5cc80991722014c04d8e271c7205545d6830d1d1a2e6a0aacba50136167c14c40a3801a2eac051830917360c445d6806b01360c0c5ce916901322e44029830f174207bc34d8757030e1d4436786990e56389c35380c501ce3d3c0aa8b950846069c3e28b24834f07bc2b2856d0ade18f4117814f07f9061e0098b93174a148429887e3174d05560518309173601ac04d8303173a45a404c8b9100a60c3c5d081ef0d361d5c1888bad018a00345d5801317262e942be82e11afe2e9c29087e2814700345d58013172602645c8809b01ce0084013802b1e9e0f140518155175a067426582a1018e0da471981e303de2e545d0864f238a15ac0d68245083505565d48b2505fa2e92051cba9174a028c1958bac814702645c880a3029a053c0068bab078a004c5c98101174a014c04d80e70042009c0158f4f033a132c15087510d2e031c33c8d8d02aa193c317922507222e5c153900d01c9028e5928ba501322e445d4800d1756)) (q (ReplayFast.packedGroup 6 0x446402c801702da008427a81410d52082402d88d28863357c3eb87052352419443c42a79bda05b445f805b00b2008400b8e4f1ca621dc0a088090d52082415388cf1ac21f5c3f087050e7210a41f0838d112620f40a783ed022e32445a68c7b096e10c2729cded02da38f2469c86d10f20e346b083e111a5393e6f6816d11ae38f628b80969bdb38f40b68ded16a63fca725c177235a1aba71ec0bb015a05b41ed82469bdb05b405d80ad1bda145c1274ded917e02fc05d805b00b23fcc7f08517026e237c1128c651bda23940a7850b11423fc41c68fdf0c9a15aa6f6c05911be08946328fe100b61bf449f8ded071a3f7c1f0861911d937b669586330fbe1e6444a883f0a1637b249fc36d1eb1231602d8059127e0e3245fc8c5210622fa6f8c613214d323e30783c7191d34ae30f862111292f9629f8e3c97c716dc2de830d191d2f3e1858be2979b088484d80d502f5179e2e08df10bcd2efe24e87b693f327e45e74a0380e2422a4fccbcd038206ec5df49f793ee280c4fc40cf819e2fbc06e8be4819f033c0688d2a9c7f2b342a08ada9c7b138c4d94bcb80ce01b45e54e1f80d2387a20dc0b5079a106a352c6a50e7e118a71dc6130c2a2a5a71ccd5d0a051c960d981048d7307ac77783b10e4a1ae40d04e358c1e38ce27884ef006138c651b8a7907c6295270bc6530ad934ce25d85e509b134c6071843b065d32b62c385c11e25319e061849098af096c17a82bc98a334cc2858d30982b30540f481e303de32b260acc1503c207ac6334c1598a2315a5becc1516f9385626492549c1701cc8374df980d239826fbc1ff07863eea501ca030a9a27ba554caa915b937c624d85aa9bdf3f0c3194ddb84f63002498c30b1d79248e1818923023e24c26ebc4bb20ad1fc603582ed1c4d1f8e3f887e28f4f116c3d388289ba7184c31d4da387ba26a41ee899f135a18a46d1899b09ba0f644c283cf131a0cd45de4dbb8c5e156432a4da387ba0f644c286171b4618ea092c1930249368e1ee89a90e1a0f741ec8985079e263419a899f1b4626b43148bbc9b47430c4c24d8d87c236fa6c1cfb31f79359e0cc87169a53066464c4d15840206ca38bc3e30e2e3262689c53d228127ae6dc87950e6208946e982230ae904960928428933b36ec902495983f210da493c92712b2267408989ea99c3041c7cb4cd5804e04ea396c199023e1cb238fc19922f6364a37fc19909be1c7c5eb4289850a0a24018432381b20c8c37f822e99a7137c4b0496d99a625b408a811313d1334e4ab8925023e24ca655c3e10721329e15d897699330f8c5eb4c83843e3b5263acadf15c6446c574472da4621cb2639c2fb05ee33f260bcae520fa26c25fec9950a69283e0dd920486ab3ecc1aa494b9296283a488c19312212fd61f48b4097c7181c3068f7e977303f48504bb7820206d25d9c4e30a9a14425d6c3f51bad2eae9058ad882b30bec0ac4ba98c4a443a5d3c4871dbd2e960358d28974712f48054ba1893642125cfc4b71d91004e0fb8012973b03546694b9b81962ff25ccc0331a250b260dd82c8972f18f48ea43b383aa0eca1dec1cb0779191e80a86468f9b18543e64b958c2a361230dc61b1fe92e4e308861713f92e4606f9044852714c41494b878096376a592c30d0b6a3c1a57fc60520a92b5e9028e4f1c852b168be852694130c6c2e485e893e328244f84abf87c62792551c5c51f5529c62a28e88941341945044a519c6235824f3c1fb1be1279619d8c0c936706647cc4999a23e1f024c1c4dd12c3185491d495383fe06ca49fc3e11f5924f61f08634926b184c1ba492fa33a1cc23bdc51502f21ad43bd45958b06116c87090bf0b29248608a8600921310447e648b388b6137408a8c0e9087184c6de472d823e070a2cbc59710861cb2409c33506dd1fde56b819913651fc63f88af50b9e2be23f8c5c30b8a2bca3f1caf715fa170457d47db982e2df23e2cce1192e05cc5c347bb80fa359c16f478f8c5e0e3c6d183928ea7122c6b684f1027a011c257474d8b7a16dc18685e083af075c21f824a8e9701ac71f45098a122ecc5db4749829e0dda1c4c14f07111cb619a83548e57441479f46fd998631ec0b98b6e861f0c3c15046eb8332085c1f18de711662f5a36ecde71e6a4622360c11322bd1aae2c188288d330cec3e446938b7e17945f186588d2312dc26b468f807e118434780808beb16042fa88130b711a2e05186091175190630b90b48c7f0fa47224455826a1152300c4dd1e19000e25b80028bc7078c11545d3861216446d285ad803a04ea2d0c5830c5218022abc4e9091635b4281450980ee2ecc63982d71905130e00e802b027912fe058910086c70d8c7a94471924211c408a811f125d11c64a9811313c910e606f8092886f3a5432a443185f64522205c4bf1ea90ff60fc824d016210521fdc0ab016a09321fcc2b922c50f162d68fa707690efe07a81b0877b03d40fa81b08767037c1cdc047011d0e260898177232220f21c2d20b15d10dfe01782c505960c341c2437b89a2179a1bcc341073604c41b34375842e36f21b7c1131b810cae7d58df70936329a184c02d003e04ea181c303022a046c4c143039332044c4f3430193a2272426889be85fb01d402d831121dd0b8603a84c71ec90aee4d8811314150a9e6498c4702e22e0a151c53f157d) (ReplayFast.packedGroup 6 0x20c402d8021002e0e640a0888504b21abc0bb817b0292113461a850b186d1136407844d18a6035c40782b11206313c61784591db11136233850b056630f406a8ed9056230c212cc76b1fb507be46b88e509ba185440780a51062018c010801704b222841cc814103dd096631480a500c6016c02c804f0042053c6308b4518d62fdc0bb828f08ce16741b186af18be1f241598037067e2e7491e41ef8212018c1598259183904260848851014a04244088847109615cc03188bf1ac21f542268f8503de0e6441f814f1b9e0f34420444d8212211c6b087d70ed615cc6f2884483df029440888bf041e088442284dd0c521854402806300b601640278119021a3e140ba816f07322d445a3883f08d2119c81282911c110426052857300c622fc0848831104620846b087d70fc21c643b587391bca3e141cc8819089a06ec64c81ee889b22fc052844d085104262b980bb015a02941238021002e04f445f806300b6016410b865d11a2202446b88cf0c3a1db46308b4518d62fdc469846702123b641588c5e8edb22fc6b087df0d66234430e8809014a008400b813d017602b4123806300b6053c0a48893073221dc7c290d9179a2ccc60c8c2508ce3b6232ec8bf042e15cc05d80ad014a091c0108017027a016c02c8615022a2fdc60c865d0eda239232ec115117e085c03185f7127e248444a839910f11806052856f0a3d15ce05d80ad014a091c03188bf00b6016428b8e3d11be0e642b9889d105623844858621029e08946308b4518d6426c52885430d4115ce28b88df014a38f405d80ad048e018c02d80590732420c4508831101e239480e814f18c22d14635829108d20ac44818c5f18da46ec01b8547229110c63068502885b185c6e543a19ac22382153c3e31a423562052c06307420292097c5c113e104b62c19000814b04bc0528b8882170f84349837a814b02947af812d0216096648b83dd10cd09461999050825b018c1d380a5021604b4485888506660f74442890316623ffa096c063014a0944085851d031e237c26e862d037205b445f8d610fae1f743ea87df0fc21dac33887730f321ce46f284f9054e0acc09685130a2229442b9925b088e089c25b8431085a09641b69128886335843eb876b0c5a22fc027880d11fe44a487083eb1cfd10b602188bf00b641a4216833322520db45b68bbd200910b6027880702461a745048750854f0fb4109842c84b3016c02c8d0316da47c466080d31dce12dc6cd425191ca04be7af80a4825b016429e82590ae23144645410b814a3d7c428816d00c60e9c442811f0215029644a90651141018e153903700c622fc052851d11be146c467861f1ac21f7c3cc812d108a087c2189140825b233c6b087d70e0a187c02c82510322041c0968877025e3e1c41e88a71fc6224a128c20904a20f6c43b4251919e35843f0873900b610bc18a88c51126474459440a59712018e15380a5106214740528063110a0f6c46f88bf014a018c44282a71062180402c8251203a064421488e5020e3cc2300c05b00b20f841c688a107c615ee1e688b4814b018c15388bf00b6016405288150af60f841c68f5f103115ee05d805b00b200844118d6111e61f5c3f087190ed61ce41ed8811079a206c0d784271bca06ec5ac8c99196a1ef462d444d87c607be1e6881a814b029428e88de824b0f3445540a5917e018c1538059014a07bc104821f089a064409281070c01113602c805b071a0f8440a8fdf104618bc875883683df016402d80a5071a0f842b78063117e07bc1ed8fdf0c3210c46cc41ef91e621e2052c8bf00c602940f788791a56225431987e10e720f3445583e3085110c615388bf00b601641288c6519b6330c5af880b213507be05288bf00c60a9c104821f024b01644118879108e04b40c840a58ade13d402c8d6109ba1f5c3b584fb020e029410481910a3d029626e8d610fae1dac27d8d950086041c3ef87990ade018c27a82a7017602b402c87710af611346ff867b0a3e37ec0c8824d03723b3c09180e901d62eec0e68c5a80c70a9c45f8059069a10c408380a511be018c0f78191041204bc3ce853d024a231469586330fc21ce432e8428824b22fc1538431014a237c02c810703de0644104879d0a7a0d34097805b11ca14fc4778803071a2bfc7f183e10a6e049445a4803917e0a9c21880a5017602b402c810711be07bc0c8824d04121e7429e834d025e018c05e902f0ca91e7602d80590aea1e543ce87050e7210a421783e1062a0e343b888a123a243d23b8cd2b1b3107be1a68096814b0444090811f00b601642b7851d1062208c30f8d6109ba1f8439c81ef0a7a113446980a5248a31ea052c05f0cfe1b54401805911320294260822b19221dc421448d381a6035484d489980be19fc33e86d51eea10a40f3822a889b01645a6850b170107be6b087e10e721f543b9861f100615bc02d85110a2607bc214842703c6036411586d30d9e19f4353805f0f962dbc5948899089a3de20f7c8030ade016c02c804f07c207bc3b8838d16de491440c857d07d6330c68680d3096e38123b8c05b00b20f841b6838d103110c615385f702170d3447288310a3a04bc6f2810b0ee222d43868fe3107a2282153c8bf00b2008400b816d1bda0a9c27a81410d52401c2be8431110a239408d8bff1886142c62444318862))) (q (q (ReplayFast.packedGroup 6 0x240c48580070746016c15a82731b0e3cfa052c3d3000d0286834916d06f50276450888511ae2144472806389ba047c859404f906220bc41b90b91055009669586328017145c7c24007814a028430880071056187431987d70f42208c00580251042137404e8815009e1f241a78f3f104d013e05280071056160c4134025814a02f4084400b82120f6c00380a5014238f440a85f71041001e0508109001602b43eb8705004a05bc00383db017621e2003c00b004a05cc0b780a70a2e001c05080a500c6008400b814f017e2344449804f07320fcc0a088a7167a48dc7f1867711b902fe05080ad0fae1dac005802502de3792027c893073221da012c0630142029c05687df0d661f5c3828517001600940a780bf11260e6443b804f022e05ec01b8356809f001c45f80630142029c05687e10e72145c05f800b004a053c449839910ee10a43eb87051c56056470686790dce1d9c37187290dbe10bc177880911a205240a6861f0faa1dcc3ee87af0ade184402782110cbe139423385890a221f2419a8b8d07fe037425c85a309b102fe08483db117e028405687e10e7210a40508007014e02b43ea87d70ed60094005814f1bca046c403887f023213740a4814d0c3e1dcc3bf8611009e0f8417d80bf10f6410c81281590dbe1b8c32f872908ce11242c48bb31dea1f241d783fe817f029403180a10756042445f83d110de2b5c6dd888a804b028405380ad0fae1c1428b8109119e009443c811b0177364c1e888aa815b18cc6b0861d11c1029e0528097013b0f6c0844025800e002c0508063117e0e6449f8894800f002c08480a5117e02ec056805b000e237c127822516b605c460c851f026e025a003c05b0016001c0b980a50a2e05bc5a98b34800f002c04e81090a2e029402d8007021a04940b8802516a63062012c56f037202fc02d80250afa347c61b81cb03aa32e45f081e901da00cc5cc8fd10cf2126424e86b7014e3472092c05b16b615f45ba410d8016027428b856f117e028403181f10a162384467861d0c661f5c3ea876b0e1e043408d8879073222548258124821b3ef42a9878b1c4a3b2423584e109f9001e2b781b9017e016c0128d1916e233140b8857d186a346c0e581d503e232dc5ef80ed00662e640038fd10cf2345c24c86b7014f1244290819e813b016c04e84b709722dc468d81730afa331204ec05b16e634640b984c1198e15f468f400b80b6016404e8c7d001612dc63f400b80b6016404e8b4700c622fc0868221014a008411288df0a2e05d45fc836318e200dc03086830ece19ec36b801702820d3410780a1014e187431987dd0ce231fc26c8a090566113c63c800b063e0a02086c0a1117e029c30e86330fc21ce43ef86b30fba19c402d8059013a2d1c63e81090372029405d80ad009e005c6308177049e15f401a856f18fe320480180d7096e19e433d86831fa21a1c3b3849909b240d403f8a09176a37e45c88c58814f016c02c809d168e31f405280bb015a013c36480a704aa31843eb87df049e15f43b586b30a2e31fc640817711c2234406b84b70a0a00d40868eed247a111c27c40a780b6016404e8b4718fa22fc05080a500c6008400b82250442083c0ba88df17f2145c1b1814111c2234463883991ac2187c26e8037113a1f5431b80610e1e1dcc33c83710a261e241f7923e813b22fc05081ef030e027411288df0a2e23844688d610c3e13743ea877320621304289409d830e0274053817903de22fc05080a500c609543ef86b302ee00d403086791c1a0a641b48dcf07560f344584255874202820c3c17903de02840528063017602b402c818704b2093c63586a118c60ab462f8255051e35846af846e851f398c45f425983de05e40c388bf0142145c47088d11ac2187c3ea877320621a8484d4187917e0284110820f06d60bec17788e10cde35820bcc1ef117e028402c8b5102f2089446f851711c223446b0861f09ba1f543b985130982061a0bcc0a102f21ad43f083a0830f01645a881ef021222fc0118221041e23f40c382fb169228cc5a741efa106028608480a5014202f61ed8e3c81430294031890b106222fc05e80bb015a016c0f788d70236046408688850732228412c8291049e0a3c0b88b5b06da02845b0428f901e016c02c804f18c22d1414782b3173a240c634845924790a46031890b014a20c40f788d70232043408d8885073222843158615101e016c02c804f11ca13740a7829118fa2d1c2338c7f01ae48f42c5833d1b550a46031890b014a20c446b81ef023622141cc88a111ca053c26e856f117e046408682590c56203c02c804f051e0a44635877b0a2a15f43ba8c9d193e1dac06b84b91fa248f422b8d948523018c48580a51062235c0f7811b110a0e64450828f029e137445f8119021a09643158615101e016402784670b3a197c33d8291200608441598c8a85230e6445081790d5e1a642bd4259901e016c02c804f02ea05bc110820f16a22d1c1478291249e23920f7c1ef0412029403188bf00b6016401080171062239412c8173029e22841cc8141246e2cd459e885b0b3e2d0c15982971c42108c59d425991ae22fc0f780a51062089446f88e509ba18a410482590ed21dcc8df851284b3379447241ef814a20c446b88e503de22840a78e4a83df180446f81ef0afa018c05288e511ae) (ReplayFast.packedGroup 6 0x2df464648cf829e14222bcc3f5067615e200bc0170d351c5638a89d28a9b257c4b2854d12f122c649489c7137226ec4e489c30cda25ea227c8b10885032e8a4844f01962fba002c0050b71232e18682c4918b16e42dd8075014922fe69b8c9506da343a45ac181072504f6016801f027922c605880c1049122b6069822e85472acc566854d15e10a56151829491572a440a78a1c914f2cdc32a48a192f22ba410c89b4913b257c5578219133d02fe2ef80be852b2ab4573854d05290a8e55282a30529226e0a78c97192617946444899822a1e9e2c187a6892715cc31788990ab2016c08184c90926061c01681ae9133103c6dd48958c5e016a449c47323d5222e5fa8a0f1b252216188865290ff13446ad487d9e8a195a43dd141122241fa43cc4e3108921de182860e90e314fc562486f854e3cfa181c92306062552436c4bf046d21064208969128e29aa2bdc6172485100e201857a90230374699422d81b608b2001c0d300050c16303881083af0c1469841898312075a433c069179518463088e3a90b70f045e7485987062ee21b8c50106e11a5602b869490a3185c8a246e580aa1b920d3c5cf034d212e1798dd68b43184c2d0484781b2408a422c617221108b60f3822c9083263c48f822513491f7e3ea8493018605143ef48118c1a204445244eb8c1a13b4275828f06cd106e05b841a907f0c7c72b483b8ab248a441bc9590ca920c62e18ba8905f0354227482b805a124a413c4dd21251f8655087e0904718243058603020a0814101865490432514508481b8b0e3ea2310cc0b14ea2dac65245419e321874310429b8536150455548199e363d7240ac21f2131188630f86211441203e03e880e9017180c40548118ab220423fbc7f714ad20466fb8654901f0454000480d827e0002357c33b0d5d202e304855917fa016a404c0c100151106220857e900f02cc061824c8ae718bc2098572900b116c797480390c2088c84c47e195522b0a3efd049098e1f522e9c5d3195d1f76248802f058909be13785ba8fab13a46b647bd8332456a3d7cf270ff11ea620880c68f4313bc27884930a1a14e23c0c1390f011b4636882de8f3b3874265905a8f1741944f947838482003a3c0c12b00611dfe122877b873a0cb4221434b8696488a3b8ce471e86395a3b6c2f100a51cde079839286ab137408f835509f51c9614583788047090c0114707891e16da2bcc14f0a9a15e2373c19320911b8e0dd8e408dbf0c7c7ca46d78332071a357c2b90d5d1b2610f86b580fa066a359c565086d19be0cc84e30cdd1abe23c84e3033236cc29546a182ba1c9234cc4791ef919de794852a8cdf1e0c2d7438984320e22336c1990f01197667586528c6f41647d2460180160e322fbc0b11af90e2e32b81f9071516c605980c3048d168e5dd8c7705aa32122cfc59f0b46127424d8be88b4734ec2508bec8b3f2fbc6a3849f1a7915ee2048029069d15ce2ae86548aa7185c6b944e18a7e3722237c53f115d11568888dca889b0f8c1128dcd13c9103610c91ba86d70cb41b543f381c2024a003c0071c710ebe0038e0a8753001c50143a3800e38d21d0c0071c650dee0038b868513001c1444371800e1152170c00705c1003e003800e86d7001c74b4363800e33421a7c00708190ab6003922e8533001c6a74291800e47ca147c007236d0a060038f6684b3001c7a84255800e3daa11bc0071de108ce00382328443001c6c040c7800e031a018c007006108460038d5c841f45842bf41ef843e37720c6c5591e21061e2ac88a523b214e20bdc769067619a20bcc21702261c1a0bbc31f179105be13d85968207040c29c41598b7e3e920a6c53d1ae905260cc8f371e2e2f5a0a1c7e71b622b1209bc53d136504963f384dd1e79046622d8df0822f116c853410d812a011c2814109891638842dd40bf899615aa051c48b014631bc29c40bd8ab2182430185350b62016a052c0071d4d025e28591ae80b715643284059800e0a1c8db858d1c69013e18f8736804b453c8ce87c08043008481a40238752110a010c7350ce2453a00bc7570901002e8268164800f001c1eb80070046042400b8021004a029409d80bd021202fc01280a5000e002c7ee800700b6016486783e1004a013a005c8230c3e025c005881882130acc011400b902a0ccc00588ac817f005c0108025014a04ec011885111ca221415980251062008c003805b00b23fcc104843b071a0e2445040bd88823fca056c44708c102762239258804b02743368007004a390c319818d0c3e23aa04ec0ad11ae239426e805900460acc003809d046e064408380a521963bf2056c0a50159027605280230566001c02d80590042005c0a1819108760e3404e40bb8c263caa011c00707a6008a053c61b1e31008e0538007004602ec1ce886d0c4218cc3eb87d50ed61dcc1d480ad102a147c0038621015a21dc43c84dd10ba053c41d90630a2502ee02d82b504e621f442f887e8047029c05d802307aa001a011c00700460e7442c888f1135008e02d801700460a3415a40bb9ebe029a056c51b1c79029e00380a72196221405683a9073a20c4450890301762cc448585831c7a235c08d87a71196404480d88508177029c00380ad073a22844858871110902b60538885000e016c15a82731206242c79f87a90e1a391c1e588b4814f)) (q (ReplayFast.packedGroup 6 0x192443985b6970318bc3c78da51b412df6264810296eb106c1d08b728b2316448514aff96e22dd24a9caff020a254c1c64b6b86820e4c7348b6a96f718245b992211dc6399429b4b75814a0dfc0184b73a18e481c29b4707918a01cc052870700612dc605a841b16ee05949104b6d854a3b5a5b5c341071e0f4c1e68e59056909c614e82b513fe485c72c809904e12d863178411053e0e3a490c287074224841474b5b87460a748f4827096b302945ac860f005e13ca5acc0a500623f142db85bd0bae0b125a9cf2107b60dfc3c0829d16532ca415a4b519e4204cc095862f06822d443c0829d0f1d2d467e284a89563187c30e8ab0842318bc052860f1b420a74108410986821d4c2458367050e1534304860311763c44771810924412d3e2c185a48e9b132c3a64b4d8b8a453a345c68b169336ec2b98559112a104477b810280b3122c143854d0e4a0d0402c83a102ba4884788810998ba0422345c62f068215cc2ac889517a202f408183a320a60a1c90f418d99321a2c6ac40a38ab202f40c680a322192d1e1128217134d2d164dd8929089a270a5a1c96f145a292c2268ab290870894421468b856e064c3454ac395862b5c11289a695032bb45428aeb15e2486c56644ff9f7a13fc22d8a8095af252456189908e6b0c7c8c184271a022dec697873501ae19c47e4914e9573447c398486f94ee35944de46df87a60f348b283d90dbe2bbc57e861310dd1b7e60f86df15e22b5c4e946df90de184c4658a4b139629bc36f880090df307c55c8b431b72372c31d87310ff21e6c390908d13a229e451b886f14a92d0e5398af5146247044e6411794e6045c52e494b929625e259ec21712f52cd603e82da966326344a18375147d2b5e8d58a7a922325e44da89d314f6085c4884ab993962ae45378a2d07de2bc255ccaef1eb629ba0a4ca55136228dc4bb8a9d02922b52554c96f152e2b3452589a9247229ba53ac145209129ae53a897694af2b044bc814f147123464ba89770b8625e2410caa912490fee7c783fb03210c4641c84ea801300242ec83d3079a295a004c3110a3a0f4c1e683db07b2234413983650a02208414582870622002448bcb3702d207dc2bf48d195720c441ec83db079a0f4c468851d0986159c37d8417146615fc3ed853d0c22150448b48d18a2e0c42004c273082e2344004431187a60f3420b8a6b0622140430883d3079a105c1ec83db0a3e2ae4139828705160d6c4108b31032217dc002858122ca36e45018ad6966318c428f834d1dc6061459a86090b662cc42b18b3d0a820e1259ecc4d19ce32f434f8b8a966b001430780c11f6d2ae61ec83cd07a62cd2280c4310a060a1c1458aaa86230d941ae810707a60f341ec85010c22147c3188127026228cc188858f0c1e136c6dc91850ff2459455c8a9f211a2a62188c5b3062114061ae813902561404318860f1677163c2d9432fa42a0cba59ac3670c160d0c188443188620d9a275c4eb0a052cc60ad8ee311dd269652582b913950c4618880050b7248544d24b29a26e12c22d9c0a50b6601cc4624b0f82d60642573cae71481295e5ab89f3882e295a46bd21305690c464818310919f28644a489bd119e298a188c8d713e60c4415a4af3835613bc247853a95cf297450d89bf20522a224b3c96714b1122689e8af2824b184c092437f86fe1222481c0b1016617822d9c5d9014a16cc05b890295c336e46c48ad78ff2232a46bc307065d0a6e14d88d6947b2a5454e84d114f928460cc86c29197292c5778a6f15e24774575488d95822a348708a9e90333cfc7b08af28a9b16f446585b6801300243088819128625dc494893b129225e4492854d106a0cec18f91e31c5a0e8450887bb0a7a3c444a74819911a20624c1c97712e628f44b7494b95822a7c4c189b49043252c60f885f1041159e25f85671c01210612588409587086410b8a6c95732a748b88ae49083184c4208b0e955b030405789f2955718245bb8210955325ac10f8948954b092c4208adb15e22acc58790de95432bdc56f8545156d29d651b814f157929ae2ec8b5714af307c3f18d3894672d5c60f4a21941e264a508cb57001224a44a1896f12ea184c7c04a0f9482286c54086eb14b9280e3098e2893ff0304057832e93e70cbc70049a584ce0ad24c7cf9d1e7e2bca337c975124a257c4b2894312de253c33789289157266c52189c114fa2a4c455896980fa06645d74959a24646124aac95f12ae25bc4b98595129d247e4e8891f12ed251e57185451575251654e8aef100a2a2a04fcb97013d24fe3f18d4c9247396c5674005858a0012459c9cf135e2bb455d8a9b11662a22490c48f16951b1e54e897713622b543638a54923f2a2c54e89b115de22cc55e491792f2472471646ff953a28dc4d88ad50dfe2952488cac1151a2bc454f88b31369242e0f88cba8a9b24942a689651276255c37f8942800f001c28f444f864e113a481c58d118a362c2f04489891216f247fc2a50719234e4698a8891fb2a545418adb0f4e2b7a479cf3f12dd23be4ff853691cb23944e948eb935a25cc54c8cd315a123964da88a10d6a2a32470c45b1539237e6e1844291bb2b447de8a9885370a6c569853f1571235e14d8ae0870b482c1c28bab0a7e2b02469ca9b15e61e9c576466d93622af44bb8a3714aa2b943368ad491a3) (ReplayFast.packedGroup 6 0xa943c78517004e001a275c02107b20d9c275804904e60f4c5ab85090c2205246e5879b0e2623cc15982170bcd13ae010836704e6145c01083d316ae01345018583121e13aa49ac94f12e604644ab48999286293c5208a43149622644c6458d9b7a163471841178c22045a479c8f312e514262848948900b1bfc402844d943a2a44521844d152916be5098a2d1372289c2d78a34923f28745498a9115322a5c521891721b60cec39085a0922f287454d89c12052290a469ca631bca297a41bcd7f106d233e6018b3e910b25dc4a7897312be25944b5897509c614fc65647a7929e25cc4ab87a712dd0c3e150830f110922ce5a3899f134e42c44d148a99386271c85889c8914f13fc4a448a393722d144e4482ba246116c27e87690e1e0acc10b8c0e8f432884125880f0d6b2d1c35a41878ab216c43d081870a6a20ac28646778a12085c43788b31526270453e8a4321b611e40cc807d0ced21be08a800106b201f4507480f9316267c4c6844d134d1bfe5418a411436113453f46af937a264450c8a5d14c628fc53386af14ed1b2610b82b28d3325ec4d789ad1aca26a2336c9b1042e247a2f3c6110b1914264de899114ba203c52f44ff9252253c49286c912d5123e37f89768913092c24743618c2616348ce82170e220ace4c5899f157e2632158caf9151628dc55e89d113622b543578a5480430d8401041b58c22234c2c28db91b961f9c0da87c11b6a1e444c384ff0bce29f2155ca85159a2acc576869915b506d66f88488805329e4537886f14e500861ec83db079a00a41cc86df074e2d5c1e980210a5a19b40da8613009b0134537402185560acc15885170a12156441d857f087212fc010838a8a130acc15881490a1200ac00d82cb012a245c14b88ce80530f6401446ff8dfe2952247c48f137919d633a886690fb26fc4e689c10f4e272a433cf5b167a36f20dacdb9036a1dd44a48a1914c6299c8bb8a6c836b18ec6dc87390eea1f040da89291372271c4e19177139106d60da8d5a905f3eac7d28300904729544bb8a790dff28dc55e844d15c903161628d9f018203142eb86fe822f29bc08b8a5e8e6b3d6c33ac6750b191bfe70b8658804b16fc0124675968e1c5a284c16702920a5c4c8850914dd05267188148852f18442c686750412108c14b46758c223d6c31d8b31125226e44e18675157d0a5e14b87168dd718ec37b8721105a26ec6ac89b8836f48340db82010cad18865378a7314ba1e9c52f458d8c7636f439c903513760f8c4dc448f9322297456b86b486b326f44dd8929137225ec37589c6836b3a7c5a39034809b2d0c56d402985560e9c1cc8b5707a60f341ed8361009a02ac05a8f8f0052215445c88a3048e22a2026c04d036a0e641d383cd07a61b7c1ed8b5705620d84247835900b614b6792851e86b301340da801b07320e9c1e683d30dbe0f6c5ab82b106c2123c00e83590bae0b142c686090b7a14b431084368b1b183c4ca8b4a809b06d4158836107b60f3400e860307a62d5c1cc83a70dbe0acc155801b091e16342dc82c5016201322c6c6050c92008429b8093015e06ba247c01f003a123c2c686510ca621cc6cf85ba8b1b123c2eb82c30c1216fc2c684150c4302bc026c0930099163632a853d0a06184455486210b1a24a44df897b139a22644e046219c621bfa2c6cfa5132214264a48a7314ba226452f448f803e180c5c382c3237216e4185cb2b0cad0b0e00f801d0bae175416284910b7906d61618361036a3c941cc83a70dbe0f341e9883b0a3d06d616183cd07321b7c1e981b50ca2194c1038415018a0c2c2dc85bb0b1a12420dac3990dbe0b0c1d381b51c46229a13ec33b177906d61cc86df0baa175c2df83cd07b60b0c13e809506c20d6415582b305620e9c5ab83d3036a123c20a85090c1e11442de450990460292247c8cf0e6a25a20dac3cd217a06d213ec1b303fe080432a41b587321b7c2eb85bf079a2d5c1b083db05560acc15883a707a60adc162802b036a219c5c683e1082a07e40ef827d137a272c494893512f509f613e8b8913622a2c535897700fa085c5d8427d932229bc4a48a7314c6188459389f9165a09f414b846905de20ba161c3db012a0d841e6835905560acc15883990dbe0e9c5ab83d30c0a180c28480210b7216dc2478b370585123e43e85368587123424785610ab214c4125810500620b0c07280c68043181432485370a6a064c7a380208a13180c28485b90b6e2cac32b8b3712752cae6cf830b082a00bc633493b8c0616e415b86050cae2e1c281802f005a184416281b5097e2e2c49d89bd137624a44bd89c72472270249dcb7b063e0a5c31d894312761c846ac45098c0616fc2ea864b172216f4248802d02ce06d401088cf12d214244dd897b0332271a010c5bf20a6192c46780210e6b2cf4284cb2b0a1229ac0b987350e2f250c1f1893a804300844dd871713710086284802114d52e4615b85bf0bae192c162802b02ce06d45c6c96904122e2c5c689bd167b2cf44944b8d97122dea5c5c9b11c62304a5bdcb7b14b92e2618f914f052e1f044a19087127525a64b489bd137626e44bd8d67138d25a64b48a8b004229724b4cb7b004226c456a8a6b12d229525bdc991143228fc533807d17112d762b081a4852f0a5c60e8b5d02e2318a1bcc37916f52e260cc8bc6970f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd6e09e8021000e0024790827307a62d5c15882b38c2236e43e787f90f4a0acc46542b187a62d5c00383d9027a00a43f185d90a2e146c1c28563049622145a38cf2852f18446dc87cf0ff21e944658297056104f600383d316ae0f6409e861106b6041c6dc87d10ff21dbc465835d0a3a0e144a2888d214a0cba1aec6111b721fe43e8876f0f82045c48884eb11ba47742e2914f13750d6e09e8021000e00241e98f2104e62d5c3088db90f9e2b843fc87a5130e3cfc465413d96ae0084003800907b20d041ad8133027204ac1e98b71014a04f430c8d6b020e145c1c28563049623940ac8489168e2c4c5ed88a91c5a22cc1f4807d14810d6e01085008697184c73d413d9b42183c14e8aaa818b285c5784095853a0a7c002400787b22d5c06283d3000e02540998107027a184408b89450fa21dbc185832f105e170454d8a890b2a2aea062c3d9000e0254062834b0c5e0d040938133026200845ab8211014a0e8c1acc29d11690d2e003809502662d5c08386110f9e372c3d28db506160cbc79f8273024e04c41e98b57026614740838021022e18446e589451b6a0c2c1978df1105e16fc46282b71aae1bac15a83150bda28f4250909514fd0cbe55b8a9921c22a1a185cab31bca2a5a062c007012a04cc5ab8127026203141a0862f04222d62062c13d000e02540998131024e18445ab83d3020e008408b80c50fce1f3c4a28e2f0f4a0c3c79f882f0b7e0c2c13988c51aae235a185c127026604c41e9802f0686163c279860f170e231418585b6861f293c4d68ad11a5228c2161c8e115150ac63e887cf0ede1e942cc85fb0b0613f454c40c594de292c4d48a2d159a3ae452583e314590256003802116ae0f6404a80c51e42146c13986110fce1f3c3c887a505620ace14b881885632bb45778aeb0336458a157ca6f15da292c5168f4b1395066e4d28aec818b00840038095018a146c3088b5707b20f4c28e81170fce1f3c71787a515ce245c0c882730336116c40c419b833628b20c8c3d307f60f641b3860706860d141878aad056a05ac21b81910abe17dc14042ab89921942062c09507a60f645ab80c50c221abc158891f0d321f9c717879115ce16bc0cd845b214e293c6948ad083372bb452590291395025604a80070336008479082a5050e1c94317834106963a3c49087070826388403a81028337008400380950a363c84139813d16ae18440cd82c315b62b3429f8ab28423236c48788cd0232241a0adc807106d025609e8021000e0f4c1fd809504220d6c1e98b57018a04f40108007022e0fec04a821105160a1c1d083d9009209cc3088921055606447a3815b0a7614dc246853d055e039406385d70566367c2dc858114060b0e5428aef115e2b6a159c11716fe26b44c9899f133616544d442ab830a17dc1fe8105058a064c15585bf0ca6180c2dc42ab905e26c45728a371516274452a807d0d8508461ec83d306ce1834303860b06860d141878be3155a0ad4246816b086e48541408190812b2d5c062813d00420f4c1ec8117012a0844139819b8c221f3c3d2819b052f3cfc4c3421187b20f4c1b386070c160d0c1878211065e0ad20cdc6110b3504f628e8006818b146c0034095950a292c4d48a2d15b62b344e5807d1421001e04a8007018a04f41a0862f030e124c28f41878fbe3f143ea4095800e04f41a080210129056612588a6827b001c5ab815907a6061c1ec824b020e35ac014813d09fd061e062800707a6061c9144159818a14b401083d9018a2d5c1e9830506ce3c9414b40c596ae001c1ec81591ad6041c1e980c50cde092c0148b470556184c3f388b311521e440cd807d15162a1c52083f91511056601082b306820562159c2b3018a001c1e98b5707b2041c6b586af06b21e8433742b3818a001c15983d307b22d5c3578885101e1134891896085670314003802107b20f4c1258b570d5e228c337880f168e1bfc03e843100922f4a09ec04d06c2123a062c517000e008406283410c5e2e0414e82b3027a1642159c0c5068200840acc007012903165ab8517000e0f4c062810707b22aa433786af06b22884415891e818b0f4c5ab8517000e0f640a486af123e19bc30886990fa219dc10b81150d9643fa04acf21054a2e02003c00706ba05640038095060a147a04ac00706860d0430383d9018a2edc0ac834502ce182c5ab83d30b720b0c04a8aa90c22142449a88ab1b9621bc38982b2842302bc05986b282b3001c1ae800700420d6c21840078422001c336836507a62d5c083862100420f642758611098618bc3d3887d063e056447e8b47100505660ac88948987041c31084c312aa201402644c3898615642b3857e8cdb00841b382110516001c336868b0a3d19b61e98b5700420f641b38211000e0a5e28f80490a120abc41d860509d6147c4528f47052d0846003802107b22d5c1e98db70cda041c6b5812b0272084428b824b0912228c27f880f0d6a1bfa336cf25000f001c083866d07a62d5c5548621126a18443e886cb11322564549899b042e379a336c007020e00845ab83d3025604e433682110177215441a88b91192241c4788217017519b61e98b57000e041c1ec83591ad6145c12584890f4213fa003c3d300422d5c1b38273000e179e3088dcb0f362aa479f88ea89d719b44bb4007804213ac1b3828b050e) (ReplayFast.packedGroup 6 0x2ec003827300b1001e05d808d001201242ec86df06820e641ec800716ae0f4c04e8ba70052049c098827100620b2c20d886b123a22e446489191a4a244a014c94b172e1f8c30881070052372c20c8db507d2045a04ec0bb0c22002436f808d020e2d5c02487e30bb20f641e98341073200a43f38d63013a09c4165851d0ac60e14693864723ed027630887e71ac6372c6da809d11ba252c7d291dd137502ee0468365000e023402480090dbe0d041cc83d907a602ec5d38db704e21e0205dc009011a04cc5ab80490fc617641e985170496158c1c28b2319e622845cb9156811b01241e980090dbe0e645ab8f2104e6023402cc6111b961f9c3cd8d63131e232a024c00707a6002436f83d907322d5c02480590176049c0988b3b16ee02541bf828f165102ee30881070ea602746e587e7129636d46b188dd214a171438a8fa511a5016600386df07320f641e98133025604e45b88b3b15fe0a1c5a9404980121b7c1cc83d9000e3c84143808d00920424245854d0c12180c9138058809302345ab80090dbe0e64790828b050e09cc1e983410bce02ec30486030b66012435040bb8dbe0e64790800706820f645bb809506fe0a3c0ae8952811b002436f8399017501260b08937244900261ec8009011a01243178b57022a04f40838133029223a484a88da8293049c0038ba70e4a0d041ac8030827b00240468115000e2e9c317804910723c8414383410e4a001c1d1828f00b2369208acb570012045409986110fa21e146e58db5020e04f428e815b12b2052209ec107022d04565ab8049011a00247908273022a18443e787d10f4a1e140bd851d027a3cfc4d68ab715a2469c56f413d93522b3455991a715b5045602480bb8622001a046c15904e6001c05d8b5707a6045404686110f9e1e9409e86110f9e1e940bd863b0e42061c0c68f3f15e9063679f89ad1462273456f83e3063e20520c3ca2d031a0aba0bdca4f1e7e292a0acc00902b2041c003851b01762d5c1e981150c221f3c6e5863b0ce236d439c872102b6234c08b817b030e379455e4187830e087c6f289c3144a0f8c215418795be27245159175031a2b8a0bdca1d031a245a0acc0bb0012012428e8190817702ec0838b57011a18446e587d1022a36d43c2811702b2056e4cd8de5133d05660a48f8b1bca2a9a0a4ca911526469c54a4117834e290a05dcb57011a18441e987cf0c761e94390811704e602ec09ed1bd14dd02ee18780bb1e7e26a208bc115001201241e983670c0e0d0c1a2815b155a2c3a08ac51d001102ee1878f3f149628b46948acc811b146c004404d89be35d2004c00907a601240038b57009a09cc04680bb0bcd0236026804900120d043178007062204ac5b6404d809200241a083d3000e2d5c790804d011a02ee0848b490a3d023604e851f0c5e15cc7098cab0119027653c89b112ee085c363408d8c22041c31d89590e72297c4cd89c112ae0c7c212404d96ae00240248f21020e001c1e98b511b6e02ea004c0090a3e001c1e9804c80132d5c1e980070a2e0022024c3d9011a0f4c1d38399000e2d5c28f80098012156405192290b620122004c61102922aa404e8a1914e628fc52f8a610012234c315858302f502762c688670fce1c5c38786c8811b0f4c1d38399000e01365ab8517009a208c309808d0aae19d4014408d916236e439a879514c62b5c536918914cd012625f85dd0715008600e808c801326444a4811514bd001e1ed83cd0092041c0038b57027a0f4c0108009068209a404e8187022e09cc14b411796ae04f41348021000e00241a08049013a061c1ec83d316d60a740ac8609022e1c941088b5a822f041c4888b970c22045c3f187d108321dbc1f491ff034f379452241599ada43a4307409d96ae001c024810707a602741398297013a09cc024813d0c0a35b413484730c322d5c00383d91ad6041c1e9851b0a2e0acc125848911ca0ac44208aa51c5a1f3c8858aa0813b04f402486051ada09a4239800707b22d5c04e86110fa21f9c0da875d0ede1e44446832f21e62a6c4d78a89094e273a04ec007009204f43028d6d08e618645ab83d904d235ac08383d30a36145c3ef824b02b200bc472848905962d1c15882b31082338c65f8ccb19ca2f5420c8e2d05aa027455081a7139d0ace5b98de3018229d2158c0c506c20fa44b38e9084d301241b280490042001c004834107b204f415883d316d60a7c1618391056603cc1a08d6d0c1e0de413442c387b20a7c1e98b730567182404a42b180920084003813d00120f643028d6d091a180c1e982b1012a0e3477180f30a6e3994102851d0ad50ac6301860512622dca024c021000e0024790804907a62d5c139813d1e4a0aca024c021000e002479082a50042001c09e804905863b8c0048f211e4a18445ab83d905160a1c1e9834105620e3c913853707c2248429e815d12222e5c71642c380123c84145828706820f4c1c98391053e2dd2024c021000e0024790813d1e4a18445ab83d900920a2c14383d30c0a180c30c922712420b0c47f8ee302ba14dc28489110a7a38b43e880c507d247fc1fd876f21c22912161cb7505ca3af2158c3a10836258a0dacaed15d6066c836413d87a62d5c0038021027a0d6c08382b106ba17643f18d41036a0b0a1fdd1ed14b90d8657d8a7707d2294a1aec0c51501)) (q (ReplayFast.packedGroup 6 0xc8c59c8c47187603546198c41188600e47e484b718963f4475a849b188900de1ce813908420f5c1c6891b006e0264053818d12d9029e1b48c33187e30443708c3881330e741ea838d0796484c0158e65088100de1ce83d5071a06a41fe4009806200147d1809908020e7409c8009055215bc21083d707c200dc49383030fe900de59c8c3b006e311a004ce8b07c2029c194843b0d520022053c56f08420f5c4b68c4712da30ec59c8037854a30b46208c43006e052c25b8fd10d02126c3808c45064a3ad4625409996ae0e741eb896d16720aa4028839d187e0f543bf829f084206a42218c3b018e0f2c2be80d50966099c6248c3903e61be41528c2c8063145c0024009812a260a002c0050a3e0e7431784091c3a0524154839d0c5e102470e853d07ae1e748238443041235fc0fd813d16ae02ec4308ada800b147c0048099073a04a42818433073a0e34709803107ae0f2c5ab800481330aa400440959ba224a2002c39d000a0372004c51f073a026415a8273012a1004203840507c204a428181071c264904098814502fa0d6400481931f62029c15a827307c2260c07280c7032208440ad859f050a1f8c1cc41919d6a12343f187c482fb0da42b1817d23de186c319901913ed05167098edd047607541ac80c70ac612cc16a8145070a0a6c4fb861b10be1f846f78a4c828b2e146878d2d17e20bbc06a80671a7d04c6709827307c20da40a283590ac606440be813123dd04a6302812883230f846c781b31d66064418882f48323158c0988d2d1a96353465d8d790bca1fda098c29b10be0de204cc51f07ae0e7409880950802101c04c417d8ac60e147f88982813305141ac8421054a05f41ea8267013105f65ab80dc8133169c2b180988263025409884011d16101c1eb839d08423c940d983fa826310d404a40dd8bb2158c1c2893e81330e4c06e4095873a110c04a8963071a05f4281851e812b025428f4005873a001417a409587aa0e742069221035a0a7c14e844308420dfc2818099018604c40fa81fb0322178418483cb012a099c5aa83a707272d5c1c24099873a110c20681ad053a0dfc2818dc324420a7c8238099039606e411d83cb018e025413384b31a6a033c1c98cf91786168c787885687271fa41c989c881330a7c6c782370962140c5ab83a101320f2c0a24099873a0f2c47780950131103628f839d088607dc0b280ff02fa140a1fec2b502ca00ac00d828c87a734242608d0e86470c8c49643038606249c2e2847084b7015412d43a7970a34b406a83d281bb34b406e83a687f7158c354895b170a337c65d8e7518910f4e6a483a79a5a348c3748cfa8723455c1c843a1874e2bc217ac3a115e1096e12d82f50e950f3674f897685130a2417443a795de0e9c56d43b5898e15fa1d3d0dd150a2acc57584d10a8a3fda1d1c53f19dd0e8656d8ab3135225bc5778aeb228e3ce48bc439993c2290454389bf15120cd440d43878a7e0e1a1c9c7e31b721f3c1c887f90f622e5c8ab8ba915420d1455e89c307f229121c8cafb23ee2bdc1c5c5871f410e1e26f814286ff44b414643798fc227dc4ad89ab022626ac5268add159e25c455a82190db90dc64d7811f15350d9e7bd8e5c8663270408f897a82c348842de409f83322d0204cc0990c5e04f204cc6131b721fe43f1838518ea027c57e88af151900163098385000a0ca440f82091b7221843fc8ae915ca429456f4005880e001c0028095244207dc1548386800b030404c8963071a001428181610b590c463098db90ff20e141888ae9136a10344bc4311972e19120c8c9e7032102ee1e580ba82b70c443c340bb87aa13a400380bb0c5e416c70e80a10a7a1dec1048f251c260e44198861310c2280489989c8817700c41c68085a4420252004c4e90796002414e838d080a101c477815b03a2021405d416f890a12a2044c089095d04d62c1816e826704d479241298c1218346d04031923604cc1ac40099e4a13a44318129001200c21b2c6131e810d5613d835486c3160c2cb435d8f5e2ea21adc4dd0c521f321acc4e911dd0d164a38afa827310243ce85730efe04e4063402388121e742b9836b00450d0e13d919a865f0b441da4323924e0c0c3998470835308d440f40659cee0192052c609014a06a445d43118e9a16da187ce5f17310b96274855f24590aae17082aa85ab0b544858c5a85ab07a40f68c9481bb037406a8b828587459c0634085810a0cb407242b38b062112158c6fb17750abe2b9862f014219447e6855b0f510a5e22d84fc851f13a4405887685170adc4ae42878b064492138c27b0f7504e6204862f20b60e742eb829f02721802134c32d064e2da406342658c2e42ea118c62514e108460948370836b001c13241a783d2387a0c8c1f52091063678d8926830f077c2b2417b82e231aa0aec4dd0af5056e2748f251dba23ba0acc2a9013105268ef8e65071904f6204905b089e33aa09cc39d0c06182c2048b610cb9026e121809a8267081482441318462207a095c2f108460c8a093ca7d00fa270208bce8d1c32315a08ac96508f2253a084c0a10b7502ee2558483018d02862eb85d5018d02763ca87c1014102364e1807d14fd016656d89a9043e29ba024ca9508b62a0a014c6150b8a3e92003c3cd000d00261d084870a760744256400787b600245ab804907a6) (ReplayFast.packedGroup 6 0x8461d386ba836b038c67f8b6f02d637dc1df81cb0fa605c461940f781fa004a053c00b1a1e05ac0f681f103e632d463d8d0507063d1a02fc00d17ba34340058d0f097203242b8805d9a0e014e2508e511d85012e0b686fd01fa0592006cd0d0016343c25c816b0192038406f8b6f19fe330c0288571001a2164682844308460bc411686cf00a637e445e8cb50a3a246a006cd0d0016343c06f8cc30ae2032463d86fd0bc61b4c33e838c801705ac68680c90096330c1088d0716de002c05380390cf219ec33f86b70d0e1b540068cb500be3b0c02e822b17ba15bc0708d9119fe1484211819f1a0a03b40da405f81ee017c5ee400d9a0e012c0058b6f014e19e439d800d02d634340578101036241e41e140f79a0e012c0058b6f014e19e439d800d198605ac68680af037a03dc65a8d0b020206c429085da801b06e46838d0d16de002c767800d17b908460f281e31a0a06d642c8c7a81ef07041bf400b809605ac3058607015e05b400586fc8097341c05580b301620a0467f80af046e2f745b7816b0c0e183468684a1078a32d407b8ecf127206fc16782d7186633d402581b481ef02bc05880b3046e2f745b780ab050233fc0b5860b0c0e18340b6800b18f605c42be8c331b2203dc18782cf05ae0b4c67a8cfd04c60dec1af82c515e60842187cd0d09420c3a1e2c0af016202cc11b8bdd1a1a1284055828119fe2dbc1df87b70d0a1cec2be8d9105260f0e29083c2877f05ac30586070c1a02c416782d3077d0f0e2ed8d0a877f323c67e438d9cde2dba1bfc37f18650db61df8cb482d70e345ee8d0902d62dbc1b683c31a0e343425b853d0192111c5cc80330cf61a0c39f876708c646ec26a43c3871a0ed45ee436d97ba2dbc686820906da0de43448d07073f2e6c33d873f0cf21d1401984a1173e40cc84a80ac871b05ac02fc0df06f2341c006c0df1986038467f8b6f1a1a342425b8057019202cc058803900be19e4341867d0e761d9c00685e51a2238842ee8d050b4e07948108ba119fa16d4685400d9a1a037c66180e119fe12dc02b80c911221364685856f052632d403481e1108e00343f88d051a220e3467e437999860de45b7416b82d6342405780b1016634346878571198608dc5ee83b5073e342c05780b1016634342b88cc3046e2f740338b6f00a2038c67f84b907860b3c16b82d319ea33f45928f071a22169c17985e510961fcc2a485d10ec90f0e05780b1016634342b88cc3046e2f745b7830f861e1eda1cfcd0d0ae2330c0718cff015e02c4059823717ba2dbc25c844b093a0f0c5df86890d0a389439d839f0a7e11f21e1cd0d093a02c416782d705a633d467e8f070b4e11fc1d3875482d7343c0b58bdd16de00cc68684b91fa20ed668683af8942341a1b6c209015e19f41b643a182da246a0b5cd091a1e05ac6858b6f1a1a343c68384b9007247320b5c0df1986079c0708cff00ae343425c80c9074219e4341867d0e8a1d9c3f8816b09aa204467e844509323854688416b9a1a038467f88111a2212e406484d50932265406f8cc303ce2dbc05980af08d6142c63d9053120633f431e8ba50f1a155429084510922183c016862f02d50e865b783a11a190e9e33e8b988743052c6834399923632d21c6c5b51f9d0dfe0dc81bd196a03d481f437982da1bf40ba8e6718650db65cd836b82da1bf40ba8e1318650d766618b6f0dfa05d47418c3285b30b6440b86f2820b16c425f83a91d36041212cc259075e385a192cb5705e90be65ab8a77146a0f8c52942f585f2293c1e782f4831f063c12542f585ea29cc4e68325063e2bd2192c007140e185c4e682f514e60c444d68aeb233a474c39891070c750c4617c83d1149d0be618889ad000e281c19a92471b822a6408982f886470f8432a86530a7a16fc6e484230bd50c461ee8007140e2bac8e98c0086130a1431d4303972a20f217cc51b12e5060e313818285eb001c1ea8a0715d6474c1e58c01149d0bbe0698e0484df24b48d8896c8487262c08f8a1c82c315147f58ba882bf001c4f841598a6221ca05ac449093e102c8cc8080803b0074666409b80d60be2042c0070a3a00141ea83cb010a101420480b900ea17841374085873a0f2c1ea80b50486026c1938159004602140af836b02c20ed41374161899615fa0acc07300ea05642de40b5873a001c0028073004e01d405a816502c102161ce83cb010a433a16ac331136d0aa630b8b3484d709ac6c940ef81de18fa152c113043248ca14ec3f507890a6e15c89511b25060e0c183f51ca90a2e2078652850b1ce438687211115099e5dd836d17b908ee02b806d097a389a04cc0990fc22ad2108c3d12421075608f8f2e835b3e5c50941a98bfa0a2c2fa4191961a10e4581418d88b623da0bec4dd0c4615145d4835d1c921fe43fd87ff0ed61ddc3cc8de50a2215d402187cb08ce1a92098c27b0261056e8be85aa8293185c840414584f60cd40c991db1b8a41ac38d413d87ae2862098c00713a904a60dc8da281cb24a415c894281bb02c4057841481ab12d424d87ea81770f0c7a640118d461d1428584c10022055a053c03900be37fc0698cc681331f84491403798522d940b88c6c80630c2409d82910e6d0026317840902923872002c0311f4600240188005006e10cc0028031001200dc1f0839d027215bc1eb82b504e6))) (q (q (ReplayFast.packedGroup 6 0x30cc0558cb5037e01ba055c08318f606746878003186603a4683800d1a1a342425b80a782ae142c356874f1d91020e07d801280ff006c81c406f9a1a00346838ecf16dd01960088c7b079e3b8a030c0031866003410281fb040231ec6618cb50376178a017cdff1cee0352001c0030a2e018428e802e80c301bc68381b9001a2dbc7678d0c8097036c006806480073424025818118f6062c6618d0d16de000c2858d0f096e036c006800b162a341c01c8dff088e3b9c33c867b0cfa1a8c343839f17ba018465a81d1052612a41cd40618006141c28781e300a2036c03480ed072a197c19e858b0f921f1c388918d06e5012e6868b6f0096003468381b900c101be0ed8bdc8097012c017406183b63b3c5ee405f889608ec6028ba308fe0bac2e485210b4e34442b48cea8097343427a8d07009612645b7800d007237fc33d873f015a3422025c05f1a0e3434006800b0a36012c4a6405f9a0e343427a800d1a12111c0308b6f0072017c6ff40619a0e342428d800b0942126c5ee83b30736330c0dc81d1196a2dbc0f080db001a2c546ff86790cfe1adc36a822b0ae2343c7338c7b0a0e35d464d405f9ff619ea025c4a117ba011c1cd83dd012100fe006856312b6343a01ec67b0e7e02b2018c007000a05a2006cd0d02da002c01e800d198600fc018804b048d00c60068cc303ee31ec01e803102da2dbc0b88c331b860f6402ec517027d012e01f803d00620034661816d046a2dbc0258dc3222a30cc00d817102ca31ea025c00b02da0034661803d007e08d4752403f801a330c005816d007a09240fb8c7b049600c45b7817118660f546e1403d806200340ec8cc28063341c5ee84a1007e00f4025803100ea342c255844908c2001c27a8027003205b443a8141023630ca018c31516de0144250803f01a2019c0068cc302da2c54018814b1fa219ec341867d0ade1a1c3b38ec30f6e135c0dc82cf1c361f3c0eb81df0ce234148c685e880972dbc5ee874300b900f65b78cff17ba0e9c25086890eaa1d8c3db803d0fe60b3c1698cf51a2233f41308b25061a0b1c68585a7210900ce0098c7a806312ec25c8d110532343a006cb6f006608241bc817518661bf407980d302da34240258cb500fe003401784f51a0e111c003813b008e2f740de868f09423432017c007027d0036003820307a206e40618cb51a1e03cc0698d070072059c3c7836912c60e3c0d28619001a43148c38bdd096202d42488d0a801b342422380390372080c68280c3018232d41e98d0f03ce034c02884f5001a2f7402f80b50d1e0f740188d0b09321f72006c4f50372080c68280c11a12079c069805100de1414018800d088e00e41018d05018601a40f380d300a2020c236802f0cf60182017c26119ea094c01784471a0a01a41048b150e7e197c056846501e212642c984911ee61f1c6858cff088629a2041c7471c4a1cfc71380ad05e212647b98cfe80df342401c80d300dd01fe104836a80df3bac764404b84120e8437e403384120de437e816d0c0e182c0258bdd01060da41c183470692341c68483d310120e640198d0f03ce034c0de80b51a1634140198d0f00a201bc03f803199fa31cc018407f80ce0b140d182cf1a2201fc17f866a810708240ba8c331c6e1bf2037cd0700bf111c66b846a80bb1a0c5cc404b84120de40ba8c330dfa034c028816d00961bec0fe8cb500d2080c68280c1008e01bc68781e701e60da41a3834906820a4409d84450372003467e8c73006234241e9866680630ec40348e6b076201a40d086b91c222092006c2e70589002e05580af02d6181c0418cc300ba2f745b7800d0372002c0b6817506ba30cc1a080470061002e02e8bdd16de01440708cff0016343c0418cc303ce34342b8805f097205ac06480af019633f405382cf1cde04ac33c867f0d06341436a8767017608bc3f28cb5063637e2065c05103ce12e43f8867d1cdd029e02e8bdd16de01440708cff0016343c0418cc303ce34342b884b902d6182c303860d019202c413682c5191e0f0465a8d0500d2108c62a400d80ba00345ee405d8016343c0418cc31a1a15c425c80c9076a13543b0868700ba02040198b6e80bb017461980831986017c05781b9037a0db202ecd0d0016343c0418cc30ae212e406481c100b9020e0058d0f02d602cc05780b1046e038c5ee8cff010630cc05386bb01960b3c16983bf19fa32d40f6826d058a06fc0758eac8197029c34480af016202cc11b8bdd1a1a3b6c68340a7810630cc05780b1016608dc5ee8b6f02d619f45cd817101ee31ea041c05f0016343c1de8cb503da05ac0418263015e02c4059823717ba019c5b7803301c633fc686800b1a1e12e45cc80cb0cf60bc417982ed0d0e34146888cfd10b60f0416285b5059e2efc6854083815e02c4059823717ba2dbc01980e319fe34340648cf517320b5c33d8687075e020a02fc00b02d61834290853700be06e4686800b1a1e12e40b580af020237dc0d78d05078e0d1c0f98cfd014e2f7407080df16de33fc6618ba50ae2108c36a88ad02da0d72053c16b00be06e408080af035e0f1c67e806b1bee3414639800b1a1e07cc5b78d0d0016343c25c80332291017e686800b1a1e05ac064800d17ba019c02f8cc301c62dbc67f80510066029c07b8c7b0422326c65a83bf036a01fc682876d0d09) (ReplayFast.packedGroup 6 0x3a41eb89bd1bb628fa074c007120e001453740e78116145c28d80e91392372c6d380f107a2039c13d8ada81e32b0c4d381131b260f2c52440e9879e03a2076d15f145503a628b808b14920cd46e081131b45039e6008a4881cb280485889f481c336e43ca80d702263cac1e780d281af269c8c4899e81a729148c48a4881a321440e440bba3662aca028c051137102d628b90f715b5029e08989a68117001c28d8b570116145c01380d7079a25ac30b867281172d5c28d896f0a36145c06580a7000e035c5ab895f0c26022c4b284e30285022e4b5809112ea022c2b0812907a2009c4a1833509d224a40728095028a41ac29d87b51df1022e4ba858512ee25e44688625106237f43fc84730f663ebc04580e5233d029e065851b16ae029c4a190610175029e5ab851b01a625d406581b912ee145c4b580b508e603844b280d1014d038606b80cb0a362d5c4af84e31aea185c1ed8026816b2d5c28d80d70a2e25ac4bb84a9129e02d483440db8a362d5c4af84e301ae145c4b589770f0a1e648348ac5129d034e06b80cb0a362d5c4af85a701a611cc3c3896500fe138c80883d11252250c06d87b90f0a2b1206dc97707f20c42069c0cb0a362d5c4af851712d6034c3dc87851aaa25948308f25020e036a069c0cb16ae146c069897681b7001c0138f1d1285035e5ab851b12ee145c4b580cb037214f44af853f12ca001c0139061128603444ba878708e63cb43d880d399660c42068c6170f0e11cc824819309d2169c788894f1bba1f9c3e78f150c7638bc3ad870d0a062d04252810705ee0334346835681972d5c28d89770a2e25ac492896f0c26032c27480d10a7a1e1c239800701a603544ba8f1107aa253c0f7894881ab3a442e082f481a7009c4b78613012a475c79240d181962d5c28d80d112de184c6e58da71e4a041c0038027012a0d5a068cb570a36145c492896f12d6184c84f83d51291032e5ab851b017725945ab851b0a2e25ac4af84e30a7e25bc3098d750ce611cc25483cc816b1e6405380ab8c2e1f42053c007004d024625784e91e4a00b445d408f82ea05ea041c3cb14a501fe08a897480df0adc87d406593e2173c50640618486275202fc6230c522b02028c1311459012e53d8ae9043e26d201fc81d10b900d66ce8a26806718942a284dd0c2a437c84a8e4d0fa2455c71681e501b61de425d82ff1302144a018c96d101900be2ad834e805b011c07a81d10275009e4959065126500863e18f2c80272a3c8328a948023483c59b917f0a6d0036119800b8ab2016c189865480130ae419d829c800700240108cc3005a07dc001800b0026061401380ff01fa00c408240098042330c01681f70022342c0018c33001a06e45b7803500260614019808301fe05a465a80090afa343c68681ed0a46035c20e40098042330c005824f001223bc01f402d800630cc5b78c7b01d200446858d09097a0084661800d1a0e029c687857d1a1a008466181fb0022342c25e800d1bfe035c33c86831dce1cec3b38ba10bb622442e0852123023442010cd070022342c0108d0d0ae2003401640219a1e008468380111a1600342b78d0d005b00bc5b740219a0e00446858d09089612f40068d0d01b6126c5b78dff1dce19e4341867d0e8a1cec3b385db08fe1a4429085c10ac6344432484cb030e017a008c00318660144661801117ba070403740119a120144661802d1a1a12640018c331a0e003458a8061196a01a407581e10376019403f804b002201d400582eb018e081c68282ff18e60bc46888cff0b6a0b8c01082c680ff000c61980511986018465a81bb03c203ac034804b002200b468684991a0e01d4006800b162a40441e8806505d6031c1038d0505fe31cc68885b51add019625b844700ae036c02187511c4e382434e873d1c4a048c231815304ee1152030c1d30016012c298907900fe3452025c02d1a1a12dc0288cc301b61264687857109aa012c5b74011805a343425b80511986036c24c80031866003426384831a1e02ac0f38571045613540dc81bb0ebe32d400890b718f500b60288cc31a0e000c619800d0016343406d802d018612cc26384c91a12343c0558d1103ce15c411581b90376023c65a8b6f003637fc773804b036219e43f285210f1217142aa402d9a122dbc68684b71a0e111c02b80650a7a014466180db000630cc0218473001a2c546ff8ee70cf21d1435b8b9f0c5200b42b78293196a01a407581e103761a7c0cf8ea90cb6354c27183350b1636b2016c00d1a1a341c6ff867f0daa12dc02b806500a2330c06d8075000630cc0058061018e0bac05a8cb50a6205642b68495005a007c22980a1036e0b0404840b580d207840dd82ee80cb01446618d0d01b6341c0018c33001a002c68781e70ae202ac11581b90376024c65a8b6f1bfe19e40328d088157341c00686d30cfa37fc5b740519a1a0144684409b8a42125a028c00d1a0e2dbc6ff86830ece19e43a2867d01ae01440558bdd0016054c05a8c7b0026061404181f702d2006c65a8069013607b40f58d0f1a0a131c17084111d41026e25b80750016389c17580c70992344404d85c905e633f43488cff09323dc205ac4b7006600346838b6f1bfe19e4351867d01ae014400581571a1e15f414982e1196a0bac03481e91c4d00ce0018c3301ce03a401940ab8006)) (q (ReplayFast.packedGroup 6 0x3c438b80070842021c1ef40f181ee25944928199000e009c19a83b70e4203c2043c0ff017a25dc0798979106a0abc04384b081f706e46d180ff017a001c07e802681e703cc1ee80fa81ff0f440038027124a25dc07f896e820b491c2ff909281ef022c07b89790006147a081d1b50bd503de003802701ee02f44bb896f0206249407fc01b01fd040e07b810187a202f207fc3cf125103de07b80fb12ed03f604a8c0081f724a40038027063e02543b840f787ba03ce00380270c2e0c2449240f19ba625ba05cc6150c7501ae4f0898500fa26da033c06b0fb21fb4033406b8c72019a034cdd91cad019e03386170171019e440806b118e03c4429806900ce071477f821711f220cc28c88d911c602e2035c0b907aa21a4033806b079622dc838871d0dea419c48240f1800e221c07883d1116d03c6034806b1e2902e60038886816f070c3be8dc68033001400c8cd480eb185c869407380e601d405b80b9194503b6076802a806f233c01b40e995862082073ca7915ca42ac4d840dd89a22a8a05fc007011901e622d835a80db1c3470340178a8a037445780dd09a2039c2e685cb0ade18942a280bf0c7a03a42b1852100f2086410e820d002e05542b58b19040208141fa8b0b034e2c2200bc4c7163a2c6c03680570896005a03cc63d0ade03a42b1852101ba17c426880e70b9a172c3128545017e06e42bb8b110f2a1e5c3c98e7113ce1b143ac87771ac6131c0b68f050c8a2eb458e8b1b07ee015c22584810eaa1d5c353869b00f2383c28940e981ba13442a28b1e81cf151431287be817f18f42d385c322ae2c7c05f8b2081cb001c82340dd81ba419417a40dda0ca17148bc83650ff21ffc38c876b0f32451c06e80e181162a5a06fcb410376364a06ec54509ba05f427d86e30ae9033e26886151e6635ec33883228187001c1d540bd928641944a0407980f208740e240b38b822fec6f88e911f561374271874080a736e43fc87311b961c4c1f7912b08520c8402940a9844a03ba051cd831079017e30e805e812f18bc145408d8f16282a02ec11f09be066438f82231475016e16b915280ab0fa40d440538666430483b90f11b2e13140f3900e8057280478c861f13dd006e82f827b063e0b7c30b8d8506ae07048d0400f9492001c1d289d88007000c914400d811a267a005c9cf0b822742001cbd10ab2000c007823d0396229429c860500160aac006400f8006001c0c5805c8007156400190e30ae62f44317800f001a040c1828dbb001608dc12a801b0a662d2405e860e8037001c45284ef09e2156487185730206225400d8bd120a60a241ef400f800600ac44a85590036132400785b0805736ec44a855921c615cc5e8823916fa1e0a007c1cf0a71000e007805b01c2156432b86550c0a14d4264802b05d6006c45281f517a202845ab82fd1e8e11cc2df80070ade148428e824701860eac0dc81ab019e000c5f88d4b1a8a34dc45f84b705f228b40298de88007000c02a80cf0c7a15bc04b8c931776323425c806703e602a204bc00300aa033c2b780971a862c1c5f584b900a6288c6f48a2c812f07c4260850b11ce46ba02dc00f0ab2195430288a51e8e195c29a9053000e038400d80c9048208f406f83ab0a2e09bc0008c47187230ec59c8bff1892310c03384b905da07c42858694801f0384104801b0ab207e400780b101660324120823d01be037487381630036028c02d8605114a3d142ac805b0c0a34d400d8007075615bc290850316ae00c44b68067188e30e461d8bff1892310c62584bb012d028e00d800707560f842ac856f0a42192c2ee80a3051e34d4072905316ae00c44b68067188e30e461d8bff1892310c25c809785da07c404b40e58756411c29c859f032603948d88ab111da296a072c96d21ca264a007c1f900362f442ac80e5001e0c4c26480e7082903960fc801b00b61814452851d2055038600d80e301c23d8c0fc83d101c9039e83980e58a3a091a070c0e30ab2195432b8605060e14d4264802a81870734436402b97a215641d4800f221a229200dcbd10ab20f2c1ea80c3245208fc11a82ad048a040c06386550cae0bf418380070c0a2294286802b00360a3421f82b481af29144a1814f1425030e91480c30ab20f2c11f8103099210d432b40bb825e282a05ac0b50a2e2b2404580bb0432268c11280e4817702d405d89c715aa2a9c045851701ae03843828731206a03961eb8a6681c3001c4fe89c701c2391c1e88a4681c309ec56640d7800e27f44e38ac91346044c1c4913f144e072400389fd10c2214429e8e1d14cd02ee05a8007079e27f405d808a81a73ffc17a40bb948e0cd41ee836f134502d605a80e7000e022c28b80bb10c236e429f8795157a27d479d80e1202229fa05dc0b501ce001c045851714020f7407040b581ce145c05a80bb15ca27248d08a6c817721846dc853f0e622af44e1903514c502d628b808b000e039c07280b51b721e5406b81131e560f2c06940b58a2e001c07380e50176145c4e484211b96369c05a8a2b07a203a205dc4210a2e001c07380bb01c9039e003808b0a2e039c5008219044a26141eb89de81cf022c07382191b46022c07382250432145c28d80bb13622274271853f08de35d48be899281770f446dc877501d202ec6e58da721ea04f205dc08b00a245dc05d40e98a36) (ReplayFast.packedGroup 6 0x27ec30b80ff052a218207fc63d004903ce1ea8b5701c72b3400389fd232a271a059c0e30499028e2e286231b9610648ce8fab22ae1e8c3e081f3169e17a417d810080f30c7c7f340538c2e470c029406384f60f544e740458b16162436d80f2807f3c0c00380b3140a02cc003803f13c20bd408c8078807f02cc0518079008a000c003908f00c6448417a8007140a160c4fa862f13aa220c2d38619011a00fc4ef919d0f9e35c46f887c10dea0cfc19d833d08be116450480f313b612c437883cf00ee0afc41689b6807f001c1eb83cb0a3a26144ed8027067600fa059c06300f2011405990fd0a3a009a05dc7730e1e0ccc43c814f06ee167428a40b3808a000c89082f50c5e1864512812d1565028e03c8045000602cc051862f16ae0bd40b591210c32045407f83d50175045628e804481ff2d5c0138fdb1f6a1da442283cb142502ee5128abb15661e7c4e140b396ae001c03c82f5008a000c4fe80a302d6448484786190a3a009c05986690ed23cdc1eb89848167001c3178b570146275419d83cb13b5028e3178b57008a000c89082f5000e423c30c80b30146275450289df01763e944db83cf02c5028e5ab82f502d6028c8008a2c81472d5c17a816b025a000c5ab8a23144e17040518f0914361e440ad40b38c5e2d5c17a816b008a000c89080790c3202fc05983cf1b46047c13281ac816718bc022800316ae448405f82f502d62bbc51b8abd1d322742051c5c11bbe3e6a03cc0450006001c847862f0c323c0c17a912113d228748578a96808b0114031c007211e3c02022c007211e0574051804502ce018c059807915da2acc12882f480f302cc03c8063014601140b3815d05ea186407f8abb09ba04b207fc2f5066618640968d6509ba270c92383dd133d02ce03c815d00c60ccc051804502ce0bd4003908f15222a6c54b845504fe02ca03cca9d014601140b38af902ba018c17a8007211e0ccc5fd84dd1579018e05180450a420574003908f0c5e287401a82f50b0e18bc51284dd0c3205641e88e9d142501163178045143a286c516862f144a165417a404585ea01140098aaf1506165456d404582e2057419980a305ea001c8478619008a018c1e784dd066601e2031c4dd06660bd430c806300f3045407f8aef0b0601e207fc4dd066614842ca890114963e2484a87e71bba35c4849845d08ae0444717858b135203fc70883d7059232645374115977a2a12031c33305ea0f440318a85137e0d544c940638b2a018c4d44045952e29f417a815d153a13442c188d5000e423c30c8fab0b92171c5de8ddd115e280c6f8914d09ce13942a3804504ee036408a41759802294a0b8c0a3000e423c5488175157a29fc30288af1126128a051c15d2242028c0b88a9102ea13e43b780aa82eb29fc22d8ab282e3028c890862f02e228745158a27143614fc0ba84f90ed61e548348a3682eb116c51641718c320bd40ae9121025a18f401281710146001c847853f150a22bc577417182ba028c89082f50c32004c54181710b062b6a0b8c3330f9a116c56d416b8b06161c57640a3a242057417a862f0c32028c50e8333177a2a5a051c15d0c5e05ac5128aa702e2028c4cf417187ba0f5c0698a6282d744840ae82f5000e423c317861902d62b341c38ada82d718f4012816b212604b4808898a82d70e1c51591cf1391057617a8007211e00ac4fa89e9011a28142ca89e102ba26dc6b289f102ce0e1c4fe41678c06181480986491e21057617a800713ea281431789d50c320f3c0ae416384fa276a0aec9db067613745de4035806a28d20acca25104e262a0abca25138643e45594153801e269c05392331591029e053802a82972bbc0468a5523960d8209acadb001e04d40154145816a147a0a1ca4b04f6276a0a0c6d10291016e02d8148827f2e3c64f817319dd04f6314815c80cb2834311802b130a277c4ed8065190504ee10c813983320d9a051c11f0145008e011813882632d5c52f412f8c2e27aa07ecdc10bfe4612033c0fd2081014e03380528067019c019412b80ce3812094c0672291048e03386e4822b019c704410180ce1c9a07fc0670cc50056033801481fb019c32f40fb80ce1a5a07bc0671c4d03ce033866481e3019c33040db8ab60962069cab3157a270c00d827b133e30041e88a44804b0094065cb5715a902f603e90ac804b2d5c01280d5017a0f3c52340bd800e2e4c31d870d066a37041ee89a3246a044c0658a92804b02f40788b57138e299c06980d5159a009489c8a26804b025c01289c681a7035406d89c701a62b3206dc0d501b6223c07940f181aa03c456680f3a1062b2a078c3cb01e2271c069ca4704f60cd406940f1911e036e84189c481ab001c4fe80d50c3e27b206ac0071e3227f205ecad921062b4a04ac0070009021e5598be5159901fe578800315b5009e4b7807f1292001c01383cb05ea02f419a8e0307aa24a203fc977010e25d4003802712de01fc06d8929012a0c7c00d82d90202249203fc96f010e25d407b807f01a9036e043897512de161407b8965000e009c30b87cf0fa21ec43c283cf017a0f7449281991e2a257c271852b0b52056a043c007004e03dc043894f12de185c4b28dcb0f361f4417a86ab01b6255a043c0fb124a03fc05e80f712ca001c0138421010e03a4396808b12ad021e07f80bd01f6)))) (q (q (q (ReplayFast.packedGroup 6 0x6e453780e507b6036c8238a0515e218ec19a8c010e4203041978d7a818318bc0608a97016a2bba072ca6f145a001c8238a0501c736e431d8c010e621c8415340db8c7a272c1d683db208e281431d833518021c841eb8a6f018a03fc6bd404d952e184402640cf8c7a10841e880c481870f445254087810e001c5028ce11e4902d600383e1150a411c31e89cb14de194c2df8f9f09a201fc05a40c182da272c0038a8501721ce453783e3145a18bc1f383e507c2411c48086530b7e2bbc81a8f9f0182134c266812a81830c7c067402193962bbc05689a907a2292c1eb8020815b2a5c0038a05023e1844052cdcb1b6a0c2a04ccf97149502461eb8a6e811f26a43cc878515b6469c525918907960162044c9a90226047c034c96f0a322a5a033c11f1475019653783e91566039486a40578e5e358c39887190e7229bc1f4856f017236e454b85ef0be6191490c853d0dce38fa010ca6f000e2814823831f1eb636a41f08a2d1f9a16fc01040478356292c0c9890707ae29bc1ed83dd208e28144e58aef063e0194578807f0006015c21383e107c628b43178655052614bc75b8dc515da011c5f18a8501120292032c06917e9015e8d1804f800e2812023cdb90f821f9c71784d100870c8c5a0403d8006157406d403794c618e43eb80071f062772016c003002d002e3168748800b00142a080070015004605d87028017002c00b8011005a145c28d8027208e00140a283930fa200dc3bc804321a245dc4c54039805626144ed91a713e900b628b8b57005a001c823851b00160512016c0050a3600440058563005900de0078a2b155e15e4574402d87260f5c20b80c3146634da008c3d10a2e002c0088563000a00b41c283cb0a36030c074824b19bd00b6008800b000a46c41e58f5f013226245148a1f142a087c52840118a2e2d5c01680070a3600140088026805b184c00580b4802328145168adb15660e244d4400b809e0044002800b0a360f441eb85d916ae030c4f94011800a002c318804f0a36053a005c4b1009e00145ab82f505ca022c0038f25020e145c28d801109d2011c01690490a7614f42b0847300ae00742e986490c9a00e4061818907aa0f2c01e82cb001600dc0cd872b22be0142005c0070296411c00585c1026a43444d74039800e00b401c826907aa237a01cc24b01d230544cb87c50fb633745af82ff097600e4094405783b63c92027c51b000e0242021c9f5133e0a94522403d93e228148fc8f22806f2de46678173190d00165ab8517000e013c00284a9096211cc28d8091002e411c05a838503b6140c26d8d74800b013c003851b0a2e0244021851b004e019401b800710720014074824b007a04cc1c24043800e146c0998562807b001c67684f509322d9c01c803d008e05fc09f80ad0e861a0c8018cf0807b33b401c849917b62e6401e8cee806f146c032850309da001c41c80050a2e03a40c78017004e00dc5b18c25011e029c0608165040a0e8a01bc2f50a0613b430284db000e013c41c851b000a145c0748065031e005c013904709ea00dc05380c122fa3df201bc0270932308c0218499166600e405687430d06400c01b4043802e009c2d38369028e0df41c08165123608140218c2b1832301c6108523070a44d461386590fde16d460d4043888e015c0538043015a1cf439d80c10a7e18a4234914319ce332423f80eb05f6019c2ce825d1da503064fa8113133d019600388390a36001427a84990a2e03a41258cd919b62d7c01c80ad0e861a0c8018cdc809f146c41c8007000a013c08a851701820e142b180e904962c4c0738027070a001c17a806510c2054a060c007009e045428b802701ce20e47928005003a03a412582f500ca04b479284e91ada120c0718007208e055407a80f906b214f406085df059a1f8c6588ce9199e368c1d890d1001d055600390c9008e12c2071c4e91bc6038c53a414f9e4a053c2584115809e04542588f250c5e053e00380470ba5045600385170265013e1eb804f029e3c92027c517022a001c0738027002e0e141ee804f05ea1f8c02f8390829f076c25841158a2e04540a7404f8c2e013a0a7c0070267411c0a241158c5e37ac41c84e902662d7408a82c3053e10441cb92030521039e1e785170a36053c00b8007107200141e884b100ee03a4013804f0c2e36e43e887310f2a1b2c0aa8159206a0aec0734159939246244e1415594c642c4536404f93ea26dc015808d13be14fc027414f800e20e4002851707a203a409689b7005602344ef8985208e05da096c5171e4a041c274814f025a29e489f885101cd053e30b89c9137a25ec6dc913f0f2a21ea096d1311f061cc481a8a6e822b384c0b284ed0a0503fe168895c81c705540ff853681ab170c4f8401796ae005c1ee80e280db0d2c0368dd2804b171417a4017804a005c28c8b571346035454991212125009601280cb96ae009a012c0251e36032a079c27b0e55032e012800701e6268c53389fd042e044c6048a47079e2b3400389fd1346005c4e3851721da2a4a00bc0cb002e03cc5ab8a66802f045407f8007025a25f44eb89ed002e0092096c0ff022a04b41d289a2825b087c30b8025133a2d5c523411596ae2b2207fcb5713462d5c07f8115079e271a08ac00713fa03cc30b8a6702ee2b2207fc0f314ca2b1c4d0821f000e) (ReplayFast.packedGroup 6 0x79e5ab830083c72d5c5e041e196ae47fa0efcb5723ed076e5ab90da83b32d5c89a41d796ae22220eacb571105074e5ab889e83a32d5c42741cf96ae21520e6cb5710c9072e5ab88f483932d5c47d41c596ae23a20e1cb57122907065ab88c2837f2d5c48e41b796ae2a420dacb57157906c65ab8a24835f2d5c52241ad96ae2aba0d5cb5713e906a65ab8a3e834f2d5c53641a596ae29e20d1cb5714f906865ab8a1a833f2d5c4df419d96ae27820cdcb5714fd063e5ab8a5c83172d5c545418996ae2a0a0c3cb57132506165ab89a683032d5c4d8417f96ae25ea0becb57135d05ee5ab89de82eb2d5c4ed417396ae27520b8cb5713d105ae5ab8a7682cf2d5c54d416596ae2be20b1cb57157505765ab8a1882b72d5c50e415996ae27020aacb5713a1054e5ab89c8829f2d5c4de414d96ae273a0a5cb5713a5051e5ab886a828b2d5c572413f96ae28aa09ccb5714f504d65ab8afc82672d5c546412f96ae2962096cb57158104a65ab8ae8822b2d5c51c40ff96ae2a7a07ccb5714a503d65ab8a4081df2d5c4dd40eb96ae2952073cb57142503965ab8a4281c32d5c45c40d996ae283206acb57137103465ab8a36819f2d5c4c840c596ae2632061cb57136903065ab89c2817b2d5c4db40b596ae2bea056cb57130902665ab899e81232d5c4c5408f96ae266a044cb571539020e5ab88d480ff2124089822880c70f545ab800713e2273c00a827b079605d2001cb57000629dc00389f1002a018c5ab800314ee020c0038c0113e1000e5ab807f000e27c4001840f1f9a16fc30b8af9079e3e944e7407f96ae28d403f83cf000501fe5ab800713e2273c034cb5706663abc00a400396ae01a45718b570006005c55d84e316ae019c4d78003002e294c0cc800713e20cd430b890d136638bc29e8c99076e24f451a406980d22d5c00389f100ce26bc10f8a530c2e3e4451a406996ae001c4f88067135e087c30b8d8d0c6a14f4003889713e1019e5ab83d114a6001c4f883dd139e005413d8e471b4e001c21689f080cb2d5c50680d501190176274801680af0fa47ad404f9e4a005a026c535002d011e8248016804f0c6c12f4015809a26a40278089009e011c28c80571496013c00a8027009a0172023c02700ae011a02ec813135101360268090802b2acc0b6801515b6015c525804f0c2e2bc4118803301c1015e034804d809e00540338017009a2a5c26f8057212626a2026c01500ce005c02b8617009a1f440478ab2809b01344e580571352185c31d86cd00b214644b74059842e044c068404d879e013202bc3d1009b0054033801708422bc40328a4a808f26a40898098802b00540138007140a011c4d48113013200540138047000e28144d4811300fe29bc10b80c4808f030c0dc8da3139601fc5378007208e18f40728aef063e0014023862f1b5228b2023c07f14de272c18f8007208e02d46bd4015808e005456d804d07a2292c1ee8056809b2bbc03f801500b22b6c0238a85000e411c6ee4021a27e02f200ac047004226a428c8007140a01fc5378003002e01745258a9709be047c542904712022bbc92381d522be0ce419b845d08ae28b400a90e3081e3f343ab853d0b7e35dc0268ba1079e3e7c4e540879f8e0532023c047010e00861ee85190041021e0238003002e2acc2718007140a26a40439093152d021e28c8047810e001402380ad135102260828a96810f021c1e88088814b21448a94089802e2acc4d4807f15b6001c537904721ad021e00b807f15b6292c04389a900b204e4559408787ba030203fc07f07aa030203fc421000e28148238091135201fc54b811f014901fe54283d51396108404889a900fa021c1e5807f1495021e210809113520f2c5258007140a411c4838089023e2a5c011808715b501760038a05152e00fc02e4089800e28141e5809880ff28b40038a05208e18f40438adb00fe146400b86d7004d01a61e58a6e80cf2bc402389a900d2019c10b896f000e281404480cf01fa2a5a067c51900d1019e027806715e201a402389a90112031689f81c910a20f3c4e54089808e0222034c421008e2b6c02c8ab3000e281430b90de80cf1084578804714960314559806715b6016407740678c4a011c4d48007140a0a1440086450a7a01a429b819300cd01a602389a9140a0cd42749247152d019e0bc806700d1011e1ee804700fe0f44525805715e203060028020808f2acc06780c30c4a0f5c5378007140a0fa47ab8007140a0cd41eb8a6f07d206e42908551008e1c1438c835306a225741db80eb0082095c0cf86bb0db20a0c16780c0808f15442a7853d07ae29bc1f4856f0c4a001c50281b912021cc43fc8429084e190c06c82f3025603ec70880e71476046c0238a9681cf15440038a05066a0f5c53783e9075a189482381b90a42067c16484e704d60d4c15b870307ba19a42fa819a819f2acc1eb8a6f000e281456d80cf1bc23912072c09115e200fc308842101ca0f8432985bf07ba272c3088fa515dd03960dc8da314de272c7ad8aee818329bc4e583ad142e030454b8611017235ec3908007140a036e67b8c0081830eb450b863d1566189406087f90c8a14f41518047808e4122060cdb907b6411a02bc9cb01b629bc07280c112de08940738af100ae4812073ca6f000e18bc0978a0481b7108404840c19396)) (q (ReplayFast.packedGroup 6 0x45a011c53d000e08a40168023005e019405681ab02ea066405b406581b60d4a017c7030e1636c43658d53035e379c04c401d80020f5c065800704520f84103801d005a0f2c204864f02d2019406d802f06a5019604681ab113605ca00ec007022e14f411483cb07c202ea008c53d0002004405880af048a0f5422183cb003900be381870f1c5e00bc60681af013e0262017c091013e039a00ec3e107ae001c114801d0812002c0f7401d87c2001c11480bb083e02f40428078802300041eb853d000e00441f0801d03ae0884017800701b20404049806b160a2fcc71680650c4e084200ec00100220f8429e822907aa00741e580bb9f2e465c097401d8ab6100a008c3d7000e08a41ea8443012608241e58011227e3e5c07780f5222e0312008c0ad00d62c14854400d801601e405e400b81b63702000c01d01e6002c00880cb064a0f5c05d800d06520cb40498229079610f40a380f501c201f4011800101ae0ac200ec0f300220f5c194832d01260c9c003822903ae01ac011800102e610f4219801d0df62f9c1508266801b0f5c00381ab02ae00340d84157838a008a006c329019600341e581ae801b00b40cc800d038d02ee003802d0452073c0568023012220f438180990c56001c05684e30175004607983d7005a0c9400380cb04520f2c0ab81cf015a026406280230c52138c6c980110121055e079800706520c9410181ab038a008c0ab420381e610cc1e58007065200b40658229042a075c0ba8023033205cc19d82030ed237940028170840705d42718db11c5e371c29583bb0a7a11cc15b86ef0405085601684e3064a18a41e58229028e038401180e7002220f20a3c02d09c60c941148d93066a1c342d080148017001c19480f307ae00b419280cb045202f40a3817f00460354199883d0e0636c43878e2f079603bc919809f03323c2c06081e5042a371c43c800b0a96161c12d40f386520c540038517064a411c11480f31f1a08b2079c015045e03cc0a5422f802a0a1c0ac81550b8a26642f4422d81b245cc046422b84f60052114c00707ae145c28e826e844706740898186843b0f2c06241f3864a17042c381f3079625fc0ba41f3867607ca0ecc1d9025214fc0964117820202f41e5807902ea036482381171b5e0846042817280f3019403c41ef82e607bc0ba420f8a2e05c428e826f040342540d5404d80ba01320fdc0d90c4e045c32141f3879605d20f7c0cb005a02b40cc8bd70e361c4c4f281aa83ab195428c803e836716fc8d28656822f0364012808c80c7018c046884d007236e407cc731206a02f2031c0bf005602b401c8177017900e605682cf079e04040ba808d007206741ea817b1b961e8c07c81b300c6169c3f38e2f005a06641928c9902e618bc31a865107c216fc1db83b9022e17f42fc85a4836704040468039033a02b41e7817507aa05ec3f38db10a7a0544015802d0332371c0d540f9815a00e40ce89f103660f3c0ba80f90f7906ce08080ad011a0f540bd8039033a00b4031c1ef005500ee29e906880730f5403180ad1b721e54015817b1a2600ec03187e71b62023401c87cf0f62005c239816b13e232cc1924039879e00e2031c101079e05d4056802d07aa06640bd81ab09c618ec4d987210a7a32640b9863507c2083a01dc49902020f3c0ba819307aa05ec01d802b0c7600b439081b3193215cc0b9403b879e05d4046863b0d9a02b46dc873103260b3c0ea817b20fe087c77d803b00c62f2401383e7064237cc2678dc90a8606aa0d9c5210365005e29c801682d7122c00b4151843e0542080c08d01b2411c6dc87f90f821eac00a82cf03aa0c9431185830b8a2a8c2d290a51eda17a417d81f302d604020bec17d208e07ec6ce801683f700143f38db102e2137c01588710355060e1928365035505f6046800302fa1704192417d859e080c00186b1002901e606c800302ea060c0b98203000601e40ba417989a2067203cc5a700ca036404683250bb2188c1c58b1700f20e740bd416b87d20f3c0ba40b393fe001c056806b02f6087c1f980b317b1059e0768211005505965a6832482c7001c056415f800e03620a6c17f043e053a07ec19d050e067a07cc4e30355036e19a833301cd02d60ce827b033d019e00981311b7e023a031cdbd02f5000e0b1806702fa000c031816b016a189406d814d01f20fa43228801050a057a06dc0fd079e000c100815f000602d4031816b01f20fa4033817d01b605e428c80ca829b0f3c07ec06302d605340b280fd02fa005400d815e81fb0534031816b02ca0c7c07e8007165e27c207ec06302d6000c05a83e90439036e0b380db000e27c40fd80fc81b70f740a681670c2a036c10ec3d101f1036e001806302d61f9c71780b507d235ec00380db13e1029610f80a4842f465400a421196ae375200acb57002900e65ab8038804b2d5c012403596ae00d20a1cb570285055e5ab8156814f2d5c053406b96ae01aa106cb572401034e5ab80d280c32d5c03040ed96ae03b2028cb5700a100365ab800c81af2d5c06b40e996ae03a2018cb57006108165ab82d480972d5c025412796ae049a101cb5723f108065ab834483ff2d5c8e541fd96ae0cc20fdcb5706e107e65ab909083ef2d5c73e404996ae01220facb5714ad07c65ab8c1683db2d5c6d141eb96ae329a0f4cb570fc5) (ReplayFast.packedGroup 6 0x3abc00a4019801a0cd40038015064a380c07e81190a2e0562006c007001a054400c802d079600740a2802b02a6069c796831f0ce201fc8a88096803b016400c802d02a20f2c003800d07a201f4059863b0e7200740aa818102ca069402d8021010f146c0f5401d864a007402cc1510796016200ec151079600341e8807d0166005400387d10ede00741438109016d01fe00c802d000e05441e880ed024e03ca03ec15107a200340038617015602b202cc019005a05441e8800d000e062c0cf819d031202ec0c34019800e01640a8801907a202b202cc019001a016410b817e80df0284192405987a2054200cc00d02a2001c0ab8059081e006403e81c302aa062c04681b5034a051430b84e30c6a14f4037831d062e3e640ca8d7508ea021a037c15100b2103c03e86350a7a00340da84e3000e023430b815503160d1c7cc806f166901f60a880591dca103c0ab8007001a01fc2b98fcd0c6a14f403e80bd029e067c0e680c10c2e1f9c2718f2d1b621e4429385290ce2024c23a819501920c94504808786d218f407d872907fe0dd40a3407d810e154c03e40a1a4960052043c157000e021a03ec15100b2103c31a853d068e055c30b807d0336063c6e38f2d0c76064c37a8739079240d415b81bd105901f60a88059081e01fc31a853d1f9a15cc772834702ae01f405780370382371c6a98bc5032606540cb847508ee000c1e480a1056e032411582a905ba0c6437980f71b4e0d5c1a8811d066e03c2057c01b002901fe00c815100b2103c0ab8007001a06240d381530056072c0d6807d121a0c7c30b842d09c60b6c6d88d7b0f7618ec6d382b704ae0bdc13c87391d8e449c03f81930416059a00cc157001a06e400c405982ae00340dc8059003302ac059801902d605a40b7814f033e02bc060416f8fa21e1418f803709c2397400a81bb068505a62b7816903cd05ae006808482d3134418f818e8033055c2b7800d015618ec39c81b902ca006426881e702ee063a00cc1b9001a055c2b780ab0c761ce400c8165834a07c421740198372055c00680ab016600640cf80bba296063a00cc00703720064270801504e20532059c007011a02ec0ce40ab8ade06e40038617017a02340bd806b00da0c7c10f80b3032101660ab8007001a016405e808782f606740d584e3208e001c04681b900c61f3c29e86711aea00541928df10936356a02cc157001a05940d080d502ba03440d881d3027e138c30b863b0e720c7c3dd8279166a095c05586cb1b96369c7ad842f1d8e01641f082f70416086c065808703a9059630b8157000e00340b281450312069c0a981cb035a1f4431d80ed1eb60c7c87883ed09c61e1439c811d021e0fac21782750376059e10d8fc70a550596360814682af0f2c0a8c00d000e05d410b80ee828f147406541378b82458c16885ea818b087c0624127820e013a074c007019603a40f58f3b014d03ce0038166801b0f3c1ea800702ea185c07980f501d606a40d7800d001e14fc0a883dd0189003628b80f5000e05d430b80f31b9636d407284df07ba027c006411782320c92079c3d5002a0f3c07a81a9000e00b400780eb208e0c9408480f301c90426881808a81e716540d740e1800e05c206bcaa30649031e0d1811f030d0246112899c810b00548ca815480430084044407981220c9200fc03d033a184c04680bd233a372c3e0879b064a21fc355801f005500f603c8005007901e6309808d017a036403c805702f501e606c808d00f2060c0154079875a184c6dc87f9017a01e406c808502e60fd40fd403d817a0eb40be803f005a076c01e800102f500f605e83ad02fa00b4309863b0e42035c29e8d7508e603842df803d136632a4056403d8ab615740eb803d018e24240b990290212000a070c6131f4a023206bc613011a06cc7d240d382e206ac26e8f89093207dc00a40bb82f602b4031853d02a102de0bf818d02b102c68b78184815f14fc0a8409f818a047c072409b83b604da036c06d0055024e2df80a1064a3e6c0014049809237c2048c00303d20e2a03fc1a7206a0512036c179011901960b2808c8033006401b4031800e05ea017c2b30649008e22d806c803b053c143817a8033034c0d54011826a134409440018a3a0002005c135027228cc7ad400180220f540038001001602f41e5807880170004008800307aa0064005801c8033000400883d7000e08a41ce81e90bb20064625401d822a0c9406a82290b0e173c00e40018002004400183d70046001c1ea82291c3a00bc01880d501a20c942c385c1003b0a6c00e4031800e00041ea83d700460044017802d0006032c114883d0e121c0c38587b10d960f2c1928587108a00c4104807f1bce149465980ea806300042bf402f9c3a00b400180bd02e607cc0464011800e0004042802f13c605bc5b48011022e0d8c002803e80230214008402f8a2e0f541eb8001004615fc21c8085000e08a4018820f024e0c0c06a807d0341008e00380ad043a08a47cb400d852e0052000c001073a08a40068001073a14f4065800702e606ac1eb80ad1f72007e28b8170803b0f2c0734011845200366e083cb01b5002e114915e80030004003822907ae004400e83d50886082412283cb107212a423984c7004600bc00f800b02d60254006400b8452002c042809a803f007c517402f800e))) (q (q (ReplayFast.packedGroup 6 0x185c31d870d1c8e43c4020402983da007601381050027004c013800b011e0f3c05781588027009c1a6800b011e185c0728f971b9618ec6d38721002601841f180df1f21004e0058027011e0d34072801d01fe00a418f8369007e3e5c08e810f0c2e36e43d5879518020cd404181b7064a18a401781db09ca00b4009801500ce0f8421181230d262d3a017cd71177a0112014c617165e36a45e483e102b6004c31a809b0059009e070800b02c600c400386150016018c29e8201005206ac26e8027223e002c30a803901f100a630a80630a7a036488f87f9214a0c92013c007043e00ac0dd8f990059008e00d814a803b04c4005808f211e0c240b8400b8016003400e80ff07a204bc05c870d0046391c1ed80d88047002c006801d07ba007e0a5822b02bd0076003801f003a0f44017908f0046000c01483dd01de056405e833501723ccc6e08db918021ce439087a502421fe402a8829004d00a600e800b0075008e00e800b0076005401785c3211e0caa00fc033003b0f4400f8031003a06a200fc3d1005e007c005831f165e0fa40f080f5063e2cbc1f4834d002a050c011401f87a200bc02480e1157220fa005c02f0016007c003908f07ba00a40bd80d900ae02f2013c14f004e1bb44ae4029803e0cd41ee8015005209ec01a81588053300400f401d866a007200fc3d101ca002c01783dd07a203bc09781a900520c92005c3d1005e002c1b481b9003e06a41ee800701ca423c31e80ef063e05d424c8db91eb61cc481a8143008307943e786f5029235a416f812105ee033404083ff0e461a1200fc04107ba007a020cc0100820f74115815880830f74020822b029d0106003908f005e002c02086371eb501061ee8335006b00540608125064900be1e880eb07ba001c0468c01000e07fc00a400b87a200bc519804f00860f74020800b006a0342005c043009e00bc51983dd0082185c00581151b721fe4028d1dd0649002e51980410c2e014c005814a8083185c0d2815d0272189c0128418805f013c021802f01a206941ee803582aa185c071402f809e010c017813102b60f8c1ee81591d7e0052017c02f0066010c017806902b900be0218617009e1f3c37a80db006a137c01783dd00822fec192404181aa0ae46a882cf00a100be26f8043005e30041ee8050805f185c31d870d0fce38bc6dc873107c643c46ac883d004e3d6c020802f0dd900d60218617009e18ec38687e71c5e003402d803507c63aec8788d59107a35ec6de82c90d7a3d2202dc04f00860c9430b87e70f220fe42c3813d010d013e02180e7069a0f74077814321e1010e02183d10093001c0ba4043800e0f740bd8173011a423c1f18f5b017900ce1ee814e8033190400c8099018644ec0194037818a003a00cc11f0149005e723809f06ad003600b8043000e423c6e58db5001a067402d8170802f00640248043001a00dc0038017211e36e401f809c802f068c0639094801b00340038043002e06dc0d5842d1b4e48d41eb80988087001c02181ab1e5a1e94027806f0181013e1ea80168087146c00b80190ade003400380cb006e010c03680ad0276434c10c805d07aa01ac0868b01087e2c12021c0cb006e010c00380190c2e01dc08381eb08de013a03bcf970019010e0068007033a088c7cb403787ae005e03e80770032010c024856f001a01fc30b8f830e62005c0b68f9701d211bc01b8225206a021e1ee80c0802f022c00b407f80ee00640248043000e06ac29f906880ef005c00c80430092001c006807700fb1e548ce801480ef13440278107011623047cb817a80870034003819d066a005c00c80770086444a03bc3350c2e066c0c387e71b8236c408391a7009d010e00a800707ba02d201dc3dd033d005e003908f1b9636d400b803b034636540cd403b802a005c0d1807d001a0cd40038dc109ee423c6e58da71c8e1f9c2c98669064a18a40cd4017802e00640248007211e00ec23781b68077045c00a4017800e423c6e58db5002e04c402d8036802f001c00c856f211e1f443cc87cf0ce200fc02480170076023c0338bc9043e042a01dc017001a01f419a8007211e006431d87390fce38bc6e58da70f9e1d6c024804300763b1415b807f043e089c10981d11b82391c0138b2f1eb6048408882c904e6095c18a81fd0d761afc70882e901e21bc407d8077057a11ec252407f800e423c6de803b802e006402484d1000e423c01d4043801a01f400c801700921344003908f0fce38bc5a0803b9bba0f8400380190ade423c3e887990f9e19c401f8049043e108c0588102802f00640248007211e1f443cc803b00320124268800d00fa0cd4003908f0c761ce43e786710eb600fc6e081070086064c00b8473094a01dc0ee8209064610a2021c00d000e423c00c807d0fce38bc3e78671007e010c024407d800e034c0ce4049800e062c04686171b9636d40248089036a016e870801480b30cd40938dc08093001c046800d066a370402483dd010901260038086803301640038019005600347cb8107002a0c94027804880b30034003801900560cd419281ad0c52138c5de8014803300641ee800700b2411c01c4059803200340f680219f2e044c0a34019801a006402c83350002008202cc007000200aa00cc019001a007e003817b003e005200cc00d066a0064010c153003b) (ReplayFast.packedGroup 5 0x5c001800b07d2006c0454003800a000c00a86130002002c096813300120084094804b0022007c270814b079e001c097805901b1008600180090186007c0a583cf000e04bc01080d8803f0024167800c80130f44001800701b204bc0048c008037005c421801480130f74004400d801a005e0008017079e06a4003817b003e006c067401f87ba005e00a8001002e053a00ec5170015006e19a800b1b82044c0454017800e46540bd400d800e005400691950159003600a86130f9e19c4006806500360212006c003002a04d401180d88013007c001c00d00150006005800d004e00040128003064a001c01480050056185c004801d1b721f9c31d81c5033606d406087c10f221c3404a84d1026e005a004c0250002009c003802903d2032c19280030b0e07240948153012a04fc004800f07a2029c076401d800e0c940008025004e0014014802b0c2e07a40658db900f21fe40168ba9003900b603a816103be0f44061402b811a06ac06c802b00da4552002c005001500a60038101004a07a42ec80270002000c192800b005214f40ec804700e202541e785870016076429e804d08e616ac3d887fd0f6a011c48d861700be036c3d6802d1bea08341fa80d1027e20c40d8402d825a07d42828ca08053001c08080270196000401681bf012a0f74014402d800e040430b802503d20c9402f9156805304b409480c307120452006c0050019009e28d800a804b00041e5800b000a00540038325004a00a4013802c805302140464025801600140039047004a00a40068073005e0514075823101a2146c04a402f800e002c002800d059e00a4192805f208e17148ab83250052002c00a8005000e411c01284210a8a072c051402d800e411c06b8029800e0f540058005001a036400a91950295009e036828703cd00960068325033606b40da80dd025900760088132802f43d40d8401382a61514060400b80160f2c00b800702e206ac26e801302ea005401e911d0339005e00583d50c2e1f443b787cf0f4a01bc00b834d02b208146f280c08033003c26880f4802f0f5c005401387aa002e0058013011202fc0fc90950369004e0098017029e009c00580cf026243b400a4017804e0d34005801303c63e5c1e781a88027002c01386170052004c1e7863b0e1a005a009c029003a004c013800b003242240614019801600a4013801d0026185c31d8db92112052439c86f70ff207440bf811b206a006418f8f5b03ca0b7c1f88141004a01ec09584cd1f3d00a6009800b004e0d34014801504f6081484a80c0803b002c00e8027001a126431e80130c2e18ec39c802902fe0c7c7ad90350456)) (q (ReplayFast.packedGroup 2 0x2c28d80cb001200740078003002e0054497883e801f005c00180150c2602440a2400987a203ac00e81af0006001400a8613001e006472640078012001c00b8003002a184c3f38d63003a01440a24009800e0f3c0058517001d001e1e780170006001400a86130ade001c075820d003237241ee8036800f) (ReplayFast.packedGroup 1 0x150c26001c0048db90f2a00740068003000a00040a981e7002605342bb4009800e002c00180170a36032c004801d001e054c05480c0801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29221 : (runProg 6 (evenMask 217) (s29221,get4 s29221 0) p29221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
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
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h94 h100 h107 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s29221 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R Z5401 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1580,Z7047,Z1580,Z1580⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z269,(R Z4295 u115 115),Z269,Z269⟩,⟨(R Z885 u20 20),(R Z5730 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1897,Z7224,Z1897,Z1897⟩,Z3357⟩,⟨⟨(R u65 Z430 65),(R (R Z4685 u114 114) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),Z6041,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2166 108),Z7579,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3550⟩,⟨⟨(R u108 Z576 108),(R Z4947 u115 115),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1375,(R (R (R Z6841 u28 28) u68 68) u99 99),Z1375,Z1375⟩,Z2507,Z3737⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z775,(R (R Z5476 u107 107) u115 115),Z775,Z775⟩,⟨Z1606,Z7073,Z1606,Z1606⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z309 7),(R Z4362 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z969 u115 115),(R (R Z5790 u107 107) u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1937,(R Z7277 u99 99),Z1937,Z1937⟩,Z3417⟩,⟨⟨Z460,(R Z4746 u115 115),Z460,Z460⟩,⟨Z1202,(R Z6685 u104 104),Z1202,Z1202⟩,⟨Z2295,(R Z7633 u28 28),Z2295,Z2295⟩,Z3596⟩,⟨⟨Z623,(R Z5033 u120 120),Z623,Z623⟩,⟨(R u84 Z1428 84),Z6892,(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2633,Z3776⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4066,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z802,(R Z5540 u124 124),Z802,Z802⟩,⟨(R u94 Z1646 94),(R (R Z7129 u28 28) u98 98),(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z4451 u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1058,(R (R Z5816 u107 107) u124 124),Z1058,Z1058⟩,⟨(R u7 Z1995 7),Z7412,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3449⟩,⟨⟨Z490,(R Z4817 u107 107),Z490,Z490⟩,⟨(R u121 Z1265 121),(R Z6745 u68 68),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2404,(R (R Z7747 u28 28) u98 98),Z2404,Z2404⟩,Z3635⟩,⟨⟨Z663,(R Z5275 u124 124),Z663,Z663⟩,⟨Z1484,Z6919,Z1484,Z1484⟩,Z2826,Z3827⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4224,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u65 Z843 65),(R Z5617 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u36 36),Z7189,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z3321⟩,⟨⟨(R u71 Z363 71),(R (R Z4602 u107 107) u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,(R Z5846 u115 115),Z1103,Z1103⟩,⟨(R u57 Z2091 57),(R Z7452 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3501⟩,⟨⟨Z531,(R Z4875 u107 107),Z531,Z531⟩,⟨(R u94 Z1326 94),(R Z6784 u68 68),(R u94 Z1326 94),(R u94 Z1326 94)⟩,Z2443,Z3690⟩,⟨⟨(R u7 Z707 7),(R Z5371 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,Z6968,Z1553,Z1553⟩,(R (R Z2876 u115 115) u120 120),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3935,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R Z5413 u124 124),Z758,Z758⟩,⟨Z1586,Z7054,Z1586,Z1586⟩,(R u121 Z2961 121)⟩,⟨⟨Z291,(R Z4308 u124 124),Z291,Z291⟩,⟨(R u84 Z902 84),(R Z5748 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1903,(R Z7238 u28 28),Z1903,Z1903⟩,Z3375⟩,⟨⟨Z441,(R (R Z4699 u115 115) u120 120),Z441,Z441⟩,⟨(R u71 Z1167 71),(R Z6213 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2206,(R (R Z7590 u28 28) u99 99),Z2206,Z2206⟩,Z3568⟩,⟨⟨Z584,(R Z4960 u114 114),Z584,Z584⟩,⟨Z1386,(R (R Z6849 u68 68) u99 99),Z1386,Z1386⟩,(R u57 Z2521 57),Z3750⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4028 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z779,(R Z5488 u114 114),Z779,Z779⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7077 u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z317 7),Z4384,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5796 u107 107) u114 114),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),Z7296,(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118)⟩,Z3427⟩,⟨⟨Z473,(R Z4782 u124 124),Z473,Z473⟩,⟨(R u84 Z1219 84),(R Z6716 u68 68),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7688 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3610⟩,⟨⟨Z632,(R (R Z5045 u114 114) u124 124),Z632,Z632⟩,⟨(R u84 Z1437 84),(R Z6896 u104 104),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2735,Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4100 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z806,(R Z5570 u124 124),Z806,Z806⟩,⟨(R u1 Z1666 1),(R Z7134 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3254⟩,⟨⟨Z334,(R Z4464 u124 124),Z334,Z334⟩,⟨Z1073,(R Z5821 u124 124),Z1073,Z1073⟩,⟨(R u71 Z2019 71),Z7420,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3455⟩,⟨⟨Z497,(R Z4836 u124 124),Z497,Z497⟩,⟨(R u121 Z1276 121),(R Z6752 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2411,(R Z7756 u28 28),Z2411,Z2411⟩,Z3645⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5296 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),(R Z6925 u99 99),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2832,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4247 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z851 65),Z5631,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,(R Z7194 u98 98),Z1782,Z1782⟩,Z3327⟩,⟨⟨(R u1 Z389 1),(R (R Z4616 u107 107) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1125 u118 118),(R Z5852 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2115 121),Z7460,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3517⟩,⟨⟨(R Z544 u107 107),(R Z4883 u114 114),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1341,(R Z6794 u68 68),Z1341,Z1341⟩,Z2451,Z3707⟩,⟨⟨(R u7 Z716 7),(R Z5380 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1557,(R (R Z6993 u28 28) u98 98),Z1557,Z1557⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3974,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z765,(R Z5426 u115 115),Z765,Z765⟩,⟨Z1597,(R Z7058 u28 28),Z1597,Z1597⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z296,Z4318,Z296,Z296⟩,⟨Z935,(R (R Z5759 u107 107) u124 124),Z935,Z935⟩,⟨Z1919,(R (R Z7250 u28 28) u99 99),Z1919,Z1919⟩,Z3382⟩,⟨⟨Z450,(R Z4707 u115 115),Z450,Z450⟩,⟨(R u71 Z1174 71),(R Z6329 u104 104),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2210 u44 44),(R Z7596 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3574⟩,⟨⟨(R Z593 u68 68),(R Z4989 u124 124),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1390,Z6884,Z1390,Z1390⟩,(R (R Z2556 u114 114) u115 115),Z3757⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4042 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z787,(R (R Z5501 u115 115) u124 124),Z787,Z787⟩,⟨(R u94 Z1633 94),Z7092,(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R (R (R Z3069 u107 107) u115 115) u124 124)⟩,⟨⟨(R u71 Z321 71),(R Z4402 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5802 u107 107) u114 114) u115 115),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),Z7306,(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118)⟩,Z3434⟩,⟨⟨Z480,(R Z4796 u120 120),Z480,Z480⟩,⟨Z1235,(R Z6732 u68 68),Z1235,Z1235⟩,⟨Z2336,(R (R Z7713 u99 99) u104 104),Z2336,Z2336⟩,Z3615⟩,⟨⟨Z647,(R (R Z5054 u120 120) u124 124),Z647,Z647⟩,⟨Z1461,Z6902,Z1461,Z1461⟩,Z2757,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4114 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z810,(R Z5580 u115 115),Z810,Z810⟩,⟨(R u65 Z1703 65),(R Z7149 u98 98),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z338 7),(R Z4570 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1077,(R (R Z5830 u115 115) u124 124),Z1077,Z1077⟩,⟨Z2044,(R Z7437 u99 99),Z2044,Z2044⟩,Z3470⟩,⟨⟨Z509,(R Z4862 u114 114),Z509,Z509⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z6757 u68 68) u99 99),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2420,Z3661⟩,⟨⟨Z683,(R (R Z5310 u120 120) u124 124),Z683,Z683⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6934,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2849,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4260,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z859,(R Z5642 u114 114),Z859,Z859⟩,⟨Z1791,Z7202,Z1791,Z1791⟩,Z3335⟩,⟨⟨(R u1 Z404 1),(R Z4644 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1137 7),(R (R Z5862 u114 114) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R Z7480 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3524⟩,⟨⟨Z548,(R Z4893 u114 114),Z548,Z548⟩,⟨(R Z1362 u28 28),(R (R Z6811 u68 68) u99 99),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2463,Z3715⟩,⟨⟨(R u7 Z723 7),(R Z5386 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1562,(R Z6998 u28 28),Z1562,Z1562⟩,(R u57 Z2936 57),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3990,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z771,(R Z5441 u124 124),Z771,Z771⟩,⟨Z1602,Z7069,Z1602,Z1602⟩,Z3018⟩,⟨⟨(R u7 Z304 7),Z4338,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z942 u20 20),(R (R Z5781 u115 115) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1924,Z7262,Z1924,Z1924⟩,Z3388⟩,⟨⟨Z455,(R (R Z4724 u120 120) u124 124),Z455,Z455⟩,⟨Z1186,(R Z6581 u104 104),Z1186,Z1186⟩,⟨(R u108 Z2281 108),(R (R Z7613 u99 99) u104 104),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3591⟩,⟨⟨Z609,(R Z5018 u120 120),Z609,Z609⟩,⟨(R u84 Z1422 84),Z6888,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2585 u54 54),Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z797,(R Z5508 u124 124),Z797,Z797⟩,⟨Z1638,(R Z7108 u28 28),Z1638,Z1638⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z326 71),(R Z4416 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1032,(R (R Z5810 u107 107) u115 115),Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z7329,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3443⟩,⟨⟨Z486,Z4800,Z486,Z486⟩,⟨(R u57 Z1245 57),(R (R Z6738 u28 28) u68 68),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7740 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3619⟩,⟨⟨Z652,(R Z5220 u124 124),Z652,Z652⟩,⟨(R (R Z1471 u30 30) u61 61),Z6906,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R Z2767 u118 118) u125 125),Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4194,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z821 1),(R Z5586 u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1720,Z7175,Z1720,Z1720⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z342 7),(R Z4583 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5837 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2055 u36 36),(R (R Z7445 u28 28) u98 98),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3491⟩,⟨⟨Z519,Z4867,Z519,Z519⟩,⟨(R u94 Z1315 94),(R (R Z6769 u28 28) u68 68),(R u94 Z1315 94),(R u94 Z1315 94)⟩,Z2430,Z3672⟩,⟨⟨(R u94 Z692 94),Z5333,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z6941 u104 104),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R (R Z2872 u115 115) u120 120),Z3860⟩⟩,⟨⟨⟨Z262,(R Z4278 u107 107),Z262,Z262⟩,⟨Z881,(R (R Z5650 u120 120) u124 124),Z881,Z881⟩,⟨Z1879,Z7216,Z1879,Z1879⟩,Z3351⟩,⟨⟨(R u65 Z422 65),(R Z4667 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),(R (R Z5869 u120 120) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7522 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3545⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4903 u124 124),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1366 u28 28),(R Z6828 u68 68),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R (R Z2479 u44 44) u64 64),Z3722⟩,⟨⟨(R u71 Z739 71),Z5390,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1574,Z7040,Z1574,Z1574⟩,(R u57 Z2941 57),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),Z5402,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1583,(R Z7048 u104 104),Z1583,Z1583⟩,(R u121 Z2955 121)⟩,⟨⟨Z270,(R Z4305 u124 124),Z270,Z270⟩,⟨(R Z887 u20 20),(R Z5736 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1899,Z7227,Z1899,Z1899⟩,Z3359⟩,⟨⟨(R u65 Z431 65),(R (R Z4686 u114 114) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),Z6057,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z7581 u99 99),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3563⟩,⟨⟨Z578,(R Z4949 u120 120),Z578,Z578⟩,⟨Z1379,(R (R (R Z6843 u28 28) u68 68) u104 104),Z1379,Z1379⟩,(R u57 Z2509 57),Z3738⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4014 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z776,(R Z5477 u107 107),Z776,Z776⟩,⟨Z1614,(R Z7074 u98 98),Z1614,Z1614⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z312 7),(R Z4364 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z998 84),(R (R Z5791 u107 107) u115 115),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7293,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3422⟩,⟨⟨Z461,(R Z4748 u120 120),Z461,Z461⟩,⟨(R Z1203 u20 20),Z6705,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2310,(R Z7649 u28 28),Z2310,Z2310⟩,Z3606⟩,⟨⟨Z625,(R Z5034 u124 124),Z625,Z625⟩,⟨(R u84 Z1431 84),(R Z6893 u98 98),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2634 u52 52),Z3778⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4068,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z803,(R Z5549 u124 124),Z803,Z803⟩,⟨(R Z1657 u128 128),(R (R Z7130 u28 28) u99 99),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z331 71),(R Z4461 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1062,(R Z5817 u114 114),Z1062,Z1062⟩,⟨(R u7 Z1996 7),(R Z7413 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3451⟩,⟨⟨Z491,(R Z4824 u124 124),Z491,Z491⟩,⟨(R u121 Z1270 121),(R Z6747 u68 68),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2406,(R (R (R Z7749 u28 28) u99 99) u104 104),Z2406,Z2406⟩,Z3641⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5283 u107 107) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1485,Z6920,Z1485,Z1485⟩,Z2827,Z3829⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4235 u115 115),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u65 Z845 65),(R (R Z5623 u107 107) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1735 u36 36),Z7191,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z3323⟩,⟨⟨(R u71 Z368 71),(R (R Z4603 u107 107) u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1105,(R Z5848 u124 124),Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z7453 u98 98),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3503⟩,⟨⟨Z540,Z4876,Z540,Z540⟩,⟨Z1328,(R (R Z6786 u68 68) u99 99),Z1328,Z1328⟩,(R Z2448 u107 107),Z3691⟩,⟨⟨(R u7 Z710 7),(R Z5376 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1554,(R Z6972 u28 28),Z1554,Z1554⟩,(R Z2877 u115 115),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3939 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z761,(R (R Z5415 u120 120) u124 124),Z761,Z761⟩,⟨Z1588,Z7055,Z1588,Z1588⟩,(R u121 Z2962 121)⟩,⟨⟨Z293,Z4310,Z293,Z293⟩,⟨(R u84 Z904 84),(R (R Z5750 u120 120) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1905,(R Z7243 u104 104),Z1905,Z1905⟩,Z3376⟩,⟨⟨Z443,(R (R Z4702 u115 115) u124 124),Z443,Z443⟩,⟨(R u71 Z1169 71),(R Z6273 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,(R Z7591 u28 28),Z2207,Z2207⟩,Z3569⟩,⟨⟨(R u108 Z585 108),(R Z4964 u124 124),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1387,(R Z6853 u68 68),Z1387,Z1387⟩,(R u57 Z2522 57),Z3753⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4030 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z780,(R Z5492 u124 124),Z780,Z780⟩,⟨(R (R Z1630 u30 30) u64 64),Z7079,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z318 71),(R Z4386 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5797 u107 107) u115 115),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R Z7297 u28 28),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,Z3428⟩,⟨⟨Z476,(R Z4790 u107 107),Z476,Z476⟩,⟨Z1222,(R Z6717 u68 68),Z1222,Z1222⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7692 u28 28) u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3611⟩,⟨⟨Z635,(R Z5046 u114 114),Z635,Z635⟩,⟨(R Z1443 u124 124),Z6898,(R Z1443 u124 124),(R Z1443 u124 124)⟩,(R (R Z2740 u54 54) u61 61),Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4102 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z807,(R (R Z5575 u114 114) u124 124),Z807,Z807⟩,⟨(R u1 Z1672 1),(R Z7136 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3255⟩,⟨⟨(R u7 Z335 7),(R Z4546 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1074,(R (R Z5823 u114 114) u115 115),Z1074,Z1074⟩,⟨(R u71 Z2023 71),Z7425,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3456⟩,⟨⟨Z499,Z4837,Z499,Z499⟩,⟨(R u121 Z1277 121),(R Z6753 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2412,(R (R Z7760 u28 28) u104 104),Z2412,Z2412⟩,Z3647⟩,⟨⟨Z679,(R (R Z5301 u114 114) u124 124),Z679,Z679⟩,⟨(R u126 (R u94 Z1530 94) 126),Z6926,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,Z2833,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4248 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z853 65),(R Z5632 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u36 36),(R Z7195 u99 99),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3328⟩,⟨⟨(R u1 Z392 1),(R Z4618 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1129,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R (R Z7461 u98 98) u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3519⟩,⟨⟨(R Z545 u107 107),(R Z4887 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1352,(R Z6795 u68 68),Z1352,Z1352⟩,(R Z2452 u107 107),Z3708⟩,⟨⟨(R u7 Z719 7),Z5381,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1558,(R (R Z6994 u28 28) u99 99),Z1558,Z1558⟩,(R (R Z2902 u54 54) u64 64),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3984,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z768,(R Z5429 u124 124),Z768,Z768⟩,⟨Z1598,Z7059,Z1598,Z1598⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z297,Z4330,Z297,Z297⟩,⟨(R Z938 u20 20),(R Z5766 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1920,(R (R Z7252 u28 28) u104 104),Z1920,Z1920⟩,Z3384⟩,⟨⟨Z452,(R Z4716 u124 124),Z452,Z452⟩,⟨(R u71 Z1175 71),Z6337,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2212 u44 44),(R Z7598 u99 99),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3575⟩,⟨⟨Z599,(R Z5010 u124 124),Z599,Z599⟩,⟨Z1391,Z6885,Z1391,Z1391⟩,Z2570,Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4043 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z788,(R Z5502 u115 115),Z788,Z788⟩,⟨(R u94 Z1634 94),(R Z7097 u28 28),(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z4403 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5805 u107 107) u114 114) u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1977,(R Z7310 u28 28),Z1977,Z1977⟩,Z3437⟩,⟨⟨Z482,(R Z4797 u124 124),Z482,Z482⟩,⟨(R u57 Z1239 57),(R Z6733 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2339,(R Z7724 u104 104),Z2339,Z2339⟩,Z3616⟩,⟨⟨Z649,(R Z5055 u120 120),Z649,Z649⟩,⟨Z1464,Z6903,Z1464,Z1464⟩,Z2758,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4115 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z811,(R Z5582 u124 124),Z811,Z811⟩,⟨(R u65 Z1704 65),(R (R Z7153 u99 99) u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z339 7),(R Z4571 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,(R Z5831 u115 115),Z1079,Z1079⟩,⟨Z2046,(R Z7439 u104 104),Z2046,Z2046⟩,Z3471⟩,⟨⟨Z512,(R Z4863 u115 115),Z512,Z512⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z6759 u68 68) u104 104),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2423,Z3663⟩,⟨⟨(R u94 Z686 94),(R Z5312 u124 124),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z6936 u28 28),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,Z2851,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4262,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z864,(R (R Z5645 u115 115) u124 124),Z864,Z864⟩,⟨Z1871,Z7203,Z1871,Z1871⟩,Z3337⟩,⟨⟨(R u65 Z415 65),(R Z4655 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),(R (R Z5864 u115 115) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2131 u107 107),Z7487,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3530⟩,⟨⟨Z551,(R (R Z4896 u115 115) u124 124),Z551,Z551⟩,⟨(R Z1363 u28 28),(R (R Z6813 u68 68) u104 104),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3716⟩,⟨⟨(R u7 Z725 7),(R (R Z5387 u107 107) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1563,(R Z7000 u28 28),Z1563,Z1563⟩,(R u57 Z2937 57),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3994,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z772,(R Z5462 u124 124),Z772,Z772⟩,⟨Z1603,Z7070,Z1603,Z1603⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z305 7),(R Z4346 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z943,(R Z5784 u124 124),Z943,Z943⟩,⟨Z1925,(R Z7269 u98 98),Z1925,Z1925⟩,Z3390⟩,⟨⟨Z456,(R Z4730 u124 124),Z456,Z456⟩,⟨Z1191,(R (R Z6633 u99 99) u104 104),Z1191,Z1191⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z7615 u99 99),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3593⟩,⟨⟨Z615,(R Z5019 u124 124),Z615,Z615⟩,⟨Z1423,Z6889,Z1423,Z1423⟩,(R (R Z2586 u52 52) u54 54),Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4058,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z798,(R Z5515 u114 114),Z798,Z798⟩,⟨Z1640,(R Z7118 u28 28),Z1640,Z1640⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z327 71),Z4438,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1044,(R (R Z5812 u107 107) u124 124),Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R Z7359 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3445⟩,⟨⟨Z487,(R Z4811 u124 124),Z487,Z487⟩,⟨(R u57 Z1248 57),(R Z6739 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7742 u28 28) u98 98),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3620⟩,⟨⟨Z653,(R Z5233 u124 124),Z653,Z653⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6907 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2769 u118 118) u125 125),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4196,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z823 1),(R Z5602 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R Z7178 u28 28),Z1729,Z1729⟩,Z3317⟩,⟨⟨(R u7 Z343 7),(R Z4584 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5841 u114 114) u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2083,(R (R Z7446 u28 28) u99 99),Z2083,Z2083⟩,Z3495⟩,⟨⟨Z520,(R Z4868 u107 107),Z520,Z520⟩,⟨(R u94 Z1319 94),(R Z6780 u68 68),(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2435,Z3675⟩,⟨⟨(R u94 Z695 94),(R Z5338 u124 124),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6943,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R (R Z2873 u115 115) u120 120),Z3861⟩⟩,⟨⟨⟨Z263,Z4282,Z263,Z263⟩,⟨Z882,(R Z5652 u124 124),Z882,Z882⟩,⟨Z1883,(R Z7217 u28 28),Z1883,Z1883⟩,Z3352⟩,⟨⟨(R u65 Z424 65),(R Z4668 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),(R Z5871 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7528 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3546⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4935 u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1372,(R Z6830 u68 68),Z1372,Z1372⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3724⟩,⟨⟨(R u71 Z740 71),(R Z5394 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1577,Z7041,Z1577,Z1577⟩,(R u57 Z2945 57),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3899,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R (R Z5406 u114 114) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1584,Z7050,Z1584,Z1584⟩,(R u121 Z2956 121)⟩,⟨⟨Z288,(R Z4306 u124 124),Z288,Z288⟩,⟨(R u84 Z891 84),(R (R Z5741 u114 114) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1900,(R Z7228 u28 28),Z1900,Z1900⟩,Z3372⟩,⟨⟨Z436,(R (R Z4687 u114 114) u124 124),Z436,Z436⟩,⟨(R u71 Z1163 71),(R Z6061 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2200,(R Z7588 u28 28),Z2200,Z2200⟩,Z3564⟩,⟨⟨(R u108 Z579 108),(R Z4950 u124 124),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1381,(R (R Z6845 u28 28) u68 68),Z1381,Z1381⟩,(R u57 Z2512 57),Z3739⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4018,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z777,(R (R Z5479 u107 107) u124 124),Z777,Z777⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z7075 u99 99),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z315 7),Z4370,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5793 u107 107) u120 120),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7294,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3424⟩,⟨⟨Z462,(R Z4749 u124 124),Z462,Z462⟩,⟨(R Z1207 u20 20),(R Z6713 u68 68),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2313,Z7659,Z2313,Z2313⟩,Z3608⟩,⟨⟨Z629,(R Z5036 u114 114),Z629,Z629⟩,⟨Z1432,(R Z6894 u99 99),Z1432,Z1432⟩,(R Z2635 u52 52),Z3780⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4082,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z804,(R (R Z5557 u107 107) u124 124),Z804,Z804⟩,⟨Z1659,(R Z7131 u28 28),Z1659,Z1659⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z4462 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1070,(R Z5818 u115 115),Z1070,Z1070⟩,⟨(R u7 Z1997 7),(R Z7416 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3452⟩,⟨⟨Z492,Z4825,Z492,Z492⟩,⟨(R u121 Z1271 121),(R Z6749 u68 68),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2407,(R (R Z7751 u28 28) u99 99),Z2407,Z2407⟩,Z3642⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5287 u115 115),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1487,(R Z6922 u28 28),Z1487,Z1487⟩,Z2830,Z3830⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4245 u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u65 Z847 65),(R Z5629 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1736 u36 36),(R Z7192 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z3325⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4614 u107 107) u124 124),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u94 Z1107 94),(R (R Z5850 u120 120) u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u57 Z2097 57),(R Z7454 u99 99),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3505⟩,⟨⟨(R Z541 u107 107),(R Z4881 u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u94 Z1331 94),(R (R Z6788 u68 68) u104 104),(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R Z2449 u107 107),Z3694⟩,⟨⟨(R u7 Z713 7),(R Z5377 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1555,(R Z6982 u28 28),Z1555,Z1555⟩,Z2888,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3963 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z762,(R Z5417 u124 124),Z762,Z762⟩,⟨Z1589,Z7056,Z1589,Z1589⟩,(R u121 Z2963 121)⟩,⟨⟨Z294,Z4314,Z294,Z294⟩,⟨(R Z915 u114 114),(R Z5752 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1911,(R Z7248 u28 28),Z1911,Z1911⟩,Z3378⟩,⟨⟨Z444,(R (R Z4703 u115 115) u124 124),Z444,Z444⟩,⟨(R u71 Z1171 71),Z6305,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2208,(R (R Z7592 u28 28) u104 104),Z2208,Z2208⟩,Z3570⟩,⟨⟨(R u108 Z588 108),(R Z4977 u124 124),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1388,(R (R (R Z6864 u68 68) u99 99) u104 104),Z1388,Z1388⟩,(R u121 Z2550 121),Z3754⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4031 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z782,(R (R Z5497 u114 114) u124 124),Z782,Z782⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z7085 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z319 71),(R Z4388 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1007 84),(R (R Z5799 u107 107) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7298,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3430⟩,⟨⟨Z478,(R Z4793 u114 114),Z478,Z478⟩,⟨(R u84 Z1225 84),(R Z6719 u68 68),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2332,(R Z7694 u28 28),Z2332,Z2332⟩,Z3613⟩,⟨⟨Z644,(R (R Z5049 u115 115) u124 124),Z644,Z644⟩,⟨Z1447,Z6900,Z1447,Z1447⟩,(R (R Z2741 u54 54) u61 61),Z3787⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4103 u115 115),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z808,(R Z5576 u114 114),Z808,Z808⟩,⟨(R u1 Z1675 1),Z7142,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z3256⟩,⟨⟨(R u7 Z336 7),(R Z4548 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1075,(R (R Z5826 u114 114) u124 124),Z1075,Z1075⟩,⟨Z2033,(R Z7427 u99 99),Z2033,Z2033⟩,Z3458⟩,⟨⟨Z500,(R Z4850 u107 107),Z500,Z500⟩,⟨Z1288,(R (R Z6754 u28 28) u68 68),Z1288,Z1288⟩,⟨Z2413,(R Z7767 u28 28),Z2413,Z2413⟩,Z3649⟩,⟨⟨Z680,(R (R Z5305 u115 115) u124 124),Z680,Z680⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6932,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2834,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4254,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z854 65),(R Z5636 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1788 u36 36),(R Z7197 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3331⟩,⟨⟨(R u1 Z398 1),(R Z4631 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),(R (R Z5858 u114 114) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R Z7465 u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3521⟩,⟨⟨Z546,Z4888,Z546,Z546⟩,⟨Z1358,(R Z6807 u68 68),Z1358,Z1358⟩,(R Z2453 u107 107),Z3710⟩,⟨⟨(R u7 Z720 7),(R Z5382 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1559,(R Z6995 u28 28),Z1559,Z1559⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3986,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z769,(R Z5437 u114 114),Z769,Z769⟩,⟨Z1600,(R Z7061 u99 99),Z1600,Z1600⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z298,(R Z4334 u107 107),Z298,Z298⟩,⟨(R Z940 u20 20),(R Z5772 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1921,(R Z7254 u28 28),Z1921,Z1921⟩,Z3385⟩,⟨⟨Z453,(R (R Z4721 u120 120) u124 124),Z453,Z453⟩,⟨Z1182,(R Z6409 u28 28),Z1182,Z1182⟩,⟨(R Z2213 u44 44),Z7602,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3579⟩,⟨⟨Z603,(R Z5015 u114 114),Z603,Z603⟩,⟨Z1392,Z6886,Z1392,Z1392⟩,(R (R Z2581 u52 52) u54 54),Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4044 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z794,(R Z5504 u124 124),Z794,Z794⟩,⟨(R u94 Z1635 94),(R Z7100 u99 99),(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z324 71),(R Z4414 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R Z5806 u107 107) u114 114),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u7 Z1981 7),(R Z7322 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3439⟩,⟨⟨Z484,Z4798,Z484,Z484⟩,⟨(R u57 Z1242 57),(R Z6735 u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7734 u28 28) u99 99),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3617⟩,⟨⟨Z650,(R Z5056 u124 124),Z650,Z650⟩,⟨(R (R Z1469 u30 30) u61 61),Z6904,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2761,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4116 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z814 1),(R (R Z5584 u120 120) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z7155 u99 99),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z340 7),(R Z4581 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1082,(R (R Z5835 u120 120) u124 124),Z1082,Z1082⟩,⟨(R Z2052 u36 36),Z7441,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3472⟩,⟨⟨Z514,(R Z4865 u120 120),Z514,Z514⟩,⟨(R Z1312 u28 28),(R Z6761 u68 68),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2425,Z3665⟩,⟨⟨Z689,(R Z5325 u124 124),Z689,Z689⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6937,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,Z2865,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4272,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z869,(R Z5646 u115 115),Z869,Z869⟩,⟨Z1873,Z7204,Z1873,Z1873⟩,Z3339⟩,⟨⟨(R u65 Z418 65),(R Z4665 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R Z7491 u28 28),Z2136,Z2136⟩,Z3531⟩,⟨⟨Z557,(R Z4899 u124 124),Z557,Z557⟩,⟨(R Z1364 u28 28),(R Z6815 u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3718⟩,⟨⟨(R u71 Z733 71),(R (R Z5388 u107 107) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1566,Z7037,Z1566,Z1566⟩,(R u57 Z2939 57),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,(R Z5471 u124 124),Z773,Z773⟩,⟨Z1604,Z7071,Z1604,Z1604⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z306 7),(R Z4350 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z945 84),(R (R Z5786 u120 120) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1928,(R (R Z7273 u99 99) u104 104),Z1928,Z1928⟩,Z3412⟩,⟨⟨Z457,(R Z4732 u124 124),Z457,Z457⟩,⟨Z1196,(R Z6653 u104 104),Z1196,Z1196⟩,⟨(R u108 (R u100 Z2286 100) 108),Z7620,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3594⟩,⟨⟨Z620,Z5020,Z620,Z620⟩,⟨(R u84 Z1425 84),Z6890,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2629,Z3764⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4060,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z799,(R Z5516 u115 115),Z799,Z799⟩,⟨(R u94 Z1643 94),Z7125,(R u94 Z1643 94),(R u94 Z1643 94)⟩,Z3211⟩,⟨⟨(R u71 Z328 71),Z4443,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1046,(R (R (R Z5814 u107 107) u120 120) u124 124),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z7367,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3446⟩,⟨⟨Z488,Z4812,Z488,Z488⟩,⟨(R u57 Z1250 57),(R (R Z6741 u68 68) u99 99),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2401,(R (R (R Z7743 u28 28) u98 98) u104 104),Z2401,Z2401⟩,Z3632⟩,⟨⟨Z654,(R Z5245 u124 124),Z654,Z654⟩,⟨(R u94 Z1475 94),Z6917,(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R (R Z2770 u118 118) u125 125),Z3824⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4216,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u1 Z825 1),(R Z5606 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1730,Z7179,Z1730,Z1730⟩,Z3318⟩,⟨⟨(R u7 Z344 7),Z4586,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5842 u114 114),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R (R Z7448 u28 28) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3498⟩,⟨⟨Z522,(R Z4869 u107 107),Z522,Z522⟩,⟨(R u94 Z1320 94),(R Z6782 u68 68),(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2437,Z3677⟩,⟨⟨(R Z700 u110 110),(R Z5343 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z6961 u28 28),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R (R Z2874 u115 115) u120 120),Z3862⟩⟩,⟨⟨⟨Z267,(R Z4290 u114 114),Z267,Z267⟩,⟨Z883,(R Z5715 u124 124),Z883,Z883⟩,⟨Z1893,(R Z7220 u99 99),Z1893,Z1893⟩,Z3353⟩,⟨⟨(R u65 Z427 65),(R (R Z4675 u114 114) u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R (R Z5872 u120 120) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2161 u46 46),(R Z7568 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3547⟩,⟨⟨Z573,Z4944,Z573,Z573⟩,⟨Z1373,(R (R Z6839 u28 28) u68 68),Z1373,Z1373⟩,(R u108 Z2487 108),Z3733⟩,⟨⟨(R u71 Z742 71),(R Z5395 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1578,Z7042,Z1578,Z1578⟩,(R u57 Z2946 57),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3911,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R (R Z5410 u115 115) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1585,Z7053,Z1585,Z1585⟩,(R u121 Z2957 121)⟩,⟨⟨Z289,(R Z4307 u124 124),Z289,Z289⟩,⟨(R u84 Z892 84),(R (R Z5745 u115 115) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1902,Z7237,Z1902,Z1902⟩,Z3373⟩,⟨⟨Z440,(R (R Z4688 u114 114) u124 124),Z440,Z440⟩,⟨(R u71 Z1165 71),Z6173,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2204,(R (R Z7589 u28 28) u98 98),Z2204,Z2204⟩,Z3566⟩,⟨⟨(R u108 Z582 108),Z4951,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1384,(R (R Z6847 u28 28) u68 68),Z1384,Z1384⟩,(R u57 Z2518 57),Z3741⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4026 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z778,(R Z5486 u124 124),Z778,Z778⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7076,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z316 7),Z4382,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1001 84),(R (R Z5794 u107 107) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7295,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3425⟩,⟨⟨Z469,Z4750,Z469,Z469⟩,⟨(R u84 Z1213 84),(R Z6715 u68 68),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7686,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3609⟩,⟨⟨Z631,(R Z5040 u124 124),Z631,Z631⟩,⟨(R u84 Z1434 84),Z6895,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2719,Z3782⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4086 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z805,(R Z5564 u124 124),Z805,Z805⟩,⟨(R u1 Z1663 1),(R (R Z7132 u28 28) u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z333 71),(R Z4463 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1072,(R Z5820 u120 120),Z1072,Z1072⟩,⟨(R u71 Z2018 71),(R Z7418 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3454⟩,⟨⟨Z493,(R Z4832 u114 114),Z493,Z493⟩,⟨(R u121 Z1274 121),(R Z6751 u68 68),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2408,(R (R Z7754 u28 28) u104 104),Z2408,Z2408⟩,Z3644⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5290 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1490,Z6923,Z1490,Z1490⟩,Z2831,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4246 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z849 65),(R Z5630 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,Z7193,Z1779,Z1779⟩,Z3326⟩,⟨⟨Z387,(R (R Z4615 u107 107) u124 124),Z387,Z387⟩,⟨Z1108,(R Z5851 u120 120),Z1108,Z1108⟩,⟨(R u57 Z2099 57),Z7458,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3506⟩,⟨⟨(R Z543 u107 107),Z4882,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1338 u122 122),(R Z6790 u68 68),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z2450 u107 107),Z3696⟩,⟨⟨(R u7 Z714 7),(R Z5379 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1556,(R Z6992 u28 28),Z1556,Z1556⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3967 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z764,(R Z5425 u114 114),Z764,Z764⟩,⟨Z1592,Z7057,Z1592,Z1592⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z295,Z4316,Z295,Z295⟩,⟨Z932,(R Z5754 u107 107),Z932,Z932⟩,⟨Z1914,(R (R Z7249 u28 28) u98 98),Z1914,Z1914⟩,Z3380⟩,⟨⟨Z446,(R (R Z4704 u115 115) u124 124),Z446,Z446⟩,⟨(R u71 Z1172 71),Z6313,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2209,(R Z7594 u28 28),Z2209,Z2209⟩,Z3572⟩,⟨⟨(R u108 Z591 108),(R Z4985 u114 114),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1389,(R (R Z6866 u68 68) u99 99),Z1389,Z1389⟩,(R u121 Z2551 121),Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4038 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z783,(R Z5498 u114 114),Z783,Z783⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7088 u99 99),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z320 71),Z4392,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5800 u107 107) u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z7300 u99 99),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,Z3433⟩,⟨⟨Z479,(R Z4794 u115 115),Z479,Z479⟩,⟨(R Z1232 u120 120),(R Z6720 u68 68),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2334,(R Z7698 u99 99),Z2334,Z2334⟩,Z3614⟩,⟨⟨Z646,(R Z5052 u124 124),Z646,Z646⟩,⟨Z1459,Z6901,Z1459,Z1459⟩,(R (R Z2744 u54 54) u61 61),Z3789⟩⟩,⟨⟨⟨Z88,(R Z4113 u124 124),Z88,Z88⟩,⟨Z809,(R (R Z5579 u115 115) u124 124),Z809,Z809⟩,⟨(R u1 Z1678 1),(R (R Z7145 u98 98) u99 99),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z3257⟩,⟨⟨(R u7 Z337 7),(R Z4554 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1076,(R Z5827 u114 114),Z1076,Z1076⟩,⟨Z2038,Z7433,Z2038,Z2038⟩,Z3469⟩,⟨⟨Z503,(R Z4857 u124 124),Z503,Z503⟩,⟨Z1296,(R Z6755 u68 68),Z1296,Z1296⟩,⟨Z2418,(R Z7779 u99 99),Z2418,Z2418⟩,Z3651⟩,⟨⟨(R u94 Z681 94),(R Z5308 u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6933,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2836,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4258,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z856 65),(R (R Z5641 u114 114) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u36 36),Z7199,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z3333⟩,⟨⟨(R u1 Z402 1),(R Z4642 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R Z7471 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3522⟩,⟨⟨Z547,(R (R Z4892 u114 114) u124 124),Z547,Z547⟩,⟨Z1359,(R (R Z6808 u28 28) u68 68),Z1359,Z1359⟩,Z2454,Z3713⟩,⟨⟨(R u7 Z722 7),(R Z5383 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1560,(R (R Z6996 u28 28) u104 104),Z1560,Z1560⟩,(R u57 Z2933 57),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3988,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z770,(R Z5438 u115 115),Z770,Z770⟩,⟨Z1601,Z7068,Z1601,Z1601⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z302 7),(R Z4336 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z941 u20 20),(R (R Z5777 u114 114) u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1923,(R Z7256 u28 28),Z1923,Z1923⟩,Z3386⟩,⟨⟨Z454,(R (R Z4722 u120 120) u124 124),Z454,Z454⟩,⟨Z1184,(R Z6565 u28 28),Z1184,Z1184⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z7612 u99 99),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3589⟩,⟨⟨Z606,(R Z5016 u115 115),Z606,Z606⟩,⟨Z1393,Z6887,Z1393,Z1393⟩,(R (R Z2582 u52 52) u54 54),Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4046,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z796,(R (R Z5506 u120 120) u124 124),Z796,Z796⟩,⟨Z1637,Z7104,Z1637,Z1637⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z325 71),(R Z4415 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1023,(R (R (R Z5809 u107 107) u115 115) u124 124),Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R Z7325 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3441⟩,⟨⟨Z485,Z4799,Z485,Z485⟩,⟨(R u57 Z1244 57),(R Z6737 u68 68),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7738 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3618⟩,⟨⟨Z651,(R Z5206 u124 124),Z651,Z651⟩,⟨(R (R Z1470 u30 30) u61 61),Z6905,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2766 u118 118) u125 125),Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4192,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z817 1),(R Z5585 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1717,Z7173,Z1717,Z1717⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z341 7),(R Z4582 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1088,(R Z5836 u120 120),Z1088,Z1088⟩,⟨(R Z2053 u36 36),(R Z7444 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3489⟩,⟨⟨Z515,(R Z4866 u124 124),Z515,Z515⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6764 u68 68),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2427,Z3670⟩,⟨⟨(R u94 Z690 94),Z5332,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z6939 u99 99),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,Z2866,Z3859⟩⟩,⟨⟨⟨Z247,Z4274,Z247,Z247⟩,⟨Z873,(R Z5648 u124 124),Z873,Z873⟩,⟨Z1876,(R Z7205 u28 28),Z1876,Z1876⟩,Z3341⟩,⟨⟨(R u65 Z421 65),(R Z4666 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),(R (R Z5868 u115 115) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,(R Z7502 u28 28),Z2145,Z2145⟩,Z3534⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4901 u120 120) u124 124),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1365 u28 28),(R Z6818 u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2478 u46 46) u64 64),Z3719⟩,⟨⟨(R u71 Z736 71),(R Z5389 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1569,Z7038,Z1569,Z1569⟩,(R u57 Z2940 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,(R (R Z5475 u107 107) u114 114),Z774,Z774⟩,⟨Z1605,(R Z7072 u28 28),Z1605,Z1605⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z308 7),(R Z4361 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z948 84),(R Z5788 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1931,(R Z7275 u99 99),Z1931,Z1931⟩,Z3413⟩,⟨⟨Z459,(R Z4745 u114 114),Z459,Z459⟩,⟨Z1197,(R Z6677 u104 104),Z1197,Z1197⟩,⟨(R (R u108 (R Z2291 u107 107) 108) u124 124),(R Z7624 u104 104),(R (R u108 (R Z2291 u107 107) 108) u124 124),(R (R u108 (R Z2291 u107 107) 108) u124 124)⟩,Z3595⟩,⟨⟨Z621,(R (R Z5027 u107 107) u124 124),Z621,Z621⟩,⟨Z1426,(R Z6891 u28 28),Z1426,Z1426⟩,Z2632,Z3775⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4062,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z800,(R Z5519 u124 124),Z800,Z800⟩,⟨(R u94 Z1644 94),(R Z7128 u28 28),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z3231⟩,⟨⟨(R u71 Z329 71),(R Z4450 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1049,(R (R Z5815 u107 107) u120 120),Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z7402,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3447⟩,⟨⟨Z489,Z4813,Z489,Z489⟩,⟨(R u57 Z1251 57),(R (R Z6743 u68 68) u104 104),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2402,(R (R Z7745 u28 28) u98 98),Z2402,Z2402⟩,Z3633⟩,⟨⟨Z657,(R Z5266 u124 124),Z657,Z657⟩,⟨(R u94 Z1476 94),Z6918,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2825,Z3826⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4220 u107 107),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u1 Z827 1),(R Z5615 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1732,Z7188,Z1732,Z1732⟩,Z3319⟩,⟨⟨(R u71 Z362 71),(R Z4594 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5845 u115 115) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),(R Z7450 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3500⟩,⟨⟨Z525,(R (R Z4874 u107 107) u124 124),Z525,Z525⟩,⟨Z1322,(R (R Z6783 u28 28) u68 68),Z1322,Z1322⟩,Z2441,Z3689⟩,⟨⟨Z705,(R Z5350 u124 124),Z705,Z705⟩,⟨(R u94 Z1547 94),(R Z6964 u99 99),(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R Z2875 u120 120),Z3863⟩⟩,⟨⟨⟨Z268,(R Z4294 u115 115),Z268,Z268⟩,⟨Z884,(R (R Z5723 u107 107) u124 124),Z884,Z884⟩,⟨Z1894,(R Z7222 u104 104),Z1894,Z1894⟩,Z3355⟩,⟨⟨(R u65 Z428 65),(R (R Z4682 u114 114) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),Z6029,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7578 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3548⟩,⟨⟨Z575,(R Z4946 u114 114),Z575,Z575⟩,⟨Z1374,(R (R (R Z6840 u28 28) u68 68) u98 98),Z1374,Z1374⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z3735⟩,⟨⟨(R u71 Z745 71),Z5396,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1579,(R Z7043 u28 28),Z1579,Z1579⟩,(R u57 Z2947 57),Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29221 ok29221)
