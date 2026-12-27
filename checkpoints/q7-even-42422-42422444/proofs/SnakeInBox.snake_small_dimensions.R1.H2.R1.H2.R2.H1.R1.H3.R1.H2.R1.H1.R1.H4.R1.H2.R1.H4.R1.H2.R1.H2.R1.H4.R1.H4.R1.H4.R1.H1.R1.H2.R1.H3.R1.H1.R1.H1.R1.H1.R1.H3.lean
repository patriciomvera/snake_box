import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s40850 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326231) (lf 7969849211738563002400) (lf 90117)) (node (lf 123156108132496) (lf 15704342552) (lf 123156108132496) (lf 123156108132496)) (node (lf 140200551833759) (lf 8634031088580233429044) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025179297) (lf 8634103163766457532500) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 42334217707533) (lf 3342663) (lf 7969885257028256448574) (lf 42334217707533)) (node (lf 57727112241189) (lf 100066027552796) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 8412670160794827784246) (lf 1663051) (lf 1663051)) (node (lf 59930565173291) (lf 8855473106447699329120) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 10403111059) (lf 3408241) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486540) (lf 8412490009113151242280) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586627) (lf 8634085135074296856634) (lf 6107586627) (lf 6107586627)) (node (lf 140203773485231) (lf 6494001586253917896712) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 18143888236565) (lf 1117021358502264839) (lf 18143888236565) (lf 18143888236565)) (node (lf 1499191) (lf 8412634126500250615852) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 136355146301546) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007709) (lf 7010456383720266088468) (lf 1007709) (lf 1007709)))) (node (node (node (lf 1597575) (lf 3309861) (lf 792723701350400036) (lf 1597575)) (node (lf 55528894308389) (lf 1117009263874179096) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505150531) (lf 1144013269855060020) (lf 55530505150531) (lf 55530505150531)) (node (lf 59930162520101) (lf 1053959967663145046) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 918828892453732493) (lf 3473749) (lf 8781650082664010203198) (lf 918828892453732493)) (node (lf 7046766601) (lf 125354795368476) (lf 7046766601) (lf 7046766601)) (node (lf 59928820162635) (lf 8412724203990356328502) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 9372063007504822370404) (lf 1941613) (lf 1941613))) (node (node (lf 810733704834072708) (lf 3187075) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819243183) (lf 125355600674856) (lf 12819243183) (lf 12819243183)) (node (lf 118761551593620) (lf 13690945612) (lf 118761551593620) (lf 118761551593620)) (node (lf 13577312605488510992432) (lf 5682263784414951669772) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 121506840682645) (lf 1026913080728420376) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120623129) (lf 1080958476085837868) (lf 8120623129) (lf 8120623129)) (node (lf 6241820701) (lf 9150548943038434689100) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902529118) (lf 909808493958610964) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10000343173) (lf 3309873) (lf 7231979452087373643814) (lf 10000343173)) (node (lf 125906229502117) (lf 1080987063388209176) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295801989) (lf 9371999930721760002100) (lf 14295801989) (lf 14295801989)) (node (lf 1892455) (lf 8855491115348650704982) (lf 1892455) (lf 1892455))) (node (node (lf 1302663) (lf 3211615) (lf 1302663) (lf 1302663)) (node (lf 90068884532267569981440010) (lf 8412670146501176623132) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062970472097464460) (lf 112162668904506) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175177933) (lf 81372115501076) (lf 16175177933) (lf 16175177933))) (node (node (lf 963857191810515078) (lf 196615) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97318524526761) (lf 98967589650476) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110881943) (lf 139652204838996) (lf 122610110881943) (lf 122610110881943)) (node (lf 974931) (lf 6272568601973985820684) (lf 974931) (lf 974931))) (node (node (lf 4228112411) (lf 954862082686615576) (lf 4228112411) (lf 4228112411)) (node (lf 12819325099) (lf 9372062976718496792620) (lf 12819325099) (lf 12819325099)) (node (lf 69825498701903) (lf 8855464088253328293964) (lf 69825498701903) (lf 69825498701903)) (node (lf 17249018081) (lf 7010510428015306260502) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1368199) (lf 3277117) (lf 999892582073499690) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 756690505345335324) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503777987) (lf 128655075131446) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243941) (lf 1144039658134208602) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436088337) (lf 3424615) (lf 5436088337) (lf 5436088337)) (node (lf 24741897609229) (lf 9371954881531346681884) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 8855355991966666555450) (lf 16040714443) (lf 16040714443)) (node (lf 110621361578709332567834670) (lf 5534689829625983565832) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 2214797321) (lf 12214255627) (lf 2214797321) (lf 2214797321)) (node (lf 1482899) (lf 8855274919476792344620) (lf 1482899) (lf 1482899)) (node (lf 53332287332377) (lf 125359358771296) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986798679) (lf 7010555458514021908492) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 1080963973643681816) (lf 1318945) (lf 1318945)) (node (lf 12685058205) (lf 125356405981236) (lf 12685058205) (lf 12685058205)) (node (lf 1008928926440472734) (lf 8634040113371674230868) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293449) (lf 8191327228716233981974) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3440925) (lf 87967910199328) (lf 155659)) (node (lf 2885984291) (lf 112156226453528) (lf 2885984291) (lf 2885984291)) (node (lf 1144019321196232862) (lf 963869282344288308) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1153045214564942040) (lf 8634112170965712289876) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 81000834017446539126980612) (lf 3391821) (lf 909831583702794302) (lf 81000834017446539126980612)) (node (lf 2751782921) (lf 8412535038512355262492) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233317385788735498) (lf 9150539923744552026166) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 58830516477995) (lf 9150639026026098540640) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 29139004497941) (lf 3359091) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 810740297943646248) (lf 3288719403) (lf 3288719403)) (node (lf 51132995625029) (lf 8855464078357723643962) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372026984762366017710) (lf 792708306576998408) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 15944730714125) (lf 10469212184) (lf 15944730714125) (lf 15944730714125)) (node (lf 7986405399) (lf 9371864818334892130348) (lf 7986405399) (lf 7986405399)) (node (lf 104576584825608357357895706) (lf 139654620758136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 892989) (lf 8191075026037589147668) (lf 892989) (lf 892989)))) (node (node (node (lf 873787397950718084) (lf 3309863) (lf 7969849213937586257956) (lf 873787397950718084)) (node (lf 88255274414891845003001860) (lf 1026938369496236056) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953868503918561476612) (lf 8855446060660679245876) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 57731139018789) (lf 8412724221582542372950) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647185) (lf 3408215) (lf 972886378143219782) (lf 647185)) (node (lf 97318121808009) (lf 136349911810076) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162629) (lf 8486529194683838267446) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742765) (lf 9372026979807314968678) (lf 7315742765) (lf 7315742765))) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 136350717116456) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 128656551526476) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303419363505) (lf 6272559594774731063308) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6936696433977169445004) (lf 11543085080) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8120508441) (lf 8855446056262632734764) (lf 8120508441) (lf 8120508441)) (node (lf 15101304989) (lf 1035940071327088716) (lf 15101304989) (lf 15101304989)) (node (lf 141304358887647) (lf 8781623037976501747732) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11074117765) (lf 3522869) (lf 855775195645329446) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 1080989262411497496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125907840311429) (lf 102266795671606) (lf 125907840311429) (lf 125907840311429)) (node (lf 65427989127239) (lf 9372026971011221946454) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1695903) (lf 3375457) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 9150539909450900865052) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 123157785346106) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 909809595953266710) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143619768341) (lf 123151744958475) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030833321) (lf 8855247897879028072492) (lf 132503030833321) (lf 132503030833321)) (node (lf 122060287959190) (lf 126458199326806) (lf 122060287959190) (lf 122060287959190)) (node (lf 13651140118578578866258) (lf 7453160222693544607756) (lf 13651140118578578866258) (lf 13651140118578578866258))) (node (node (lf 6375858207) (lf 1080962874132037656) (lf 6375858207) (lf 6375858207)) (node (lf 1548349) (lf 8633895980591412068404) (lf 1548349) (lf 1548349)) (node (lf 69825364451359) (lf 8855473095452583051340) (lf 69825364451359) (lf 69825364451359)) (node (lf 3187075) (lf 7010555464011580047382) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9739988966106397196292) (lf 3309887) (lf 7305766433879904206896) (lf 9739988966106397196292)) (node (lf 100617059377319) (lf 8412490002516081475612) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044291) (lf 7822338321638029361206) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500754985) (lf 1144040757645852762) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879456909) (lf 3309929) (lf 11879456909) (lf 11879456909)) (node (lf 90673421238059478307651620) (lf 9150611967044938924060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192783) (lf 8265096210403906191418) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 5903633718300100444168) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269787) (lf 14227767307) (lf 1269787) (lf 1269787)) (node (lf 1532067) (lf 117659287601196) (lf 1532067) (lf 1532067)) (node (lf 12691900407449987498008) (lf 136354475212896) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121147497) (lf 7305766414088694906892) (lf 8121147497) (lf 8121147497))) (node (node (lf 18143888220177) (lf 918836583665713176) (lf 18143888220177) (lf 18143888220177)) (node (lf 69823216705591) (lf 136351522422836) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144036915261587614) (lf 1026937269984641108) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3244301) (lf 7969714100451206758426) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548883) (lf 3244321) (lf 6494001601647080685604) (lf 548883)) (node (lf 1351843) (lf 1117004865827602456) (lf 1351843) (lf 1351843)) (node (lf 4765294659) (lf 9150548929844295155764) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564909216) (lf 8855491114249139077204) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 112711552868493) (lf 3211601) (lf 972881979022901310) (lf 112711552868493)) (node (lf 26940786647049) (lf 8633913981795782049820) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509461699) (lf 8412679167994082541622) (lf 129206509461699) (lf 129206509461699)) (node (lf 109412288167125515646877738) (lf 9372063005305799114848) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 83417800140907063963435012) (lf 3506547) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 100066832859176) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632852) (lf 8855491099955487916090) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372022478413690945710) (lf 855758702970912776) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537319477269) (lf 1026906483658555416) (lf 33537319477269) (lf 33537319477269)) (node (lf 12282290327) (lf 9150539918246993887276) (lf 12282290327) (lf 12282290327)) (node (lf 6510321755) (lf 8486457149184428113996) (lf 6510321755) (lf 6510321755)) (node (lf 2105565) (lf 7231979442191768993812) (lf 2105565) (lf 2105565)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 7305793448880598712356) (lf 2483101701)) (node (lf 125905692565667) (lf 1144031961552699416) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543875) (lf 8855464075059188760628) (lf 15369543875) (lf 15369543875)) (node (lf 107598678058756990325784612) (lf 9150593984532266614870) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 385055) (lf 3342681) (lf 999917871512141912) (lf 385055)) (node (lf 92919873962120) (lf 8265060165114212745244) (lf 92919873962120) (lf 92919873962120)) (node (lf 100344827939107644646129676) (lf 8634112154473037873206) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 9372063010803357253738) (lf 7315693645) (lf 7315693645))) (node (node (lf 84022336846697872777953286) (lf 3539325) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 8412670153098246389800) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 117661971955796) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153054011731837104) (lf 7305577262904345001996) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 8117414155484147122316) (lf 94564040146968) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1531963) (lf 9150611975841031946284) (lf 1531963) (lf 1531963)) (node (lf 1008927826794610844) (lf 8412724216084984234060) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 140754603065534) (lf 7010483406417541988374) (lf 140754603065534) (lf 140754603065534)))) (node (node (node (lf 13221798021) (lf 3277113) (lf 792726999885283370) (lf 13221798021)) (node (lf 8412526040113757855876) (lf 1117019159478976536) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687883331) (lf 9371783759039157452854) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798918) (lf 1053965465221333082) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140957193) (lf 3514795) (lf 1140957193) (lf 1140957193)) (node (lf 1053944579064430763) (lf 1053928081825939484) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5302214727) (lf 131953878499386) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574827) (lf 999903578733396030) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 48930482233367) (lf 1080956277062172683) (lf 48930482233367) (lf 48930482233367)) (node (lf 1080961229026328744) (lf 8412535047308448284716) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1777753) (lf 139652339056726) (lf 1777753) (lf 1777753)) (node (lf 958517) (lf 7010483400919983849484) (lf 958517) (lf 958517))) (node (node (lf 14966595743) (lf 918834384642424856) (lf 14966595743) (lf 14966595743)) (node (lf 4094074925) (lf 8412553066105004310580) (lf 4094074925) (lf 4094074925)) (node (lf 123710025162959) (lf 9150639015030982262860) (lf 123710025162959) (lf 123710025162959)) (node (lf 3318163) (lf 7969849206241004863510) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11342520453) (lf 3195205) (lf 7305793463174249873470) (lf 11342520453)) (node (lf 6715398561535624495238) (lf 98966515908636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564253833) (lf 8486421108292781178934) (lf 14564253833) (lf 14564253833)) (node (lf 66528037642281) (lf 1117024657037197402) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 792721505079361672) (lf 3441003) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 97318390292645) (lf 8855491083462813499420) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473473078771728) (lf 963872580879171642) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192058063) (lf 675614717875765256) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 85232590957989897410068490) (lf 15435874315) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094074901) (lf 126455380754476) (lf 4094074901) (lf 4094074901)) (node (lf 15101272279) (lf 131956697071716) (lf 15101272279) (lf 15101272279)) (node (lf 17181909208) (lf 855760901994168332) (lf 17181909208) (lf 17181909208))) (node (node (lf 10625473221738958618640) (lf 1116994970222805016) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11732696719070832541726) (lf 8633995059783214399540) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 53332689952801) (lf 1144030862041104468) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260687) (lf 8781505947684724785178) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 7969759141945038684196) (lf 1335429)) (node (lf 1351717) (lf 1026937269984591896) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1035926877187555380) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 9372026969911710318676) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552966797) (lf 3342673) (lf 8191327250706466537534) (lf 112711552966797)) (node (lf 57727112224777) (lf 116558702215196) (lf 57727112224777) (lf 57727112224777)) (node (lf 128656552321218) (lf 1008906378532306998) (lf 128656552321218) (lf 128656552321218)) (node (lf 130857723322570) (lf 9150639028225121796196) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 99516339626117) (lf 3424633) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449468967) (lf 116559507521576) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237781) (lf 9372026955618059157562) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856716849) (lf 909801896888844296) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88521223397525) (lf 819747494782369816) (lf 88521223397525) (lf 88521223397525)) (node (lf 3691421721) (lf 8634040091381441675308) (lf 3691421721) (lf 3691421721)) (node (lf 6510321749) (lf 9371900864724097204300) (lf 6510321749) (lf 6510321749)) (node (lf 1810621) (lf 7969876226739257507860) (lf 1810621) (lf 1810621)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 999889283538616356) (lf 2483200005)) (node (lf 99517145063557) (lf 139646433181720) (lf 99517145063557) (lf 99517145063557)) (node (lf 14295867589) (lf 8855473082258443518004) (lf 14295867589) (lf 14295867589)) (node (lf 15839568036) (lf 9371972927815693402198) (lf 15839568036) (lf 15839568036))) (node (node (lf 1187975) (lf 3473755) (lf 1187975) (lf 1187975)) (node (lf 58827026571307) (lf 9150503880653881835548) (lf 58827026571307) (lf 58827026571307)) (node (lf 130305886871693) (lf 8855491097756464660534) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726117) (lf 720652914045222924) (lf 15906726117) (lf 15906726117))) (node (node (lf 100615985488019) (lf 3441023) (lf 100615985488019) (lf 100615985488019)) (node (lf 11216124826914795126824) (lf 8412724196293774934056) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103367511432038939215151174) (lf 126458065109076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958563) (lf 8191020978444014092300) (lf 958563) (lf 958563))) (node (node (lf 2214846487) (lf 1116987273641295896) (lf 2214846487) (lf 2214846487)) (node (lf 34638576050203) (lf 9150638997438796218412) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 9150593979034708475980) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249067257) (lf 6125057705276382412822) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 319495) (lf 3440955) (lf 8191210146121038413866) (lf 319495)) (node (lf 56628540203047) (lf 1144050653250650136) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504854511622) (lf 12214550582) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15973802150) (lf 1035953265466703962) (lf 15973802150) (lf 15973802150))) (node (node (lf 2214731785) (lf 3424613) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131685) (lf 8412724189696705167388) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 7896125300132025040954) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574799) (lf 5460866824533992112136) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 18143619751945) (lf 12080701492) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080961228892078224) (lf 9371765739143089799212) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769431) (lf 15704342618) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 8191093036038052151308) (lf 8121147447) (lf 8121147447))) (node (node (lf 12819095703) (lf 1008906378532012056) (lf 12819095703) (lf 12819095703)) (node (lf 12685107381) (lf 116560312827956) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862815) (lf 9372062994310682837068) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178761) (lf 7453367393773962166294) (lf 3178761) (lf 3178761)))) (node (node (node (lf 221195) (lf 3211591) (lf 882809987549134910) (lf 221195)) (node (lf 8486322024707295297670) (lf 8412526031313100505116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13289160840) (lf 9371864823832450269238) (lf 13289160840) (lf 13289160840)) (node (lf 13282196226605860044840) (lf 8855464099248444571744) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (node (lf 130304007577741) (lf 9372026939125384740892) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933395) (lf 1053944574500356154) (lf 5704933395) (lf 5704933395)) (node (lf 140203773485287) (lf 8191075019440519381000) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 102265185861787) (lf 16643981319) (lf 102265185861787) (lf 102265185861787)) (node (lf 12685058197) (lf 139649520484396) (lf 12685058197) (lf 12685058197)) (node (lf 16711885013) (lf 131956831289446) (lf 16711885013) (lf 16711885013)) (node (lf 1040507) (lf 5903633724897170210836) (lf 1040507) (lf 1040507))) (node (node (lf 123705863938193) (lf 737304) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551866551) (lf 7896161325630509187124) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944728738600517664) (lf 8855446078252865290324) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162391) (lf 7010555469509138186272) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155653) (lf 3162395) (lf 8191210140623480274976) (lf 155653)) (node (lf 123156108116112) (lf 16107044888) (lf 123156108116112) (lf 123156108116112)) (node (lf 860289795624386718) (lf 8855392017465150701620) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345490593) (lf 8855464092651374805076) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 42334217805837) (lf 3162443) (lf 8191246185913173721150) (lf 42334217805837)) (node (lf 3288670247) (lf 7527091322972686172188) (lf 3288670247) (lf 3288670247)) (node (lf 58829979623499) (lf 8486457137089800208438) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930564976683) (lf 9150621011627589025888) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1237139) (lf 3441009) (lf 1237139) (lf 1237139)) (node (lf 8707709974640019669132) (lf 8633850937998068514856) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586579) (lf 8855446063959214129210) (lf 6107586579) (lf 6107586579)) (node (lf 140203773452495) (lf 7010510420318724866056) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 18143888236557) (lf 774704900767711256) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228309031) (lf 8633995055385167888428) (lf 4228309031) (lf 4228309031)) (node (lf 50033349713947) (lf 139653681234026) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007677) (lf 7969687075554907602964) (lf 1007677) (lf 1007677)))) (node (node (node (lf 1335443) (lf 3162407) (lf 7231979450987862016036) (lf 1335443)) (node (lf 55528894341157) (lf 1144030862041055256) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021443) (lf 8412724202890844700724) (lf 55531042021443) (lf 55531042021443)) (node (lf 55531981545509) (lf 1080981565830021206) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 918828892453707908) (lf 3490133) (lf 1071961172301643838) (lf 918828892453707908)) (node (lf 97318121824421) (lf 126454307012636) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388921869) (lf 8634085132875273601078) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194667) (lf 9150639029324633423974) (lf 7584194667) (lf 7584194667))) (node (node (lf 954848892909928580) (lf 3219847) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16040468655) (lf 126455112319016) (lf 16040468655) (lf 16040468655)) (node (lf 120960574849172) (lf 123158993305676) (lf 120960574849172) (lf 120960574849172)) (node (lf 13577312605488510795824) (lf 5903624713299868942348) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 103914654638221) (lf 1080956277062172696) (lf 103914654638221) (lf 103914654638221)) (node (lf 3557105689) (lf 1116987273641672748) (lf 3557105689) (lf 3557105689)) (node (lf 6241755165) (lf 9371909871923351961676) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902529086) (lf 7969903248337021779988) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11074084997) (lf 3326257) (lf 855775194034716710) (lf 11074084997)) (node (lf 125905692565637) (lf 1117015860944044056) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 9150666023434607001652) (lf 15369543813) (lf 15369543813)) (node (lf 57731273482311) (lf 9150639020528540401750) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1433735) (lf 3277151) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 8486457122796149047324) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854107422429315212) (lf 116560715481146) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177901) (lf 999880489391865876) (lf 16175177901) (lf 16175177901))) (node (node (lf 963870385950048390) (lf 1105944) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 132503030849709) (lf 7527082324569524437036) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441649815) (lf 14362034262) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007715) (lf 6493929530858903093260) (lf 1007715) (lf 1007715))) (node (node (lf 6375596059) (lf 963869282075574296) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 100067638165556) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701855) (lf 9150611993433217990732) (lf 69825498701855) (lf 69825498701855)) (node (lf 17248952545) (lf 7969741119849947774998) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1630343) (lf 3162431) (lf 972870984980430890) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 8264898035527627112476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430101703) (lf 131953610063926) (lf 14430101703) (lf 14430101703)) (node (lf 66527500755045) (lf 1053968763756265562) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436219409) (lf 3457383) (lf 5436219409) (lf 5436219409)) (node (lf 33538124898317) (lf 8486529180390187106332) (lf 33538124898317) (lf 33538124898317)) (node (lf 14966972615) (lf 9150503897146556252218) (lf 14966972615) (lf 14966972615)) (node (lf 110620845065368920025317422) (lf 5903624711100845686792) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 48930482233353) (lf 12482723847) (lf 48930482233353) (lf 48930482233353)) (node (lf 1532087) (lf 9150422824656682041388) (lf 1532087) (lf 1532087)) (node (lf 66526426865689) (lf 126458870415456) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798647) (lf 7969786150348663422988) (lf 7986798647) (lf 7986798647))) (node (node (lf 18144022470681) (lf 1116992771199516696) (lf 18144022470681) (lf 18144022470681)) (node (lf 12684992669) (lf 126455917625396) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621446814) (lf 9150548947436481200212) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3326217) (lf 972859989864153110) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286731) (lf 3490077) (lf 8191327234213792120864) (lf 286731)) (node (lf 2886000675) (lf 1026932871938015256) (lf 2886000675) (lf 2886000675)) (node (lf 1144019320927797406) (lf 8265105214304626065460) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1013431976714764448) (lf 8855473099850629562452) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 81000834017453136196747268) (lf 3457357) (lf 7969903271426765963326) (lf 81000834017453136196747268)) (node (lf 7046766631) (lf 8855256896282189807644) (lf 7046766631) (lf 7046766631)) (node (lf 113813212455107) (lf 9371900852629469298742) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288176133265261609034) (lf 9371999954911015813216) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 46731190542357) (lf 3391859) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 8412526037910170271784) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 9150611983537613340730) (lf 46734814781461) (lf 46734814781461)) (node (lf 8855513644349823500462) (lf 792708308187611144) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 33537051025429) (lf 954848888546885656) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638307581975) (lf 8265096202707324796972) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584816600607743361050) (lf 954875277229064268) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 761917) (lf 8781370836397368541204) (lf 761917) (lf 761917)))) (node (node (node (lf 1089541) (lf 3326247) (lf 8191210142822503530532) (lf 1089541)) (node (lf 95119098552483) (lf 1035945568885194776) (lf 95119098552483) (lf 95119098552483)) (node (lf 11953940561512599404548) (lf 9150593965840568942644) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 59930162274341) (lf 8486511197877514797142) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 253963) (lf 3424599) (lf 1071965570348154950) (lf 253963)) (node (lf 792726454291169416) (lf 139648446742556) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388872717) (lf 8634103147273783115830) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 9372063008604333998182) (lf 7584194661) (lf 7584194661))) (node (node (lf 954862087519248516) (lf 3441021) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819226791) (lf 139649252048936) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 131955086458956) (lf 52232775720983) (lf 52232775720983)) (node (lf 140753663541484) (lf 6493920523659648335884) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 8117288054694580748428) (lf 918828887084204056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1405152774043533336) (lf 9150593961442522431532) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 14832804045) (lf 1053954470105006156) (lf 14832804045) (lf 14832804045)) (node (lf 141304358887615) (lf 5903651740395191353366) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 891803992664358950) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 1117018059967332376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377182341) (lf 7527109351664846848054) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 9372062999808240975958) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695919) (lf 3408225) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 9371900838335818137628) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 125356808634426) (lf 5436465223) (lf 5436465223)) (node (lf 8855504637150434525356) (lf 855771897982861344) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677910037) (lf 126452897726488) (lf 1677910037) (lf 1677910037)) (node (lf 132503030833297) (lf 9150395803058917769260) (lf 132503030833297) (lf 132503030833297)) (node (lf 118761685827734) (lf 128657222615126) (lf 118761685827734) (lf 118761685827734)) (node (lf 991349) (lf 675616915288408076) (lf 991349) (lf 991349))) (node (node (lf 10805829787) (lf 1116991671687872536) (lf 10805829787) (lf 10805829787)) (node (lf 4094124085) (lf 8855256909476329340980) (lf 4094124085) (lf 4094124085)) (node (lf 69825364418639) (lf 9150621000632472748108) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227907) (lf 7231979443291280621590) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740061023700435124228) (lf 3350935) (lf 7969849220534656024624) (lf 9740061023700435124228)) (node (lf 127005338443943) (lf 8633850931400998748188) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489704943750) (lf 918834385582129206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 1080992560946430042) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715081) (lf 3342697) (lf 10805715081) (lf 10805715081)) (node (lf 90673421238059478307651596) (lf 9371972895929856196636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192781) (lf 8412670162993851039802) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 7010438362724686807048) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 50031738724379) (lf 737287) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532051) (lf 11543461932) (lf 1532051) (lf 1532051)) (node (lf 123709622509781) (lf 139653010145376) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121147481) (lf 855760900383555596) (lf 8121147481) (lf 8121147481))) (node (node (lf 53328528777241) (lf 954865381221548056) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823216705583) (lf 139650057355316) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 1053958868151517268) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 7969849208440028119066) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548899) (lf 3277089) (lf 7010510435711887654948) (lf 548899)) (node (lf 11476983971) (lf 963886874261880856) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 9371909858729212428340) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214430691488) (lf 9150639019429028773972) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 95118293049477) (lf 3244369) (lf 999903577189777470) (lf 95118293049477)) (node (lf 57727649128485) (lf 8855274910680699322396) (lf 57727649128485) (lf 57727649128485)) (node (lf 113263389532354) (lf 8486466144289054965814) (lf 113263389532354) (lf 113263389532354)) (node (lf 109412288176132714901618730) (lf 9150621013826612281444) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 8633895973994342301736) (lf 4228243499) (lf 4228243499)) (node (lf 102762974708232082422267924) (lf 9150639005135377612858) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1974385) (lf 8781505937789120135176) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663781805736280084) (lf 1053928081825431576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015642742935) (lf 963864884297777196) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869909) (lf 8634031101774372962380) (lf 6241869909) (lf 6241869909)) (node (lf 2105533) (lf 7969849205141493235732) (lf 2105533) (lf 2105533)))) (node (node (node (lf 4630585349) (lf 3391789) (lf 882795692287361060) (lf 4630585349)) (node (lf 99517413531813) (lf 123151745499160) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289283) (lf 9150611980239078457396) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076771388835266596) (lf 9371954913417183887446) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 647199) (lf 3359067) (lf 1071975465952804952) (lf 647199)) (node (lf 96768366002312) (lf 8412634117704157593628) (lf 96768366002312) (lf 96768366002312)) (node (lf 121509793849541) (lf 8855473083357955145782) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693613) (lf 9372063014101892137072) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517438318590189256710) (lf 3359103) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695672361) (lf 8265105207707556298792) (lf 62125695672361) (lf 62125695672361)) (node (lf 65427317907527) (lf 14227816532) (lf 65427317907527) (lf 65427317907527)) (node (lf 140753663541424) (lf 7453151215494289850380) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 8117414157133615890572) (lf 1008900880973791256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 34638710399019) (lf 9371972904725949218860) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826911) (lf 8486511192379956658252) (lf 1826911) (lf 1826911)) (node (lf 140754602934462) (lf 7969714098252183502870) (lf 140754602934462) (lf 140754602934462)))) (node (node (node (lf 7231862348606289805445) (lf 3309881) (lf 7231979454286396899370) (lf 7231862348606289805445)) (node (lf 1368103) (lf 1080992560946429976) (lf 1368103) (lf 1368103)) (node (lf 12027664488512300269574) (lf 112162400469046) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108203214782563847118798886) (lf 1080987063388209242) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731789) (lf 3539297) (lf 2214731789) (lf 2214731789)) (node (lf 1053944578930204834) (lf 1080949679992815644) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6375989323) (lf 136351925076026) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574823) (lf 1071961172771455038) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1677910025) (lf 11543085063) (lf 1677910025) (lf 1677910025)) (node (lf 8855234388183685070992) (lf 8633895976193365557292) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287348821) (lf 15033172058) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523817079) (lf 8191075021639542636556) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671579287) (lf 954863182198259736) (lf 10671579287) (lf 10671579287)) (node (lf 4094074909) (lf 8633913994989921583156) (lf 4094074909) (lf 4094074909)) (node (lf 140202833862871) (lf 9371999943915899535436) (lf 140202833862871) (lf 140202833862871)) (node (lf 3350935) (lf 8191210135125922136086) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342585993) (lf 3227973) (lf 882809985938522174) (lf 11342585993)) (node (lf 8486285992611741450374) (lf 7822230220953321111580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564237449) (lf 8633995060882726027318) (lf 14564237449) (lf 14564237449)) (node (lf 13282196226605860044900) (lf 1144046255204073562) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1204243) (lf 3457387) (lf 1204243) (lf 1204243)) (node (lf 97318390292621) (lf 9150638988642703196188) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716473473078755344) (lf 8634040099078023069754) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507192058031) (lf 7969687068957837836296) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 102814874558611) (lf 15704342535) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557072917) (lf 128654404042796) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930391) (lf 136354743648356) (lf 136904298930391) (lf 136904298930391)) (node (lf 2097401) (lf 8781505939988143390732) (lf 2097401) (lf 2097401))) (node (node (lf 87046200935750735069642768) (lf 13690830872) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11732696719070564040734) (lf 8855355988668131672116) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332555735073) (lf 8412724220483030745172) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293455) (lf 891797395594592282) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 765702103586127908) (lf 1597573)) (node (lf 55528357404707) (lf 1035944469373550616) (lf 55528357404707) (lf 55528357404707)) (node (lf 13624729795) (lf 1053941275965472820) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 9372062998708729348180) (lf 1876069) (lf 1876069))) (node (node (lf 774704907479523460) (lf 3375445) (lf 972881980096708670) (lf 774704907479523460)) (node (lf 3288670217) (lf 117658213859356) (lf 3288670217) (lf 3288670217)) (node (lf 128656686538946) (lf 1035927976699183158) (lf 128656686538946) (lf 128656686538946)) (node (lf 130857723322538) (lf 9371999957110039068772) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 117108525670533) (lf 3449251) (lf 117108525670533) (lf 117108525670533)) (node (lf 7449600047) (lf 117659019165736) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 9372062984415078187066) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722695761) (lf 74773770665992) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86322065875085) (lf 11274616856) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120623157) (lf 9371909854331165917228) (lf 8120623157) (lf 8120623157)) (node (lf 6510321741) (lf 963882476483821644) (lf 6510321741) (lf 6510321741)) (node (lf 140753327849660) (lf 8191237155624174780436) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 1071946878650286116) (lf 4630683653)) (node (lf 125906229469349) (lf 1026943867054456856) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369609413) (lf 9150620987438333214772) (lf 15369609413) (lf 15369609413)) (node (lf 15369535652) (lf 8634112172065223917654) (lf 15369535652) (lf 15369535652))) (node (node (lf 1302673) (lf 3490139) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 9371864809538799108124) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472097464516) (lf 9150666024534118629430) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726093) (lf 720652914447876108) (lf 15906726093) (lf 15906726093))) (node (node (lf 118209782145171) (lf 3473791) (lf 118209782145171) (lf 118209782145171)) (node (lf 91882494582086001678942224) (lf 9371954888128416448552) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151126) (lf 128657088397396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958547) (lf 666609717644263436) (lf 958547) (lf 958547))) (node (node (lf 4228128799) (lf 1144008871808172056) (lf 4228128799) (lf 4228128799)) (node (lf 11585104751533025091626) (lf 9371999926323713490988) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 53332690034719) (lf 9371954907919625748556) (lf 53332690034719) (lf 53332690034719)) (node (lf 17249067249) (lf 6272631657866327261206) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 581639) (lf 3473723) (lf 855777394668585002) (lf 581639)) (node (lf 88858040197222780681601030) (lf 92369446043676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768159698950) (lf 123157516910646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503769766) (lf 1053967664244621402) (lf 15503769766) (lf 15503769766))) (node (node (lf 3288473609) (lf 3457381) (lf 3288473609) (lf 3288473609)) (node (lf 33538393350187) (lf 8634085118581622439964) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449862223) (lf 918836584605384762) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324327) (lf 7231754255613330292744) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214797333) (lf 12080021515) (lf 2214797333) (lf 2214797333)) (node (lf 1499317) (lf 102266124582956) (lf 1499317) (lf 1499317)) (node (lf 53332287348761) (lf 16107044954) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800679) (lf 738667311682322444) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966579351) (lf 1026920777309929496) (lf 14966579351) (lf 14966579351)) (node (lf 12685107373) (lf 117659824472116) (lf 12685107373) (lf 12685107373)) (node (lf 140202699579599) (lf 963886874530332756) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211529) (lf 882787995705966614) (lf 3211529) (lf 3211529)))) (node (node (node (lf 352267) (lf 3227975) (lf 8781532989073698357310) (lf 352267)) (node (lf 1384489) (lf 8633886960198017777692) (lf 1384489) (lf 1384489)) (node (lf 118760544960648) (lf 7896161326730020814902) (lf 118760544960648) (lf 118760544960648)) (node (lf 13282196226605860028456) (lf 9150612004428334268512) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 10134659219) (lf 3309935) (lf 10134659219) (lf 10134659219)) (node (lf 6936768500368374268044) (lf 9372062967922403770396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 1116994970223067194) (lf 6107619411) (lf 6107619411)) (node (lf 131407411994831) (lf 720650714149552136) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 102265051635858) (lf 16644104312) (lf 102265051635858) (lf 102265051635858)) (node (lf 12148056213) (lf 7822338316140471222316) (lf 12148056213) (lf 12148056213)) (node (lf 16711950553) (lf 136354877866086) (lf 16711950553) (lf 16711950553)) (node (lf 1007723) (lf 7010438369321756573716) (lf 1007723) (lf 1007723))) (node (node (lf 88521290514576) (lf 15033171992) (lf 88521290514576) (lf 88521290514576)) (node (lf 140200551866543) (lf 954862083089530932) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738600452128) (lf 9150593983432754987092) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227927) (lf 7231979448788838760480) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 286725) (lf 3195163) (lf 855771897110446112) (lf 286725)) (node (lf 1335331) (lf 16643981336) (lf 1335331) (lf 1335331)) (node (lf 1144019321196298414) (lf 9150539922645040398388) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123709890961569) (lf 9150611997831264501844) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 80999653353768227677749252) (lf 3195211) (lf 891817186803892286) (lf 80999653353768227677749252)) (node (lf 26940786663433) (lf 7822239228152575868956) (lf 26940786663433) (lf 26940786663433)) (node (lf 99739700883462732043010058) (lf 8634031089679745056822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801099) (lf 9371981940512506298464) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1269907) (lf 3457393) (lf 1269907) (lf 1269907)) (node (lf 8707709976289488437388) (lf 8855211866882985787432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 8486529196882861523002) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 747672311913824264) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 33537319477275) (lf 819740897712504856) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228309015) (lf 8855355984270085161004) (lf 4228309015) (lf 4228309015)) (node (lf 104576584825608357357961290) (lf 136355548954736) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 958525) (lf 8781343814799604269076) (lf 958525) (lf 958525)))) (node (node (node (lf 1597587) (lf 3227943) (lf 7305766427282834440228) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 117653784674328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 8486511179185817124916) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930430971973) (lf 1117010363385856086) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 253969) (lf 3539285) (lf 909834883848290372) (lf 253969)) (node (lf 92919941079177) (lf 128653330300956) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 8855446061760190873654) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742821) (lf 9371999958209550696550) (lf 7315742821) (lf 7315742821))) (node (node (lf 954862087519248530) (lf 3375485) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11745452199) (lf 128654135607336) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573102740) (lf 125358016593996) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 13577312604388730732592) (lf 6051198665889813790732) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 121506840682637) (lf 819749693805658136) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120606761) (lf 8412724198492798189612) (lf 8120606761) (lf 8120606761)) (node (lf 15101305045) (lf 1008918473160212556) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902398014) (lf 972858889278717972) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 7969849215037097885734) (lf 13221568645)) (node (lf 125906229436549) (lf 1144037459110920216) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 9372026952319524274228) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616135) (lf 9371999949413457674326) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695879) (lf 3318163) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 8634031075386093895708) (lf 129204361732267) (lf 129204361732267)) (node (lf 1062970472097415308) (lf 117660227125306) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906676941) (lf 720658411603361814) (lf 15906676941) (lf 15906676941))) (node (node (lf 963870386419851398) (lf 196619) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 132503030849705) (lf 8412526040109193527340) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976533143) (lf 123159664394326) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007699) (lf 7010438364923710062604) (lf 1007699) (lf 1007699))) (node (node (lf 4228112407) (lf 1008905279020367896) (lf 4228112407) (lf 4228112407)) (node (lf 12550758555) (lf 7896026217641687826484) (lf 12550758555) (lf 12550758555)) (node (lf 69825364451415) (lf 9371972922318135263308) (lf 69825364451415) (lf 69825364451415)) (node (lf 1157564758855909600) (lf 8191102048734865047574) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 1122313) (lf 3244351) (lf 8781650071668893925418) (lf 1122313)) (node (lf 100616656707747) (lf 8412471988117571960860) (lf 100616656707747) (lf 100616656707747)) (node (lf 15503843527) (lf 136351656640566) (lf 15503843527) (lf 15503843527)) (node (lf 57731273498665) (lf 1080990361923141722) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9731940489) (lf 3178857) (lf 9731940489) (lf 9731940489)) (node (lf 33538393350181) (lf 8634103132980131954716) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714439) (lf 7896161328929044070458) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332299202606) (lf 7010429355525432049672) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5972959257) (lf 12482723851) (lf 5972959257) (lf 5972959257)) (node (lf 1499299) (lf 112161729380396) (lf 1499299) (lf 1499299)) (node (lf 66526963769369) (lf 128657893703776) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986667575) (lf 792710507210866700) (lf 7986667575) (lf 7986667575))) (node (node (lf 53328528793629) (lf 1144014369366392856) (lf 53328528793629) (lf 53328528793629)) (node (lf 851282596235411612) (lf 128654940913716) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1144037465621381278) (lf 9371909876321398472788) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178765) (lf 1071939182069088278) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548875) (lf 3522845) (lf 972865487422292000) (lf 548875)) (node (lf 11208532131) (lf 1053954470104891416) (lf 11208532131) (lf 11208532131)) (node (lf 9371806279240076607646) (lf 8412679166894570913844) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9445746397716005191840) (lf 9150621005030519259220) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 112709673787525) (lf 3490125) (lf 8191264200311683235902) (lf 112709673787525)) (node (lf 57727112241161) (lf 102265050841116) (lf 57727112241161) (lf 57727112241161)) (node (lf 129206509478091) (lf 963870381855916086) (lf 129206509478091) (lf 129206509478091)) (node (lf 109412288176133265261609002) (lf 9150666047623862812768) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 46732801155093) (lf 3424627) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 8633886966795087544360) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 8634112156672061128762) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372026984762365821102) (lf 7969849198544423469064) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 33537051025421) (lf 85767946993688) (lf 33537051025421) (lf 33537051025421)) (node (lf 11437512784544503480342) (lf 8412670155297269645356) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825607806998102042) (lf 8265096220299510841420) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020074998952721350716) (lf 7969741118750436147220) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 872488965) (lf 3195179) (lf 855774096133701668) (lf 872488965)) (node (lf 99517145063587) (lf 1080981565829988376) (lf 99517145063587) (lf 99517145063587)) (node (lf 13758931139) (lf 9371954894725486215220) (lf 13758931139) (lf 13758931139)) (node (lf 107598678076773038304280644) (lf 8634085150467459645526) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 385035) (lf 3490135) (lf 972888577166475338) (lf 385035)) (node (lf 96768366002340) (lf 7822338307344378200092) (lf 96768366002340) (lf 96768366002340)) (node (lf 100344827939109294114947140) (lf 8855464076158700388406) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194637) (lf 9150666053121420951658) (lf 7584194637) (lf 7584194637))) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 7822338313941447966760) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 136353133035596) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731837104) (lf 7010429357724455305228) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 8117414157133615939732) (lf 954857684640038936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1405189058061565992) (lf 8634103141776224976940) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 14832803997) (lf 1117004865827717196) (lf 14832803997) (lf 14832803997)) (node (lf 140203773386943) (lf 7010456384819777716246) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11074183301) (lf 3178809) (lf 7010555475006696325162) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 1053968763756265496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 8412553067204515938358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 65428391780423) (lf 1026943867054456922) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 927837191354318982) (lf 3440993) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 1008892084881145884) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6376005711) (lf 126456320278586) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 855771898385514528) (lf 1957999) (lf 1957999))) (node (node (lf 18143619768329) (lf 11275395112) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030800529) (lf 9371756731943835041836) (lf 132503030800529) (lf 132503030800529)) (node (lf 999917878962077846) (lf 131955757547606) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 958565) (lf 6272586616372495335436) (lf 958565) (lf 958565))) (node (node (lf 10805829783) (lf 837769590141796376) (lf 10805829783) (lf 10805829783)) (node (lf 4094124077) (lf 102266661453876) (lf 4094124077) (lf 4094124077)) (node (lf 105784551419033653416149022) (lf 9371981929517390020684) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3252619) (lf 7305766419586253045782) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740061028098481635332) (lf 3547567) (lf 855780693203468336) (lf 9740061028098481635332)) (node (lf 127005875314855) (lf 8855211860285916020764) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564253893) (lf 8265060179407863906358) (lf 14564253893) (lf 14564253893)) (node (lf 62129454227497) (lf 1117021358502264922) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879456905) (lf 3359083) (lf 11879456905) (lf 11879456905)) (node (lf 90673421238057828838834188) (lf 8855473069064303984668) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396644407632502292496) (lf 8634031091878768312378) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192090799) (lf 7969669054559328321544) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 85231410240267290920763402) (lf 737291) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1482805) (lf 123156845821996) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 126459138850916) (lf 14564384981) (lf 14564384981)) (node (lf 8121032793) (lf 7969849200743446724620) (lf 8121032793) (lf 8121032793))) (node (node (lf 53328528777233) (lf 102260621656088) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216672815) (lf 918833286070501428) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018385) (lf 1080980466318393428) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211535) (lf 8191210137324945391642) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293473) (lf 747687705076613156) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 116554273030168) (lf 1368227) (lf 1368227)) (node (lf 5033746499) (lf 1008905279020679220) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 9371999948313946046548) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479093893) (lf 3260753) (lf 104460584615998) (lf 112710479093893)) (node (lf 2751766537) (lf 9150422815860589019164) (lf 2751766537) (lf 2751766537)) (node (lf 1053955576194228418) (lf 9150548930943806783542) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407546245323) (lf 9371981942711529554020) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 117108525670547) (lf 3375481) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 102265856147496) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726246480931749908) (lf 9371999934020294885434) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856913489) (lf 7453367386077380771848) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85837127663780156267462668) (lf 1116978477548142616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 104465886920854) (lf 8265105209906579554348) (lf 104465886920854) (lf 104465886920854)) (node (lf 6241869901) (lf 8855392030659290234956) (lf 6241869901) (lf 6241869901)) (node (lf 1941725) (lf 855765300040679444) (lf 1941725) (lf 1941725)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 8191237164420267802660) (lf 2483134469)) (node (lf 95119098552453) (lf 128649974726680) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840311491) (lf 9371972909123995729972) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304034852) (lf 8634103164865969160278) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 647215) (lf 3391835) (lf 1071978764487688286) (lf 647215)) (node (lf 96768365985928) (lf 8486421093999130017820) (lf 96768365985928) (lf 96768365985928)) (node (lf 112713566560397) (lf 9150620988537844842550) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 666609718516678668) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517546408279848181766) (lf 3383707) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 62125695672337) (lf 8412679160297501147176) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 123159530176596) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753663525040) (lf 666609716033650700) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1302559) (lf 1026915279751708696) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 9150620983040286703660) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690034775) (lf 8634085144969901506636) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153061708313116862) (lf 8191075027137100775446) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 73735) (lf 3359035) (lf 7305766430581369323562) (lf 73735)) (node (lf 56628003282983) (lf 1117021358502264856) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736546106338197510) (lf 116560447045686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 1117015860944044122) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 3375461) (lf 3288473613) (lf 3288473613)) (node (lf 1053944579064422562) (lf 1116978477548650524) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449731147) (lf 139650460008506) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897103) (lf 122053643190352) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 48929945346057) (lf 1116987273641295879) (lf 48929945346057) (lf 48929945346057)) (node (lf 1080961229026328720) (lf 8855256905078282829868) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882133) (lf 15301640282) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 7010501415318493364236) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819095707) (lf 963870381587218456) (lf 12819095707) (lf 12819095707)) (node (lf 4094009373) (lf 9150422829054728552500) (lf 4094009373) (lf 4094009373)) (node (lf 123710025162911) (lf 9150666036628746534988) (lf 123710025162911) (lf 123710025162911)) (node (lf 3482023) (lf 855766399552307222) (lf 3482023) (lf 3482023)))) (node (node (node (lf 756683911430455428) (lf 3293509) (lf 7969876249829001691198) (lf 756683911430455428)) (node (lf 8486322021408760414342) (lf 810733700873879580) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14497136836) (lf 8855355989767643299894) (lf 14497136836) (lf 14497136836)) (node (lf 13282160193960349040680) (lf 1144050653250650202) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1543675923) (lf 3506539) (lf 1543675923) (lf 1543675923)) (node (lf 95119232770189) (lf 9371999917527620468764) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 1008908577555562554) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735759) (lf 7010483398720960593928) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 837756402579759250) (lf 15704342539) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363716799950764670996) (lf 131952938975276) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16711885015) (lf 139653278580836) (lf 16711885015) (lf 16711885015)) (node (lf 2040024) (lf 76972793921548) (lf 2040024) (lf 2040024))) (node (node (lf 10625756950164884619280) (lf 14227767320) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 96114251522628260181950494) (lf 9150503893848021368884) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332287299617) (lf 8486511196778003169364) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326223) (lf 84669375315994) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 7010555471708161441828) (lf 1204359)) (node (lf 55528894275619) (lf 1053958868151468056) (lf 55528894275619) (lf 55528894275619)) (node (lf 111063963566275) (lf 1080962874132348980) (lf 111063963566275) (lf 111063963566275)) (node (lf 57731139264581) (lf 1026938369496268886) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 918820095555379332) (lf 3391829) (lf 8781623061066245931070) (lf 918820095555379332)) (node (lf 7046832169) (lf 10469720092) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 1080963973643976758) (lf 1679437) (lf 1679437)) (node (lf 129758144315562) (lf 9150666049822886068324) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 117110136348821) (lf 3473785) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 11275026472) (lf 11879702699) (lf 11879702699)) (node (lf 120960776315076) (lf 116561923440716) (lf 120960776315076) (lf 120960776315076)) (node (lf 62129454063665) (lf 972852293282758664) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 121506572230805) (lf 963862685005709336) (lf 121506572230805) (lf 121506572230805)) (node (lf 3691323417) (lf 1026915279752085548) (lf 3691323417) (lf 3691323417)) (node (lf 6510321693) (lf 8265105227498765598796) (lf 6510321693) (lf 6510321693)) (node (lf 2089087) (lf 8781532965983954173972) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 792724799251415078) (lf 4630814725)) (node (lf 125905424130181) (lf 1035951066443415576) (lf 125905424130181) (lf 125905424130181)) (node (lf 13758931077) (lf 8855491096656953032756) (lf 13758931077) (lf 13758931077)) (node (lf 129757741613220) (lf 9150621006130030886998) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1433745) (lf 3539291) (lf 1433745) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 954848888949997596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990904631520952460) (lf 9372026953419035902006) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726061) (lf 882782501033508876) (lf 15906726061) (lf 15906726061))) (node (node (lf 118209782210711) (lf 3506559) (lf 118209782210711) (lf 118209782210711)) (node (lf 11216124826914795094032) (lf 9371999924124690235432) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038389123694614) (lf 131955623329876) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007735) (lf 8781316788803793485836) (lf 1007735) (lf 1007735))) (node (node (lf 6375612447) (lf 837768490630152216) (lf 6375612447) (lf 6375612447)) (node (lf 11585104751533025091610) (lf 9150666019036560490540) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 53332690001999) (lf 8486529206778466173004) (lf 53332690001999) (lf 53332690001999)) (node (lf 17249067233) (lf 6493992586751244533782) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1122439) (lf 3506491) (lf 8781505956480817807402) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 7527028272577902870556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893165251) (lf 125356540198966) (lf 13893165251) (lf 13893165251)) (node (lf 130857387475110) (lf 1080989262411497562) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 5435957257) (lf 3506533) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131661) (lf 8855446047466539712540) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 8265060181606887161914) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324303) (lf 7453115184498247565320) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1677893641) (lf 12214255623) (lf 1677893641) (lf 1677893641)) (node (lf 1532085) (lf 8412553061706957799468) (lf 1532085) (lf 1532085)) (node (lf 66526426882073) (lf 16643981402) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800663) (lf 7969759128750899150860) (lf 8523800663) (lf 8523800663))) (node (node (lf 14966841503) (lf 1035927976698888216) (lf 14966841503) (lf 14966841503)) (node (lf 12685107357) (lf 12080332852) (lf 12685107357) (lf 12685107357)) (node (lf 140202699579551) (lf 8265105231896812109908) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227913) (lf 909809593470238742) (lf 3227913) (lf 3227913)))) (node (node (node (lf 614411) (lf 3260743) (lf 7453376422963449479230) (lf 614411)) (node (lf 2751782949) (lf 8855247889082935050268) (lf 2751782949) (lf 2751782949)) (node (lf 14497136776) (lf 954863182601158710) (lf 14497136776) (lf 14497136776)) (node (lf 1925227) (lf 9371972933313251541088) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 3342703) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 6715389554328785485864) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151171) (lf 1144016568389943354) (lf 5839151171) (lf 5839151171)) (node (lf 131407411994799) (lf 6125057697579801018376) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 102265185853586) (lf 16643981323) (lf 102265185853586) (lf 102265185853586)) (node (lf 103915996881045) (lf 918828888023990316) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454570708) (lf 139653412798566) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1007707) (lf 7969669061156398088212) (lf 1007707) (lf 1007707))) (node (node (lf 123156108132508) (lf 15301640216) (lf 123156108132508) (lf 123156108132508)) (node (lf 140200551866527) (lf 8265096207105371308084) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944727638820388896) (lf 9371954912317672259668) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277079) (lf 7305766425083811184672) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 548869) (lf 3375389) (lf 8781505950983259668512) (lf 548869)) (node (lf 2617548835) (lf 17046683672) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196298398) (lf 9371900851529957670964) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 141302345441441) (lf 9371972926716181774420) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 81000833945388945089052676) (lf 3375437) (lf 8781541996272953114686) (lf 81000833945388945089052676)) (node (lf 57727649128487) (lf 8264961085922410414108) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291179273090748661770) (lf 8855392018564662329398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 8855491120846208843872) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 98967321215016) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 8634103149472806371386) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372026984762366017742) (lf 7010555456314998652936) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 51129505521691) (lf 837755296490422296) (lf 51129505521691) (lf 51129505521691)) (node (lf 3691307031) (lf 9150503889449974857772) (lf 3691307031) (lf 3691307031)) (node (lf 104576584825608357357961242) (lf 139654083887216) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 893021) (lf 7010483405318030360596) (lf 893021) (lf 893021)))) (node (node (node (lf 1597603) (lf 3260711) (lf 855774094523088932) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1008923970718318616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530505150469) (lf 8634085131775761973300) (lf 55530505150469) (lf 55530505150469)) (node (lf 59930430971941) (lf 1144031961552732246) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 385041) (lf 3359063) (lf 1071964470836527172) (lf 385041)) (node (lf 97318121824393) (lf 131951865233436) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551710733) (lf 9150593966940080570422) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742797) (lf 9150666050922397696102) (lf 7315742797) (lf 7315742797))) (node (node (lf 954862087049461892) (lf 3391869) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819226795) (lf 131952670539816) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 126457528238156) (lf 1761367) (lf 1761367)) (node (lf 132507192107185) (lf 6124985642184786214924) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121506572181645) (lf 837764092583575576) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120606745) (lf 8634085127377715462188) (lf 8120606745) (lf 8120606745)) (node (lf 15101305037) (lf 1026932871938129996) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 972858890352525332) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10000375941) (lf 3473717) (lf 8191210143922015158310) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 1053967664244621336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747289221) (lf 9372062981116543303732) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 9150666042126304673878) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433759) (lf 3342687) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 8855392004271011168284) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 12482986042) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 720658412006014998) (lf 15906676909) (lf 15906676909))) (node (node (lf 7896026205551422750854) (lf 123151744958471) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97318390276241) (lf 8633886968994110799916) (lf 97318390276241) (lf 97318390276241)) (node (lf 122060287959238) (lf 125358687682646) (lf 122060287959238) (lf 122060287959238)) (node (lf 811091) (lf 7231799293808627335180) (lf 811091) (lf 811091))) (node (node (lf 6375596055) (lf 1026919677798285336) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844155546) (lf 8264961099116549947444) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364451407) (lf 8634112166567665778764) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162371) (lf 6494019608349008805910) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79790579942186610048679940) (lf 3277119) (lf 7231979457584931782704) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 94568469331996) (lf 127004935774371) (lf 127004935774371)) (node (lf 15503909063) (lf 139650191573046) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642343) (lf 1117019159478976602) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715085) (lf 3228009) (lf 10805715085) (lf 10805715085)) (node (lf 26941055082509) (lf 8855464061865049227292) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 954865381624414266) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090855) (lf 7969660047360073564168) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5972893705) (lf 14227767303) (lf 5972893705) (lf 5972893705)) (node (lf 1499283) (lf 116559775957036) (lf 1499283) (lf 1499283)) (node (lf 12691792317210438565912) (lf 131956428636256) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2039929) (lf 7231979437793722482700) (lf 2039929) (lf 2039929))) (node (node (lf 53328528793625) (lf 12482723864) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564735) (lf 131953475846196) (lf 1564735) (lf 1564735)) (node (lf 9371954918370892693662) (lf 1008922871206723668) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3195149) (lf 7010483408616565243930) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 1071944679627227168) (lf 286739)) (node (lf 11476967587) (lf 1080976068271767576) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 8634040095779488186420) (lf 1597507) (lf 1597507)) (node (lf 1153045214564941984) (lf 9371981933915436531796) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 95118293082253) (lf 3178833) (lf 909831585313407038) (lf 95118293082253)) (node (lf 3288670245) (lf 7822257242551085383708) (lf 3288670245) (lf 3288670245)) (node (lf 129206375243971) (lf 8265105215404137693238) (lf 129206375243971) (lf 129206375243971)) (node (lf 109412288176133265261412394) (lf 9372026976508780085344) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 46732801187861) (lf 3473779) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 6863008542915004121128) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632900) (lf 9150620990736868098106) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372026984762097385646) (lf 8191210127429340741640) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143888187405) (lf 1008892084880637976) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819292327) (lf 8855392013067104190508) (lf 12819292327) (lf 12819292327)) (node (lf 1810525) (lf 8412670172889455689804) (lf 1810525) (lf 1810525)) (node (lf 2105581) (lf 7969786154746709934100) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 8781505953182282924068) (lf 1409359877)) (node (lf 125905424130211) (lf 1117010363385823256) (lf 125905424130211) (lf 125905424130211)) (node (lf 14295802051) (lf 8634103146174271488052) (lf 14295802051) (lf 14295802051)) (node (lf 107598678076773038304280612) (lf 8855446079352376918102) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 647179) (lf 3277145) (lf 118754235842640) (lf 647179)) (node (lf 792726454291169416) (lf 918820091930968092) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344827939109294114947084) (lf 9150611981338590085174) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194605) (lf 9372026982006338224234) (lf 7584194605) (lf 7584194605))) (node (node (lf 47832447000599) (lf 3506557) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 8265060171711282511912) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470535) (lf 139651667968076) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507124990128) (lf 7231790286609372577804) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 8117414157133615939724) (lf 963864884028997656) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1405189058061467672) (lf 8855464070661142249516) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 14832738461) (lf 1144026463994593356) (lf 14832738461) (lf 14832738461)) (node (lf 140754603065566) (lf 7969687076654419230742) (lf 140754603065566) (lf 140754603065566)))) (node (node (node (lf 13221666949) (lf 3227961) (lf 7969786166841337839658) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 1080990361923141656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 8855274924974350483510) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 1035951066443415642) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187857) (lf 3490145) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 1026906483659063324) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7449747535) (lf 128655343566906) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929895) (lf 855777395541000234) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214797335) (lf 1080956277062172679) (lf 2214797335) (lf 2214797335)) (node (lf 797232803100295312) (lf 100067101294636) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122060220711062) (lf 136353804124246) (lf 122060220711062) (lf 122060220711062)) (node (lf 958549) (lf 7010456379322219577356) (lf 958549) (lf 958549))) (node (node (lf 12819112095) (lf 12214255640) (lf 12819112095) (lf 12819112095)) (node (lf 4094124061) (lf 7822257255745224917044) (lf 4094124061) (lf 4094124061)) (node (lf 105785658228184424395685918) (lf 8855491109851092566092) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293443) (lf 855766397941694486) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740061028098951421958) (lf 3178821) (lf 972874283515314224) (lf 9740061028098951421958)) (node (lf 127005875364007) (lf 9150359765465805717532) (lf 127005875364007) (lf 127005875364007)) (node (lf 13356277897) (lf 8412634131997808754742) (lf 13356277897) (lf 13356277897)) (node (lf 66527500738601) (lf 1144042956669141082) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879587985) (lf 3391851) (lf 11879587985) (lf 11879587985)) (node (lf 90673421238059478307602444) (lf 9150620974244193681436) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396716465226540220432) (lf 9150539925943575281722) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140203907735783) (lf 8191029983444245594120) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85232590831888008332066826) (lf 15033171975) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094074917) (lf 125355869110316) (lf 4094074917) (lf 4094074917)) (node (lf 136903762043093) (lf 128658162139236) (lf 136903762043093) (lf 136903762043093)) (node (lf 13872496543863466164312) (lf 8191210129628363997196) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 53328528744465) (lf 1053944574500093976) (lf 53328528744465) (lf 53328528744465)) (node (lf 11732412989545260630046) (lf 8265060178308352278580) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018337) (lf 1117009263874228308) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244303) (lf 855768598575562778) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 7231889378995314442276) (lf 1204357)) (node (lf 1400995) (lf 1008922871206674456) (lf 1400995) (lf 1400995)) (node (lf 13356277955) (lf 1026919677798596660) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 9150666041026793046100) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552835717) (lf 3293521) (lf 1071961172301447230) (lf 112711552835717)) (node (lf 7046766629) (lf 112160655638556) (lf 7046766629) (lf 7046766629)) (node (lf 128656686547147) (lf 9371909859828724056118) (lf 128656686547147) (lf 128656686547147)) (node (lf 131407411765419) (lf 8855491123045232099428) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117110136283283) (lf 3408249) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 112161460944936) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400518164) (lf 9150666026733141884986) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856913457) (lf 882780299124572168) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85837127663781805736230924) (lf 1144000075715018776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 3691421737) (lf 8412679162496524402732) (lf 3691421737) (lf 3691421737)) (node (lf 6241869853) (lf 9150539935839179931724) (lf 6241869853) (lf 6241869853)) (node (lf 1941693) (lf 8781505944386189901844) (lf 1941693) (lf 1941693)))) (node (node (node (lf 4630618117) (lf 3522861) (lf 8781532974780047196196) (lf 4630618117)) (node (lf 125905692598437) (lf 136347495645208) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377182403) (lf 8634112153373526245428) (lf 125908377182403) (lf 125908377182403)) (node (lf 15839568068) (lf 9150611998930776129622) (lf 15839568068) (lf 15839568068))) (node (node (lf 81605370723245044590002182) (lf 3440987) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1400875) (lf 8855355975473992138780) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 9371981917422762115126) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177963) (lf 666609718919331852) (lf 16175177963) (lf 16175177963))) (node (node (lf 84023517546408279781031942) (lf 3408255) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11215841098488869093392) (lf 9371909852132142661672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 65426780905495) (lf 125358553464916) (lf 65426780905495) (lf 65426780905495)) (node (lf 974965) (lf 7969660049559096819724) (lf 974965) (lf 974965))) (node (node (lf 2214846491) (lf 1080958476085461016) (lf 2214846491) (lf 2214846491)) (node (lf 33539064422427) (lf 8855491092258906521644) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690034767) (lf 8855446073854818779212) (lf 53332690034767) (lf 53332690034767)) (node (lf 140203706269886) (lf 720658410730946582) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 188423) (lf 3391803) (lf 7969849217236121141290) (lf 188423)) (node (lf 56628540153895) (lf 1117024657037197336) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736550504384708614) (lf 117659958689846) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15973802182) (lf 1144037459110920282) (lf 15973802182) (lf 15973802182))) (node (node (lf 5435957261) (lf 3391845) (lf 5435957261) (lf 5435957261)) (node (lf 1417261) (lf 1144000075715526684) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 7822338323837052616762) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 118755511042136) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5972893719) (lf 12080021511) (lf 5972893719) (lf 5972893719)) (node (lf 1080961229026295952) (lf 9150404810258172526636) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106603545) (lf 15435874394) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147479) (lf 7969732107153134878732) (lf 8121147479) (lf 8121147479))) (node (node (lf 14966579355) (lf 100061598367768) (lf 14966579355) (lf 14966579355)) (node (lf 11658617006051033448476) (lf 112162266251316) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 140202833862863) (lf 9372026965513663807564) (lf 140202833862863) (lf 140202833862863)) (node (lf 3514795) (lf 8781505945485701529622) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106507) (lf 3162439) (lf 8191237178713918963774) (lf 106507)) (node (lf 8486322024707362447494) (lf 8264952078723155656732) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 118760544960648) (lf 9150503894947532996662) (lf 118760544960648) (lf 118760544960648)) (node (lf 13282196222757368004648) (lf 8634103170363527299168) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1812111379) (lf 3162479) (lf 1812111379) (lf 1812111379)) (node (lf 97318390243469) (lf 9150666010240467468316) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1026922976333479994) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735727) (lf 7969714090555602108424) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86871888846994) (lf 16107044871) (lf 86871888846994) (lf 86871888846994)) (node (lf 12685058213) (lf 136350985551916) (lf 12685058213) (lf 12685058213)) (node (lf 15101272277) (lf 128658296356966) (lf 15101272277) (lf 15101272277)) (node (lf 17181909208) (lf 972854492306014220) (lf 17181909208) (lf 17181909208))) (node (node (lf 123705863954589) (lf 14362001432) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911309471) (lf 9371864822732938641460) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 8634085149367948017748) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195157) (lf 6494001599448057430048) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 7969786163542802956324) (lf 1335431)) (node (lf 55528357437477) (lf 1080980466318344216) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 1116991671688183860) (lf 1613893) (lf 1613893)) (node (lf 57731139264549) (lf 1035945568885227606) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 918828891648401540) (lf 3424597) (lf 999903577860980798) (lf 918828891648401540)) (node (lf 57727649128457) (lf 123155772080156) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921925) (lf 1116992771199811638) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857655943338) (lf 9372026978707803340900) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 117110136283269) (lf 3506553) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702695) (lf 123156577386536) (lf 11879702695) (lf 11879702695)) (node (lf 120960776315028) (lf 117661435084876) (lf 120960776315028) (lf 120960776315028)) (node (lf 13577312605488510992464) (lf 5534689831825006821388) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88521223348365) (lf 1008898681950502936) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120623145) (lf 1053936877918961708) (lf 8120623145) (lf 8120623145)) (node (lf 6241820749) (lf 8634040108973627719756) (lf 6241820749) (lf 6241820749)) (node (lf 69826438225983) (lf 7969885233938512265236) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 9463472261) (lf 3260721) (lf 792724800862027814) (lf 9463472261)) (node (lf 99517413499013) (lf 1053965465221333016) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369674949) (lf 9150639001836842729524) (lf 15369674949) (lf 15369674949)) (node (lf 129757741613220) (lf 9371981935014948159574) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1695889) (lf 3162463) (lf 1695889) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 8265096193911231774748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062962225558880396) (lf 9372062982216054931510) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177957) (lf 720657312494387220) (lf 16175177957) (lf 16175177957))) (node (node (lf 819742003734659206) (lf 92361661284363) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11216124826914660876304) (lf 9150666016837537234984) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110881991) (lf 136353669906516) (lf 122610110881991) (lf 122610110881991)) (node (lf 974947) (lf 6051207673089068548108) (lf 974947) (lf 974947))) (node (node (lf 2080595991) (lf 12080021528) (lf 2080595991) (lf 2080595991)) (node (lf 11585104750433446215706) (lf 9372026947921477763116) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 69825498701911) (lf 8634103159368411021388) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249018097) (lf 7010501420816051503126) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1237127) (lf 3522875) (lf 882798992432857130) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 7822176177757792567324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430036163) (lf 126456051843126) (lf 14430036163) (lf 14430036163)) (node (lf 130857387475110) (lf 1117018059967332442) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 3288604689) (lf 3359079) (lf 3288604689) (lf 3288604689)) (node (lf 33538124898341) (lf 9150593952646429409308) (lf 33538124898341) (lf 33538124898341)) (node (lf 14966972619) (lf 8412634134196832010298) (lf 14966972619) (lf 14966972619)) (node (lf 110621361578709332567834702) (lf 630578719991365640) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5972893717) (lf 12214919222) (lf 5972893717) (lf 5972893717)) (node (lf 1482915) (lf 8633913990591875072044) (lf 1482915) (lf 1482915)) (node (lf 66526963769429) (lf 17046683738) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800631) (lf 765688909446594572) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140627843104918) (lf 1053942375476805656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685058221) (lf 123157382692916) (lf 12685058221) (lf 12685058221)) (node (lf 1144037465621446862) (lf 8486466160781729382484) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3260681) (lf 82470352060438) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1155085) (lf 3293511) (lf 891817185193279550) (lf 1155085)) (node (lf 22542605918217) (lf 9371756723147742019612) (lf 22542605918217) (lf 22542605918217)) (node (lf 14497120392) (lf 8265096208204882935862) (lf 14497120392) (lf 14497120392)) (node (lf 61030211084387) (lf 8634112177562782056544) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 1220755) (lf 3375473) (lf 1220755) (lf 1220755)) (node (lf 8707655931444491223180) (lf 94569274638376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151123) (lf 8412724206189379584058) (lf 5839151123) (lf 5839151123)) (node (lf 140203773485263) (lf 738665112659066888) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1286173) (lf 1080976068271767559) (lf 1286173) (lf 1286173)) (node (lf 103366241058964) (lf 8265060173910305767468) (lf 103366241058964) (lf 103366241058964)) (node (lf 51133398212635) (lf 131957099724906) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007675) (lf 8191029990041315360788) (lf 1007675) (lf 1007675))) (node (node (lf 1008894837821505680) (lf 15435874328) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 140200551833775) (lf 8412670159695316156468) (lf 140200551833775) (lf 140200551833775)) (node (lf 141302345490649) (lf 8486529211176512684116) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293463) (lf 855771895499833376) (lf 3293463) (lf 3293463)))))))
set_option maxRecDepth 524288 in
private def p40850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2212914c31d0199489e02a80b70fd624843ec806b000a0942912c34b0199462605b91890265488e1c9840ca373018418f80cc80df01bc8dc81f4a43b070403c921c80930124051522181de184a90fc38b22d9487607c838b236d486e0168088a3ff036c26891fea337132402a919aa433015422a5217816e1fac490888f09dd4856194921385aa009c908c4e10935483e19482d480d3015400380688feb1fd405b520d8f3e0fd2905d20509814826025809aa40f01540a68132a40b106424d5203883211e2900c5f10fed47fe14f87cd80aa1f323e8c53509ae1f4422c51d7829a475a8fec7eb016d47ee02a806ea3f302dc3f589210fb201aa128c25104b947de884833c921724a44858748a3eb015413f803100cd47ce1dc83eea3e31f7441e5159a2b201ba8f7c14d01b20a14185916ca3db015403451eb8be213c28f4c0bb018e1e7c372871306ad45b602a9193118a20a412d800f000a45b28c9c0550fc21ffc8c95187a30e0982433c8f910cd45c605b917103e920c64628830a3cf0c8c388518380be076c2a0814090e7244c439488190d622028bbd183016d1fb63f680b6a1c70ee405b917702d91fde05b84f121c61faa088c3230e5500be017805501b2060403487f7022147968dc81f0a3c3015406891e0a3c702ec1a751e1810a01a48efc7dd0fd10af61dc82bca3bb164427d85b50b0d24160308904a3b701ec15e51d9863a0b5242bc92910ad475e02a80d9037207c409891d5a31a20428d3c0e905ee469a8e9c213064a0b528e8d1d10212043456251d1943a043c4c947cf918a1f3a8e7c31f04e147363c689171252249a8e5c4670a9d1f5e3eb88a2920b0c7c48251c9926e22d649488b4a38f46344174919923624623f9c7f3016d471645688d112792276494889c8f4b1d742df87a4a387075420651c181fa05f28dfc3e9077924ce49a893322891fde3fb89230fb546f627385e48fa703943e951578176455a8bac2bf016e45d441651bb922620928dcc8110fbb244c3ee51b780ae02dc8c4813690ab24d442a51b5905a464419d47e792461f9a8d9d15b067546c641c833ca1ab1d243c690d5121146be8d587a4a35b1d2c8a291ab8f1a435449951a9a18223528b3c62f0e92459c46a51a78092026a8d2c22b0559461e8c38824a33b01648ce51838fd624843f248238096027a3e9c03f01351f4644080b70fa61fd23e4c82310521f243e887d910fe460a43dc7ef016d1f3605b87eb0fde1f243e687d910f6460e8c1806aa34702dc22a87ef2343244c43d519f9052231443f519d841609728cdc41508a9466620a853508b5465e0a9917ea32b015c06d829b02a602dc3f587ef0f921f343ec87fb2327019c0018130a323248c41d518f839e102203ac04100e946168c280b6a31b244c3fd518b81be45728c4c7fb230f244c3f751858fe2441409848418fa221028c1c00708a91fe649087f8a303015c01880d9029a45fe0339159816e45643ec5169a2d2208a8bec1bf026145ee4908822a2f3017403a4805924620128a9c0bb22a521de4908876a2ef20148bac9230fd945ce0f880b722e34564407516f81f604fa3fec7fd11f2209a8b6c13100ce45ae3fc916992421f628b3c935121100e61b98039044945963e88828a2c724dc477c92911dd094641480b70fa21fca124c249003209428b0c20b04b5457e080817ca2bb0cdc8adc0b71072456649087eaa2af011c04d515580c20cac482c20d04e11f563ea8904a2a702f420451518ea61e8c861d0c30edd101e0758074880b101c0638404a29f1eec37787b0a29b10e42d5851ca29715e43b847d78fae247a8a4c59d03d617e28a3c16b032545163a990fca287077420480cb0bcd45063df8770a27f0844014513d8bf21d3c27a88cd113e144289dc75f0f4944e608e851ea1fb1de43d248458f1a43f4422490d921a1d2289bc809113f246c44f48b3916624d440351359176234442e5133913644c649a88b2a25f22cc49a8914a25b03bc1a7512b8e9222dc48d890c914f24d44535129878e0da4167512792362112892c7650ab604bc29d5123864e0b32890c325059d447e2d586c5088a12ea88ec4f70a06446e214801510de24843e35119926624d447f51178c6e1e5428e51158f721dca889c05d01da0aa403a50df8836437a888c4dd0836126a887c0fb024136f66de910f0cc219ac6e5510f9baa198c6e44dbd9b8637043338dbca21b1f043bb510b8676442641189211071218e4908862a20f21f4882c8f90ff9440e35591018e9a18d487fc78d11b243f648d892aa1f7137c24d50f981d607340fd50f78e561cd419190f589ce0332879c5a7098143c60e885e0a1df16e42fd48bf924222fa876c0fb0245080e2d384c483fb080c05d81fca1d72ddc1ed8cd2a1d315ec3bb50e781de0d52872c87721c7248444750e186461c3a86fc4dd0925178e11d863e8bbf178c06485dea1bb16bc3cd50db8b2a1df424186a721b3161486bc78d1166435649a8924a1a7084c16650d18efa1a9c241868ea19f245c46bc92911ad43363c68835120e24b2865c5a70f3516363be85c70b1a13543d050c98efa1654241858aa18f195485d50c58b22161a861c915218324d449950bf954e0f3c66850bda142420c3279046a177084c1928278a17316443be85b509f6161285bc6ad0b3612b23b7c74b0edd) (q (ReplayFast.packedGroup 6 0x4792969c1c5071604c2044c0d7006e12ac04452d18eda19e2967c6b90d3946d616c820923694ace3de92b285830c4410583b907160b02966c5710c114b2e2958136a59315140a052c786420d52962c0ef03f54b0e4408452a1c701ec18990e2a583169c25d52bfa2d2097295ed18704b94aee144922ea57300c403652b78f764ad6360872aa56715c4417c5d30c110b0641782c0a5631bd43d751f5840e47d48b4825aa5174a2c12f4845908a0dd2957c05f03b20332956c7bd0ba61eca955c1db027d4aa635d869ca54f005c8bc52a5a3fa1022922c05f24894a8e0ee840282db0ee40e0816ca3fb0d8c20550f583ba43d2113c209057e47f411352a1887212ea94fc0ff02454a7634e870ca53715b48a652998822114a94bc6eb01994a562938140a527010c20344ad911612b2948c25d251f004c22a528789ce4a1a946c30b0c8e1c5c37150f5865e43d2945d19f08b14a264288826a50f1eb493f5285870e45f2941c4ab010d475645d85848497084412541f38bde14ac0f991d50265442e18586470e2e442c12e52818a6a04da93fc32f0e1d49f61c08402a4f7105c23552798a4e49de320846aa37f0844127482fa37e20ba93ac40524e7100c19787aea4e3192c937c41108a949b60ec916e85ff0cbc3fd42fb85fe1e5c17d526b887618da8dac309236a0afa934c1a30135499e3d685e4a4cb1aec3cd52638f5a0cbc20552618ff245f290ec4cb11a1486e033916b22f9486619787ab0815481e3de90caa3ff1ef42e987aea3fb207441751ef81d601048bc51eb924e233c2fb51e9875e199c49751e1911a249a8dfd1bb245d46be0a6917ca35b096c8b287e100d546661309187a33e11528c0c76d075d45de3ee806a8fd701843f5515189b647a2037c05500dd44ee03b917684a30164128511d80b2461a862c779235d1406280911ca16f01f48ff47c980b61f2249ac1b92301219602c8864857b01ec15e4931899a47aa497c30d067924b618b921c81ef134c8cc402f81ee00ba495c779235924a603b91e0924b06e49034923837247ba490c4cb2431246e03b921a92271dfc8df490d8ef24542483c779227501ae02a806a80cf0154033406d80aa01b2349c77b0d251a3e3bd868e8d231dec348468d8ef61a32345c77b0d1516263be85888b0b1df42c246318e9a18c2319c74d0c6505b603c816c84b7016412d408980ee0222045c07701150afe03d82be82df01e40b7417180f205c222bc05b08ad115602d8454810b01dc042448780fa121a229c05b08a5116e02d845a88b3016c22c425f80b2097a131c05904c5097602c825c84c30164130413780ae04da099c057026504d602b81348263015c098448580fa1212043c077010d23f627590b686eb1d441ba45138e9e144a28bc74f0a2d14563a785148a231d3c28842c180f60b02244c07d09111e863bc87a087771dfc1dd458b8efa162a2c3c77d0b0d23ee3be90c4877f1dfc1df43bd8efe0ef2287c74f0a1d1e8e3bc87a28f4f1de43d346358e9a18d2316c74d0c5918be3a6862e80eb017c03a48f992362432470c91b11c122ae48d88aa9097246c42548d99236236247bc929124922264948888906724a4419401592260052473c91311cd213e489884e903b244c40e48d1924247f23e3c9210f8d220e49088f690db2484441485f90da217a424c86d109120de4368836901b21b440648cf91a2233a45dc8d1117522b646888ac91472344451488d91a22232405c8d1101523ce48388f291c7241c471488b920e222a46dc90711b51f2e49a87ca91db24d447648df926a237a435c86b11f923ae43588ea918f21ac46348b190d622c244cc86b1131231646288fa91d323144744853918a214a410c8c510410f5e47c83d6918723e446148af91f222ba428c8f910a1204e47c881290e3248c438481b9246206a3c6c9310f19249e497878c924b249c3c64911924a1e32487c92d0f192426495878c8e9324443a44861921e1d223e5c9090e910f5e43083d6802b1f2c00a47c78f8e00528f2c0d900aa4792917c059245d45f607c805722f9497e072803f22f1473e03091cea3bb1df48ee47a58ef21e92203c05d080d431e03090c684e30184138427980c209e213ac06104e909ce030827284ef018413b413f80be04fa0a2c05f0289051e02f81468287017c0a1414180be050285dc061217549763de879aa3cb4794033525b839a45be02f916e80df17d403752598f8a1e6a41ac907106906ae02f81cd027d06a60d587990351495e1ef86c905f949562ba8770a4a70c34928c0df066d4646362843b097520b68c8882ca49f47540f8524d8d9212ea8f9c60103f911ae031846aa2c307442f44869918a21a2412c31700b207048f9882522c12e4e1c3916c90cb0c5c0e083b922c20fd4412c82512262192414c5bf1725200e49088028f9f00543e78828a497009422651138086444a924cbcd248f0e9c4f35245839a0332921c0270899490627391b8a47f119c2a5523d863e0d5a91dc16503e9160e2c1857f21a91fc6071915c816f1fc405b5237894636f28bbd17701111fee27280cc8fdf03b406647eb80aa02dc02a87eb0fde248448987d90ff6019c91b8130a4731c64277523784f60e04138523590ee1f62919c5270bd148c68ea81f4a30f461c05b522f86224582916c5a321a948ae43c88859246) (ReplayFast.packedGroup 6 0x114aa38c6970cad4ba60dd92e8a8df0a0c19e546d861609425c9c15317251f263e4825ca8d70d8c16a5469840e519e18c825ca2ef45dc44952b18f764ac2a32c0c9017e0802a31c6fb0cad488e1959222a8c302fc05e87ad0e21517e20c8492a2e706ec8b9545d842a09c2a2dc29d0679516604d809f28af0f7486e41718b0205c2906c1c906364832a2ac1bf01f204daa29c057038e1fca399c31104c51cbe397878f0e6551460e28136a3830f8c0d791c125c5513e2e987bd0ad61822a26d3172875512e48788f30d15512647988b89433120434549c7938e28644c8810d15812866084810f1431271e4e38a7902162ffaa23c05f019951164ee866313b550ae04183d52855510e37787aea8831d543b7543f8af24532a1ec6170c5950ee2d4860ea873073c9c954378d4616e4a1b87470e821a2c8b187a0a86f16e4351835923c150d63a9876e8a171d1c2858632a2cf16648b354338f2e1e540d781ad008e027a9acc6ab0da2185c9ac868aa3c316442dc858491fb166c8f088fca8631b3c30c868aa85f0f8c3648099060150b62188443005150ae0cb91370a29492e00b924aa853012c051542786621c8295fd2bf00d550961c29012a847226c453853aa8431d8c30c90d4a7e716643a783e91e9d3f6e35393f29e9718543a690d49e8f3f6c7a5849f1e8d3f6e25184a51fb5507e7e98387208d50769ca85f88ae715cc3b8541ba1821e8aa0cc3e90db9505e21294158e92504e451850ea823228c3a4540f8d7e1e6aa06c4832171502e2d784c0a8130cc417554078d9a1e8a423c8db108d50162d2856b0a3d500e7b882e1205950063c6880d03294ffe17082d91ec13d567aa82dd20394ff630b862ea7f7120c2c253f98ac24fde27b8510a7eb13d42ab8510a7e7185c15d84830d214fc6479885aa7df243c46d862ca7db23cc34652ef89a24bba9f5c2bb27d34c7c34653cda3561e8a7a7c77f079a4f320c0c1811e9d4f9e27b85b921b53d467c981891ed906060c08f8703123d427a7cf4f1fcd4f962e9860ca7c716e42c353e19fd640040c18f6ca3bf00b48f691df12351f5e3eb8510a7bf13dc9eed32712114f6e9a7850ea7b31ba43984f818e961dbc48b88d711ee1d0c3174f4f9f02063c7a741818302060c79653d7864a084c13953d5a2d604c29e9c31f041a0a8c13953d18e7e1d1c29c53cf8ef21aa436d88f7126e4ee29e6c6a90576244442a83baa79742e42ac85b5279322d49e3c8cb0bf14f1603d83090fe548ae268841508b648ac24453c38c02179a9e0c64f08b14efe07c9188a77b0c5c0e4887aa77717b42e753b98eb61e8a9dbc0ef276b073c06653b381de4ec60e880cca75f0c74178820f05994eb69d68f0b051240fa9d6c29d05060a6c78253ab8d564dca499c93312294ea622f8028a27316a42b59138a74f185c31953a58e421f5448e53a3913e23c2970d2e108a5055679b81551e3d47268e48586a7431a7c35d8492a73f039c79a52eb89964bac22c51b58d0e46d29cec04d024d4e6e32a8278a7331a1c24353978642100a042d1df01094e564678926a7270c9c06653918d761a6a9c7c0f501f23c828c4c05723114e362e98404a717024418051db86120cdc41691da857f0c2410482d9057d4e2626c864508a94e1e38c833ca70b074c0808146a70707541e1832708054e061e19122a6ff0c7c153835286b322ec49e88b911e61b44345873f0f410be617c80e9013d0d461ac80bd06a11b7615d86d120b9171e2e386dd0f414df62d7809903654dee27390e0a6f3127c2fb53778f164dc42df889b21821e829bac4eb1b5d44f63c5855322793f0e1c28fc2a6e71854317537189ea154c288536f8ca64db646f88d4a6cf18543e5516789ea4d9a3c2c7890f0a1e0c30a9166a6d717e49b4c8cf12794d9e2a987a50a224d9644f8938a6c719bc3b753618b4a1472095c7bf0ee50496095801702494d7e36887a2a6bb23cc99c535b8d6e1e6a9acc62d26af236447853558f7e1e6a9a9c6bf0e694d4648787d50e494d3e4518926a69b16e42c885f8a697227446b862d0e8e143a99cc6a326714d2604c84c4a68f1114291468f922223b434753458f861e6a9a1c7c30c254d06487933f91e61a4299ec5770a394cee222863ca6731b443475337913e216299ac80b124d4cce44e85bf2663232c2fb5117887e445a997c7970f261caa996c5b90b114cae27b9329916e4c9e44f8510a64b21c4448532389d61ab425753218236148a98fc8ed12214c762af850f083e131298dc07d00f61a8c34752258686489298cc3db0f354bf62c992fca62f07e40fb80cca62b0cbc3855313821e0652988c5770c114c3e165869aa61b22ec2c4530b922221541df51cda39a1dba980c07d00ee4c02984c11d06fd4c1e34893058ede4c0e48c88f0a60313ac25752ff8c2e1a4297ec4f70b15470e19383c323854bee02c887f2342459443d800b04b94be603e84d511a14bde07380cca5eb194c4718860a5e70ee41fa52f1892e126c20c82028fcf1f9c43c52ef882a4bb622a92eba46a01aa07bc0570a6a03dc8838136a5d30c341f752e78066036c14f806aa5cb0c343f9886907dd4b8e2d481b2a5c348d48f652df807e027296ec10103554b6e0e9810102e94b6636484c2a5af1c5432286e28c230e14098460b8c221e4430552d5820a0d740ba51e58376))) (q (ReplayFast.packedGroup 6 0x19acaaf557faa5e380c98f8e069d871d44761557d9aea3584550810f22ce351aabdcd3b1b063594552810f22ce352aabccc350da230c2abbcc410f4a303aabac8f32ae724ec3d1530797c22fa45f38bdb0c2e19ac3ab93068487090c31e531f8ef24c7aab8c7512aad3b063a88e011d8233b2ab7c8f911e155b63a5874f180955ae36993b8aad3072c0665535aace4d76a9a877b2a5e243c73c935d1cf95596ab2956787a62a7aab2cd610ea254baab1c43d00514d063bd9340aac315443ba555f8ef223dc48b9434aa471e34487885f11e6548aaaed303288154c6a98877b0f725524a97890f1c0e4d74701555ba6ae18baaacc3a51649555ea97877b1aea35c498fd3390d464c7aaaac3d31549554e48b876eaaa307ac4fe554f979a0f3c538554d8e9e2f94aa5d52f17c155265ec83d31531551e5ff8c012a8b1d34a9755439ae655061cd8c5caa7f54dc3558ae4aa7b13d497a4a138ab2284a760c6ab1d8154ee3518d70aa7310f426255378d461a9457355358d461a9473c55339a763b0e3bd8ec31a6d54c635186a51c0529ce5ff8a73179e3004a8f874d0d4a185c1e79340aa5f1dec761c6a51d854c2e1e58ec09d87185c9a04ec18efe4c2a75fc10f28023b0c76085f11d7d54b61e583d3151950063a783d3021e5002a95cd812a530e6c63055279d5a1aac74c552586521c32a91c6910c2e0efc5e8552197ca1a945f0551f8efe1dec5e9551d8abe154c608468f8ef61a3aa8dc7790ef63102a8cc4f52841545e2af856113955456a8a8c2f0d4630c2a8ac6ab0d4a30f2a15c5a1285547062d491c083e706f40f950e38382438a037c0dd00dd544e06e94cea98f1384a6351e582c247929b7c66126dd527e3ad949e80d30374034546f861a51ba5c9c2891725516e186945a9eab4ffc7aa538781c64e1a9dec05927794dde3ae9376a77713349dd52eb81ba4baa07bc1c701ed4bce18992f2a5af136496b510b850e442aa6cc6a529b1451e1e79146a8ef1664a3b5475863e51d29fcc59327f150de368943682e3070c0b852cb838e4b2a1acc6a306b14f0626c93c0a507035c94153b786424eda9e1c1d127854f963de93e48c230714308532d8b224cb2980c6ad260154463e1873492631b0439a42bd86260af2497c0e11261056606f892e805f05640174929805a24a2877c59121dd4cf62d2933ca9931324a6454bf83ae52faa87c1d702ed4d262d79348aa1b07340a053a78d4a4e9a911c1d9244550c63519430a6ff03b49bf53ab8cc24eaa9cdc32d2735498e0ee9262a6e316649b8550b8d7e18e248dc0d1123543a63e090e88ae71f042b954438f76510a869c32521a5540e36186b70d82542c05f9502aa171adc3608496aa13106429155078c9e1f22a82c7470b15540e411809f003600fc24a84dd08f1540626f8496a9ff13ac2fb54fd8f1e1ebaa7dc7510efe0f2c48754f9821a4fd2a7bc75d0f4153d62b6851ca9e70c7c13b54f18046005c126526981ce49a2a77c6ab0c594bb6976825ea9db1ae431c53a1a7421a6aa75c14d292553a68b591ec920b0a8c48254e78822115aa72c4e106521a5c38547c9a5da1f22a71c20704fa096a933c4e703ba499a399c20b0e6553861e589bea9bf1ef43d954dd99860f3c54c54db879e2a6a557c593155d341633586671a09536621293a69fd73faca6c86ad0d5636faa6ccfeb1d2e1ac46e74feb8d461a9c3528dc0955f16842cf8aae9ea33d447f554d78b4a147aa6ac7610eae1d747554a15942a164c2cf8a08942b28542cb898aa9a703bc3054dc78d564eac31786171b8d0bde07482f706a9534607683569b9738342128dca810b00b404254cf8bea13c2927c14f01f2060c069924ea99b081c18b825aa5bf039496f50ed808243b2a65c0d7099e44ea8a3c597228d430e3a990c30f415326209849f0909531e34b849aa243084c890408581a2021403354c582c2036403354c3807a18a4215524f8372493c30854c18f5e1022a5fc4df0bc952f635d848f0d3152ee1a786c306ad52e607781fb04020d3c1ab949d8b520f8c3e1949ca96f07642054709841a09e2383c70701961c229b7c61527561b4c9b7481b861a038c3fbc71d0fed00e6147803910360cdaa5ac5570ab615746fd54b38d6218b2a33c64f28cd52c62d781b2a95f16ac29154ad8b2613dc2875395a72a17f2a55c381270552a63dd879aa94f071ca52c5350265068e0d1879aa94716b428f54a18c960a1c18580df25f6116c006801328d9248e1c58922a93f1b4c32851f5841609428cec311233920ee13f91f49037206c41d549d8d861e6aa4dc03522753c660a881b903e93b7e78c84a51dbd4fde2c993f6a9331f2c48a54978c2e1a9431754958c2a18b2a49c317243d52460dc8f1ea91f1fe409853478b564d1aa46c7530f414d263649348a77f06fc9df548b84461acc31a547fa22a51fa976c013000a4bb2a44c6bf0c6d521e2c890c4810f1f9c043548589ea143aa41c06300be152a774c1571dd13b860a78ee09dc73ba40a58ee29ef305840ae81531ef1520613187fd026d51fe06180c100c2017c1ca836308114df61f1937ca8f351e489250dd87c24372a3ec6c7048218f2a3dc06300c2196aa3cc8a7119151de08693708453081c43c887f10364594474822904be0e6c33b5475854e51ce8bc801904e101a63ef887d00d2) (q (ReplayFast.packedGroup 6 0x28fa982c41f0c6d44ce369866712193b0e1cd8c6295e31a8c4849341224e227c3a38ae186ea145410c841f0c792b7685c913326e12b5e366865695a7195c5f14a3faa6254cc88882b709023b0c51f8ae115e21d4498295d90ea21dec56e8ad32b822a7456b8aa0a60b1d44ac18de187a62aa2578d56d2b422fac99c88f117d21d4c5784af98cd61c82578c77b17c22f7430b84f711f12b865f38aa715bb0f4cab84a3f947e35fc5f28d3b2aaa2b746b795550ea21aac3358d832abe158c5004add8ea2169ca938eb11cda2bcc3bc84f7021e2424488889f2262144428a85850aa2107c2e28e430a9a131430581cd012207ea569d52f263e2baa55ec4e10e1929f62a88546947f29f43a88a3f15a655fc1e98abd157d2b4e3bd875115a64d741e98ae115be2b6456e8acd15af4ce43a9861709ee55ba569c75115a61a8c5788af90abe2b5ca1b84f715d6185ca97869111e2311644f83710a212b5e56b8acf26721d4c335930495f32b54a1b8afa95e31dec3a883d3021e560c9a089090abe1d1c9934ad395e22be45698ae695e31d441e9810f2b0654bc2af8e9f2656397251fc751147e38446fb8e151c262b1470083d30d5619acaaf85510ab2151c6f04a3f8ea22bc47458e891cee2b6c74386ab0cd60f4caaf8563147d2bc65788c4515a22bd457993a315c931163a883d3021e3114aa5855f2af21df49ef55799cde560472d554b9d6239b4a8ac7792ba1311635595271cb630f474d4af19d5e39ac5788ead187b56dc27b855f265129f6ab69515187a55e453e8bfb17fb2ff46034a7d94fa308c6158c2914ee552c2b189c494fb3114a9b855f2b32552c53e8a7eab33305ca1b8c34aa97185c335869111e223d448c889f117650d43b78c210e824bf40c58510aa6f307ca1b8c46988b30746228c31267f4cfcadb4c3d988230fc6178c3d1836309c60093a38ea6157c33595ae9d870f6c90382b709024e8caa595652a6e55247615537ab3254dc5538aa9153a2a842af84f70c2e19ac34888f111b2227c31783730a21568e3a8952f154156663a883d32a5e043c3bd8d710d4624249a0889f0e8e14442af8d72aa9734ecaaa8aa51aca043c3a88d7f1b0235646b7855f0efa13dc35593dca74712045ef95152b422f94538956d2a962fa45f08bdd2b32157c30b84f703161a449d18510aa7f54ac5f25531aa664444ae680c5017e122c3b995310876568aa98c7912ac60b1c15b9531098a025cada5535a66a065aa98c7c10902107ca9f95cb0ea254d4a9895d52b8a2b4c5738e5d021e5772aeac7510ef65704a978e9f15d6398435195d4aa7f2f9469d95550ea2107caed87792a7e39dc56d8e512bae3a1aa9fc41f2aaa54fcaed55df8c2a198435593eeaa7f577c6ac87790ea256dc27b88b71176227c4938515021e54faaefce6b15e25776adb84f722661452aedc7511d5e39bc57a8e9b0efa575a995d32b2b6d568ead182370c7d5766aa4957eaa6b1d44a9a55d78d56575608784f72ba74d3c28a55d1a1ae56daad1c4790c7e010cad155b98eb61b4c3d04bfd980650dc5fe4ad38ea21a9430b952f0d220f4c47a95b915a5570eae18e10ab9b54ccae68772ab9f15d42a355cd8f22126c20c84c501224444ab195250936106400d82f505e6195cad182ad06c642eaae5cbdf17d62f9ca1b8bdcab930acc17882b0ab8f35fc3698d76ab8b50dc98f83d31539570e3698e0895e32bc40878e10ab830f4c5554a7d94ea50dc53e55bf862e2e4a55ecabd159650dc56355bd8da21b6c7404e0b8da21b6c7054ddb8b7216fc6ed55a9804a153c1b1813e98731b4436d8c38aac71ee4ad45533aa661384ab195bb8f221caa897cd651b0234ec6c1912f1ab156be3b784f72b5d56e645d95b789ee4782897c4f723c2157c8979434ab6b0dac014556389c2122c0629562ab671f0c39555638e5e0dacab155b189ee4bf4899850eaac70bcc26282c72ac538ae2e28e2aab5b043c0868988aa6756b4a9955a7ab4e3a22ad6c49b08320d241a5801b2222568e8bc8478aa67126c20c86372a660bd4ad155a987821ecaad3c5b91cd9550e1fe959aaa670f6c163849b2b4e00841619111056e12041828091096e0334ad5953303c20734a35854f2a8654acad49564aa872f7c5ee8be927962f6aa99c48109360084012801b02520f6cad38305096e0b0c04880cd2b560adcaa183fd07ee54cc15b95acab5f44bc8f05543858e0b0c15b946b2b3656b4a99d52b0ea25594aa195492a65550e3bd87512a862a745548aab154213dc3a9861722564782aa1c75107a654bcaa155adaada2f945ee8a7117c22f7c5f595990b7254bc0c2818b1f1156ae1ed9344ab531d44ad4952f07a62a7455493cb153556a66aa8d732796351a90bc0e3242d569e3df8734ab4b44c446455a38936106426287910e695686aa49546ab335484acc8bd8916735845508d751a6e22cc6aa559f8f86183aacecaa51aca360c69d8d5911674cb44599312ab371eec3d9559997ba2f8497e933f8c2e4cfc45c4d059a0a3342983d515260d565e1e583be8f6b1eec3da5595aade1a4aac9c6cf1c1d1a4e30c86db0d25564630c87caab1f23e447886908cff19fc3d0558d841e18f2abcd5152af1562ea1a876f0eae304aabcd52f2af21a3aac4c20f0c71561e2bd8608ab0b1b444865583aa5e3a8498f8e9cab03) (ReplayFast.packedGroup 6 0x4c1c603868f2ace0f4c5508a9b153a381ca2490b88d1f1d44aa2953b0d1e1b345789540980f301ca84552791b24e9a998d3312a4315dca9055238eba171486255218b56147430584190936547e05f80c903f54cc694d8481287e4cc46c0550997d21d446c286a31bc24d02a82c02902425422a60d55115414f2e2d58447012e131299fc5ab0872131417980971cb2009424d84e10e5d4cc66ac8aa51aca28046a581eb27954c8636885c521854c7eaaa8be4a5ff05dc05f8025093538762df8e1ca4b7005c00d81770192126a760c5ab088e4c8272cc5ab087204842914bfd819204fa349c10f15b9031634985af07c602640628bfd1cb205f476081b0a3b30f2c6614ae18ef61d3c4849127113e2b828e8c3cb19a13b069ce8127060a00648ec4e598046009416a80cb09352ff606380c917f937fe45a93309a230e9458e4cf3874a2caa602c3cb19a9216e5ee8d1117d50f1600d824c818b1a4c42d8c05018a0f14618c3a713e92fee1cd8c54878b03145fd885b056e12041e28c1d1bfe1f0499c8a73874e281a3e0c3a714050f160628bfb10b60f8c15b8481078a2bc49038a73058637fc703954085870e6c62c40c597f60f8c2d78481018a0b0c69e8d3f1a6635043e094371a690b0e06295631a7d03165fd83e3056e12041618a73018a481c6ae8dff1b124ce46c242c397f6216c3a882c322220adc2408c31157a33cc6ff8e592672555c6b8878925fd39666c386a323a133ce6ad8d551abe396433086571aad30c615b84812ac635746ff8d850d461a44603c6171ae52fee42d8bfb17a70e9c5004a7387c60b1c04c8bd2818b16bc1f182c7013200843e08a72804300840624bfb980e356469d83e30b5e44442408bfb1aca36043e0c7c10f352fee27b8d830b7256dc45b88b5113e232c5fd8d810aa6573c6a54c07aac63602602c69310b60b1c161809907c616bc88882b7090230046798d01180a301c6188ec1263e34dc04c83e30b5e0adc35286170d2223d445d925b2b6634d292dd32d217205a469881b1035e51ac92d854ea63f12046ff8e07263b0e9c4fe4ec19a8212046ff8ec10f12474634886171ae93b063a8952f1ae930c61f185af26aa34fc2408dff1862381e35292fe98630f8c2d793551ae5301e6038c1d874e27e2603c3e30b5e4d546ae4c058d2616bc1f1809919e6356469d8d012b6602642408c039806360c51f8d6498070f8c2d793551b012fee2fc851103c2041c9be4aeb988654dc615485b958a216a539caeb2691216e5398789056e120442d8e0717ca2fec60e8c311bfe2ffc6018c071d823012618c6910c2e30d499c8c30983b305c60f8c1d18423b063358e5897f70f8c2d784810f361f045fd8bdd1bfe1a4430b8c232b3230c26ffc4f701320f8c2d784811bfd396668693589c0f29cc3c483e3056e1204ab18be517ba481c5ec80991c0e13dc5f085af0c2e1a44478889f263a2f7a703c4f701320f8c2d78c330c2e1a446ffc8f111ea227c45d92fd02d206c408385151a1b107c9a443c581320f8c2d784e10936009400d83c5024e06c242dca730f1202641f185af056e33cc5f28d0117b256cc1f185af26aa02642408bdd09ee343442d8d11947e2f7a42dc5af186a30b430b869110b623c2686cc33188e4cfc6154d0784da1972680c4e1093610649a44cf3ab364ac41e1849b0362009400d8126980316bc1f1879b01321f0c5e9d349086a2bac062c0c5093529ce5628a7295e30fe43db4aeb8b5e10d4224849b005202fc0648173040206ba562c43b269129ce15b84812a9a551a51fc4f70b5e56dc45b885b913e4c7239dc7bd0f5d1a4e51f86930e7354b4aa74693947e29cc349873b10b61d4490a91d322220adc24087390cbe2a9c351868f0d9e2a8a39cc77b0ea22b1435187390d1e05ac367865f19992b16668816b077e217445d92fd1a79216e3a8921523a6444415b848110b634cc54e877b0ea2043c5788d5a90b754bc72e86a30d1e1b3c32f8e588e7728fc5398d59154a1a4c39d9111056e12045e9885b02d60efc42e88bb25fa3b04708485b8efa1d4468a8d1119da341c27b810f0d562424488889f2262144428a95b70b0a154420f8d010b8a33cc23b854d21f2182a39dcaa5180248548e99111056e120439d816b077e217445d92fd1c222f4c760473b9a2233b468984f7021e1cec28888a3123e4cac32f8d0c8e77157c2aa8d0123fe33ca349c751242a474c88882b709022f4c39d8ac52a5e35545758ceb1c0e2b040b583bf10b623cc349865d1bfd2bae5e9873b158a120415b87512a5e355490a91d3222213dc8e88aeb263e197457151d189020adc3a8952f2982332a562c73b056e12046ac950519da3854562816b077e217440588bb265a37dc2d3959f03c247440c955059ab20adc5528481199e53060b592fd274744d41df535d8a2a1ed645188dc8e7748543dd87b5064e0b54013849b0192530239cd35d0e721cec34894490b154d76488934122625412539ca3f14e62f4eac482d501962f4624d8a79883218da539c2b7090229cca90874f2a3e24448988bd32a5e548c5e88c1702d629e25e9cbd3183629ec0b592fca42713843954c018f721ecc3d7832724252ff616a802709352fee5fd8bfd1801311627b855f2b6e311445b532b8cce5102993c8f307ce55ca98fc77b0c321d6caca4a3fa4d6)))) (q (q (ReplayFast.packedGroup 6 0x1efc6c441778b4205fc0c683c503160f4c087954102ee138424d8a79243105de88885a10316043c1e9818d02fe0f14aa08481243229e424d80cb017e032490986570f221e4c3e18ae102ee1aa4aab85512bc905de0bf81ff021e2dc436d8177059e55920bbc17f0032008c094809b02ee3e12570c5a102fe2de43548ae1056e55961b58c18aa831dec3a786a51212449cad093e7874e26a2934c6a916dd48661b19540a3fb05a497e8d54831b125c24c80cb004e00948fe82cf09c20324065817f031947f624c8025004e125c27080c90196062c0bf802107b6306415b91fd0e5612043e187bf269e0f4c2d0954502fe1d3c6e18d891cbe4f9cab251fd89020f4c2d0817f092e126401280c901960f6c60c82b72a8a10648fe87c328020d24178863d074a2c828fec4810c6e0f4c2d082b72a8a05fc90c855f2ac930962d3849b25e21e6c30789c7803649a247ac5a70c11062e3bd85a102fe1d3c24089c70d4a062c1e2959528962444366913117d62f74adb872b0f862f7a0c5c17f0902125c24c80cb017e032427080250036106404e812903160adc0c6d32f1831062e2d08e072a8a23d45ee88bb25fa2f5c0c5818d084a3cba60cc17723f9271e3bd85a102fe1d3c88884812be60f14aca95f51212244444f913111da271c53c849b09c2484c32b87c317d6567460c95b71849271e2d0817f182e30d427b95b71846169c3e186090aa2271c28855f58d522d02af9c499004a009c010934f17c147f68fe83c6abe31b3439755ef8a6a3ce2af6c8d926e551d60769474961b1dec5864abf8b42546c55f558791d221faaa6d54d11b930de2df87a097931e543c79586961b167ca97425787362d3a124c599150d087e61b8bc9168e30bc39a834d04922c34a79821f0cca095c80a55eb869a1cd2af4d44b17c12d1635286a91689579e473887a8223044439a51e7a3ce1cd2aabc7790e9e1e3449388491146555aaf2c43b098a1f4c23f55e3818e07ea9edc74f27b557563a795d5124d57861e88a66abbb166454f55db869a0332aecc0e90e5d575e3df8d80abab228ca7c55cd8e9e1204ae255cb869a0d140665555aaaa2faaae2d5af289557061708e06811b0234a9c55af8d9a1caaad5c55108e954be21286a70e9e249c484952f111a236425882e129b1568e48788f32b3956861118374aafb1a94abe559d8c321b6c345559b8d521a9c5a155998f7e1caaa03d4070e5556561ea8b40903b2074112558987a22d9aac1c8d929b1560627080ccaaff55fc35986b1170555fe5d686b51b7d55f635486a717012afe5a383d5157d55ee3df9212aaf31e34041880d032d2afe3a78b47185e2fc435a84250106249c44684b0956334d42ce8a98955b2ac4abc8aad0b362afaabcc59d0b463632558c59f0b3216845585571955e55c2ab9cac90b46365aab8cd1d0b462a625fdcd3f17f62f62ab7c21904420bf41a48b28aacf1a9c3528d24aac70e9458f55578a2e107c1ba82190c7d555636d8be2aaa31a9c3528dc2aa9f52cc8679434aa9b228c28b55498736319aaa3c39b18a5550e5e1839f160d54ee012934eaa670ad47c5d2df06093e167c28f8b03063cf2570c74f07a6043c9a0874715c150062708730a69f50b431b525b87f21eca912c7791b0548666928d6f0ea21dec3539341124e1d1c4518511021e568a75fc3490e6937ce9a7851697a316fca0e48b38836137424a43c5878a22cc259863691670f1490c80c917a112de8d3863e878b031401083db11661e4425b830106060d0c1a48df31d7e47f4064849b04220f1275fc3c706d2496c1264df387b61ecc1fe92b1244922cead583db26aa031488884812432550c459954917b21d4469d877b28023afc6f38df31bf637f46ee86170d4a1d4c27d90d49d7f1d4475f5401a80254c60ec854ea8030f1c0e9854e9d7f1dec6998d371a8254ec2dc86a507ce249c1e388bb02d21622459c0c507b64864a9980c909361064262807f004a006c09480272a864d5488884810e9e551caa6940111663afc1f381d90a9e54c2a99c1cb039e0f1a459c3db26aa550c262807f11653afea0083db078e05a475f48b3a8021dec1ed88b302d20f1c1f381d90a9e54cc352957caa671d3c493891111764304a9995b70f4a350aa99cd5f21723542a00d5332acd3afe459877b1ac2500454f48b38e9e3afc45986cd28955536062931f2a864444aa683e703b2153cabd554d87b6550c064849b083212041e38169098a01fcace5547a4320f6caa1951b26aa12045f28bdf0e9e2f8430b8be917ba2fac3a984f7225656da90cc3db018a551c1e38363263248643dd840b06861cbaaa3c36b02ed54ee6998d371a8234fc2dc86a50ea64312a00c6a5280154c66a98d451ac235ac2e2875d2a6154ce1e995c11552311454e4ebf8ef61d3c3978349049a0c0c03f88b30d4a249c75f88bb25fa2a72a98c6a5218954863bd86170d4a4e2e87f862ea44b48949c5832f0e61512e3bd86170d4a512a9c5d22527160332163c2c718014bfe05d92feaa1310e49a442f5a79600842d583db058e0bd404c93310d1e4d2299fc3a713f54cc628e851f08320454014468f8832146c014817303610bd617a868ea60f50c4981932a85eb16ac22284c505ea18fa347d5210d1d301e2e285848d1f4cc494d85ab07b61e6c15b8481267e50fc3e2914d0aa2) (q (ReplayFast.packedGroup 6 0x5dc09480c50c4a29e424d84e10e56189453c84991806360c5528d592bae35942408a3f096a18da312c4810c4930bead787a08c4b300c6b78d831ab22f946b286250c4f1acc5b946258ef21d3c6178bb907a2552a062c177180603140bb8c031ade189c3124c038b2616647284627890205dc0948aa50132300c6ac46258902125c24c84e1004e006c20c8d591aca360c5f287790b7244bc3978349049a18946178d808c4b189431390349b4b1ac421293da9a23041c1ba4177825605da680ca792af6126a679c5b920710b1e3df9319058e0f162c785af07890b1e3df8a7e82ef05dc3e189c7058d30066008acc988b0f445b54b97972e29862c9859f1b5d0b1e16381770f862984600c5a72b3e3004612c49b25e2006c073945894c32b340bb42c782ee1f0c0948481058e2b342d386090aa21cac36684e125e202641e287870b262b3c56a86170ea61a2c478891926c629841a4951098031384ad94b098b26167c6904acd8f8629fe9098496858f0b1c2c98d5e858f05dc16387c314fe0f14680872a94ff1f0c24b9401069233cc6c4467f83c2182a163c7c3025229fc2d4931882ef05dc163911114f2126c2708657159a19fc53ec5930b32354a33fc4810cfe35746b495b70b7222ec49e89571af519fe2408b090ef61d3c33f8b6d07a21aa448788f32b3a358a33fc77b0e9e19fc5b583d10d52243c4798a7c96132f745ef95b70b722c2445d8c3b127a255a584d5b70b7222ec49e955529192b3653c849b2222138432b8beb1b122ecc3bd874f1abe13dc5668b791afa0f4430c875521a92b363548b78858f0b1c0bb49578db61d6c3d042c787b604a458480c50b26303c56682c70132255c60040c580420312584c0210b32031253ed59d1aad03160628a7c95c313dc9ed40c5818a0f1253ec499004e54ea062c3db1802031404c895784620c0a3a4c425269519fe27b87530ef61d3cadb85b9185e22ec49e867f0e91171e1e88ae082ef05dc3bd81290e9e120461285c712ae164c5848b771ad20f4453e4b0989ee164c3bd874f0ea62c243528617185e30f65b68c3387a24352617c5930e9e56dc62290d69613164c3bd874f1ac22dbcadb8c450d52435a4abc77b0e9e2dac6ae8d531aaa0f4435482230ea6166430b95411212236428590d48b8f2c245ee8b4117c22fa44ad895717be1d4cadb85b90abe30f445c88bb116a23cc49e88cb1c0e171c8a285f90bee0ae40ad80e122e530965d98beb16f235d46c483d12a8204345034b0d87a22c325d1d2a522512e5e3bd8b791aea34bc1e8952e90b70f14062942e82ef2e5c0bb885b174635a41ed84810b320f140628099060608646b98d5d184a56da5d1cba3185e164c6a94c2f97460f14062942f0692558a5d1c4810b320f140628099285e28fc1a48d1090b70f6c8888481092e1264270841910b635a46b98d5d2b6e22dc45c88d911e6381c15b8d2d2ade536242dcc0f07b6216c6a984f71ac22e8c691485b8ef61d3c2af885b188a56dc45d9567124d216e6aa86171a421094aa7866f0e5e0d2458e4177972e0f6c240817716120f14062885b013230cc60f8c2b060656dc10c8c25916e236468693a69613164c2cc8c1490b712041e2809910b505de1ed91110902125c24c84e10832303c5848c3317ea307c61584f702ee15442a3951c981f164c2cf85991b492c261ed8b0918462fbc60a84f7174756ac0bb4b098abe2f8430b8b0909ee05dc5eb4b0997da1094aa7866f0e5e0d245844b9797d62e5c5d98ba31b112ece2c985991cad2e8e1e280c5285e0d246794b97890236241ed8d6b1aea157c2cc8d5f1a5e13dc0bbc6a5084a143c45088db111623cca6c84b11c0e086403f82b7060504a60bb812914f2126c27095990902484c3e18d8317ca36046b2810f0b4230f46ac4189a26256da094c17f02ee4c7c09481891b061de408785a11ade2dcc55fc74f0d662116111884483ff55ec0ff8496831305fc98f85a10e9e120460d951b188230bc5a38abf09ee1acc48891312b6e161461385c50f86169c9668c0e825316840bf8021078a12640138025269e05fc1ed85a1078a12640128497019603242708c1902ee4c7c00d8129083212045cb87790312043c1e08d6f1a5210947ce8f9b0f3e3e420c4c5a10e9e306c5f88c2f09ee1ac421289091222243c44f91311116145497e818909612e5e2d0874f1cde3a6c6208dd30efa13dc08786b1084a574a4e3ca792426126a0ffc5a7138e567a0c6cb59173604bc4dd418b82d20f1a0bbc5a102fe06341e2818b07a61dec3a79111090205dc0ff8a7909361384abd92130cae1f0c6c48b770d52244489888ed2b3a3a0cadb8e6683ff05dc2d0817f031a0f140c583d3021e1d3c24081ff172e1f0c2d386092b3e15444e395c50ef61d3c5d88e5f0d524f7a4e3c5a72af64d5424d89c725e12e5e1e9810f0b421d3c2408ba32b8a1dec3a7848117662e5c35489091222227c476872b0d9a1a2c3a385110aa245025cbcb9d174a2b7492a8b9697470f4c087877b0b421d3c3df8bb30d4a24244889127226256845d195b717552ece3bd874f1cf62ec472f8a7d8d5257420ffc1770b4205fc0c683c503160f4c08781ff17663a8453e957b18492ece1e985a12b992b86111952094fb1dec3a79111090239845d98e7d09ee1aa456e89091c72227c53e851083ff) (ReplayFast.packedGroup 6 0x3140ff82f50ea216ac3bd83c51ae61a9430b84b51212369c1118b76896b35742c88d68878b0da453c42f587a22dda118c0c50d8207fc3bd84811a0208c435283c507b60bd46f08d010ea224448988d5d1ad236242dc91e1265a1d040b4921321890f162408d01157e1d44a2586cd00420d8c25a84470832126c1b483c4896b16ac3608523098a011c8ab809b017a4bfc074840b0e621e4c8944301808e03a404d423183fe340406286c1096a0bd46b983db0b560c0429186c1098a4f2c01084b705fa08c41e2849b004a048253ac5c50b7238c2180c445060112d606281ff169a35ca0ffc4b5092e4ac40ff468f97de165460a41ff896a126420c84970192032c0628ba31f0a12d40ff849709c244442408beb17ba2b4c35281770b722f7a0ffc1ff1f0a12d424c841917c21b0c31b41ff9f0a12d424c801b004a009c24b84e10196008488880c509022f241678be10d1e16b4998855117d607fc569468f8192032c60c44b59f0a1d2c3bd80c509021b042d58c25096a1eeca2b9319138e2b3453a8b45122244c4ae28c17184642e494d8c0c896b0da406285ab0d82008425a93cb1cb2026434784c49cb3031401086c1096a4f2c1e2849b004a3962760c6c114ef111431b44b5818a3e142d586c1004229dc53c8be117d63b04998855109693b062d591fc896b12040ff87530c2e29e45a285ab00423b045f19327096a1a3a993c3dd0b561b048888481098a148c0cd86570d9a1bcc3459327225147f604a8447098929e62d586c10042111453c84c5093602541e24a77818a3e14612874b09022d345668a7517c2512c36680c5004247f42238419078a126a53aca7514ee165c60a4a758b22167453a4e579cae16442cd8dae9b630e6c1d389ce974716943e1959f1b62148c0cc83dd0f361b0c5d14e579b76165472b5459a826348c2ca8d52a8271644a00c59b1a414f7e867876ea6c71b3432e82a70e5d4c7e1118da6984b16ac36087c328ae3092934cd550b22358292dca9d0b222a7a347c3dd0d1e4cc28e6c74b2399309698c8c24a43305a4909c3e7078d47f62d586c1098a148c02395d90135458e23c87d3098936c606485a51b6144be361934e983330643cc9504a2571714714430187b61b0420c84b509360c0418180cb01920d24a788c18a06f0e941d3899aa06b165c2ce8d52984b16ac36087c32b3e30940648db0969b16ac36089c7088a29e43c984c50936032c05f80c9169a026c00b8c18a06724246d3d12711b20dd46d38632a06335ec3bd95a31b1134066808d68a02f08bc31c4dcd8ea61d546e64f9d8d4a1aa45344f9b8d4a49a27c2c39b074e0d8c4e74f5987422f0a6d8c0bf03f6567a6d3c41f020e148a680c59d155131f663e8ab90b362b7a63ec5a30b3a36e2600cc010b3616745594c35986a348c2d18a9e986b166c2ce8a96980336c42d18ad897ef01342914bc98d7e29e25cbc6db2b3a458c9dc40c5825603125becdf10b2a36625a6d58d059d2c2663e859118fd1a4e2558f58843f16e40bb40c5818a087c6188d3e878b122cada42c786920c1210fc0c517b107fe352959d0cc655720bbd59d22c6255a062c0c50f76271c0bb80c50f76496ca2180212222120416387b3256207fc1fd83fd0936125c06695a90d820f14a2b821f1aca35646a58693154929ee35988f6858f05dc06287bb24b654fa0ffd2b1092e1b041e281fe82ef05dc06287bb058e1b042d383c52b3e29ec6124af5a826237256dc4f709ea3892568c7bb0e55271e35f89c682ef05dc35f80c50f76271a0bbc0c50f76444424082c70d820f143d992b128ae1ebc1fe849b0d9a56a45688abf14fe1d3ca258aa1021e05da568c7bb0f5e1b3453f874f090257a4566d59514e12afe1e995e094ff1684aee43c58d821eec1e2931894f71b043dd9212941344ac85c42c7818a4ac424b41779ac2351c56e8d54818b03140bb8bc9058d216e2c9859f1b4d0b1e062878f0d82125c3ca81770d86032c24c8027059e006c35f80250192540c3cb86a109020b1c5f28d83183218242a88d6f0ef21d3c6ac81270b2606c40b495b125fa109445d8b8307a2249a163c0c50d822c2442d80c50d421e3c3ca87970d86540c3608177092e18242a880cb0932009c167801b004a03242408a7b0ef61d3c60c8127036205a416383d1161a249c55f88bb021a4bf450442c7858e56c42128b64858f0b1c5be4a7b90b6031435087950f2e1b0ca8186bf0d82125c3bd80cb0932009c167801b004a03243a7848116de0f4449388bb1832049c8fe81b0947f164c2cf8bec90b7120406286a10f2e1b0c36084970932032c01382cf0f1e1e540bb95030d7e216c0648be10c2e1dec00d80250e9e30645ee84f717d2049c3a981b102d244ac97e485b8c1215442408b9717ee30d45a68c210b3e109427b850f1142236c44588f329b25704258462587a2088c81b90312066405c880831527124b5c462887e82ef03143608499092e1b0c0658027059e006c01280c9017e540c3cb879502ed0b1e5868b6a82ef30641008127036504a61cd8c6a818b04a406282c703fd04a60628d0102ee03143df812909020b1c42d86250ef2300c3a78adb15a229ec5358ae52b6e0f4435990d690b71efc57a8625a8ae29fa163c2c7018b031431287c3180118960bb80c51ab236042c98be5159a216c1a49558818b))) (q (ReplayFast.packedGroup 6 0x44c488f8e110d22120c70e86d10f421e9c39f818b8e820f9c34688fb056e062a70ecdcf1ba938462c887790ea2249c4678909115616e42d68e111c3a13ac2fb8e2d8aa2147270ecdcf1ba138462dc85ad1d5a15bc72084fb06c632e48928a529b3b16b41ee876729123674350925896ab1aa43518b549b3b0d64a448d9d183a38441e88e1d02ef2d9424181769c3b2fbc708c5b90b221de43a883dd12224304a46839b1c221a44368848306c631d2708c5b90ef216443a889112182523436695292ab2571c704c26d0cb13676a448d9c9bd737ac35386a916c937ae5b986b51a5137862df8d429a4f255c693435986b235aa6e7c6370f1e1dca6d4c6bf26a936763b3808086b30d646a94c078af21dd21acc43f1aca4cfc5ca85ad175a301c3c583d117522eac5bf856f09060d62603cda90ef21d442d683dd180e1b44a2c890f122223cc8609131043e36e42b78d9d0b8a53da10fc6d10906434410f868b056e0f9c3a383c702d24322603c7791b6e3a3424185950ade24447179131180d36a635186a9175115be2b7851c9b3f1b4c333871e99e735a4611c39b18b52e5621f948880430f7401084df297e179406381dd225100861b6802084631b1493541298d8a515a040c3dd0d8a16bc92c402182522de40948b95010200845b5848102ef50dc5ba4129972a44441ee80810ef61d44010848107a21aa41b1812904622e7c24b84e10cae05dc72b890f122223cc8988c2282ef1dec34881770b36243c48888f3218256747328c9b1c3e1b443af8c3682ef366c0bb8da88d231644348412981022e541b186a907a216b43bd875102521e344248b9f09321064291810706ea086431d46918ef62444898890f11e616e499691e102d21d1c3a08691218a0adc90941298b3616445cf81290e61308e5db94311cd242e471f4bb79ce642e47244b95810200845db4359972a13ec2e283590b092ede5b683dd0ef61d4424083d10d522edc487891111e643048988d671aa635ac3689339043e1a2c15b83e70e8e0f1c0b4858a980f13ec6034c1780fe0baa5dbd459173f1b1453b421f8da21a2c39f87a28103087c04080211aca34ec5b98bef03fe35bc6ac82230b321d443be8909224e0dd40868a0095e3041c0f081ac843f087c20c843b09312b863be8ae0843f087c5d6849709c22bc4611952a930335fc3578b72843f00840408d65175a125c24c86250192138410f484587a246aa10fc69322221d442408bef108a260470a8e6f09ee56a410f49818cae26025cccead0d5e2ee25c1ceaf0d5e2eea4c0cbef0d261d443bc8911218244c44c095b71ab126066f589811c1121163498e111cd6545475746938b3216446f546259706373c35a8bb681030084240911117a6020442284970932032c05f84e1004e006c2078419049e0b3c04f8cf303fe305c60c862504622fbc3498e6b173e396c6d58e6f1c42088c27585bf20711a4e0ff87511bc2087c27d8e35173239143498d9e982f1d447288ba71d1236d41e882310b2a305c7164845887216ac0108bd3010235942918845287e39b2612c1eb2839211608381ff287e16443be875117723a641e88844810302042228419093102068888481184a2eb424b84990196131c2708027010233ce6118d80810330643a880811cd639b45cf8e6f1706195c6794081859e1d446f08b8317de02025c1c6ad0d5e2e0a040c77d1222430489890b90102195c1188e3b1c8a26062dc95b881031df4493888d122244c45dc89811ba23ac427585b923c24cb425790610e82140c040808321c643126f0c7511b9e2edc75683d10d6a08c410f84fb1c8133ce1e887791cc624443ad86d321821e842df82311c41311e29c8c3b915622da612d1110ea212047288e87174e3a2435783d1175a125c6da84e10b2a08c47168c1718471ee43d74c1789f61df474589270b8a47525d6c6c50c6d1a4e11184eb19e507fe0ff86af0d562eb225bc30f22b9087e3be8927117642e48f08e4483ff3a5c3598bb6818b1d548e64021818a008410f84b703fe2f9225bc4b7092e13840ff86930d86305cacc8d80979304fc2a74693896e126400d802703fe03145e4824f182e125c95884970932359401380cb059e02fc00d809f0832103c27091110c4a55ec3ca8b4c8c4b3064abf8e6d17723a646e88eb10efa088c31285b90d2640e260cc59b0b2236aa25bc1ff17ca07fc06284b71b02305e0ff8c0d86c654a25f7c3d116e52e8e35f863e95cb2b943598a6a969b15e428e4ad387a22db253cc3d1044640ca4e3c5b91c3912de01087bf0d8216aca2b957b0936009c012801b2a0907fe06281ff078b1efc8a542318ade151a0bbc5bf02ed07fe062802103fe087e2d287c32b3e309424b849901960324013802500361064a82852307ba06643cd86c322524ac495241ff8462125c9588231092e13840ff91110902087c60f8bf51856311c35385b902ee195c61d421f83fe08c424c841900360094013849709c202fc010911109020f1489795511aba362425b821e8e631cc42ca85911b711cc672a859b1b59087e6b4821f1af50f1611881ff09322f24aa8849709c2444424084b5078912de23c872f0cba0a9c8bc43c58cae1d4417a9030846307fc5f481ff018a08c436087bb28ae16ac3cd89c709021eec68083c91ae61d4436095c48463031411895090462) (q (ReplayFast.packedGroup 6 0x1e543b885510a222bc4a0e4b47968e18da760c6931a762e9c6ac4e0f9b3237c47078e191cc7120ca18421f87fa445410f4b7f888618ea10fcd6b04622dfc569875107fa1de46b28e6311ee249c4888937117623b41ee8b7f1d82348c10f8d529d8304ac6b34eaf8f1e4952731c0210d0939062cf8db69b3b1b3c7424d8d8aea1dd26c5c7bf24a92d1e20f956115c122e6368875f0f41222e368858391ee24dc3d044af8ef21dec758449589be12521fec58317ba160c5f482310b060084ab68d8b17be2d1c60480210d0a0f745f28bd909ee157c5eb84831b1a0ff445b88b9116a227c44588cb0a2252b45f38107083e13ac25785fd00fe078431b879503650ff61ee8c09090636342af84f725fa42e42c281690b660d8c5f3930717c62f6c233865b22420f1c1b583fd179136362af8d8d116e227ca56841f2911363635f84f70b0a16cc31b9443083e52b45f1889b0eaa56426c5c2310b0600845ef8be517b2157c5f58189083e52246c54189a95a2f5c44d84830311362e5f38cb797d605dc5eb4c83821a4fe2621c6f50e55160e1188f850b063572610d5e70ced160e17a8582981f119c23e45839c6a30643a880210d0a310c27b85830aa236046b485610aa60d8c69690db0b66353c60789e30ea250846bd4583988613dc01086850ea238d460c892711462b842888107021a160c6c083630ea238d460c8927117613dc20f83dd13c6508469690c921b605a42d98d7b28f618dc3c787950f5e1ecc0d681b10e061c141fe92f68b07310c01086850ea238d460c8927114613dc288810d15c2107c48888ed218222ec1ee8c83196e30841b18583090656dc52c4cb79b723a4410f94891d19320e5708e35124e233c7448eb11ba2552c2dc93789887008469f4c4188ce195a607c4670a8d2fc6233865a8d0b303c60f45838ea237446ec8c770d221d7c2dc85830d0a1e825a3d59b17e22d1a61fc4f711f530ae0d681b101ce027a610cba725fa37642418eb0983f307c2cd85911b15307e6c685951bcd306e3a093da98231dec9124ba789ee4f8a5bfcba70d4e1aa45bf4ba79b6a1ad45d34bf5847a18fa5e3c2f517d12f163ac875519052e6e2cc85931ca92d361d2839b1621272e857900d0be242c24e4c5911bdd08463a987590eaa32da040c1410729008621f8b4d06ba16b4a7a8bad01020d8c1ee85ad173600844e58bc717da2fd42d683dd01022e6c1b18021178a27242d685230236045460886671cc62f8c31d82110052118432b841d0e06125a608c76f122e2f9445a8bdb17ba42e42418bd6978f30ac5e383a11389272e6148c2b1822156c4e54bf5987e307c6218bf51b3a3042609c6190d9e1a32604c77d0ef6306a5e2c7590eae2f125fec65b0cae09ac386408181022d362d68b4c97972f2c61085b518252f2e2df85b9181102062d694f5010127264e483a117952bae0a7853a81030084732811d29120204575811b022a16b41ee87c50f360da431d82471cc600a45fe8be70cce3aba613c4830d212ff67318aeb18520f74613958b07ce245c48e88ef11c62f9c6208e4102d244a405e80c717f931060148c411d5f2f8c735c4610cb6195c20e826b157931063a087471cd610742278c409cd71204a188be49883527c32886cf188130a67358bde984f309c614958b122a4304abb8be72b0a2faa735c5650ab2270a732c5ad0a45398e02e806308f1396e0e781ac9853310c61f8c1f17ea120ca9b4aeb987e307c5fa848315d50206a448080984f30546058c27185a30ac9908c2897e31ad45f84e41916a2f945eb90c917b92fb62cd859117d9008621f80209c230da4ada4397872e0e641d18b10872f273c1cb899a98471d643ab8c56804316b41b180210ade38b2010c5ad169a00825fec201286504a6888849717fa153a010c5ad025214742a8802106c6308c1ee8b9b1b6238447204e598efa244489891dd0b16347c2418d4a9caf15642b289f69ca306b40d880e704013906a098c5918a6315c6318c611b3b13ac6ce4e358efa1dec7364d9d89063672094c02106c604a43dc8e2d9b623194708c3991409373e6e78c5a9847308c2d68e109c4308f431d4e11969a35a26e7c39913f536ae3c787b09b53032c2f04c2386c6308a5ddc911226243225cdc6bf29512e0e368948c86b316b4a7a4177890650da010c17700420d647608b830d4e1aa45c44b8397761ad46e9435997061aa43518bbe804305dc1ac843f14e6008472b8d5f0b5a38b42d68da91b560f445dd8bc1177e2e242b784eb090636745cd4dab9b521df43a885ad124e233c6e787510b5a38446d58d889c231df448891312172120c6974dcf9d623abc6e9856f09d639142da85f69b531df43a885ad07ba36a46228dd91d6224442419131217253d472540218042447a6d5c56f1aa136762da8dff217131161e88b788c4b189435386a90d462e120bbc43f02ee1a8431b4b9997321aa43518bbc9833306435386a9170d30665dc86b51ba105de0bb8c4502ee36743bc83590ea216b47088bad1b9e30643688dab0b7e1d743d08937280223da6d5c5ad1aba15bc6a14c198ef239b460c8dab0ade249c2758e21119e16fc2fb85510c6e38763c787709b9f373c7384e118b5a0f746d48d5c82ef36741ac8021291238441e88bef223e05da708d4890b7216443bc875107ba243c48888f32182) (ReplayFast.packedGroup 6 0x35145ef875d09f630f2172c3dd0b5e484c1ae91150d4a1d3406a877b1ad6354c6a28bdf1a6a359c3ae85c515a6164c44542b9ab7a3674747418b8b3216446f84189a6d643f20bbc5af2425035688a8021057203540c48d551ade35d469281771b1635c20c4c02101aa06240958d708313035415c9115004206246b78d2502ee355206ac021222a0ae40c5835d11fa03543a6903307ba0b94176856f184e20a2176d115057200840c5835d11fa035417683d11b162dd2176cd8b17cd0b966c58d8681ab40cc3a68c1107ba21144b680d516ea2dcc5a087bf184e452c19a40d58b7216443a683dd02fe282461388f70f1a24445f289751a9625cc45488cb126e20dc89882230eba13ec3d287a121720b9418d84d5056e0d8c17482ed18c20354251912522e643ba504c74d07a22f945ed861709061d7427d8a0892db16443a68d2916ca347c5eb86170eba13ec61948fd86ba062c01082b9206644543a68c1128262f746908d5b1ab22dac1e88223121e236ca6c83c51a6523ee2c8855b279242e2414cd8b1afd15be6c58d2a8317008415c911506ba062a1e3c74111f50b968ee92190f49062e8198c1107ba504c1e388290ade0b942dc87130e9a0f740c58be5185e0f4447b88cb2ac217da2b7c74d206634846ac8bdd16d60f44111890f11b64e9ca6c9255083e34cc3c8856e90531d346088d2f16f2357c6c18beb0906311447e8b0d083e35042d6856e878f504c3a68c11108a378441482e50e9a062c5f28d4b07a21d7427d88f71cb2431449b816907ce56e43d083c71aee1b348908658905320a45b548459a5e35446af8d8317d613ec2da8c4521b5062e0c583d1196d13a6275939485cb2d940bb8b72831334bc6a88d5f1b06281c27584fb090616d42ad8188831716443a688f7122224dc89888ed0b72185c36887a703161e8216dc6170e420b6c172955b23f90ae601083dd0b5e484c0ff8d8d057107fe0ff86a30d521a945d742b987ba16bc9098021057235c415c8021222a38740b48d75138e351c2748d549053447c4228bdc857338740b483dd0b5e484c86b82b910522da45ba84e916d50ae686b8e1d02d2445460882b892d716e42df8e2285730ae42cc8591180e34ca15cc3dd0b5e484c4b58de10e9a0ae447b8911126e44c488f84e911f6352c3a0896ca23f350c6ac875d12db1b443d042b987ba16bc909896b1bc20f4415c835d09d22f6a4b5cde11a9a356c50184fb23ba22dc455912506c6318a274c75d09f6477445b88bb115624f43d086d106c631848928a00857337844b58d431ab227e44b6875d0ab6185c36887a1126e24f446b88ef119e47f434585f90bee0b7c15c81e703de13a49d387ed110a532286bce1d0e9a05a488a8c1106ba2fac6228d5f1aa2164486b91dc99231d743af8c90905316e44144e1d86ba0dac70e4a258b7216fc5124de18b72378270ec5af2252447c2d7914d024e025421e8e1d098944a61ee81ad2252394288fc3dd0b5e15e488f8eaf2253031c0e79128a44b55d48fe52138d824d528fec6170d1947861e88b6ea3ab1dec87f943ca2af16642c88de8a25f243c30b93eca23f16bc7578e510402049c0cf80bf003610f424d84bca1c7512434547fb80c61fea868d583121141863b290d4a0731d342e35033aafa55fa818d13111a93e1639a911308f13b0627a8d429d5f06b40d78047024d398e196945c9c1f13d4a114dff8eca14ea6abc0bf0bcd30be6178d7e9a4f16cc29d43fd8d461aa45ba402180420d7488a83fc99372c5c1d489f298f30e7c4e74c2f89d634a2610d4790bed2ede24084ba968f158c4fd421f88be10720a4c1490bf10086010835d043e2f92010c021043e0d745ee4625926e1892010c021043e0d745ef41898b2237fc2c240218462008410f835d17d50086010835d07f9008610f802106ba2f6465b8be7228252242a8841f03112bc611d863a95bb120420f84ba917344c42c3421f86da087a348c8b7113e52b2312c75d0b7e30ba2e0c5bf2b71087e1fe9115043d0fb6615804b03610da627d85b522490cd61e8958917de2dac5b2848324aa2da44d4810d15b9087e10f83fd00420cd41e88c452b122fbc5b5823116ca120cadb9437116e2dd444f91412912154420f94ac866b087c1fe80211d8240c41b4864106c608c434283351abe190419a87511822189449388bb07da34bc24188fd2172107c31b878f24aa35421f6c7511822189449388bb1c32375c2418b471d5e2eda19acc110ea2189448888ed11ee24dc48087670c361a446ad86d126362dac62c8d2112d61d7c45c84eb0f46170c2e0871f0e460fb419a8333184119de47486768d231d443128927117623dc49b83dd1f0a1a442dc816909062bc46ca88b918d10da68188ec11822087c3a883fd004208c43128685122223b41b183691c1e357c31284f71afa1d4448888ed284232f47318c7886d31d441b18c110c4a0084342891111da23dc49b83dd1a4e0da41b58d570eb61b6c30c89570f461a342d983e7056e0f1c0b48c9b2b9e4954031878f269d349e34885b90906349a818c12b07f9326e3a88927117623dc49b8f851a66326c6ab95191a85326e64d8c8d0b7e255a7c2c691174e120c68e4ec19822087c1fe8021025608c43128d830ea21a4c49388bb1a763b040b48d5915e31d44484889f07ba13dc2dc8b470f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x556635186a71ba924ce4999434aa8716e44835125817a02fc3864e6f818e03243864e458d36434c32f4bf59c8a3a2c2da8e6e8de70d14379872e88931afc2248bf497db0d14376872e81cb039404f468f97da1a3a7acd5431a42167c6994cf399e62f7a716d1251c5a3d62570c59315c1555e1ca82a30c7128763a98a1ca95b112ca5655558dce1bcc16a4e55839605f26edc04f024d29d653a8ddb1ca90d0e181830506860b529f1d03727c555462df91ea848b0914a10554b98f2552658895478742266a63cc3a918f11a4634895b685d30aec17455438b26165468e541387ba4d12827c77f0ef6345267ec77d0efe33f2256c4830959407e373869aa03340646fd859b1b2d40662cc859f1b7136eea098dfd0b3e36ea7b1c17d035d3d763c9872c9eaf3d5c8278f6305c2407a7abcf5705b20b9c7ae4f579eae0b7480c554196ce16645b6553f8b3217f2a95c0cb2a5554ee18e83230d3554de18e82ccaa5f074c0a051e3818e478aa95c0bf069d4a0e01b9282aa53083c169552183a6040409f551d83aa05f2a8cc41900515456099800911a103d607a8132a7db43f448393eca19302ec86454d58ea255b250ed4d5143940de81b89bf07522c1aa7bd4f71781542629a93beaa0b31642dc8c5aaa070f3466a5365a6ca145aa3cc41728410bb6a3c8b108317062c17654f79d620aec68d54f18d3a1bb416654c9822600a2a56c437284152661b29498a95302f405f8710a9330d9c014547987d22c52a2ec32d04e551660638710a8af0cb413c54498e82143a712ccd307d231926edc5bf1c4928ce6ed8a32a8430d841af8028a837318436d8c5ea82f344c36d8d0ea82716642cd8d9897df4bc45f741158b5a00a408a851ea68b16a49a254078f4e4ee473385b91d05500604c940aa7fb281c6c483a717d54c2e3a8930aa7db1d6c65a4de784221dba519cddd0b8a379a512ca251466171451353e7947216d451853e397d22ca41d18a04984f31946138b28a75b330c1f48c54a457160491549399aba16e46b4484b909624e2780d3ad05420a741458f00a3571d4c8d553cb8746281a96cc5af25b14d562ca9522a3834c5c066808f23814c665ee85c517b52df635691cc969b2d34aa14a6194c22df2978d3190aaa4c642b189f6a1e743cc978848b21f54c66698855d13e9443627b859311712fbe69f8d4f0aae281212bc25706c62fba761c89909dd36c62a592ab0a8d31ae3a98759197931162e290da97df0d745d9cdb11eb1095e1b1835d224a095c8868020947f2fbc5f24a1d8eb638f212bc2570aee00824bac0bd0176102a41bc6170d15171e1d08a1c84af4c641ae836326aa2ecc30b86a50ef60d8c1ae93190042171c3e1883704ad23fe2c9859f18d5095e47f82570586164c4ba48ff8e9a2f745e18bd7147e13dc3ac94168b8f2ecc1b1835d263231143a682c30b2613dc47f85c70cd63b0a47fc6170ef61d345f38bc30cd61d6447f4bb397664c629e4d3e716814e565eb83a713e54de63a98937280d4dae233857108f530c66188bd8a6ab54a45f243fba8861bbc8a785d70e5e0fecaed53398ef21dec70a4ded9bda16546ca53318ae2388a993cc630742280a760c4f71d814c8636893a528694c6e2e99442a6334c641b1835d224941862c9861720c14c668748020a5ff13ec3e552a18ae24d0a417c7bd105d47262d492b2917322e448851738eba45cc3d051ab8eba1d7c64a511f8eba171427d91c90f41432605f85e89c5346acab54da7926e1e8a64ccc990b2616546cb4c999bde167c6d64c83a75635ea16dc6610d9e0b6a51dca3b0aba38a2514d449219103562ac80d48043369c01042f5a63a2f8206ac565145100860108c8305ea0d8c06a8cf306ba0bd45ef4c0d8b26326217ac2f5223e303417a80d51b01447e17a835d17c904a6a80812885eb0bd46d3c36301aa38b41b1835d17860d741d089be94f31d3453c4ad38e3a46ca17ac0d516ee035488f82f515a616b430b86a50ef61d341118da7121216446ae511f86ba447a5ddc77b0b2a2eea935c6c125414966133865aa433222c6ee855d142d484e2ae8a44a2e7471429d514b9132205a7accf59137d1fc618687f0a25330745ee51259c5a2fa288fc0d517d123f635288fca1df15b428f50d7845a08e401450d184da118432d4845908a316272cca1d0742321271ad54917d52cf63378b3c95a7008406a8d7301aa2b4c6b44e2388ce11d270ec6c1098937c6212954d29b1367635986a5177135de62e8cb7874227f2641c0d51ae5311612b8b4085870b0c5ee4ad381aa2ddc5698c4501aa38d41ae8be907a21acc2cc874d1212227c6418a04988b03546ae4a098f76282261ecc6118670e845004c2f8bb61eba613c39d14090b6e359874d05b623dc4889521120223b439082d923f90b6e16d890111ae23bc9fe82df23f92b4e5698bb386c620a25b5c0e30e320c3c8d94b0d874227d2569c0d51a7d2826377872a92eb088c1e895472a5225ce3a6877b21a125b61a6872e91ff52643b748fd8ede433c9fe488b8ac615545134845874227e241bc6c128ad20a64fa83a118a90b96455853a81ab035401082e51ac11efea0d88fe85cb0b9406a8d648adf119c32e42e59b1a0b9219ac39d163d0bb65d98dfc85cb03543a686a506ba0b943bd8617222a516417642e5980e0b92176cd6b1aa6) (q (ReplayFast.packedGroup 6 0x5a6e0a68134ac3310449c455e989ca4e1c32a802708d53a4e6e58e92a99f06e42968134a563132ca6751df8bae4ac2068c0d123bd507e24f924f0d0e4ca64488885090d493e24f95e8a02b0c641469226a01344143ef806c9feb136c49a4f058dce196277ecf05202a0a8477e4f05852a0a5c7824fc59f8a507a7bccf7913353f7e27b93290b093de658f81eb14b53b8e0e882009dc33de47708ee29eeb3fd484a8fdf2012493c7ba44b389665862b4cc5a10b4636425ddc6a71775591e3779646ad135a2415944e98b3613a22fec4eb0bf9556e27a955aad2f13d42aa8510ad2b13dc0858510ad2715dc9a15691887e4cf2b47c5a924b95a3621f94f4a3b7038c8ed568b883e53d2871c4830d4e438c2c256478f76591ab44c23306a9512e3a6944aad0f09b415956858f261dcab41cf250c523cbab40d1a108a959fe136865aacfb1b1431c4ebf8f261e5c75f53df8ef61a9c2d188f695472a9c555956b15454d669ef943c95bf2b242cc8adea4b71314260841f09024d6281ad03524b5090e363844b048559ee18180e9013959e61ef823305f959de1ea859d11ed59d63ca872aace71094a1e4af98d562be2b38c66b140559be2f881bd03e959b652184eb142159ae2729244949f198c52755ed86e20dccaf68908acd30d24498486f90ee21bab33c2790555599635593ef8c2a4fba8eac6a523a9598e2ed92b0acc337d42b28a1a947b157c2b18a3cacbf157c2b18a40acbb04fc0118278acb71bdc3965659a7661caa9f3ca2527ce29128adc0e322b5595e3af877907d20f3c9e655d38d7a1a6aa18c6cf2ba650c2b2ac347060955de198957681ff03fc01442e9879a0ba2b29d34b2aa5594637c8656ac9f011c051564d8d8e090431c564b846e1b1c31c44458b56111428e53b389ce4ecab24c5dd0f65591e35f872aac8b1be432c564381b60a7c38e8fb8ac831e543cb81ae95c719ac57140e58b5a147201fc03f01c958fea0285a50ad658f6027851ca7f713ec9fd563b8da21a32b1cc6e70d3158de1c19630ac6b46a452c56339c7a29442ab8e0cac630c5c130562f940a27fc3338663140652244fe562d8c965802b15d2592bb200a2b14cd7d199a0fa462f550789b2541ab13c0d100d540fe0dd80e10fe9404681f829d052e0a2c808503fac4e09f4147903eac4f40841419014ac4b09b415643c78b72430489883c70f41588e3a785a111ed588633591d4ac2b00c4b0a561f853e47ea776c14f02c20594776561d81fe0482b0dc2170599586626f945eac2f085c89151f1a3e20cda7d6c1bb1f5958561488066ac2715dca6b561183ae05d2b07c1db02893b860ad8ee0ac1b21040ac4ee183c23de47704f4d80f601e47a6515b861e456c96c51db84120b648ed42c19e5a3c7c7908f2705823ca2b05c1b9246204c2b04c07b06120b648ae4fb986120cf2126c3831f71091e021824d048e1b1c31b5607ac0e192c812862920e1581e8098629208106ae0d58017080d5816109832504e15706ae08043017a45e291ec0ed2479394672881cd035954be080952e824f0104093560389ba106c23548eb8c8e51a441588eb0ce908a6325822908a9580697d84552bff00340098250abfb35ac50381eb155557ee26d84cf0bed1a0635c869a844f1a0411355f981f6050aafbc32d04ed57d60ec8144abe7314c1cd8bd6a4870144921824eabd3132427755e780a2093aaf2c23b0ee61e3c31c55e18de6100aaeec5a50f864c42aedc7970c715766234865aabaf19ac35592898e9a3e0439f873d27152e2e5c589b30abe26b25d5cb91175615844dc4b8b8aca158c5c548c18b9a05bc40288c0875b0e0ca2d92890759574e24f871e8fe313340e487f0a35355ac8d493aaaba342ec15655cf879e23daae6c0e3099a4572abbc61711b623ccabb862eab8f0144a8c512fa26a161a0d2c74d225d068e0d281a2a473038c91c51f980aa47e2ae2c24706ba448aae0c2a5041a09c2adec49f29854aee1c392baab630c9406655af89a2105422955a98202543aad0c1bf02654a060e39280aa4b1a5ca92559d8d7a08dc31c559b8dd21a6aaccc9430732257aa3fd47f12f5565606d806a8c431f7c8f642278c42089aac8c3a712b1461e26c8207230d53fe2cd94feab1b05ac8ee558b87960ef2ac4c53b029e17e27e2c38507063f12ac1d0ff296555fe3bf87ca8faf1f5c3b7557d8f761ec2abdc6a511ae23bc9b99577959a086415b82fcaaeb2274a42530f8d7a4c3aa86c329042e51aa9c3c65528b94dbe1ad824c8f9f081c3e794cca5e71d6c9b752d9861e4e1a935c1c125e5407e35b901ea3fb026496c48378d4a20da566c6a523f92ac62d5926a94ff29fc5584abf957e2b3290ac697242950f6352943ca6771b1499d53018b364c0267ec77919f9413e3bc904ea89f03eca8652e58b4a513a8a8c31b22a108a614b8228a30b015c8c244bf83764b9225ec4bf0f2a12f2a2dc38329994b8618687f31082516a8c3c64f230e519a034c14d00d24414492801100064b829dfc079277d29ee3a68a7aaadf17dc9b490fcaadb0d2411982b4aacf165448455658eae15743b755638e0a1ec2ab0c637202e50b2aaec3df0f352df63338b7ca26f165c27b810b0a2244dc8a353b386464eca8f3d1e70e55556e98293da9c430d9c1b2947b21a250b47109498aab3556475686ad1ba1) (ReplayFast.packedGroup 6 0x3cac27380cd060e0ca41968f291e4e082c3258287257904060da81b9036e3c7c790854102020502a5dc3931e4d48f63258f3a9887084c10682fb1e6a132c02d8f3b0452310c791503f828e3c7a621c213041a0bec07691b91e6a0c7c794807b00c248f4a5d871306061e4c1ed90f718863ce4204892f1e5a2264189903eab57133c79e5587841a3c94a5b94c3803245e2a23cf291e4a3cac17d82d9288d52de1098f29043203b479582fb05b211bc79d863b2d06511e1498b00a64b3c7c02b8f2922d245e406780eb01da3c8c79581b9051e5822945d0f52bdd22be10682a504e519de20884cb096608a43148f2b01c61c74339864b1e4e0cb433b8453115e1384799924f264a56f2457c0eb00ba49140668f1f03a257ba33bc629007a104443c88712b7a530c799849d11021f8c43f88e910363b64259822909c23cac38e86770ce9206e06e806a8cef191479e864b1e4e0cb403088810fc64684265805b01c64b9cb628ed901d603340da81cf10f60c347964673ab0e1152114c4b308a23cdc2398f2f082203ac26591131e4a5a0c01e829704523c9c153947522f20d6c00c945d0c8218ec22a8b0b134221fc1d386768967114479b84731e5e104479e84950e2a3cac88986731e49114622884b28ce70a5cb6144b3889e56aa228c0eb00ba132c02d80450ce6003400984151e6612cc45784e1288e192c2288f27065a49140668f1f036a07440e78f391e5a17b440d8f2b251620043b68157116215a2a23c0eb00ba132c22c85270a5a14a478f8f39039a101ca979447276643d413d8f21065a3cac79681c11e4e038ca3644b3808a19cc20a8f330aa2132c2278f3d092a1914795876d296e116429385291e72101c2598775054e147c32e9632a96f1c5432280eb10fe23a4968827b22f119cea5b8f3d092a19149c487151e5621fc47492d10eda09ec14582970ce63c9c792861b120a08349b754b781d6132c457845508a6192c29685291e4e3c7c79c832d039a139ca2348af81d60174265887d10fe46848829165112622bc9458f2b2d925b2a945c0eb00ba0c8c9d993b7019a491479c8f2d03963c7c9c78385250122be8d0889310fe459443e88c3115e03ac26580cb09ce3ce429485ed2d963cac3b6856902ae444c8bc8f1f1e4a09ec1538f270c96516c103928b04ba3cb41c080b1296e1e749dd56cb81c61c7427856c98bda3ce40e880cd060e0ca41968f291e4e082c325828704b95b1e79b84731e5d5b1603e8f3300f63ca424a8f3d09c21a5c24b56c38c8a5a0c9c49587ab0e19d2b60c14f22f947d603d91f4aa0f0a0ca83883d25b1541e32784d9234246ec22a801328cd4a360718319050a541a8fbc0df037a442a8b4c4cb1e691b8e8fb8f29233a20ac43591690dc547de27181dd00ba4e4c1e180eb1e4606e48af8f1e814b02943238287233a20ac43586e122d319f434391111e65094638b8647050e0c2c02c82050016004c002820b1e520c9c16782d505ae0f0c19d8f21107a46843ee938900d63cc476c91691e72136c0e18250a2d3018c27181dd27263cd407584cf16d606dc79146e18e2e191c143830b251a1b8426d879d1e7207748b4820b1e520c9c8fb82612d7f0e0420551698e2e191c143830b23ee0972885c7170c8e0a1c185825100f601e40058f291e42442c12e83c3064e0b5c41582d110d619f437142518616016412891b3040a082c16b8f290782448a80ac647257e4052491cf350c820c2c95f80650662489c26584cf099a3cc479e8f3900c645a479180f121ea3cb44918f1f03b65b0a95fc00100164afa8b4c64103a2138c03186551e4e3cec18582872d7e033479a80eb1db24a948b48f32a54b01f42649226a2d33cec0758ed90caa3c9c143864103a25b0479696c31e3e4a941c58f2f2c6245a497356c388c2119c143864100c605141c0963122f61f64035802b29315b0623387ad21915afe79d86551e4e0a1c185864106521c1437e8f2900f6082c8ce8251105622640e884e308ce179c2f58f350e3a13242798f33093a22ca96bd1fb1db14a9678f86551e4e018c9d98f2b06163cd407192a51e5a071496b52a583a20cbc3d692a4a5af018c9d98f2b1e761954793828708da10640e884df1e5a437c24d92d70dfa487c06680eb1db14b5e0318419087a119ca4c8144a43f3c7c0aa921ea4733cec24ac495053a4b6224ac645061e1c6407184cb107a20e442191a1110622649c4845925ae1b9491c84f1081e10542df867d093a3ccc24a8f38ad7b210419e56bb85163ceab5cc7151e6933e63bd8cf8ad6f262c4c7855f13295ad6038847e980b30145f556b393e62f5c1d38d2ca80f1e8c3a9940697131acc3588b88ad63350466a8d5f226e2aaa5a0d6a12d562d02b57c6c3069259e2b56cd610abe34dab55d6a1079a2f32b53cc5d07d2332a8e3cb4f16b60fa45bc4fb3a38e350450385610ac63a4277bd6a704ed3ba67748ef702a63eca774c1671dd15aa67128d88a38f38947ded3ad0abe316c1f48cc89e870af48e394549e7f3cfc17082d91e853cfe79f82dd1f795a9e38482b4975734fc554810f17d12e2e5c58baaa88b51144f156a5827a1522b51c7bb2c915a861e883cb16b55a7e6998d1d27f634c267cc77d0efe33e2b4ec5af09755386a7089e69f435a747d084a51e695a76255849f1e6545de06e9177249d))) (q (ReplayFast.packedGroup 6 0xc7ca5c426181d63cec0d5825105823cf431f867b1e5a0cc438b8337057a098219bcf3b1e7a1c5c18683311e5e131c27184dd1e723cd43978f33097a3e840e4807d12fe485a15ec1ab054a3c9433d8f2d061a0734075805d019a56c41348f2925ba0b641048f21067220b415e42c1865a59aa130c1ab1e7619dc2038f3700321db43ba93871e6a1cbc79e8715167d09460d5867b1e5a3cec78f82511e724af42718f3704c20e1416042618356017407581d1019a0cb479e91b91e56213c41e92d91e6909460d5867b1e5a3c7c0e282511e7a0c6c3cf8261066e21341c2886307e5098678f8251035619ec7968f3d0f3e16cc33b8f370a560982128c1ab04a21ffc42983372b0e4e1a19bc1ab0cf63cb479d82a71e560e1419b8f370583055c8c042618cee06ac33d87b70a922cda128c1ab0cf63cb4075805d065a139406681cb271e0e1496541ab84c23cdc0d5822988e23cc20d5c2611e6e4af479c84731e5e09440d5827b1e4e3cec075864b0822135c22a887f23424594449919d1e520ca41608f1f248a138479a8f3304523cac071871d249d0b0679381ab04f63cec32582611e6e11cc7978411257a3ce426b845510fe459443e9105070e097c007928084c33cd412881ab04f63c9c79d80eb00ba114479884e504c23ca4188820b0cf2033492281d1039e072c78f8f391e5a3c84160852b07161ff4432867d0c821e74388467984a206ac13d8f271e760cbc1918f2d1e56038c38e838328de4424917425184a218fe2398f371e7611bc259cf3508a23cc2128cf3b1e4e3cf43238319035609ec36c84b31e6e18fc1548f2b0eda19e4472917b110658dc12e96ef1e5a094433e86e089673cec2388f3509663cc236cd6b91e7506ae7938f3b01d606ac79e86d91e56444c8bc8f25008a0a04b4196b911d51b6636c8f311e761c5c143929308de18fe792968311d506ae7938f3b03563cac14386d91e620984794929308de3c94b4182fb1e6a0b64a23871d0c7e1afc58246d99e760a1c33b8f3708a23cd233bcf3b25263cd42388f250cee3cc20d5cf3b03563cd423882291e6106ae79381ab07023cdc02e8f3b27663ce419180eb225a0b5c79a82291e62139413093b70fde49147948f2d03963c7c1058f210a563d0a0d5cf3700ba3cec9d98f39064606ac78f852b225a0b5c79a82291e62139413093b70fde3ca479681cb04160e2c7a18f208cf71b64075917904f60a947928f3b0cf63cc4473cf350cef19dc22896c68db33cec0228f2f00863c9433d82971e6219dc79a467b80ba03ac0e7832b019a3cd42728f3d0e2a138c79c84c70db23cac14e80e32de21db42f684f11126239c33d92d10c8222bc23796828db3073c19582a729710cde0e2830d08e23b6406d8b9302a60a6c793919310d221041f983ef066e0cf43ce83b105ae1c4c8698f2900f6465426386d91e7a0cb432a870e84c31394075805d28720ca479680cd248a0c5c0da81d103963c7c79c838b271e4b2c3ff886910824594a718f25041e5bcc795828304c20fcc1f786410f3a0ec438782cd0e260b5c19c56f385520bc489652cba5965bc62388f3685ff192c3238f3105fe3cf2b77c0e31e695bb61928f2900f60c7c795832d1e7a015c18380cb018e038c26787190fea21ac372879d0f3e17a479c5481838a015c1c5948110f646dc8dd800f04c55206004800b29011ff613187fd28a9485e38c9216add706e40dd96e99e3e0e4c796427f80f61954798805b1e76033c05f80bb017a09fc76c80eb0fde3cd47918f2b09961c7418482d9052646cc19d81bd10863ce444c810125623cda13fcf3b019e00c414c806b0fb21f8413f88411e560c2416c833b2a271c7479a427f9e6a09fc26584cf1e62195479e427f81de3c8c79a80cf01761fe443b80310c8201ec13f8f3125d6248429380112a2602c418983151e5a3cf4b738f1f029a14d40988f390702498ab73c3930289544e02a893511a23c7c0db81bb1e423cb41c9938484ff03bc7918f350062206c32082190fb21f843f1917b11d2226413f8f270caa3cf479d82990e2a19d4a8996832dcb11b479b427f84120c4413f825ca35b03b476c80311e6a033c05d80b50992132c26684cf1e663cc479c8f3d0a8a580c0a2865507020a548d68f26adc703b476c803101de3c8c79a80cf017a06e40a696e31e4e5b9426484cb042a3ccc798827304f2580c13d83810a4e019c8b5969aadcb033c0768ed901de3c8cb718f2700f602f4b72827304f209ec49a8313071e3cb2b72c0cf01da3b640778f232dc6085479356e383720c445c956e1829a04fc78f56df9e7a5b763228f3aa07f149c29a903eadb7071c0e181bd1e3e3c8496e8f22adb321dc3fc96d907020e4c78f815302695b6686390bb1e62190422c499f9e761c7419881e101e201cc2388f370bea059414e899eadaf151479c5201899a4802b6ac4cf1e695b4e5c98f26ada303b479589a3053a3cea4d1c0eb1e463cd40768f2b00e611c479d8f370e3a05442fa899f9346267cb67c7c30e6a1e549a156cd8cfa0b52a8ac893111e4634a8a47ef80ba1fbab60c38107265b0478f56c98f3a0e041d883f907e23cb2ad4d5a925c60f748af56c583760c3446852358542115491a91faad8701ec189887aabdf0a8479d52bd80ba03ac23981d11e5e11c47988f350822132c79d82290966) (q (ReplayFast.packedGroup 6 0x31c10a827304e220b432083811e7a45f426d831b0ffe19d446280db0cf509de76c826101b2053413b8f3d105a0834792803100ce1f643fc87db036a075400f938f026509de76c814d01b209840da96d504ee101c000800300624614792830f062a1f6c79586d91e51101e0a6826104ee03640da840700ce00249ea44079006015413081b501b209dc90d917f1e420c6c0ea8f2c866f053c29383371e6e14b479895e91e6a101c79e433784c2031c2388f310a6a3ce40ee8f2d066e3c9410688af105a195a44ac0bb018e51ca130c27b109a02ec8bc804304c1213e14e8f2a84c30984792484d909a3cea1a9c3531e5521361508ed8905b031c1398f3b270e3cc413883810c8206d405d884d109e3b644368f3909ae225478f8535105922560e68f2301b247ec443c7df102621c62988f3490db076c0ee81d11e3e1b7c791484f9e7645e423980430c765a0c4d0484da70e3cc406382731e763cdc13883810c8202ec427884d1e72076c0e88f1f1e461b7c29694cf22f22004022888129ce3cba426d3871e62031c13884d70a5221344ce813d1e3d213e79b81d903ba3c7c2a68f390a562672426c52b036a031c1398271270e19041c08f31105b04d440088810c85205e0e681651e45201e79b815502c60734791480382c23c8c0e687fd82a63c7a33dd1511e55190e29a8458818309ec32181cf03aa07747918f211e72030403c814d0cf63b62321c27b036a3cb418d864304a20a9c7918f3b1e56053c38b80df070a0cf441e8839231a218c8be83f31e421e7c40346778fb21fe430846439db2054c76c8f2d06361f6c79181cb03a23c8479c84db0c8600c479282a30cea036c795464383964e3c13d90090c2103060ea81dd1e423ce403c867b1db2030432186770ff919ee26d82a71e763cac187871701be5af4a29464383ba3ce426d81d51e4201e49c781b5018e3b6406c80c12a1219ec79840c181823cea13bc3810176031c138960504ee08347948f2500f60c543f586770c863b623f5c3851e591f6e79d86df9db20a8479683850fd63cf476c80d9036a1b7c79280312436019c79087d90fb6075c3fc88711e725a6c09885270a6a14ac0088f311e6e195423696031e5e3cccade8f348dbf1fac79e8ed901b21b7c798880323f63ce43ec81d70ff220268d78f20900f075c79c47eb9db203643f58f2103ae03041508f2d070a3cb479c879f01b206d48c9886907e51b7e36f83811db203641068f2d036a19549c393d304f63cac8c989ff1082214c8f4480381b214d426b80691e691ff61068f248fd73cb406096d50ce91b8638b833c8dbf3cb41c289ce8ceb03e403c81b5070a4612060c0c90176031c0608ed9014e0c5418d830f1e523cb47958213287207640ea81dd1e463c7c790938f1e72053436c8f2500620a64033921b0fb21f841c087f911d209e449294a70c8214ac7988f3708da5a0cb5c86748db324141fb93ae8cf701e49df87eb0a5600cc79b846d1e5d029603180cd27260cac1908f291e4e3cac03d820b05fe036c052946c8cf30c6414684c709c613743728f391e6a3ccc06e92a50b8613c233bc1cf03ba3c8c7fa8f388c87099ca61401f84263ca41068f25003e190c32a827f25163cc2321c2131e5208347928527004e007c2f98f310a6a14b479c8f3709ce43d43d696e3278603c231fc2131e5208347928527004e007c18a8f3d0a6e43d479c85351e6219542f9c4e508d514de18a8f3d06123cac13f96e289630a3432592ec8943137c79c448581da0a9c8bc8f3b0086011431d804500865a0c7928f1f04a23c8c153814f052e26821dac2951e4905be265803110361f8c44c87e111d21f64441887701ba05bc79e87150c8a4e2427884ef0cea4bac8cd84110b361ac479984b109be221c79c88ed0b7e1b7c37283151c0d05be06484cb0062206c3f188990fb221b4401887701ba0c7c27084e71e663ce420a919b2b5e14d429786410c92190c2938f1f076a13bc250816e876b1904064803110361f644368803063e1c6c0b7ceb51d6e0504b2e952f01e60e4c79081711e5a07042c083b502de48b4242453181ba0584b374407899e03842fa8407102e226427884b38e2a3cea203c0e10bea3c621f8c2a724723caa15ec3371e5a5b7c32083f11e4e04b415e8f2b054e51749eb801926490af6265840704a23c8c02e82bd112a43d4228cf391e7617c4b6544078c820fc479382511e4603840dc805b01da3cacb048f2900e64f5a1f8d23d040e097c15e8826866f3cd40f88261852e3cea0f8c05b04a23c8c0dc814f099603841308f27070a113c15e887d066e1ffc8c6886910a62044b6183af075607d40f88f2906de17c42f98213064a0ce403c80b7061a0c6c7958f3d054e473ca2e946b0c8251c4799841508a90ce60ca880721822154acb83ef07e20c6ca46433784a23c8c0dc805b026a04c429a8009271e3ce405b81d7061a0c6c7958f3d01da490215ec2511e460384265814f03723ad475b91051026214409a813122fa07d40f883ab0a6e14c400885f307a60654404880d11f21e3479d86430c3e1c6c3394261870a081c13e831704b6209c8dd910510f6002409842519e7606ac1288f3104c20af415288e71e490b061c28f1e857b3cec13086771e6e12cc128c25104c309ec79d9293052e3c92128c1ab04a207341308f2b054e) (ReplayFast.packedGroup 6 0x72c06f8f31003e3c9c03c80ad1e42074c0ea81d71e3e3cb479c94810a565bc212cc1ab1e463cd40e5801f1e4e096403c800100123c840e981d51e3e3cb40a694e925a5096679a81cb030e007c79381b51e760a3491383171e5a07640ea83371e3e3c8412ad1fb0fb21fe494241ab9e6a072c00f8f27036a06ac0e681cf1db23c7cadf8f2c8397037407080c0830f190406f8f311e6a007c79380c9018e061c76c82511e4611bc2388f3b1e5e3cdc32385f51e7a072c06f8f311e6a007c7938059036a095412c88d1111e13b4133c49d21bd096606f8f310836007c7938311298e3ca212acf35003e3c9c02c81b5018e3ccc7d0841309da224c448888f10e6221446895bd090e0c441858f250cfa3ca4795820f05e20b3a0c3c187003e3c9c18b825904aa3cb419b87db04ed061e320801f1e4e099c79b88071e760a3415e8001030d099e06f8f31003e3c9c0da80c9018e11b479d8f2f051a099c0198f3d23f2072e03d807d00f23ca47998f212c06539434b81d52d461c4206fcf35003e3c9c26580df1e3e07640e68f2d1e460c5c07081cb1db248f43e484d1851a3cea203c2890f91072e79a84cb01be3c7c0e98f2100f206d400f8f2700b2073479180e103b23cb418b80b7118621ec8d081db1e72032406392010e26134479b8529277611649e0879d0c821c3c79e40df9e6a132c00f8f2700b206d406f8f3703963c8c07084070a6a3ce40ee81d71e5a3c849c78317071601e443d91852342053476c84d188e63cec9388f2e880f3cd40e58f2301c2132c2038f2d03aa3c84268814f277d13462688f3503963c8c2038f2d03ba3ce42f884cb01c201a476c80df1e6e007c79381b501920c641888f3d1e5211cc22c8f2f10fa468446188930b9e13b4278879d1f421c4ca9244d1803e48f479344079e6a072c79184cb01c2007c7938317247a52020e5cf350996007c79381ab039607440e78ed91e423ce479680dd0a6a24b206fcf350996007c793852d01be3c8c0d581cb039e3b647908f2d01ba24b206fcf35036a03842fa81512462054400f8f27299e101c06f4337839e0764791814d1e3d0af600f8f27051a036c79c91fb0fb21f743fc93bd1e5a07640ea8f1f1e4214ac9c795a0830f201c00f8f2700b206d48bf80791e42074c0ea818684cf0a3418c901484c3085c16a40db803e3c9c0da81db03ba074478f80db1e59061e90f8f2c81bf0e2c79640dba9d63c8a00fc01f01b63c8c12881cd0ffa3b6206dc01f030e06d40f080db1db20a9c0a78f3b1e563c7c06f81d903a6076c7968f211e7201e479a84cd0be21c74970897712de567c3e181358f2a1cd206dc161003f061c13387f9026a3cac1538f3b1db2007c43680db1e5a3ce43ef881304c221c47914261839a0b0415e4135adde0982060cf2304a23b6200fc2670ff204d40c381b503b207542038f1f271e3cc406081331e7a007c9cd426184ce1fe40da8261107a20fc3ee881301b63b641288f2303ea134419b8f3089a3094479184071e5a134479c85f11e6913460ed81d71e3e4e3c3084337830e3cec1338883026a0cdc32086552a263cf40608f1f03b2076c7968f390f3e136c18786e4866f031c10a827884c30cc409a818704c20cdc2688f31056a08349cd8f3b027a3cf2268c3371db2036c3ee805504ce1fe409a81b5018e101c796830d09a21c2479d864110da3ce426b887b001a48d2268c331056a061a19bc2670ff204d40c38261018e09441528f231e763c9409e8f3d066e3ca410990c71e62016c2038f2d24a60b5c16786971e6601f426896c4880f06d40ec81d503ba3c7c9c794a51e71099e09a818704c21f6441c80db1db2094415382a51e463cac792826721763ca419bc30905b24942133c261030e3cec1538f2b04a23c8c06f813d1e7a031c32082670caa3cc4a898159067e3ee479682d71e5207640ea81dd059e51c478f8f211e7219f47998535245504f618786e081b73cec0c3826101b63cac15192b91e49036e06d961e826b061c09a8ed9066e0a8c7958f3b01b604f43ec961e827b04d40c383371e7621b479c8ed905463cac06d8055070206d443187f904ee0af47968f23061a1b7c1f98f1f027a27dc4a285cb2d890cde09a8ed904c23c94018806d0fb204d47928f3b10da3ce476c8031070209843fc82bd1e46221ca6242bd839a072c78f917d1e4109de0e781d903aa3c8c4048f1e826b061c136838104c20a9c15283911e3e3cec0da82770a4e04d43ff8853075e460479b89ff0cce198c50189fd08e62e8a13bcf2b04ee3c840eb8f3913ee14d429596f11e6109de792917d0ffe214c8c08f3708e211cc7988f351e5e5a0c20882bd0cf5061e13080bb018e09dc0e981db039a3c840d48f391e460cdc76c8895027a45e400c827306b6266c32080bb22f2011479780431d6e059479b84711e6a3cc479d863b099617c42089683167219cc59a8a65161615dc38d8185030e5754598433784ee0734791816104c2266a13bc2771e7622541c082511e46101c79e8f1f04c206d42428f2b01be0c3c38b814f066e04d419e88410ffd1f6e88287df23f5101e78f8261080e20b43ed880382a63b623edcf1f04a21b660a78f228cf71c742658672880f02ec00c917904ef3c7c76c840704ee3c7a203c153080d19d626691f8880f3c8c0e78f2d03a23ce40e58f2104c2)))) (q (q (ReplayFast.packedGroup 6 0x4de1c38f268153040c78f8057014e03cc05484c709c613742728f391e663cd479e81c700fa072c3fa91b7113214ac79b846d1e5e3cec38a924e8153040c37291050fbe08a476c80a91e4e04dc79587cd02aa11b436f8f2e8f9b5bbcb0f8f3a890b133c2424137826e5b5424240a984523b6437291050fbe1ffc8b280a7059e1f3479580a9026d08a637288011132094423784711e463cd47978f370bea06ac1148f2b026e061cad547cd814e1344002c00500d50b3e14282cf000b001412d46e582063c7c3728733837e1c260828f20814b029479e46e582063c7c079813104ee200a370c28d257e447213bc25108e209dc791413782063c7c02b80a701e60094370831f06420c747938f2d1e52071403d8137081621ea370c1031e3e029c079801d001e03343f780cf01de3b64791814d037204c48c28621a20a00043104485890a3cf2160c103058104de8c691bb026e49e4399427f865a195413f46dfa5ce3cea13fc27908d60e042939454814b029479d4171898e03cc01184e509ce13847988f391e6616040b8841504fd1b660078287051a3cac3f78ed88cfb45a4798467b8a8a17ca2e5c4cd1e6915a63238f3a84c74a3c13144899e6a0fc626c827b07e23b64b6e87cc8817072c79a427f89120ec4b6640a7814e040c78f40a7860e0074007827f08163cf4011856906ce09e437d80cd0df209c40538f31016203cc2e580731db2054c00794a702663ce4293852d0bce3cdc30085668cf3003c9408131026e3ce4293852d0bce3cdc30086d88b970c1c007827f08163cf4011856906ce09e437d86f90c82029c79880b510022204321845924663ce2205c31b1e5a029c13f8569060e008c007836704f2594420540a78ad2121479e831b014e3cb2242c02306ce4e6a053c307003a003c2e58f3309ba03342b48023062a0c3c7948f2b014e09c41a384850599029e1878f2b1e6a172c79984dd003a4edc00f8569016a02c405380f307020e4c78f8ee10262437c40084b3093a3b0a2e5c367090209fc2b48307004a005c00e802327361a6434f86bd1c220b3213fc56904fe3cf418a8f290b96474a339c67b026d09fe2b4830701e6008c13f84e509ce13847988f391e6619e413c83810ce63c7c29a92810cf7441cad74673804615a4183867904f20e4c796950d0ce519e60128017003a384413f87030c82138479984e71e7213947988569060e03cc011800f05aa3ca41898f2d081a488c1c080f781ee3c7a13fc569060e009400b801d0046003c06685cb05aa3ca41848f2b0cf209fc7929499120919e6385834d04e5172e00e8025002e38422b4c025002e00747088f27001e0c1c18b8f2d06ce100a279c4cf1e663e840d5868708264ca21d5c64706320a3412e882b113221ac33c406f80ae0164a5d8f1e80230cb4018827b0396003c79d83ab00d646e43ec87df01de0d341a3886310ee1fe445f88131e4605840378f1f0372159c00884f32dc61c3c79490d32d9242ea037cf2302c2072c00785691e5a06ec298806f03ea3ce479b85eb0a82179c3ce85cb07025b241f990d30ce70c4c79445cb82064aaa2b4c00f0726498c4ba8f390f3a13340de85f10b9e149cb7345679e46003c0dc861102623cb41c08403090b25d41ae91151c590ebe0e287dd00ae072cb618f290fb221dc096800f0012004400180f911a20c5c1868f271e56121476c84f327ae4f4c85d827b1e4a3cec1d5838123720ce40778f22875713940b78f3086731f7c42888130fb2218c0e2814d23ca14c41d783ab03ea16741b7833889e7190432a89211e6113b60e280570396053420384870fb21f7443b87f92d3604c4293800900220cdc79e95e91e62132c49096c30c824f5c7944487839647b2203c1c500ae072c0008007000600c40988f25100246349e988810c82248479886551e7a0cde267831b10f50b3e1429594857b3cc4b6e8f310822132c22a91a1112612cc49742599e5e3cc420884cb00b6072c00784df04b23cf415e8f2308f2017407687ef237248a41908f271e523cb432781bb2d025b0a15ecf310996072c007825101de3b648dc8f270c9e0c64203425989be003c19187ef08f108a64408f2f0bea072c0da8f3100b6132c958841125321c4c38c84550a523cf43208f3929ca4a1c7948f2d00f606ecb62880f247507ceb658f3a836b17d40e58f3b0e3a099c27941ab83963ccc7d084c909d9061e272800f030b0c8c3f7416383963c9c798820728ce20ac44c82511e4612cc95840df81b2058c8f640db80f60b648d940ad899e02b200fc00f060e0c3c00f40ad8372015c0e585f50e2a5454278401f8fde3caa007cf350396007c793800f099a3ce40568ed909a2036a056c0df1e625bc400f8f271e6a003c2668f3903ba3cb40ed8f1f0716074479181d7271e072c2fa81512c15003e79a81cb003e3c9c0da8eb7030e06ac79182591db202b40078f2d03b207540ee8f1f1e424e3c79c85f1029e08a479b852b03e6462409981850632200444c88b1118e24bc27685690ace4eec35696230ea6369a114c2591db2037c114400f9e6a072c0c382591db202b40d58f2301be3cc400f8f2700b206d418b80b71026003c78f81db1e7217c40fa8471102e3cda007c01f1e4e016479a81cb015a06d418b887b2376037c798838b04c6003c238918504ef054479b40ad9e6a) (q (ReplayFast.packedGroup 6 0x94479181b91e76003c2f585f10bea3ce479b845300fa02bc79984df0bc2149c29f94a11e61114e1288f230bea3cdc0dc830b00b23cec38e96ef04f611c419e8f31243a20e20c2c4e103091146791800f037a06dc79c8f2109be56a42f043f19e46072c00b800f0282150c2a28f371e72182c0b284cd1292251c8b842bf84a23c8c00b85f10bea0fc2133c4cb24dd05c61288f230996139c22840059e623c9c18581cb098e541c79e84e109ce3ccc79c8005247a5802002c017001e06f40e38f231e3e09440b88ed92b5e21fc44091650fc6099c00240db9e7a138479984e71e72105403e805b0396131c75a8eb704a608341098f251e520c2424480db0fe621ec38e883123420afc22984550d1214cc29792f4891311acb6d44859e561c74b7784e509ba3cf43978f33090a08341098f251e520a4c8da448589ba3ccc03e84e31e72139479e871d098e09e4139827b08d625dc8ad446b838e0724b74440d80ca3ce426681cb27a63c9401883f309ca137479e8f331e760a6438a806b22ee1f8c797889909e217b4b72406589c60fcc2068f3709c6018402a800f1e56121423585451e3e05543e687dd091203340328f3a8913072c1958325065a3cb47948f3d038a01ec19b44858396009c207841708363cbc79984c9090a09ec9eb945d1e523cf438c941e890b105c797803308363ccc8bb845b8e3a3cea206c4e308da14fc797960300663ccc79d83f31e560a7c38e917687e7003c00891b886730ec4974401181de3c8c0b093d31e4a00c40778f231e6a033c00b833929e642ec13d80111e52019c79e96e30fc612cc78f8899125e4aac79c43399e763cd40778f2307024f4c79280cf002e0a648fd87df1026214419c8f1f230214c41f8cf3723063ce219cc0cf1e6a4f4c792829923f61f643fc80ef1e460e0401896e322fa3ca4790833927ae084c796834727010196795829f07e21f7c4288065017a059c77b838123010fc606780df1e4a4f4c79581672c3d037e01880cf01be01ac791829101de3caa1dcc215072209e2160c017001e149c2968f1f0726051a13bc28506165bbc00b800f0fba46ec8fd82cf02aa099e1c0813e84c70a14b7789231e7508a678f81c5243d06ae0b391fa82e3005c007929482db005c0078141027e15141c08f390f3e483443280f3876203ca09bc321225903ce0be8f20818304dc0aa40b782a647ea056c4e70f5a4f0a054c4df21e1005e00b8708814f1a5c907401da5f657fc22d401781523cc40818f1f00ae029c03c81bf02da3cac07996ef0c82005c3e88f38802f02a4798916903563cf40568f2d0f5a05b47958229003a003c0128017016e0e04708840c816f05b479596ef018102b60b68f2b015a3c9c0818f1f071602da0b6c1ab1e7a02b479381031e3e06fc053800f0646102c0b687ef17263b620b6c1ab1e7a040c78f81bf00f202a47988057014e131c27084e70fea3ccc79c8881082a14d422940f382063c7c0568f27070e02a479891691e5602dc79696ef03563cf40818f1f037e01e40548f31014e03cc00e800f236e149c29a852d1e723cdc27390f5250e1eb4a3086b70bce17fc39a40b784525bbc0d58f3d015a3c9c0818f1f037e01e40548f3100ae029c00e800f02da1fb43f9892d016e201444288690a4e14d47948f3902e20334864879d07e508a6b7781ab1e7a02b479381031e3e02a4798832f06523cb4794838b22d202da0d5c40b02063c7c0568f27070e02a479884d902063c7c0df80a700f2015c3fa88810fe645940568f270c9e098a056c40b02da040c78f80ad064a0cac18f8f291e5a3cac1c280b6815b06ac79e807902063c7c0df80a7015a02a47988023091209ca0d5c0ad00460cb41b3827882db02a433e40ad804602b4195816d06ce09c2060c1031e3e06fc03c80a701e646148ca814f018105b679a826d015a102c32081031e3e06fc03c80a91e62015c05384cb07e21fd479e88810c86498c79c41378c02080205bc0a91e62040c78f8079037e03cc05391b70a5a3cdc29a8f3900ae1fb4402816d077205fc25f91f31e4502b679680a91e6245a408180a90cae102c3208f1f037e01e47988057014e03cc3f987f5016e21a4440910505824a0479c84e708aa105479980ad0f3a19e2056d26b07ea3ca41d8869723a502a605480ad05823cb2056c0ad04ce3c9c09b826b01520e040128017003a008c00795b5080504de05481031e3e04dc1148ed9035602b4054838102063c7c02b80230caa473cb0282711e7a3cec7958f2906561c5cb77829f1e5a07149e288411f7108a605481031e3e08a43f5426782063c7c1c380a88453040c78f82511e4606e40d580ad003a003c23296d11e6a3cec06681cb065e0c841958f3d1e56442c79341ab8152040c78f8f35090a04da056cf3502063c7c39980ac826700cc0e5917709de099c79940ad804a08a423586df1e7214fc08180ad1db205540e585271e3e03cc0998621220a1f7c24291fb09a23c9a056c025045211ac36f8f390a7e3cdc29381031e3e029c079825108de09dc7918f3b1e5e06e42fa80ad02663cf4400818711323cac0da81aa8dbf072c012822908d6040c78f85b3038e13343108ed908e21522310c025045211ac29381031e3e029c07986df026618848c446df82061ff2295c3c31e5108a6054838102063c7c01180cb04f2) (ReplayFast.packedGroup 6 0x132c067800b0c82016c1288f2300ba005c0dc81852d96224c44b888f2342210422a826708b2056400684151e5e3cb44688f33008a18fca8c41858016007c79e8f3501da3cac067864100de3cc479d82511e4617ac2f88f39030a0c349338f2c830b06e4265805b030a21dc468800d08a9061638e91b082c701bc7988f3b1e6a132c0768f2b019e02fc05e800b0c82094479186d906160614057400b80de3cc479d82511e46058c793864b001602f405f80cf01da1b647958f35015e0c2c2658185857e5244b00400b80de3cc479d81631e4e192c00f8f3d04a23c8c02e800f001600147958323030a3cd40668f330996139c20a8f3908aa439449740059e4e01bc79d805d001e0a1c0c380cd000a3cd20c3cf3b050e01bc798864b003e3cf41288f2306520cbc7948f2d233a44240ac400b80de3cc479d81631e4e192c005871302ea3cac1438b2282eb007c79e800b06460d5a0b1c06f1e62007c79e800b1e760944791805d001e0cb4afb93d728ba22bcb758f291e4a058c0668f35188605d4389871d06a505d61288f23003e3cf479a84e71e72072c03d806f1e62016c0059201061254ac795416380f601bc798805b1e76033c0768f2b1e6a0c2416c829309962b4a037c01f1e7a061c795806f1e6a09444cf8f2282a35b5c78f41018052105c20d81011e5d01be00f8f3d030e3cac2728f3b04a23c8c02e800f019a0c1c1968329065e3c9c7948f2d050e082c037864104ba46ec41e951302b101be1288f23003e3cf41978f2d03760ca4794807b030e3cac79d832d1e4e0a1c02c83072dde3cd438e8159107a20e48dd88d1245e1324266838b1e663ce478f841b0cf5007e0058f3b00ba005c00f86410c8e19147938f3127ae3ca479a81cb099e1c540378f2500860834014840f082e106c797941f1e6501be79d801f0c8a3cc43238f270c82002c03780bd296e09ca037cf3b0016007c32086451e623cd438a84cf0396191c79393d71e520c541288f23001e11bc2388f2f1e6e17d427884f3112e137442091b91e560a4c16c833a803f3cd400f8f3700de3cc479d84951e561c540e582511e4611cc7978267057a468479c889304b2040200fc15112e201bc7988f3b0e2a072c26c805b04a23c8c95888931132468422a8459082a149c294852d1e663ce478f845109be007c3fa415180de3cc479d84951e5603b438a81cb09b21b341288f23001e19748dc81511e5e11cc79b92b11126468422a8459082a14a42508f3282a301bc79886cd0cba3cec00784951e5603b48dc8715039609447918267057a468479c889309be04069278f3280df01bc232806f1e763cd438a82511e46138c79c85f102023a04238860a82031b340378f3504a23c8c2718f390be2358cacf80f38f8659d2037cf3b00de213c037800f01da46e4b5d8f2680df003c0798f2700de3cac07691b880df002c0798f272b0e0944791806f1e5a06ec79a84cf1e761c5c19886cd00163cd43978951129e456a037cf3b0e2e0cc4366800b04a23c8c19582711e6a1cbcb75806f099e25448ad40f39e76007c1288f2301e63ce40de81511e5a058c79596ef0e2e04040ac416381e63ce41288f23037a136c00f805d001e03b49148f29081647d20a8c4db1e760944791800f23ee3cac19087ee81e73cec00f82511e4603cc05981bb036e3cb479096b90dc503ce79d801f01e63cacb77871702a2040602c805d002e20f441c91bb25f20974a348f33040a3c9420d8043005103ce00f805d001e03b491487ef1e520c847968383233a209c4338017001e03ca005c40b001503ce41280f307dd002e0058f2b05523c941538f27040e03b413d8f3b04a23c8c02e8017001e05d43f784c7020202c418c831706223cd479e8f2d1e52061c0c284e705fe3cc47998f39082a17c422a887d10fe230c8b2825f070240fc2e785cd0f3a16048e18f2082033cec007800b1e5605d43f784c7054e3c9c13d82511e46040479e818709ce3cc479c864b037a5802080cf3b001e002c79581750fde131c1538f2700b20aa4792827b04a23c8c3239469237606d443d81bd1e7204042718f3502c63cda0dacf3b1e4e191c366807d12e23ccc26e865c82eb002c79582a71e4e09ec79d82511e460c1c1918321063a3cf47968f290c8e06ecb6a91f48017002c79a413d867205d2005c27b04a23c8c0058f27036a3c7c0dc814f027a07c4798413d9e761c74b7782511e460cf40fa8811102a46344208fb902b20cfc09e8f291e5a0b5c79e8213218e4e04b608f20867b094479185f52de107c60058f2704a23c8c0da8f1f029e06e41528f252dde09ec79d805d092a07c479e8f2d067a17c479c807321e90cf626581f522965b2a0dac2511e46002c7938f3b0e3a09ec00b800f057e04fcb7583931e5a0c340ac83f110863cc444c84cb2d95002e79d871d04f609447918017001e0c2c0058f1f057e02bc79881511086226449792c91e710546b77833c815f0c2c265864b2d96224c8d091bb2521002e18596ef04f63cec1288f230372002c79884cb2c59002e229827b2de2002c1288f2303720c2c02c8f3b0e3a5bbc02e92011e72268c05784cf09923cf479990f5036a3cb4b068896815f0c2c02c87f68017094479181b906160164b778f3b00fa02bc0058f33083613742388f3702a25b2c44995152376149c93b825c88a7))) (q (ReplayFast.packedGroup 6 0x4f548f640a5803a01e479080090702001c78f81c50016001476c8017001e02949cf8f23029a04c48eb87ff02fe21a409e40a58702001c78f80051db202943fc8153026102960028ed90fb20a6c0ac401d9e6a001c78f81c5000a3b641c0801d232a3caa00ec00b000a3b640038f1f070203bc0088f2304da13b2009c00704a60e52003c00b000a3b6400380ef1e460584052801304f60d8c06d401381823c9c0028ed90512030479380a5070200748bd88630016001c0778f231e6a033c0028ed900aa004c49f922f0fba3ca406d83b101be3cb40dd9631062e0cdc1fa864111a23cf43ce94a909921a5c79940df82a2002c00380ef1e460f0c1ae81a927c615cc7bc40db81823c9c00e917b014a0e049178f29117e002c00380ef1e463cd40a88527019e001476c93af1e4a081c41d94cd235a02c418c8f2d1e7a454c3d6879d1e7217c42e740a5801e005c09f401d8016001c0778f23019e001476c8017001e1f6400e8f27042a036c8e796e10149036e00580071e6a03bc791815101b63cdc2a08f390be20074793880f019e001476c81612dd607d206dc00b000a3b64003801d1e4e1f6406f8f250722241200ec7d9000a3b6414480138016001c0778f23019e001476c816123f5001e0a880071e62151479c85431e6e001476c8f2b01823c9c13b88931e6a13342f681f2800f3cac0608f270616001476c828502a2149c00387d910ee45ec91e825d0026115a003c017001e04fc0028ed91e560304793828502a2149c00580cf0702001c79c854101ed001e18580051db20a1400584d7003a06f4791939f10360b3c00392c31055007600580cf0039030600b800f072204fa052c27b23f501be2ac855f1a61002e00b800f01b63cc40b6800b09c63ce40e38f1f028205b406d8f310016138c79c81c702de3c7a005c16d000a3b6400780a51e3e071c0dc8f391e46030406d8f31000a3b640378f2702da029478f81c51e5a003c03193931e52002c3ec917b257502960528151802e003c0a0400b800a3b64005806f1e4e0a14b7791fa81ef06ac79b40a582a23cb40b680f701b63cc403180051db2002c0378f27050a003c0b78f1f038e3ce487a80a482df3cd407b80db1e6201bc793800b000a3b642a185451e6e3ce42f68277112607ca0a8c16d01b63cc40e281c902a105b60b78f2901ee036c7988063001601bc793830b000a3b6414296ef00aa003c0b6887b00fa3ccc26e80cd06523cf40b88641257d05c60378f270ad225c20b7c0f7001601bc793830b000a3b64b77805500f621ec0b6c0051db2002c0378f27050a3cd43ee81591e5e036c798846d04ed0566019881a820306e479140f79e6a172c79c800b00de3c9c18596ef000a3b64142810101ee08a479680db1e62018c26790f51e7903de07b80db1e6214fc79a80051db202cc06d8f31001601bc79384c91e66098cb01410181b63cc400b800f0282151407bc5cb1e71007691e801c81b73cd4005806f1e4e0c2c0028ed9050a5bbc265923d0f9101be037832d1e7a002c79a8719099e0c94794807b06563cb418380612dde001476c8017001e036c792820d01ee48e479881011e720194320846704de051c78f81c52dd904060028ed900aa005c0e4867511a200ac447810081ef001476c829b0015036e018829105b247c4035406f9e6a018400596ef0662001476c8055001e3cec14f871d019a131c03784851e62125479e80db09ce138413c8f391e660e04235807d01ee3c7c1c992e11e5903de29a86732b5e000c0ac406f9e7601bc2328f3080df190426380051db2002c38e800f092a3cf427384e11e723ccc8cd91a111265b2c49785eb04023c8a005cf2b00163cea00fc03322ed0036b708f228017001476c800b0c82003407b800b001e191c3258f3d1e620c8c3fd400b8016001476c801f00be3c7c0a9894a803f51ec005c0051db20a840058f3d000a3b64007806f02de3c9c32e8319003e48a40668f2908160c848ce8f2d104e219c0b68f1f038a0e2cb6a86e082df01bc005800f2372058e232865682b322043f1881a80df001476c806f01ef3c9c1f993d31e4a03dc798840d1e6903de0028ed902de3cd2037c00b1e7a001476c800f0632007c91480cd1e52102c190919d1e5a209c8bd88670fb201bc79884d90f9101be0028ed923f601ac019816d1e5e11b40aa401f8632001476c84c708161f2479884e309ba3cd479c8f330e2a4a941d581c30392082c7908f2d1e520f0c9d782071e49002e0028ed9001e0c8c79a80cd0396131c27284e109ce3cc47998f39233601f443f91a122ca002c00692ef00623c949e98f27277a46747968f2907824eba006c0051db20a3414c8f2727a63c92005cf35000a3b642708f3309ca3cc48cd88810fc621fc8b291a100fa139c79c84c703960c8c381800b1e4e0034af7806a801b001476c800300623c944828381072203da005c0051db2003c9de84b12d7e3cb2002c00f00ba007c79e800b001a0014795832302ea1bc406640059e6a0034005864100de3cc400f8f3d1e76017400784cb0e3a001419680cd09c205c47998893082a5a02006cf3b01da3cac14e800b02c63c9c79d80ed1e563cd438e806f1e62132c32082511e46003c0068f1f057e5b2c44988972342210422c81590a4e5b9c796400d82c63c9c79d80ed1e563cd438e806f1e62) (q (ReplayFast.packedGroup 6 0x2f4af1425b8956129484442598efe573a12ac6d1159909461538272845349cc3d94213a1be11da107c9090e8618b2105c68d27e20eea0fac3cf266a451a0f9c7c326b507c62fc95a50b09072e53a8e9083930a2c77e41b59dfa0a2413e8efe8357009c16682d3065252f20d2c55f2399061e35e82cb07b60c0a0c2c4eb0e3d05d636087c3219505c635281a482df1b0c11a82c682db1ba43d841598f760d14b2d41558dda4a5a0a8c425296504f622394ae82671d0439e85a127b904c690584c48203331c1e78a9c81e3168407840f7817e4ab420085d30f7a15c4966860b0b5207ea078c10b27b902d6a5a80b50ac615946ee40df80c20cb4ac040db947a5982060c4df276102de2da88fa8017002c7b28f5b05b23d7a05ad4b51c6252d42b08de2816716d472440b19c3e16fc72740ad9ca625ac73940a98152290c5108553145d02ae0eb817c815302a44458a168153157c50940a5814a3ed40a98ef8814b05840a78eee80fb3ae475d953480f31f64b13406b9dda3ba2033c41f26b101963518c1280ab0aec1f483cd0775012e2aa803389ea10942cf850e80572b7c2d0859d1bf500765cd89c91bf5005e3c784ba80271df43a7910c80231b24a00400f865e4ed2006c9cf140e0fa44f3400b80164144170902080170b9c16e901a8013104c9cc400780965462002c7070e1e138434e40038d761a62000c0071e3e00743f5801d07020044793800d000e3c7c0028ed900063c8c0a680010016033c05e8017001e00244828f25006214dc0338f290fb21fe4009938f0acd00260028003001100760038f1f000a3b640018f23029a000400580cf002e003c00e8f2b06120c347948f2d1e76587c00987d924c23c8200ec0111e4e00040038f1f00160074796802b1e5214dc792838f120900ae00e8f2d00223c9c00680071e3e001476c80031e46053400580cf002e003c10980131e42486c01580311e4a0a8c17895c4803b002c79a80111e4e00340038f1f000a3b640018f23029a000405a80b1019e0c6c2038f3d00ce1f641d7948e8023000400b800f062e0c447968f2900223c84009c3c302f900460038f1f001600340028ed900063c8c0a680cf04a90036002884c8007000400580ef1e560c2c1868f271e5a000c000800b01de3cac1868f2d06123ca41878f3d06163c9c05a80b1000e3c7c0028ed9001a3cc400887d92db2149c16085351e6e02b479c40118016001476c80071e3e033c05b400d80020c3479683091e520c3c79e830b1e4e0e3c863400981e2002a000c0010166001c78f800b019e001476c8f352da645a479880051db213342678f391e7a19540324001801a0044793800100070e3c13d80051db245541da4001800e3c7c0028ed902a6001c78f8003020200340088f27071e002c9cf800301521f8442080071e3e06fc790800d0002004c79580051db24e0c79496431e75000e00680111e4e00040098f2b000e3c7c00580cf000a3b6402a917f0056000c0198031230a3cbc7928381014900060038f1f0016033c05e80051db2003c03d8079015600040048f291e42019c1e187d90ff249f40984011800e3c7cb5d80111e4a081c00e87d922f60e1c12d401d80223c940028ed900625aec0354011800a3b640038f1f02a6007479596bb001a001c78f800b017a001476c800f00fa00440df81c703723c8479c8f23273e02a43ec87e322f622640608f31251a3cf493187ad07021024917852a8183002c0038f1f03723c8c9cf96bb0172001476c801701823cbc22d81328183014420b913e8153002c067800525ad0046b5d8011001501f60038f1f0016033c0028ed900f601e40558f291e4252ac8b6401d800e3c7c00580cf000a3b640778f2303722e4a009c0071e3e002c0778f230372004606780051db201548ac400d800e3c7c00580cf000a3b6479681c5001a3cac0778f23029a004479384d1292500460038f1f000a3b64005800d1e5603bc791814d00223cb406789051e4a00c4009893500ce002433b4013800a3b644828f250062002c0038f1f01de3c8c0a68f35038a033c02a827b2c0a3ca4b6187dd090d003600880051db200341488285003a3c941068f26801b002c06780051db201540038f1f1e5a0714009887b237623443ec800d1e4e0e2c167400d8022001c78f8f2d038a001476c80550016033c00988d10fb20034797807d005600c479280a5841a002c05e80b9000a3b6400b82790c8200a4a8c84171e663cc485b8f3a80fb001c78f8f2d038a001476c80550016033c0099196801b001476c80330019004e0088f2d000e3c7c00580b9000a3b6400b807b00fa00040048f291e66004c792820f2b8e3cbc00e800d0fb21fe40a98610803b002c05e80051db209ec14282711e4d003600580cf000a3b6400b800f02b2019c9cf800c80273cb40028ed9000e3c7c0a980051db200240038f1f038a002c06783850181004679680131e4e00740528f2f002e01ec794821300fa3ccc00580b92b8e3c9400480010702001c78f81c5019e001476c80111e5603c4060815501b61f643fc94510a4e11b479892811e72180405440db800a3b64148806b8016033c03540c1826245acb0a4011800e3c7c00580051db203bc0088f2304da053414a893e814b007400480010702001c78f81c50016033c0028ed9014a3cac0778f23029a) (ReplayFast.packedGroup 6 0x1ecc20081790ada3fa2264c3df137d0e962af93f687170f7c1f18a70821300b41f183df07160e94264810914e113260af89c50abe2702084c10902b60f7c1c589be894f1be434c4109874a0f7c1c5827f021111de0e7964887170f8cad6838b074b1e6408390ee87170f8c15ec2bd13e904261ed83e307be2a345e6810913cd0a7e54f855f15310a162e987b327ca073c11442278baa5a9210ac6ad0d563712016c227005a5014b1f83e307be0852113c3df0ae638b210ac367024103ae2cb89f8805b00b42a880eb0c4107a6633839f165503ae01683e307be0f6c3c982d70b66174c07589f91a66158c077d2551ab903ae0758bd913ea15cc1d38d3e81d733f42a8879303d21e4c1e480eb01de279c2b1925521d503be27b85930e9e05ac2c388b7117a449c44f880d10be15cc07787530ac60a7c00989bf07d6043c23b959706ea23e428a8037074a089a077cbab140a05948a340eb940e158c2b98d8881cf16840b584f7225e0ef202fc05f1519033e9c69274810b08ac11a802880bf2aac1f48a8080af060c042402d87c60f7c01694052c7e5872016c58d0f3a129c2b883e307be1e643c9812509a617542e880570a8a039c7cf861300b60f6c1f181791f06017c16b825d03f643e497b84091f4a033c0778ee71ea200042658f8f005a070418684c92276189c7d140e787b60f8c1ef80e703c20852073c7990f26184a02bc3db07c6134c2ea858d0f3a15c43cc879300ae454c03cc1fb0c25015e1ed83e309a617540bc85d107be049425385710a4e1e643c982d70c2607840fd80cf01d6039c0778f51042a3e0c7be8f8f1dce000402b802d1f1a0e2c14294550ff201e210ac21504fe04242e5427f97ba26fc89b8bd8842b17242c289bc80af3e0c7be8f8f1f4a3b9c00081c100ae0c3401684c91f46189ca65913b12363ea426587e91f3e463410a841b04fd189e24e84ab28be3e62264c4a309911726084810b179d16362b887990f2618242b887990f26184c1ed85d307c617542c684a70ae20f7c0fd80eb0b923352264c4c9227517262ea85d303c205e46af8a0702d60424b588ef31f0658fc88781531f5d16361ef84d30ba62faa269c5710c41129e2b883e307be1e4c0f4c7710bd9078e0b583bd0b0e4ff41f385b30f65034e2f6877929aa0f240698d5d1a7e2eac8758979140a164c0b584f7050e44dc9ee889b114a078c0f4913110aa2034424858b0b0e562c23b830b09a60fac253949a81a717b43bc94d507921d4c1d389f9128227d44f3859302d613dc087851127ba226c45290c12262215440688490b16161c2c6958b228e11dc18585c907d6129c01a80d3227518863cc87930c11184666b855f19b917f61b3934e8beb3a342b08e168bdb29c44c483a71551173e2e686ab0a8117365938be70746280a2e5c10f13e916162c28a8f021a261a2c2c10f021227aa2c0ccad0d4a32e22b4cd710d4a35fa2b3c56714921a9452945678d561a8c523454b94161aac507424387c60f7c121961c88a7114c6b245478f2649522a0cbe113fa0e8c590453f85ea35ca29bd6a71ae914ce10b91d3241e1962082c10502f514c627d85c50a7114be3ac8753192d14b68d58765197d13c627d8c4709e114ae53a8e7487831ac41e0419387a6064a143c5932d2902be14380ae8a531d7461b45078b263f7a279c6a32c750ba635482e889e316549fd44778b4211da277c4cb253105b63dd816c84a30c7c12844ed85ae5aaa271c6c12581137e270952489b709f4a2d44d78d6e566a26ac79d14390a8e3de82a289a31ae431b44cf8d6e58e2266c0771e99074e0e9915e898f1acc53c44bf8eaa2df2259c74f282912c68a293ec894b1adca7843438d860d0a250c6a5244912562678b6a89131ac44b944878e96557a16dc77b05b512162cf8df088ef0f4c989446b8b364c8a19dc593174d0c6618c833a82c71bc40b1445b8b4e464222cc7c311e91156a21825f229d114e50081eb154911462cd84250abe594a223c4812d3910562cd85fc8067185401986610f6a0542206c44f0a8d102e2df956e880f052c7da43f58eaa198c35991cc862b1b4c18a43f388fe49ec23e41858d5a06121f8c74f27b90fbe2cb816b11710f0e273870c8783167c3a443bb8f46446439140f18e9e03c21dac10b0fad0ec640e87e8875f1f0c2d3860e8757109427a810b28550e4e35193208327043c2d08192872318bc423830a871f0e3c75386db1d590e3e36886d31d450d4e71a8d88867f3aac75986cf1d610cf615295c086771364327919886731a94313433787aa020c2d190cd05dd0cae37c86990d3e1af486943258f221dca18ecde50ac628c218dc69d0d320ca438743158f7e1c7a188d6590e6901ee03d917484df09bc79f8f4081f7152c07d8db086170f2c1ba4309865609e2183c12f1d890bfe35c863c85e3141c86a41c98efe242a019c553006506d60e481b4859f0ea4337839f13b501a62658068858f1ca4393879a85831504b0742bf86ce0d94a169488857b04240868a988547175c38187ae827715242a3813b27510a7e8a2829b926e215c1de429994ce0f34546429387aa0f3c5b1429189be4812031c06328f10a363a78df28013135400442779e2e128c78a42739e8e3f62137c07f1e7e3eec1738fc6810f035c01680872335098e00c80230245097e19592a284bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x483c19387b0902b158c07843bd82d60a1c99b83bc90271b2404c830290231f5435595770e41203e13696449013185c27b84250b2a12ca403c6cd28951a5e2418696900b1adc3748ad08e7701743de873b0546537c197944c86575944b2290df0655129e37c8dab094d0dae1b5835d0241200e37c930e90031adc0c947ff8df21eba3fec12f1d8d1fee37c94fd0d3506ce72a81b28fef1b0410147f58efa43623f9c53501111fb602e811929911fae081814084ef09dc76d47e99de205847db454785c20222126c547049a3efa3f3c153029e3bea3ebc73d0e8a1f5a3f1c4f507e11f8627a81c88fbf13dc07847dd8b4a49723edc4f50a751f462ab94848f9b1b6c25047c9813e06a23dac23b29d91e7e2cf91cc8f3b1df4ab3445187c60264364830481871ac422840b98d621854ac14061823a399202ec7c90f6a1e7406180b900c20174b44879e8f6b1ed4acc89588f6b1ed4a3f47c98f3a030c05c806100ba25341ab8f008f3f018402e82b1036a25323cec79f12be0d6c3ce47bf8b4a4c423cec79d0f6b56444a147ad91ee4de23cfc79d0742250a3cec12b12f51dc635186cf0e3d1d262cb82588e871854330862c8e670f640ba47298b4a5a4a38bc74d2bbd1c4e2ce91cc8e130f341e78a6e8dcb196c731865686531a6434e83292c351b8e240841c8dc310fc2bc87710f221472254c6cf09521c7a36fd0a3211e1a1c82d46d988025a8a34bd43d26ae20da2c6cbcb0b1a3052215c1a9004205f2208cd5b1ace16d46a642679466350201bc4ab006e1044133886f08551a262e28d5c8d071d343a78e048a5f1d5c297464f8c9e2b1a242ca071a8234bc6ba8d831556042c242467d8d86544205ac5770b4a1492054c0b5015119ee02d84d9234519ce27d8d328bc319cc2f04013879e004a33cc7bd2ac519de2cb8d328c8f31746b9839f16410cf652d8a81073e2aa2139cf4704e619dc7a44247867a0a94323820d06b6091a33bc4ab1fb919d636482028ce717a4332c7bd0f61193e55785a31b290e36425838c8c972c4458a83e91655191e19e82a50086083402e936f08625262321c61303a2182231fc5950c321b3c871462b8f7a1822313c77d0b2a5992310ca03074e2f9a0e2c7790efe346a0e0d0bb055506fe0df8f0b0e323c6a0dfc7150e2e3c220dcc6bd05921a6a0dbc1b7037e06e40e28fe6836f18840db81c11f6118867d68faa8bdf42ec34d45cb82a6052c77245c99ef6057477545bb87be08cc1bf45b785723a1a044c4ef0fce02222c6cc2d0b8a302a2c4d12b1cf912a6254849f0d150196995930300c9151e1c394248993429c82f8687214903fe02e804101fd0116022844c89830d741ad8404874b55cc2d0859f15710e465d88bbd178246a45da438f871e0e444f1855513a90e462ab856319290e3e4e98c7b0aba32221c5ceab1d661984750433f9c3615847484313839e0c841ad840283a7074c0d4430b871e0cfa121c7c30b4e1cd426080e901a5064e3dd93d881df167c212954d02a1034e2609209097501ee03d8dc30d6a2ec203dc6b30d622e1a016c0d3005a1e4c03d92551ad101ee03d879301a603ba03dc0d30a8e01ec69f87992d1a034c2a38d7300f634fc0c986b10991064e2a380d30326361403d8d3f0f32090c6bd90ef020e0c4c332830a8627090c0698d7b0c2a0b5c875838b07220884185cebf1651064e069807b0a8e34fc1218d7b0f320f8c3be802d206a0e2c3a883c9032635cc330968b2cc9064e3cc80d300f6151cb468d3e80f71e4c03d85510ee215840698a0480f70e2c069802d07c60f7c16b807b0a8e43ac0b58aa880f740d43c9925509ee14143a883c921d62aa44bc8bab074a4fdc009958b2b2e226c452831322622034424858725fa064c18585b70b761a0c0f6820900f516163558f4a8a8b07ac2a2438b8a8e0e2a2a2c561226d134e3a686ab04b10f6e3a691d487170f7c0698be882631e643cb81308487034c1ef854717d200b406983e30a8e34041c583df0f261e5c1e482d70ea243ac6ae8d690efe05ac1218bab1a7e13dc1d283bd07ce0f1c61f88b71176449c44f830b0a2a086431c89270c5635ca1e3c5b312721ecc6c443a590b2217444f880b11764fdc0c985ef187d004e27b816b0efe004c9ee85ef03e9090e069854705ae43ac1c58d5d02d600b46b483e31a021e5c1d28d89078e0f6c6c084d30dce361435586ad1ae634b4121934689a7574c34c82b70902565c89a932c878f0b5c875877f0ea20f24985892712220adc45d83c7265a1b3434395d31b010e96069854705ae43ac1c58d5d02d61dfc016875107c634043c9879707920e944938911117621541de83e70f661ec42d986f90b12360424184c9a53634b21d2c3a507ce562c42e83db1b021be43d786990b66120498643db8d4a1a9c6b98a771a590e968a787b11b0a1be43518d8087171e4c1f180d30ee62aa213fc89f27ed078e62e86b118a5034e3b383df0f32034c0848e2c82f313ac39241098ada520ca7a842f08825262069c38b02f20e9c4fa84c902f200b41f1903504fe04243b383df07b60b5c27b855f074a226c89888550f260f242f680d303c5132660e8178871705e4016933e84ff0f6c923817987160f7c016876702120f8c1ed8793099207f47168bcd17be2f742b281eb02d6451c13f880d11a645249a685b317d6) (q (ReplayFast.packedGroup 6 0x2b7e362920695b32dd41e68cd095a708ecb3e499d8b42267255bc5a10b3e2ada568c7450a1d2b1e17687a2956b2b8416142498b420922557c7c312612a3e1fb8b4c94f3547c3054a77817e0d52157cf8b055d294e3de840123be294a539c323056510d621a8bac845f0d9c868822e8d031a049678a6f8dfe124a532c3cb1629298e4cd866913fd297e06d8667143d1c2e95691ff07fe03de07b870a94a721bc9a94a4787fe1bdcabe444b886e112a50bc5d30c1d0fde1ad8a47142e199c1fb8be2942f0d6c50b8be7148f0e9c52383f70cce27fa4a5c59f1a550fde4a58e2107ed26f64de8db30b3e37d2523ca170f8129065208df90b363652520c5991c81287eb2f8df90aca287a51ec6b929da13441b3964b202e21ac1b18328845f08f4117802888b710ec22d84d1145b444423a4a2b965a168c52f4a298b3e2972511c7990a45112e2258858943b547c3074a1b8ae2303a50cc0bf07e5285e15f83f69427091c32d406f80de48623d9d3651465100620085d90f65267e29c86c1133e090a505c9ff074e2f8a433d2a110ce18224c8c9911416020c4da45558aaa377c2ae8a1a8aab158c2aa8a2a941f13d46d249c98b3e2ad24e2c42505191a9e35384832b45270e5b783cd1995270621284b2937b16642cd8d9093472dc41e68ccc9343580c8b1499f8d9a28624cec3d3021e0fc2469c5650ab228aa1fbc3f711a50456217811487ef198c1fb89ff074e0d6c5f1472d8f861cb214cc299079e0f545ad48e58b46363a2e8d5b30f2a15c430486430ba223922c4c5891c9925fe6ed812708f125ee3528b0292ef4f9c1d3858c92e702ec6ab49718d6e1b9c395496fac2614842b685de92bf298c3378ad892b305ac5dd49518b8a354a4a7c44108fe0104290494daaea24da4a5c76706b64f8a4a4c3ff019924d63cb8f5c925b1acc48d43f786b60fda278c4f10eae2c6c3378d4689e324b43378d471ade34942788d54925b2c6c58b8b1d09e22c92490cb2b0cde35d2473c6c1048523963e180cd24421cba424c11f12411efe2c9859919e91cb6360893101d243ca1fbc3f7206d14e63e192b4890b58f428f41358f86534c09a860888cb1e543c8872c87ef231c49688e5126a09b4782835b08ca19f41fb8be52a362d143df8bdb137e14e455f848514e2246c5ec453991ca2fac5ed86f304da11943df87c310da211c2d9872917b213d429c47bf890a1efc4e0855d17f11efe2aa8563138519f61a4867c863b0c742aa855d14451eb62d48847268512163e187bf22c21ca21fbc92d04da1194472893521a21f0c78287670e9625241f388e72d0e0ac41a4884910de086439483f703ba2fbc82796a1075e567ca1d848520661e542c787ac929324b4472893506b643443e1826d1e0a1d9c1b18367072a21640a08071039a076c1588729075e567ca1d82190b1e54b498e83a717a65acc24489f488cb1bc4232865c928725b406649359292250c1ad826d17b630a449a8bdc9287250c4a4c949074e27da4a4ca73267e09b42ac83a7126a27e24a3c9471c66159451849478ab2484a4a1c35b17d5239647288e9229e10044379686927f03f40bd493589f6171429c453d889e04b429e492f8efe185c9f548bd8efe22f229cc7530cb6196422786cd0a724714a46492d86b6234c3358620924b2494717855d148124962b285591459248e13688e905610cde35a83369243045c014491b89ea03c2489c5a10b262b3a47dc779279923e63bc877b1d3523d66b7935f1ae923a686888e780e22162472c4650e06341a469c35b05e9231e1368bf0918b021415648c3a3b61c7a1dac56307690a6e1e783e92a8605ac14d48bf8ad64d8245ec3cd14f522e608e94d691631b0486e44a185761282457c5b9290d225e0b58597112d095615d8254914b1f1486e48998da2204244bc91110aa244a44ac5a71071224e0ef80cc8dfb1bec37e80cc89bb1beca3184dd0d31162e15d858a842f085c169407d810601f226bc3e1261105b626b816c910f510c443914e91230aecac7488f82d613ec447458b890613ec0b593a30b1502de24180b6911f28a47ed457f8afe381a26bd61709ad222e46a88ed1599221e0ee8da90805176e1a083470199037606e92ee84ef176c066427384e6054c13b8edf093e12ac76e4883aa3a05f42ec94de836706cc0d848818bb2214a33cc3ff0cf1204e1f1881290ff54bc728487d8176208a43dd5211ca107560ea8e5a90e71b2440843fba88617641fd487181d2028202ec05d2ad1021602e80848bfb01742fe431180ba0c42437c05d2b950afe02e82be81830174060486d80ba513209dc05d0275055602e8154800f0174003486b80ba571a007c05d001d21a602e962a90cf01749d9486580ba5582122c05d0489045602e811487f701741fd486380ba508242ec05d2959216602e949890a701748e0485180ba435a427c05d1c21213602e942c90970174914484980ba4eda423c05d262d210e02e90f49083017487b40cd80ba0332014c05d005120fe3618a0887bb16a41ee949d03e6095a1fcc3f9255920f636492069077025c18148398d925572418c483106d082e30b82bb041520b60ea840290570aecaa248278c2e0722412c66b0f16109440d873f0e822bd4a77481d8b3e1094061873f0e822bd4a59481b8782554a40bc35f02da448c26b432785aa) (ReplayFast.packedGroup 6 0x4dc3348b0514c504de591839f18bd015602a8137059e2c0a1a7c3cd19910b3e0308173888210bc431416388ce15b407d90ee826f0fdc09b964702c62d341614163826e2824360834e826f01541fb81370d7e058c533934482c704dc118834e826f04dc02a83f702e62c0c167816309e31cb4503416396060d7402a817305862c0c16786f307ee015409b858f09e214bc3e1816310da16cc396800d21fa24dc42b88ff9736273a396c3a10ba323fc62a44f18f864a842e886f1108d05ce02a83f700422b2c0b9834f8d0a04da0b9c17305860d3c02a8753004204dc1fb8767106a3174278872d0afa0cf4216897f88c211d219ec33d0ed11cb662086cd0f4624dc4778ab289e3328c2cc8c84869f01541fb8021026e20d462d8599275905ce1fb81370ece05ca0f4cc5b0b361664634417397f61664679413780aa0fdc0f485a9147e591c50486ef229e510c5a6872d0bb24c6c3cb872f026e16cc190934308060d3c2a8835d01d25904971817312fe113c2784a3f80aa07a42d487c307ee28fc35f879b14cf0f845d94a3f87ee01540f48b0305860b3c48286f30f860d740b1886d0b6628fc52e83a113ce0f344d44a3fa09e40cc3a58909113e012c4958b7c809714dc00683a118ae314c0258c54920b15c41a942cf8f8622c2161c3f7059e55220f4c05507ee00840f48a6705850d4e23382ec867b08e443142ed86c236c2161c76d03d20cf417694892a16107c11d876707ee2fec6f5835319e657cc1618ab50d22120c51f476987c20dfc08c886285db015401083f705da20d452e42ed80aa00841fb8acb151e0154010904f067a40cc3a589271146244442a90c10ed22c0c0f483f705da08e44318461120a1b343d191c70a6e4eb45728c570a52316a572c3e91242012c66242ed87ee0bb2547c05500420fdc5478acb906a319a547c0551606119c32b86cd0e960cf48198021209e243c46d891121821da41fb82ed04321e8c29b805500420fdc9d6883518a6536463042eda066008482783e106fe20d40838c5d18a6271462a41e980aa00841fb8ac700aa008454781e92912542c218824483d30fdc17681e8920b1cbc482865c867b0154360823114120cf2559c46715662aee216843d10c52ace360969d08f212049b18836867b00841fb8835067a297662483cd169d20d61d089fb1402281c4f389a927e627d219ec021209e0fdc3a58b51121e20d419e4647885a118423c433d96a21b0462e8c4918c22d3c15d81712a8a1b34240872f28160cc460b41e9867a07a41cf8b1516322c9458f93f315fd0cf63a58b1315fa3d3c5874055960601542c7833d14ba191c3e185770e52121432181fb00e62ce2323c0550b1e29743238c34950f2a1c2ce85a318d92a165428acb0b3e2aea542c5a10b46366252ec05507ee28a633783a112bf26242d089f48cdf2a042d08c548493092463f859d15090cf602a858f16060cf45ca864716d63004337895f0b3a166c52e495f980219bc4af85a3165d191e3608b44867b01541fb833d046228a219ec05507ee1d9c19e86470b4219bc58c4a2b8b42167c5594a2994560e7c514405580aa52242218b0312f710c4431405596060fdc4bd8055151b0d74533d443229e0774af042e987422a0202acb03170e0ba45728b0307ee1d2c5528a6715022aac3bd891110aa01541ae8a8c85d32c0c5c38b0306ba0ba24cfcb7116cd0ba682782e907ee1d2c4cf83a1140e0e843a58339122221545cd499f8672243c41a891111da312462e8c61169e185c15d899f27d2314c366808328121cba5c3c35d05310ba6581835d0532413c17483f70e960ce4488885511da2e1c1d08a0113522e4c5034b878672312462e8c61169e185c15d95f10d190bae1d0800c85d32c0c1ae829907ee2c0c1ae904f06621d2c19c82e91222243c42a8835170e2df417583a1173728044d48b9380aa279a175c33918ba0bac5a74b878e96413c19c890f106a14dc8e3800d07420bae6248c610c2e0aec9a082eb0902020c5588c5296a32e1c5a886a516a52e1e35486b319550ba61fb835d0e960ba45be8b87074227d44fd8a0113524fcc4f34b87989231847a78b4e96fb33545bc8f4f1b050ba63a583f706ba413c19c890f106a0cc43b68537238e00341d08c4918aa318408582e90c520a325b8ccc300aa34ea490ccc100aa34a219cc3391f3635ba176c2ed12412dae2bb87290b4a584c24291ef167311f4031847e92f72c0c1ae8b6b07ee0a644bd8ac78dde115432c497b92421d4c59c83f70ece1d2c323866f12f623dc49b95f1158d2dae581835d16d525ee359897a85db0fdc5b882ec96d7478c1fb8b6b272e453a5b5cb6b12412dc6337853696d72dac58a8b0e96d70fdc3b3874b0c8e19bc1768b251e9e2bfa58ac39f16292b967ce8ae4961f0fdc587866f18992a1e541859b150d2d368a7944303ba0fecaf04b4588722ac426287d3167f444423c4b01a1fe4e9a515ca2b18d2168c5424a2b8b42167c5414a2994561684514497b92f62c0257ec3f716a219bc57e4b3d887228b45584b398ef21dec59e88f896270fdc655866f16251cb629c86f70f8624c4896834f0e5a0eba59ad6af04660d24ae84b318eae1d646494af581062bd2596c3a113fd2ca637880cc964f0aec0b583be961739842da8e38960b0e845884b0387ee2eca57ac10b0001))) (q (ReplayFast.packedGroup 6 0x24845b241b1836214922b7d04f00aa15ba292c5a50f8615dc39486092a3e4582168c525104e0b440108a2885a3209c292818b00aa1d9c41a80a90afa1bcc1688a8893a34eb46a0483588aa20d44e94827831614941ae882713a2115444348278ece02a4b568b8b08aa1acc54145258a4a0b3c81a456f86722052292c35d0ade062c54680550e96413c4e8855101aa209c48789ef11b63184a4b943d0432107c292835f179115be0c5873f0ade0d744e8c33900aa27bc2438c668adf0d7422ac6ef08aa15ba413c551167a40ca0c5c35b03164c9a3dfc3e106fd1c0e74585991c29171e2c8859d159d15fe19e843300c10bae424885106fd0a9623482ec827b0d7c424813d10c5062e1ad818a84ab154430980a883170d7415289df03fe09ec02a876703160bac1c78255238e2d4cac28b5884ab0154630852f0ece0e3c3b7891711de319c624825518b90bae619852f00aa1d2c978876f122e245442b90c116d623d42798d510c2e1f8466a418b93be15fc41389df054a15fc0c58571080a01542e382eb2135171e233925905a6015438185c70ac6164c51a4703880a2c342b18593001a27b44d882bb20b5062e233925905a610140ff827b00aa062c4e9850f20b63ef429b83e909e6333a2bfc2a513be07fc54189ef15963182152c35d0e06277c0ff82a513a21efc2bf882798aa164c62c457f80aa1d2c3ac92f10ede245c48a88a70afe164c58488271ab12c2667889ed13d713d458448279d82209c6aa457f80aa1d643b78915114e245c477885716ce27ac69b8d3b05760efc2bf8d3293d7339467389eb09f62c260978d270e751efe3df80550ece02a42be8a89a0c6143e28795408f7f44845b882d08a1f143c60182bb0f7d143e28782bb19ce164467449d183fe01543b38cf915110a96152858f13a21a4c4e9cb090b3230324e8c7bd0ae20a12349ca7d1619143e3498df6854b33e423383e100aa1d2c484889f13a2274c8e6874118aa4f74287865b020e107c1bf82a508f1274e2a88c0113a5274602a8759239a15444e88c018b522d1e3de828493a30e84461cb4713e913ce3ac876f123a1f5448b88ef11fa185cac286d1264213cc1f488c28e070d744ef8a290e0519ce3398d3091eb14dc47a470393a2413c38189df03fe01543b389ef18c22b2c297838f23992b2e02a874b2662107c8ea8c5c93df1d2c827891110aa0e8447f8a0693a31c0c4ef81ff00aa1d9c4f789d10b4e4acc544cc2317de47324f7c0550efe1cf43a2877b152233b41da89ee93a301543b389d1120a2fba381c9df03fe29fc3818a838e96413c47b891700aa20d44e994351595205661191cc8e07277c0ff80550e9633e447b89171506205454487030e7f15441a9470388ce1d2c48488d911ee245c02a876f2bae1cfc3a08759043218b462a841f27ba041c1bf86570e0611e43e9813095131d2c47b89170ece02a4611876e902b5ab440a876e95071d9c4e8855106a602a24e8c74b1212236447b89170ede1cfc3a08759102a31540a893dd13a2042c54148158eb21d0464089db102a2a224efc2cf13bd2fee2458bfc979705cc1af8bca93bf0d744ef8bf982e64cf25f8c577087211d423f91110fa612f25e7c42f1092584a4efc35b00aa33e44ef81ff16fa308c81a91cc93bf0d6c0ff835f0aa2277c20f8bcb8a422f264bf88488a4b14943cc837e97770e8450089f313ce26a47ed89f8950f163c28e49df8aa245344ef8b7d01a9277e3a58bbb150e5884651856513bd2eee3a583a1186a58845004bad879633325d1c02116812c1665b8cac960747845f046718ce2332a550d1d117cd2a4e73783c3179128ee0108ad89333266454983cd14d926661e783d516c119c61e78aa080ab2c0c1fb80550ce22e8c51d8b05133128ee4bd83f700aa19ac5d18c5c82c716940b140d581aa28ea560c5ad15812e8e02a8ba30cd632da5d3c6670cd635b25a3c55f168d2e8e581897b00aa19c4aa34b9b9d3e198c75441b18aee22e202ec1b128ca01725c9c42d067929e62b885d314f22cfa5c3c43f15e12dfeafc94d680ab01541fb8c63074201545014b7d8ada0d4a531ca630742293e5278a4896a30e846314ae388c211ea489c9131a6d25ee5a8897b15e12ade55b866715c52dc6382865896d7267c6a04b51847a2dfa4ecd24b0ae2119c6d849d393b2157c2b289d295db39e43318e80956f2bb43318ae694c70fdc65686631965272653196991391193e55b864e968b0f3c44b4b3fa55a4c548ff4b398da23a52592c40503fa077a589c121005210bc29142c386922c4a02ac055160659341618055164a2c0c598c34904665abc8e982ac90d3119c4344b2f938e1622592c35d16052c5623e847f08c21132589c6c32a652c3e77b82b28a93033495785dd0a9104de11d950a80ab015435f83f7026e2a3c5d94afd869a4d4a515d69f1a75224630c84831121216e42d8d8f0b2a37a2472d1571ac104d651588e4801f174cb3191ff0ae24ab409a800f0c152b963a087590eaa2f146388da519512b0e3aa8b3093b327642b18c7e816302c42dc8e2a958304748774ab58d8210b459f969c9567198cb144a8f847618e2533cd390ac627fa472c8e51581298eb4c8ac280ab015451fc3f7147e198c6bb4a3f87ee26865968c5e8e5b52a44b646698d824a6c2d5843913422ac209bc05507ee) (q (ReplayFast.packedGroup 6 0x10063de84008d071d2c34147338ea257b21f7c77f07dd19c63bd93e8841f1d3410741f58efe07d2315c0590f9d07c62c881f082671cdc09941a58b3206920e1c1c3118105c63bd8170810f128c04345558aaa58ca140c28111d50eb613e83ac8913167c2444245848a1da22c0c5810d561a8c655450980962eca22bca8103d6316a1dbc04f253d0b7e16f83d5079a2a4216fcb5f079e29aa025c04b0ece0f5c33882df0aa20d7414c85d11716104c1e6855f19910b7e1ad804b07ae19c439980210a4a022c02a846705be25ec4e142df94ba1d643b7891702fe149c1b688fd15ae23bc1db82df1599104e5b383cd19850f5e045835b0e7e0d6cb258d770c561ccc0bf867106ba0d6c11982d70116149c025836d00aa119c62092590d9a0bbc28487a9076e245c3b78759264e31544128c52876f09ec32088d711de50f4a4b8837159a00f42098209044a206440f887722f60f5c22b919d076e0ecc8258ff3210a09ac41647a980aa359469d881d1a511e2e57c93268c5718ac399c35d00961c141ad87328ce319c4045469387423172338c35b1209022e025805501160d7414c852506b61a4c2a892f10ba30474a51410182021574102456f874208164c483d5135106b654083d5169d04065b483d51535022e080804b07921d9c119835d011602a498481ac81170d6cb258d770ade04043b3804b04660d6c1ae878b0afa0154611876f122a1e0c3a5808b187a1744414408b80aa0d6c611876f122e235c119836d04f6352c69894970782347c17782050115174630b85d08adf012cb25823306b60d743c58055184619c4157856e8f170f24984873b8e0a1cce1d08c49079e2a02382c989079e279a0e4cd651a764dc46a5410180960154080835d0a4a0d6c0e486938f16308c3b78917113a1a4c4e18af1083e217438283cd19865214662470596ce52145b4469398461dbc48a891705321e0c3a593590c2e107c0308693079a330c2e88cc48d271d2c5b38b690fc22d6a2e8c4f50f9514965b983cd199d040602583c906ba19f429281c9107a04020e4c7670aa206b445c8bee835b06b41e794db0aba26220d6c9e70aba3312080c04b06b60d7433e85252c9604040d68d771846185c02a874b0ede245c48a88b5114e15bc2e8881b0d263b040e44693989627a44f58cd88ba31e2c51585b30e7515be2b7881b29b906b602a8c610eb234ec694881b196d040602583c906ba19f429282a300aa0d844418497035a17442b78577215a120c08045d18b4a0a8c08e88b900c20fec236826b0e0a197a2b7ccc1079e2a5a0d6c5a5079215bc08e88b90e7618040d6456f999e0f3c552452586ba0d6cb25856f25e20abc297804b04f601543b789152182174434985251a7a206c69545258f121ccc40d85248e671e246a084f318a9174602a852f0ba2396440d8cb719551a4e47a8b048adf15bc315c23309ad174650683a118e515be1ad852f06ba592c025827b00aa19c461e8bf929ba19f485f92f1055e206c3c485259a5e13cc62943b184d60d04155404b86ba012a048c6c901225952157c6c904660f7c2dd835f05de4a7c04b8305055e0c0a177c81308a20abe1a082d483174e943b7404b855e062c025823305dd022e24e82d702fe02647bb80350762022a025c2af03160d6cb2580550e9616ec67c810706be14247f5804b08ce03ec2a885710d0a47343a0875927ba3152025c18b04661494b25835f0a123fac1ad8cf9055e0154025856f1242174434981e88c4727ec2cc89f48ba3163c31582a3110228a22b7c04b03160d6c2dd95f92c960d7c2848feb0a6633e415780550ece10144cf858f145215bc05481e91fc60e1484d456f846614942dd835b2c960cf408c84610cae196c1e18b150c1251d43c796788097062c119852506be142467c82af009615440c5964b1fd60d6c02a88150ece15f40c5835b14520a8c3de88530bb221b2025c18b2c960d7c2848feb06b633e4157804b133d149613584f186820ab2025c05506b614bc2a8876f122a430448b889d2c9613c4514804b067a1e8c2308ad68a135abc37982d487f7211c0d642ef8b7614cc177881307bb006c94f42ef8d920f7c299883b10c50abe0c5876705de0abc36483dd07f61f1429996ae89c757f480243fb8b5620e21eec4390b5615dc51684ba855f062c11983df07ba1b0cb57834923a64c2415742ef831608cc1b0835b05de050c41f83dd0b5620e421c85230f7a018408f81fd0a66218c082925708c20d1c32b865b083a037c3d487ab03bd0f760c5817300c2592c7f5835b06c20bbc02a8cf917964cf42a88c3510290bbe233856d1b61062e4bd835b03150b4629b86b3238d06c65e7933c8317062c16881b105de1ccc1fd84e3206614bc284899f25e2216c1ee95708a1301543bc877b267223e418e881b1ba5138e168818b036220d2177c1b103160b443e18055106a2d34292853912621bcc97886cd0de20cc42b782ef218616cc4368a2885df01549788d750a5e1dbc48b88ef10661e1c3a588271a822de420f85090fee138c03f848105de20dc31181c91a2914968279033133e14bc02a92f10ede245c42b84f10a4a17424cfc05512434bc440a4525933e167c29248358f86119c2b8847508fa276403986c10b4e1164321884083630b440c58163169a06c2413c0550a5e35d49ac8d828a4b) (ReplayFast.packedGroup 6 0x1d749af8937113a1f42389ca591d2207ac57d467f85762e4233bc5a10b262b52056ce2f1d1e171405640b392d602cc05643bd879e0ef2339ca4d196204bc71d466fab4e3ac2120d47d04820ede1db837e8b03198430a80ee8adf1f0c9a18643258915664a58dec89e7347c2ae89f2895327e42ae8d4282c7058c6908597152d116633b8a9887b7235c477943d15ba20da1ebc7550eae3522099c13323990e6e69184251a690e4e3ab855923990d0e46185650ac634d204eca65160d019e033809d06850dae19687b085e31d2c17891cc869f2b948e6434b8ade167c2cc8db4861f245c48c88d7041d0af62d9867e848718b43a38514818b168406241638b46165454e41018f564732075d1cd183e1d2c47b81a50b3e348a062c59315390156760867280970d3c5b64021987a012c4e7804b0042158c62a80210aca1574025805518ae0c3c62d4055804215942ae804b00aa315c62d8c5d117e4b9494d8163083e314c389869718b101962d98458809704041d080eb018a00844d489f51186262410286a90b421d9c0108bef176601941ae804b13de003c53c410181d600842a8876717de2ecc032833d0036207a075c0eb17662e1c03240eb87420314010855100aa27f419c824301d622fc972963f280a107c503943d11aa0e6c42a89bf11fe17441b540eb848603141d080210aa22ecc2e88101131203ac02a83db056f107c99e4243818a0e844d4877b0042154402a874b13f615644fb929b13e6166c81c89bf0ba2081448788f306ba2eea062cbb3018a25ec03240c5804203141d0824311862ecc3b3874b13122fbc4fa89fd0b421a9403283d70cfa0d74533932714f2279c3679657140d090e1218bb3004215440b9936084870e845d9802113f615644fb882900c903163b380210aa22ecc2e88bef00ca16ec08c881e804303144e780c500420ea458840c580420192045d5ad0579019e36180bd0696098417e4065873e551a010c06718c2019c02a802100ca03145aa808b1766012c11d877b035a0adc62f933b0eaa19bc8e640c580420314032808b0486019c02a8bb300960ada187c5a52d190ade3a58a81035a314c62f93df122e5102121c6bf048614e421a92108117019c03280210ef62ecc0258b4f18ba2a040d68c5f07ea165c62c406580aa019c3fb8bb30096022c0168233061e1b1c62f8c6326561a8c3678065123a0adc3ea942705f90c3e03387f71766012c04580550b0200b462e8c5f18c6185c3aa932b0d9e4d6448b891d102223bc3ea86c90952314a062c02100ce01541878bb300961dec5a78c5b150206b462f86a90b3a0312187cbb32c9a1fdc5d9804b011600b4033802104f601542c082d718c6316c62f8c5d15021b3c995859d123a247c3ea8811119e1b24187402180ce2ecc025872500420d745a78c6318be1f3462440218e4a022c5d980210096019c13d805505ae13cc6f3891d122a1f54860895d12c2318c1c98c668e4b00842d48bb307c21f0ca07806701162ecc01087c3227231540258c5f0eaa317402a881b1162314a010cbb300961dec03380550e4a20cc3f8802116aa297462d8c5518be1d540d247f190661c940338bb300960154119897b18c6317c3aa80650fe20adc409430f939e25744b08c6318b60c3c6294833976604dc03387f7004229743928bb300961dec5a78c5b18aa317c62e859907e91fde5d9804b16691fc662d8c5518ba030c629472597662b040454713a836319a1c9c6a30da20e4cac28b830fe21c7a033c0671865070e9fb81c28adf364c2cd8df6861f53fc2758185082a06f439295fb061e1fda279c7bd0ba62cfc06484f280cf019c4bd8bb289e70d741144067996e01543ac87130ede245c42b883303fe019c3bd808b04f62ecc025856f106a588c2798aa6906b1dec41a4857996e20cc12b87131766012c1d08b2d264e26a44f387cd85760192389ccb70f9a20cc033808b00aa1c4a396c7c30e5a15c4950882d8c8607ea389c6a50a0a1c4c1d08a29040a121c50347138d4a1dec3ac83a10f9e081400787128f9b32dc03388331766012c416875904ae0e8459689a913ce281c00682bb0f9920b641e8cb70eb201541d0882c907f0694691483d8f7622c241dcb65079a3302419ccb700ce01545d988330d4a14143ac874b0ede245c1d08a290f9e0d7412c89e689e713cc555483580aa588c0d28a79153d20ce5d9806704661d6402a83a106ba0d7c177882d903627ca033cb0d176620b43bd87590116015419c83a1196e20cc3e782050e26019c45f47138e2627ea419c06700c120b604588298b76209e08f856d103f0bb440ec45f10c509de2ee82768fef07bc8ae408b811631840458c328fc30c7c13c45098d7e178a045cc230a1201543b7891718461dec3a58bb301161f8462a8c5718be13d430c890a8fc31dec3a58b2d074218644fa89f709ea242a3e4c145270a57e405d81cd0f911d2608181428a13142456180550ede245c3f08bb3170e31845d982cf0f9e1d2c62e86a506ba31243a48c588fc3142456180550ede246448b874b17660e8450087e1170e32da3f0c77b059e262446b86a5287a107c1ae87051212167499e89fa8f9f0ba44c447cba98235823d5cba3157d1ea63de8a168e871d44abf45318abe2072296c7570a5903663ae853080d30364034473f90ba018239bc6ab0e85)))) (q (q (ReplayFast.packedGroup 6 0x4b7c23881b723a651d417d41b78042196c0db449594ae290c5178a592cda14b420540df86ba0dfc2b685770af2146428d835f15d21f4c23880df1c3a125486994750e5e0cb413c901f0de2212424b841c892b0dfcafc835f020e0d7432d82ad2a6e0b1c24a86b70d3512560fe8405004240cc567871314ea06de6bd96071ae5037e574847100e61f4c1bf856d2bf215dc0fe85190a3615e42a8835d080a0d7c1b0827b0f8a1e6c350866721a64dfc53c92d5036e133424a80df083a0baa24ac5df0f8a0a640fe84050cae125429b96a92c52198c4f24a7986be031c064884904f21074526869517f9199e1bf85190af215dc3e2879b0d422ba423880730fa60d7414c856d2bf2146c2a884050cb60ab4544835501960c8c2f38667001a4f9c84990771ede40ac84f9083217a00de31480368ccf1f140fe8405153e29e4b5496290cce2792574c37f0a360d7c57480bd109211e4158846104f12ba61bf851b06be0d84574847905620ad41a2827908c20baa574c2b1056a0c7c1aa49e5ad522774932802093c3040c09f49dd99fa5aa40b1881493b727844ee89db23522792573d5d7264d2b9684590570d0e4272524ce131e9e33ba2a5c54b0d5a1ac45244add8d561ac463a8dd707d2338224cc1cd09312b5602481811311265e1398d2c82cf059c7e881531e19059e0ab81671dd50b561ae835f04660ec43b982d50f1e0c0a4c9cf0d02c240024c5d16f06f62b524c3c40503fa003448281811316263c4cb8993130e4fcc4c24ad595120ad2567c02118fa2b36010800d137227c45258a550e9a3d3a565cffd029e3f3255bcfcf029e3ffa54fca750b122a7a555c06b2bf245bc07d80c7017611a44a9471398fa07f48e38e250e25125624a8aa7920a4f9c552cf5520b1125624a80ad153f3f4c0a79002953b02f413c4a9b953605840a78eea95373ec40a98ef495330d7443181ab14d52a5e3a6938a952b4f844c44a9186ba129420d82ec951b292c65b89da894b1adc252869895171fa44e74a89818e02ec1aa42e985d22aa2542c40503fa003480295fd14061f2c8d489fe9507177c9f3909892a70d54b334719aa0a319a24ac719029e09bc7e48fd71f9e254c24a47199ff2401c38c8ffe94f302b47e28c6294eb3f540a79004911f29544ca8a2f146e27c45258a11111e26e2536cadb07e129a65178a431442292c5288a110066295a1d5cbbd0756295a47fc95d0e9a23fc48788db26e638f474185b51ccd26d637f8c2e92bb1df43bf8cfa91ff243ca0e895d11b64eac73d45458d5e1aac4da8b5d171a2e745d2854514d123f647e88fe936f26dc5368b61171e2ea42a28ba094d728ac43148378efa1dfc67b46e3a74e20dc20f86e294cf23dc49b935f0c9e3a242df8e4294cb1b4c73f4a4d88c2195a313c4250c4d27265cd86670cd63a522c4c589015900161668004877b39d41de8e1a8757375470b8af71d3a0eac72340e79c2e2bdc73880e71a2d193e8d590c4826b04d432789c923522a12149c293132a216c51b8a2101ce27c21decafb077a346a51ac91121820e843d18cbc945b15c440f41dd83ba54c218ac75b062928ae24792a893d727ac7464a278a0e39ca50bc91f142e1d343a78e02942f02b43428cfd142e0624a0e8e19227a392250bcdb71c5e340c7478e53079a4d52506c6cf167127be6ec8dad0e12365a4f5cdfb1b7239ec2c08e8293d311cc15949df997e322464f8709194d27665288e0d0ac23a0a2fac5f514ad1f7e34187790fbe55ac8d489371cf659dc57447df95de29447068e6707aa1f7a4ebcaf71d4e39c47598e8d07aa1d6c457471395f61c4c6ec83d500f927563c8878f0fa611cc26249d39cce4fdc70649cb93961abc35686ab1701272e4e58baf0d6a37024e5c6b10d662e124e3ccfd0cc219ac5778eab196a399c5a28d0e906720cc75045898b1202c433089c7161502c60588e690b6a38fa2c4c9b10cc216224d8c0b11d09269e57b8e171ce2345c52b85451d1914ae35786b31d39072e53a81cb0a5616d472549a59fc6403485489cb216214d40a78a26933f580c4ccc41908e9260eb01847492d72adc3a58cfd133202b45278c2515d9258623082a692bb3a0c6878bb5079a5072245c48b0251251e5de8ead1a2e3a3465d8e1727e63aca490ca7f0742313c6528c9d190e004c545491f977e2ea45c78709174124164d28983134e26cc4d8829b137523fe35786b3149123f635786b315ce39e46848e030a8a397247cc92b128d23d617d83050d7a098211fc769047e218a2f2c5e50a9d23be66f8c6f1b7e2e049f98dc491872ebc4618e7891d7328467f8e77174a506473e48c3995a3a7c7018e9727e63422384c5b90a0d0a4e3848293152920ce5748e5f1a162d1465742df9d620b7cad3883280c7013c031449986c204fa094c129004a1262460cae91cbe342c89b8e0491731adc39a48b1abb2218a440c6e71c8921de806814f1fc52176027841910c5216e5178a370b8a2962261c5ab09850a9e153865a90af27544f285c513ad215637e826b0d3212440664005800a1a6a3f4c7e9070e0e0c7e847e99f8641123f3c7e70fd120d656191cc90672bcc7098d1301ce39b2059d29f06fd013e027805106fd02b605980ac905326544f1965713e11fde6f1812f19111fc6afa960f29bd1f4615d86708f9b33ac15d8b8c8e4b) (q (ReplayFast.packedGroup 6 0x10140fe85df27ce241480190590576114a4b7c08d0472037c94f490783fa177c9f39003120e57f247cc1fd11f113761ae84dc8f671ecc3d1492d90ee1624805814f1fc11ff63a68779152e23dc2c48937218a241c3ae892c89bb13740c18d8d011a08ec119821903fa037c20283610eea04ac0a185510ffa177c54f47fd8532471c29b86b314fe1ff2496c75b19251ff602f85372c521ff430a8a970cc21fba26ec1831b1a02340fe877506f60d840a184dd1dc1060e1ae81828ccf26b44d99167135d0f561ea8aa889c728fc4864249884a34fa0c1c18301be023411c892d001a101440f84e28307037c0468233047608e44968183151a09243334519940a28fc28c46678afa199c431845f0a9d199e202800d04e60a642d98a7f120a1acc53d8667126e12c452c4183aa42060a496c249011a08cc202823b01be08e40fe896b13ba091c496896f08ae207c054496f880a07f406f808d046608ec124896b0472277449687d30afa11c44b749dd953624b6a9089e106f602ec323c09b05a90926124808d047608cc11680df0c8e17d480f8bed0599191e04682330532101411c823b03fa037c323810306a601ac054824708ae1fa462a8a81169e315c29b87fd1259191e04680df0afa119c5098467011a08cc2028249047207f41bd8ee10cae218ca9086e70c8e008402496a905a909261ae824881b7158c06d96ad0aca287c8d48dfc93b307ac6b4429b9c2e3a3472391671d650926046823b04320924546829b08f72a1423d8a510cc2295a23dc66b149d060e2fa81fd06f62a640c1429b81be0924006840505360d4c271429b8536037c046824908f615f214dc08d04720a6c08145f5804200ac566447b88ce08e411981fd06c20dec8e5865b0cae09ac5498a992c22060a034d085200a3c447ea806921290a6e06f857d08ce09240468239046607f4a9089e106f6196c32b90d31cde29ac0c14249811a08cc14c84050476037c341823903fa11ec12382490536040c4b58a7504e6115c5c58a5f067f14ac01589d9067e38a42fa44578fd2115c800496bad5227442b1896a85371f4c20281fd0aa215f4238829b12d625ba4c8c66b14c525be1b0837b0a9e543c16a496b8532017c8e385372d521bc44e886b30b4224ae0858132853715443e98299080a08640fe952121da0a6a124c08d048e08cc14c8405047208ec10c80df1256040c1a980a90fd2092449fcc6318ca24ceaeb8c5c9257023426ec24708e2196a23dc08d047207f423d84dc9097031c5448b0e89bb01ac081c103103e050a23dc08d04660a642028239047608640fe80df0aa20dec77083612a4204fc05d809b05370a6c16ac18105d10a6e29b96a914fe2b9a046c0df06fe0d741af83b70166011c038808d02de0ad41588341068e09e414d8d8d0ee60b543c784dd060611ec42548f98e9a1f2c76547fd83fa1de43bf95fd1aa21ff462848399aa2246c6a047ef9a9a1fbc3bc877f1a311fbe48d8d3c88f757e449f85df16490a6e1ae84050fde003414d847b08ce138e0548a828537003457884050aa215f423386570d9a2a344c484e313e2278c52c8a43053628da3f7c1fd0e5611ec03584672bf11cae389857c89c71c640fe890d09c51c6633593268a5b1ab43558dc284e707f43bc95fd1d9903c647b8909126e227cab589d2811b01c40238af106ba10141ee81fd056a0ac418f82790e2657e4046806b0eea0034054902920ea400484d86290f95023603882b505620c7c1ae829915e210140fe85510afa1dcc095878f0f220d5405f8973011a272c24980f1001a4f9c2969077205618a484f40f199fa101454d827300be274448d80f109ee366a389c46708f114664998a0682671f5c09941b7818e02ec4a940df81be08b40d880df036e1462378c53715665aa20dbc35d036d199e5039035125514b60fe87cb13223d4a28dc3a10e3106de0db80df0466146c296847108e6148c3ca87911f0914b62b68361028607f47708173295e04140c1451b86f6037a0dbc0df036e14661bd84cd82e614820dbc17301be08cc1ae8299080a15b41b0814306f615e42a881fd0476148ca57896f0b1e272c08281831dc211c4123865b153e14dcb5489dd0cd625aa0c1c405001a2b5206fc35f01be45340c182c3036205cc06f818306ba1dd488b837f023e207cafc81b7229a0d7c28e893f0bbe1e54592953310920d043f7896108ba267c20e41b783fa4534202806b02e60034382854b150e4f9c54188f91409060e1af81b106ba037c88b877506fe047c40f8183036e01cc0b995f9229a147449f85df0f2a1e4459282fb02aa1caa17dc5df19fa07f4202802120662b3cb5481cb14ea3b4483b902b0c5220ca0dbc35f05620ad41a2817310922b8c13c418382e6060c8a6807306ba047c40f95f903fa028c3ba84050a3a177c3ca82fb21a64dfc0db8aa70bbe0d7c5e48a9e836f272c14c91c70a6e5aa40db8f570cd6249217dc5df03fa101415683552a760c8c32c8021159e5aa454f41b7801a5aa44ee855d07421594647418383fa453408f80a306ba10141af8849103e2aac49f85df27ce00347f690031ede060c4c440df86be0d741bf85770af215b428d85192bf22bc406f81b706921b0cb5782ad2a6621248e9848f156106de57881fd0aa20d7420287c52aba20e435e80212d5231f424a8a9b14ea) (ReplayFast.packedGroup 6 0x146cb5489df071b36243af838d1225146e4e586850a3625be1d08c668a371d4c28d83a114ba160a4afc4050016471c4aad095210a41e40448f7092673864ac98e148b071de42c140b1816226c2489c9390f41241e3be8d5e8c3f187c35886b316f524166fd8e1709d6365a45cc41b08ba0c6a459c6ab0d62375202bcfef200a3c4402b8f70912f59ec17e485d88c20c6a0e0d2df038120e62d8955c90330a343508e1a8f8f1aac3588d2a8c3f2e3435a8d8e89f30084b548102895f2424a9384ae806b0084a7b80772d52413c202836d2046187c01a82e1041203cc4aa8b57044a1d7c40c90d509f21f1a416c6b70dce56ca33bc05f0b42274222cc6771bde165c56440c5818a11622a6d04f00421d3418596a91212244446c90c10a9a4ee47588e1b071659cc6ec47efac521bc430a8cfd152d1f861af86068f9b37346e5876318ed1cb63a6890911b25aa4b1489d10422185417894948e371d3c76787cd1c0119768888bfa8c0f0ad43f082b08c0b177c314858920ed180e8d58a668a9b00846bd44af9c2637445078e4288c7072c2ef905929ee46ac87e410382063a621dcc07b038a1a0c4198aad121223641c889d7138e440c9d58dca876b575c6358f8083f74fcc74c41039a163d3c5d840f394922e42073c5f12009037e28f85210f2a2174194408d86ba023487480df01ce08cc2dd964d0cfa0edc0598683008e01c433a81030e0a152c07981c513e2278c52c81fb132903ce33a80210d7a03cc5f783ab8a961c14ab88353940e121c19cc7191519040e04680df21d2039c11983b70b7602cc023867500e20f7420281032d520ce4afc8a9b2a3e124c4cb43398ae20bb40b3846722de031c1dc82b08427181c302955c8207023487480e700421af42dd80df04660edc0598071008e19d4181835f2b9211e49cd90df0d3103ce2b882ed08ce118c109831a81cf039c09b80f30532037c3418103038a27c44dc8a4b13c629644ca86b303f7225c51b410381be03cc006808d01ce1f0c01086b712e222e40ba95b30d9a1bac08181fb05520fcc2a8820589c6281a0fdc37f07ba124c19441038ae207ec1db96b5016503ce073808d01be03cc11d80df011a039c07987c3080a040c3a4820500425aa419c816700e60aa4a8896cf0f2a20b219cc021095e0a6419c8551155234fc48d8d4e840b037c04680e701e6040c3a482390f8610140f986b712e222e4ad982a90dd60fcc30289dd0de21f9a081c0df011a039c0798239080a15c4081835303f6008439696a90f2a059c154951083f715c411c822d0f862a4445c8175089a0aa423f40f38f860dfc1af83b70166011c038817508f20ac423f939b0ae203cc3a4935b004222cc4cb40e7811a037c10282190476039c0fd831f863e28a451085a113290c7e14c8a0517de280caeb8a8c83f7003410c857106a606fe0df8a5714a258d452541bf93b64c9c5468b2d2352281a073c2050476086420280df01ce07ec0df831f00420ba42d08d3e863f1d2404685eb01be0c7c0b387d30552091c51483a508a611bc5f783b4863f163c3a48239011a037c1d583a524ca275418f43ab81be28a20dfc0df040a086411d80e703f61a0c14c81bf00422e6425788f7126e2fbc257825d075646ac9af8e4315e6246c70941bf840a08ec073874901be08640fd8299080a06fc0b3824717de10143f4860318c906fe06f820501ce086411d81fb0a9a1a0c14c8551037e180c1238471038a23dc49b825d0d421b3432e83ab2ad638f4577891b1c190eae7238e1712362bda12ece4b1c36246c57d41bf8532081410c823b01ce037c046822d047207ec202854d0aa2180c34189dd03c2547c12e84990c0e181416690e724ca06fc1d546a1a3564f320dfc1c5077a46ac9e686cd037e4e840ae815307ba3dea301c3a112664c9a2eac6d31af5153611c823b1532272a1dad09b20d6411484880af21010c7e4ee860702cd07ee14c805f238e14dcb5486b317de04d43c085a1275a20e209ad5d70fdd039e06f820504761a0c11c821905321014046857102060d4c18f81670fa601cc25883b503f6163c09a845324ca244c237854d0b66180c53a89c701cd12c60108707061642740ab8fd683f710142b881670fa60d4c3418299076a10142b8816719fa23dc49b81fb0a9a1a84237845321bd07ee2d985d5096207ec53a838b93920e2a350c5710a9a118c18d878f0f2a18221dac57102ce1f4c14c86a11396169c101926508de15342d9860314ea2adc38d80e7a64e039a18fc6830532017c8e385372d5258a437886b30eaa4dcc46d83a11452243c62a87450769081606f820512be0c7a26eca5513e2295c4dc86dd14b10c7e10280df076e2bc4059807106fe0f741af8acd056a0ac4a9b831f04f20d5423c80bf0caa4e82102c0df016601c4333837f076e2bc4202808d040a57e426e8a9a8ccf097487382b489bb0a6402f91c70a6e5aa435982b505620c7c873847f0fce154433587ee88a71aec1014205816601c41af837f0ae2262c1a9806b04ba439cb33408d86ba02320c1c6671375023626e81831b1a023411c823b0466037c4b7812b120a29fc11d823303fe08b41698405001a23e4139820511ee24dc006840508a6241c4e64905880a003447c8273040a07f454c8aad0092272c08288f70302281c49b898f130a550c4c64453801a))) (q (ReplayFast.packedGroup 6 0x579404682cf011e10141c4924b0286013c2268027083e1b3413d837f020e1dd43b9855108e61e3c3c8860705620ad4320832d06620b741a38169209e1c347f583c328ca029454d93e721263c3c8469083205600c406e40a58d0a00344e881a9014a0a3428b80ad1142226c44e87d52182232c39183031ad617c418d416985ae0cc42a881070d9a10140bf86fb0dfa1a74179816903ae4f0c3428215064602b413387b30eba1d7c62b42678d0a3544133851711421f543918d6b0b6a4dd2191cf0f1ede0c8c49442158d0a152c19180ad042a1aac64887b286473f4c0a98f0e83af05fc0d78a9b03ae4f9c78789291edd05a6083800d0a6e27440d48add09ea144c450889b113a1f548609131119605a40f08cfd0d0a1f8c18d83038eba0c0a18dc1a91ad654fc2fc85b526ea02b2181d37712a21e820b4c1a913a206bc0b481d719fa1a1405287e3015a1c8c1818d6b09d647746d74303a6ee447c6a942dd865244941aa429b8636032c0024069817a02fc387405780d208cc1af805706925abcaaa95d080af023402b85d100d20d846d880a90b7657e4083835f046610143e2964b08ea107c23e82dd055a0cb447a81a72aba1af434280211b025aa424a829b05fb353c6c487251a7d0b76153825121c24dec3f49465134a24b4a224069811a015c2e8808f00d20c8c01f83bb05fa08b411d82a92496129401082d32d520c0c0cec405033a41ac7b682dd20ad0bf6191808d00ae01a4202808f007e01c42e8837f05fa044c1af8727054e09441948db100421f2405487e918c90eee046808f0713107419e432380ae11f2034c08d00ae1744047847d00e200fc0398475083e068417e82190476091c925844d00d20c0e6d880a880d3272c202830300d2422c848909b246e3db2034c6f100d10c0e04685d1080a57643e487e903d2297449f42fd811a17441bf81131b6202a40ce82ad21a63d5a0d0c32306a9067620291c7211642447b684a316c901a629b96a90c6a433c6f34057880a023c366808d04f6154419e8027004a01a416b82330b76135c083841d0afa107c42684730c0e0ac41d882b52ada094c19887c515261af434281e32aba0bcc0ce81a103a6015c17e8c65071a04b41c48a9b0a96295c52c966d07750bf638c86930671015e02b81619e22058480241d38a6e5aa44e8851711421f543c54069811e01a4239841c80d30234167857d080a023c03482fd004a009c303823b08f2129401094a92d5240640e98acd0a9e3b8c54d41d386f6074a17ec069004a1544202808f011a133c010904f2d520b3c80c841d12f6107c2398683159a03cc27c82fd06f6172c2e481d3893204fc43e81d285fb3064366837f020e145c14688a10a4a20ec6ae88f3106101a60478069083a11cc0c1c183065a29ca0c1c70f14ee2c3a034c025011e0234167857d12f6576420e826b083e11cc54983290f2a01a41bd83ed10f6153c0eb91bc80d3272c04682cf0afa149c0128551080a0dfc15a81071512439c09f8183153601a431e8339038a40641468a208307003410287e6811f0f1c3ba83c7030616ec119808d067a009c05384e1080a15d4afc85df0ee61e3c18182fd011e067c0cd834111250f1e0c1808d067a009c05396af0b7608cc27084df0f8a078c35e8bfd0e0d078e18181a72ab907463a6871a83530f1c6a84183830602344cc833c8307060c2ef8183011a0cf401292ab0aa2106403080270a4e25ec2ba81e308f200fc1f480610d0652fc2d984810d9a101467e9501237a1a1490a86ed03a209e40d4810706f6146c006854711021c2450345479eea421483c8f7120b6151c816451b8d0a33f434184050a361bc444087090c3e25bc6ec8e1b138a3a8230fc61f1712141c7304709a80e138c49b807b11ed146e2028a75238e14dcb5482d10e5a430ca8143e98dce04a20f1c4e10d9a137c0f189cb0d0652fc01292ab0b661064240865b08f209ac039803f12c2091c67e8685018206a44af810707d218f447b89370a36281a31ecad9138619ac50243e993961a0c20283e90a3618f455b896f120a141c73a463d8a6e5aa44e8866b144d146e10287a687d31a1467e8937127a23dc4678ad914ba012ca7f83a113dd081629b87192d51078e38780c72379060e2a8808d067a1064030802509c21b340f1857d0256137c23c877300e600fc3c881830e1e031c0c6c2011ec5060e046833d083211e401f897b00361f240308481080a196c4b0824706fe041c0058205031a00349f38aa5030506363428cfd13960fa40c695030a3604bc3f18c8a8a37368c7138de51c7213dc6d243e98d0a33f44e583e90eba04bc52e87e313a231a45198c7f190e4f342758ed487d3272c1e383e90ebe1e8c49e88cf029e285c6a284151a3d0fa66478c7b0e1232321e3cc5707d23312102c40504de471c48f8fc90e3a3f3a005c4050016471c7ea9095210a41e484f87f31ee1078e2a8808d067a1064030801b004a009c27084810d9a149c2a7812d2a42126409f8497242a031c05d8695013e06bc0e98791020e0dec31e85750a3609e40f1800d13f6081448941e38d061a1467e840503c65aa403d83c71102244486094071b1122064e1960713450f1e1e3909e83c7084451f876f122e0e8452e81e301d5146e440865b1512094c4af851b13f60ce4489ca21146e1c2452c451b8d06) (q (ReplayFast.packedGroup 6 0x5aa406b802700ee10d46c681a909ea0c64b1487610a6e1d3430a81ff0356096c227829b04320ae430a865126da18ba12dc06113a252f401096a9086a36340d484f52c521d8429b874d0c2a06ac012825b0573198451d81ff209e16242ef90650a1e435212dcd8d035242cc855800d02863f940a78535201e42d4a3293c281df03bc2cc85b7057229943814089a97a0c2c84381ab20ba53dc83d806103ae413c293841d09720074a0390971ee624dc04482e314f5078e709867f19dd040e5068d6e81df24cc70595c280ef08cc177405b804e00c4202808d00b607ec20b806115e2078c22f8077004203bc08182330b76181c14d95f914d211c42584103804e016c20b8af103c6117c046803103f6117403b80ef00c210141698103118623ac69b88ef09d60c6c00f847f007e41cc12d8f6a86371b7c6b74103880a016c20b8af1004e078c22f808d006207ec22e807701de018416981d11fd6008418d81030eea007e13d84711096179c2c4908d2126428478790770e2a007a18dc2d3209e008403081fb080a41e484790a30dbe0c2c0d3834b121e236c3ba827b08e2181c78890950432127c6e3801e81df0234010806103f600c4b5489d103520c6407782330537181c238877481df58a40d4876100c2274427a85371fd6413c16980ef0cc2290451d8f4a81df274429b8feb209e0a6c07743198aae003214dc34b0b320e6c26440efac5206a43b089d109ea14dc30a80ef020e0dfc10c8785152d078e230805a834f2b6429286cf134501de00d8025004e069a02dc0270062023402d807701ae078c14d82330c0e11cc3ba429b811a00c402d807701ae078c14d877485ff426c84e8fd115ca4204322867285370094013807700b6023401880d703c611cc303884b06f60c940be83ec83c70094013884d059e008400d84052d520c2c85181030466181c239881f01524272081d0191fd6251c0eb86611346153206bc031149901de20e808d00b600c4202827b0832018408195e50cae36344cf80770b76041c3b9878f01ae078a0e3c281038e18a4838918720810a0683d8629205d08568519085205a461c82441e3804a050c2078027092e54040659465153e09e49f39083208e3f1418c90a081af413c29b89d12c5206a406b874d0c2a13d43b08dbb14820d2c43086d30cc2204203bc4190062040c32b84792bca00946c68143011a01842a88076838f404c812824d0631040e046841900c2120402d8021004e00c420296a92ab22bc4526830b020641ec85182331d260e2c8178b970c523a62081c0212d520c2c34190192ab210141698947020641742a694f700961494a1b8d5c80b7006c01280270062023402d81a78d321a7c3ca86bd059a02f4063809f0319016e01881a70cae36344cf808d0062069c32b92031b1a177c20c826700c21a1467e8025080a05fc2a8814300ee08cc2dd86bd020e1a6c85d82ad05e6035c02d85892126428481590470e2a181414040d78a6e2744b1481a9001a1d3430a84f50ec250449fa40778bbe1a1467e840502fe00fc0f1810701de016c2c49083212641dc8508f6f0c8a1c542558dc880b7177c8519085212a41e47b8909f1faa016c26c807701ae4a0c05880ad038e1f9436b88d081df272c29b89d12c5206a430a87e301de198456c40ef8fc603bc41d41e3864a06ca0d3c41908ea023420c82670062195c03087c50902103c202827b0aa20a6c16b82330b761af40f181070afa557485d8527034e0bfcb5489eb13de08546c243038a5a22cc74e42ff947e10146f3891702d2255214dc551011a106413380310cae01842488481004a009c23c803f0afa0a6c08381b30f2a0014063813f0bc90a6e4e586830d0a33f4202827f2d5227ac4ef89ef051a0e2c3af829b15b20b764e1866113450a6e07888af1ce10a367b89095095641e213fc9cb19fa037651f80dc842b13ac83f9043204e461c84b4169913a14dc4e883c127ee348206ec2111bce473448b89c308260f0441d4031811a00c40fd81690b5e0cf420b80dd04fe1b0425d4169811a0cf4046803103f6009c20b939b00c20854146812b004e483cb57904f0042105c20286cd2d52406460c845f08c22bc40e5868303ae177c231909f02d241dc49b861d15b610943e6890a851b1294119834905590856018821504ff1184383426784760bfa10ac031011a07ec27282150d7a217210ac031004e4e6c00d8025011a139423088b900d243843ca809f055a0dec0d941fb88360cf20ebcd0b1d4232bc5d88e0503f639ea0c1c90f051a4f6c46d850a82ef1e1c6ce84f882d3413c20988f7126e350451987a681bb47f402bc33d035628aa018c05701ba02345c9803081bb0e2404640a5829e400202bc031011a015c0bb808d00620cf424780210832018400e8027014e015cb57801b09c212042d78ad30d0611e423a84f90aa215f4052810706fe21ec12385e511625162052c6cd003a35746ce8025080a277c0528711018e0cb48de813f1f8a19bca2586170d16104c13f88f0814b277c00e96a92bb2094c079808f0a0e04b42d991ca811f5aa41c64057811a0cf4247865d0e0d00c602b812b00ae5794047808d059e0e24027844d2496009c0188233014a1c1c0c184730eee1e3c14d40a584661dcc32d878f065a434c194837b253a44947379465104610aa018c0571b1a) (ReplayFast.packedGroup 6 0xdfc26b811306be52749a28175281e04ac10b805b01f2181c0b48021080a5aa4341904f0f8616a464c80ab09f203cc0fb8adb02a505a619e808c82a757e4083816902a6107c20c84730a2a182444d916109ce0bfc2aa838f0ec64d9a0a9c153083905a622e84710bd218220a9c40f0836125c06584e104f2071c10a40f9a93a044c05586f303ee07e419e8b29149902ae2d4959f219202aca19405b811a00241bf81191459007e1ae801e806b21dc0ab81651f6d005e00b900e803f023419e802700b603e42dd82d30042002487496a9080a00d4383830b1f2e009400f84dd0286052c7eb40f9811a016c010800921d25aa41678027080a00d400f95f901f2593403b8a0500420c2c3838fd70962035c0a78473200e428c84b907b033e36f42558f7281f3008487496a9080a0c2c38395f91fae041c2f5817f05a6137482e84b101ae055c3fb814f29ee11c480391ab0f46425c84381990c0224dc2658ff12142227407c8535038503c62e585c881af3f5c0a98f1280b7023419e80090b52006c081805a810f0e84629405b801243a44bd808d001200d419e835f01ae135c1bf810706c2016c0a1840501e21af445c80872d5228145f78d8502d205f42ea838a82fb5aa42028d8502d20e2c8d587a3126e22744e986611ae505a684d821314e9021e35e840f080a09ec5f781690d9a1a6c85d8087147e0852043c2110de2021a0b4cbef02d21bc4271838a81e3181c039817d140a06345f78c992d52272c67e8683020e10146c2819b07160b74078419b993200fc84d8fd5214611cc23887f720f20a348428adb1d2620ec6e1864d1e9506360d09457055905f65f78f5904fd05a61088de7010e138c48b8a611aa22274b4b8d4080d301a40d08953065a0aaa081c37b046603be1b081b3153200dc615403586ba00d206bc42d0d76123cb4e40a7879a334a052ca5513e2292c52c84a11371027e4e580ef0cd61a4a043c76f02d2245a01ac08d067a118401a85bb00360d84004808d0b52195c32d832d010e39bc55e841d02fa10b461540878cb6195c196801b06c216a437d8a99108e0fec9718037813e02ec0be403588c2195c32d832d006a2af420e841f011a0f0c00490e900425aa41af920f06f6047402d85a9006e51d4239842d0c12182c3c7819f2cf22fbc0ce4037823a0084b549125056a068403b8c991b0a281417e8d80806b195c32d832d06f6023408e836100b6050c00490e90df653b4423803517de101401b800d0112281201bc40510ee00dc0528fd0806f5aa429b866b16a100d604680090cae1bec32d832d00b60d7c1b0811d06f643a4423808728ea53b434186cd020e050c32085a9006a11cc20e80a70d2a1e6cb3c85ff139600fc0058037001a18f419c8c9914b2216c3274037939633f4341840501ae2adc01b871d15b2156449386a11146354475996971c3100de01b906681df33f456c8559146900de7b0901d006e41a206bd6a9238e14dc0d4826f0cd604bc6314087810e11f2044c3392135021e1bd82b50662016c1b0865b011a047400490e90cae0cb437d884729da1b340838143080a19042d4817f0aa200d404482d70d7a55741a388550bfe11e40ef841f0832066c06b800d0646021c42d88570e3232da06bc4050fce2a6cb5489d10a6e074c335894a811353b434186cd028610140bf8355139603a423c841f0832022400680870c7a0ce40e28a211422167c40c40879e22423c8429095010e3dc2044c4050fce081454d405b811a0cf400fc01f001100d600d8a990063123c008401f803628b2004c35d0011005e0a78fe48013023419e8031011a00240588b310012007c0958016803f10c42844017811a101401880090162009c16980d7149a413c01082cf12da07440eb8177006a107c20c8417085a208c80c80ef003e016c0448615002e243c46d862d0c66191483e90551ed21a1c1708bb881df413c20290a320ba3dcc84394f703c602b432493cd05c62dda01ac08d006200240588021059e075c20280d7004e0b4c0e88a4d12da103c00d827b006a1b0455a872f2d3a0aa4128841b003a0854140960701e6022400f4035880a07440bb81d7209e406404f80ef003e016c0448615002e243c46d8d2d084a52cc82986331ece086401a40efa09e41ec82e8dcb29ee078c3ad842510764f3206bc08d00620024058802102565aa2058c96d0036009401394bd0d6e1a6c058823306920b145268279055902c604f82cd2a6e031c232818c815b343c044cbb51d463aac74193f31969016e7098e0d0db6386a00fd4171a35005e29286db2a062f02004c05b085a00c402d94bd011a009c03b843501ae018412d80890012040c46140098062016ca5e904f011a009c03b843503fe101403081ab04b6074406b8089034e03bc48788db122244c447b893700420c2c6c685af001207ec22e829b043202b400f80170eed02b636f93731cfe3a943d28e3a801301840778435093a177c0569083213e41dc82c96190c8a18a430e88790ffa22147348e3f1d0a002485c40ad815a02c4367956b17e9022621a8405214602242c485df2141022621a94bd0042101422f8d8d0112229212dc08d00c200c402d94bd004e01dc21a81ff01ae413c01096a92c5214dc4e886150e9a36340d4876109ea096c0d380ef21a9096e046806113a200c402d94bd0042))))) (q (q (q (ReplayFast.packedGroup 6 0x25c45ca877307c21e5c1be811f2bd6026c70e95f905f50016002800907b210141f087990f26022487480a5003e001c010870706165aa4789809f06fa28140ae8f96813f0d7c0528606803f00243c9879907c2001404480a521d20f7c1ec801f000e008406d837d047608e450d809e81b743a401096a9080a0ac415a826b21a60d5487391250c1e286c26e960f1535001e0048377000d0296039847300f1001e3da80090f2e022400f90e9000a0f6420283df07c21e643c9837906be0d8419480071576106402282b50cce2a2430992d5027e1544770800d075606044ca408980121e4c3b9800907b210141ef83e10792029400f808900421c1c5cc830b2d523b4c0344089803e029400483d9080a0f7c1f083c90f6a06340bf80dd02d208640df827303fa036c04487d31325036e3418b8b01b60cfa06ec7b5003e029400284730355035e2398606817b1bc4b54800d186a14dc18783a11bce159462d40a580121e5c547801f00120f8405e802100560f641ef894717321014002841f014a09cc1e48683124e23dc6c488a3126e180c23382ed004200ac2a882df1a7e51249af40bd80120ddc0048005003e107c05287b506f21e5c1f081fd07b210141ef83c906be0d841948abb0832001c4e58aad008a0ac415a90d315121a6c96a813f0caa11f40c0800b0aa20d4c4ca40a587be0f841ec83c900be274433b96a9001a3ecc08585170042228444f87b511b614dc1688719041d007e0b98005800a5a14004400b8016056c0a78f7a80173e1c0a58fb0800b00243cb85e307b210141ef83e10f320f24002800b014a008438381ff06165aa4769801f0fa6080c05e83a50a9a13e205ec0212d5210142bb94f516fe12c4447401f80160294383800907b2101401096a906160f7c789801f06fa54a47cb815d09b9007e00580a500420c2c00483d92d5210143838f1307be007c7cb815d042e137200fc00907b2029401096a900160c2c38387970bc610141ef83e10f32007c13182d3036e199c26e916f153502960048377001605a203cc64300f1002e00483770015027eb54840501ba54840a280bb039a191c149400b80120f641ef800b000a0d84299809f00e239ac431409f80425aa4202936b05620ad41358a8921ce0d540a38a9b01f1002e0048377001502267c9814b05d23f44a908f50801700241ef87970bc600141f080a50fa6080c4e5807302ea01c43cc83790a461a0c1ec8405079206741568361145a1b3432a90d3028633f408280bd0016027c1498a1501121a8418e409f97de272c67e80bd080a027c84d400b939633f405e87d30aa2035c300800b013e0ce4149409f939633f405e8683013e0e94350825c813f14bc04f40d7880a066205ec05f13a206a40068bef1235029600487990f2e00141bc85230bc60f7c1f083d926d6029410c87990f260f2405e80dd2c1e051406b81cd0c19037610c840501e20c7a06bc7990f260b040a281cd0c1d02f65f78134814b0ac4869869b0caa11e2002c0090f2e178c1ec840507be0f843cc83c902fa0014010870703fe0c2cb548ed300d253d429183d900425aa420283df07c2045c0a181fd1fae401cafe814f23560292034c0212d52413c01580ab11ee02b449b93b90335007ea7a80d714a229643ad80a4800b05f400487970bc60f641ef83e10f3205fc29180dd000a1f4c0c6816903fa101410c824700d24b6c00f81b302ca055c7d8401f83fa007a034c1fd030202f41748a94800b00241ec83e10f2e178c0be8069043203740fe800500d606ce23d8a8c817b0ba4b5b4005aa4200241f083c907b20f7c3cb85e302fa1e640bf852300d208640d9840504e607f411c822d0d06001405e809b030229fc0e188f7126e2a8a0e1c8fd0a8a26da0d9c53705a219dc3f740dd8aa200243cb85e30f3205f40bf852307b20f7c1f083c9031a06ac3e984c5139603740b48219077106ae00483d907c20f7c0c68551079201a410c81bf036635dc4c881aa8367269c1de83910a8a1f7a0d5ca7f1aee0ed4aeb88fd136d01a600483df07b21e5c03441a78032181a0cfc05f13a20b4433b86f102665aa20cec1750d36434c15640dd955a101413980dc831b25ac006417d80121e5c2f183df07c20f643cc83c902fe0634010904f03fe5aa429189470d0600ac0cd860302fa388a0cdc0211b1105f6004879902fe0634291817d00e211c4431857d17fa122c20e417d80120f640c6817f0a660f243cb85e30f320f7c291868303fe413c01083e1005623dc49b96a9080a05f20c6c18d0335063e0c78988826b017c29b82d10cee5aa409a800c833711fc038897f10c50636004837700121e5c0bf85e307b210141ef83e10f32148c194872b0fa601c423882a7153207f42be94711396149c082895f031a06660c087cf15510636341805f0a6e2744b54800d021619ac490417f86f200220bec47908ce118a0bad53b06a9035e78980d702ba57e47cb406986be0014a9d80690bde0aaa0b4c00907be0f643cb835f000a02f4a9d818d0bde0ab20a9d52105a903e689284dc81e710641488a1d093500de8278b0109f1007e22b8a8a80130d74004801f02ea00da046c14b1f95016e0788a04806f0024046803700b502ae70984131c3638349e78b90806f08e411985a906c20dec61580370365016e04680090b52007c0f987c304f6) (q (ReplayFast.packedGroup 6 0x15744e740c3805e02f42a880050f7a4bc42e9822908ee182a05ec0ab000a008401780f500c20a6405e92e50f9e03e441a8597108902f60178005004203d407c80ab00c20a64062834f106a013e2d392b2805f00841ae804f0186015c4e5802f01ba0d0c03080bd069e07a44de8759288203ac48b40dd800a1be406e833d0cbe009c20d869f2246129a061c02106ba001406180f58df2196406ec6f921a61fec34d825f1b55030e1ae804f018603e403080ab01ba5ab43b587670e9629fc14c890911b212745c580f5034a359c6b18d5309ee161207acd3312ce25a469c949526e63d2c01e821b0a010376055829900c229fc07a40c38ece0d7414c804f13962ab406180dd0eda1dac14f96ad1716040c08b812d1ace358c1cd8716825b1d2c3c6885f121223642af8d331a7234f40b5937309d60efc16c9350822f20fc68e41038e96331c3088ccd19a2189c66140dd955a01841a740c38efa1dfc39e883719ce341466d80c319e902f63bf873d1a0a330c660881b199501865d38a62809f00841ae80bd07c216b426b8061009e040a05ec02106ba001405e8045017a0d7414c903501564a6c51f80f9106a15448a640bd86ba03745be80bc820b134c48040bd817a15444e5829900421d2c9938c3501e21dfc48788db1aee268439b841f0a42147407d90df0f2a0ca205ec9cb05324c9c51f8c35017a1dfc07ad1cd0eaa1d6462f40bd998e333405e8cc081bb00841ae80050656272c1ae82990e9604142a8892501aa03743e78c3501e203d43c6841f101a12a42798117020e148208bc16b03ea06540b28083135104164e58299147e30d440a80f98efa1dfc66340f5986a03c43bf871711a6358a078ccc90aca279a06ec77d0efe27b42ae8cf0808b1be402240db8f7a00841e48ad90532270c20980ad0b5220ec412804b8aa20a14978402f805e012c4e184130a6220ea05ec77d097d02b635d9206815702ac35786b31ae102ae5ba86ab16dd029e4ab86db2af624da052d3f70a2e10946d640798f8615dc2d2807881430f545bb408f940a2764554408d9b020b6c5bb4089a692107c39b406d884a4d740a840699af634b421295de80b7167c6d24045a722434c32c4037887a5ad2017cad90cd6270a00fc6bd2cf100262958bbd0d562ec2003c0a716ed0016002802f026e2aec002800907be0f84017942902fe001c1ec801f249600dc8748d8b228207f40a184731dc21f84116886b094a05ec4c34037805e001c00483e10f321e4c01b80a506ee1f8201bc01f0d0600bc9258005000e00241ef83e107b20f2401b8045265e009c20c84a50d9a40cc034403780120f840178007000a0f641ef83c90fc208b443584a5006d007e0038005078a00243cc817f21de1e5c1f0801f00b607f401783df28520f64202851f0aa201b49f3851880b700bc20f800700120f7c1f083d907925aa402d805f8f6a0082017c007000a00241ef83e10f321e4c01d812b005d00ee4988e1d069a1f4c8d381a7013500be04780050a1205fc003800907be0f841ec87990f261e5c1e480a1005e00ec2b795108077101402f81fd007628fc50281fd00db054c005403ba1363e547b8900502be063a017c00907c20f6420283df0792001c0bf80050a12023c02f87970f26028413d8551005e5444ad985710e9200ec23c8f8528ea01b4b178089011a3e42044c4050016078451f8e932c0e2302036c28d20923f541c38c528077580c2f984e5004e12948f3402f80be10141b681fd015600bc23881110e6a3e14a3a961b00da28fc03d8e930076581c0058a8c80db3e54802828d0112056c4d5402f8afa149c202805f03fa02ac2a8802f147e01b2050d5eb014101b603d81fd080a00ec54d8a048077101413981fd0d0654840c088331a7e109455c402f83fa101483c8f95200a3c440b0803b005e01b428c8fef0fb206f496d87f901ea3f5202fc05f13a25aa400685630216067a055cf671f223fec0ad818e811f05fc51180088113500c82d405b85a202f201bc021031a1a0c01581771b1202ac03480ad0db60b7a003c00500120f6420283df07c21e643c987970ee6001c01b9511105a56cc2b780210d9a15c4b54874902fe016c05280f114aa26e44ca8a5914421aa43a785a11051016e0bf8005006e00241f087990f2e54442b785710e921e4c3b983d9105a0084b5495b3080a0224154805a81130d7c0448471054d0226158939b08f100de00380090f261dcc00283df07c20f641e4808f083e0224010904f0056036c10c823b0d0617d40eb8177006e3a2470985610305036e00483e107b21014002817f011200843c987732d52001c04781fd07be1e5c31c85f50016548455d942905a9023e00483e103fa0f6420287930ee6001406d808900425aa428483df000e17d4005812d06c2050c233865b0cae094c366808f18c902261ef83d906be022206dc00700121e4c3b980050a120f7c1f083d90f320f241be8263011217d406d87d321da3874341904f004205dc01581d7020e34b417d923f0aa2271469f40db80425aa40fe840515361c4cafc40898dce407ca9b8934800f00243c98773000a0f6420283df07c21e643cb83c9172a2df44b88021209e5aa400f88f9000e05dc21c8c7d11ee362449b91ab039643f200fd5110aee15ba003c0090f32148c00487930f320f641ef800516fa) (ReplayFast.packedGroup 6 0x4454033403f8f3600fc0d7406786b6019c00d80690066007c0ab40698206099a033c01b023a16b40344033806a006c01987bd23fe174c4da870110d900ce01a8033029a205a019c7b500f6019c00f9115006501ee01a801b0b520f84b4786bd00d2041c35c81f300ce057201fc03f05f20aaa034c3e106fe08e40774067859e006e1ae801b006b0d6c002401b806a0d7c033801b0f760c9cb57401ba22a007c01a835b0036019c04880f100d2055a033c0350d7a0d6c1ef8233025a42ec162801b0b76209c033807b003e0d7c1ee80ff05560d1c08b815680f715cc3dc883880cf08cca76403586b6019c03d85b1003600d40b69663092e1eec051822d047204d440f82390f760ddc431879b043e27a41a2834d0e4e09dc3d740a38fc20d7c1b080710052207c06b821e80f700d4007801a80cf0d6c03388270035019e03d801a806b445401a8067003e31f4046801b06b608ec3f0863b06c211cc2378db080f715b4266403586b6019c14c801f00f62ab43da9115006901ee00d856d00f6047c40e80fa80f715b4877879901bd019e00d806706b60242033c35b00364ab48ff832f0f7a033c05d811680c312bc1248d2c80bf13843d740339b0a35cc6bd8d2d1a9e35a40198d3e806b2574030401b86b6017c00d8067222a007c0ab80690069019e03d805f0036445408f801f014208cc1ef835f00ce02dc09e407b803644542dd801f0141017e88a801f17f2017c00d807b020e028411983df0166011c0b7805c80f7007c00d85bb014101e6082807300f1017e5c3805f00d30f7c120405f803600d600f95e5014100be11d95db06fd006e00d837b06c200bc091804700be0de40b7803480bf006c1bd802f102e00d6a768160803716ec017815906be16ec02f802f003e0dfc3cb869b0036028c06a402fa22a01a41bd837929da00bc35e87dd0586007c1ad8361028601f40fe895d1b0a0c0c068807b0aa200d4502407b955234b4669808f1ad20f3c274402f80d2007c083835f06f653b40174069803e0d7c2dd8299102e017c034807b02d208641bb80df0aa2584c3988d731b0a034404788fe82d30dfc3cb879906521a6c29186ff28bd01a6034868082c3041c0aec01f222a0172017c07b2c9e06c401740d5a22a03520acd1150092007c06a40918f7a02420abc95d203235cc5028c651af634b469f8d5d1ad2109430a876309ee158425940618d0601846c240d581aa28120a8c74f02a228820a9c95d16ee31946bd8d2d1a7e334c02a8d5d1b021d8c3a7889082a31d3c6f78e130fee365c2418ec8829b0d2436196af10020564130413f8ec6185427a89c0827b295c5088a51145e28dc5218a5509f616d431f413584f20c241b5410580f215dc50c40a181422ddc5548d2d1a9e334c0b18d5d0b16360202ec05d1b0903565bb8aa91a5a2bd469f402f83fa31f4050802e81a335cc065c6611af502de6c08d2d1a9e023c6b480b71ab9031e2ec840281631dfc3bd8d12811b36146b9808d1af5024659f92ad0ba6032493a40139aba34fc0098d68805f00bc5bb4087940a31946a78d5d06d235a203ec1fd0e9a38dc3e58a4b060e32ba034c43704cd017e1669123018e032c380805e80c335cc0348d3e80bf17843db405d9ae62fbc6bd8d2d0b0234fa017caa91a5a023c03e401b8036006438086ff059a124c34e401f8ece00bc16b835b04660f7c00280210d7a007c31c86f9141206e42dd805d093a481ca5e813d047e218c07f809703fa31042be80a92bf201ac030967113f90176017835b0042001400f88030655007e017823306be16ec02f835b00421af402e801f0c0e010407f8a6b253e123c21982f309850176017835b00421af400283df240e00c611980910132114440983410592017401887ec80bb16bc02e94b080c3403478e8fe31eee0534068405f805e0d6c01086bd000a0f7c119835d01aa1da4b47805f0dd202c202fc02f06b6001401086bd07be08cc06a8769026a16ec08c968f09ae041c02f810508be207c2a88685003e0cc42ed85dd03ba1edc3668061010d007e017835b004208cc15690bb003d021e99380870e422404481889d12321dbc3a0851117890416017835b000a008435e83df01aa5a3c3b382330ed2135c02f8ac30afa02a44cf86990d3a1b3485d82ad06620184993808703150356017813f069200bc1ad82330b7603541ef835f020a051a043c087264d041601780f18b760d6c41340d582a200bc1ad80210d7a08cc2dd813f06620d7c1ae805f0c0e03fc81a81530aa2249406a899f0d321b3457c87cf020a03c20a9c061264e03e439d808710290546017835b00421af41ef80050fba08cc2dd835f028f02cc0208606810f152c3568086827f00bc1ad80210d7a0f7c11983050382007a09ac4910dfe1a62096c6bd112e1a7434d801b14dd045e3de92ad0ae226d42a4405f805e0d6cace8020805f0d6c02f802e82071ae41228419065103ae1368f0481a71b04498834d01a500be1ad802f000a2014010402f86b600ba06dc62f11b624741eb876e818b0f5c8e640c3976e4c1a05ec6150ca5012e37e8658805f0d74002802f0f7a008407a80bd07c216a405682cf0096272c06d806101f23d641a740bd800a008401780f50e960a6405580bd0ed6030c07c92e50f9e12a44d08597122203141d08cb713ee185497f40c598ae))) (q (ReplayFast.packedGroup 6 0x10c42218859004101463a58051122e1dbc39e8c1a80a32274028406186c61ce202ec5770c25015e2218431109d015602a8b490d6a2fca02ac6ad0d5e2d0a028cad111ed011e1908356808b1d9c0034021a9da0082003c35b000d00fe3dd873480770014125403580a211fa019d54b184d00c64459496805f1c0437f80cc805708642444007800a309c63c8006803f0aec0b8401b800a0d7c13a401389fe446a004c4250171001eaa4800586ba00ac1ad80050036002400f802f020e001cb25835f158e00cc009801d00620cf402282a508d201dc7f585510252107420f8d851b0235cc69f80a51ad2357469688a109d612b2018c02f000e00cc00d835f07be08cc00483dd076e03fc38940138036001400492ad0ba649b48e54007805e041c00f895d000a002400d800700621154019801d0026037419e8b99054a15444bd8683124e228c69f93f71ab9004e018801f0066006c004800508aa00bc0838b77134e1abc4bd8683002500c600280090036007c98d91ff255a03d436683e712f62e64018402f8066007c01a801d0b7600bc00d8009000a001c5bb8d7319a6119c07a8d8105762b5c0b840358b760014004801b263647fc95687bd019e2a241b081dd08d2195442882ac806700245be801a80130024015c7730f7200d2004c03506b600fc00f8033067a011400480072c960abc01d4009803e002400d88871b0a00fc019833d008a360435183e11a7e1d3c00e895d00562424487810711b223cc1bf8219047635cc2308a4d0d9a1b8a022c01b0df22932019c01f001200fc69f874f0036221c6c2895d00ba01146c086a3006600aa022c01f00ba002401f8d3f0e9e006c4438d8512ba1ed46b980f50d5616ec083802a807f0d6c004801b110e0b3c00f8009007e2e1c4ae8d011b023614351805d1ae61d34488913119a62aa46a78d692b1a357201fc01b0df203d41ef81b906c22934175400986b6006c01f8ad3008e15fc341801f000a1ef444a80450162001c5a680091ae631946a78d5d1b0201548308d3e808f00fc00d80050f7a225400f8ad3008e116434180450162001c5a680090f1a217c5bb8aa919a635745938d80808f006c002803f0f7a22540228bf0807f006c002801f007e08ccb258057008e135c01dc03b1ae5017655483cf19a5015e3de86f92ba61ffc33282c5018d011e00d803f2c962fe400f80050b760f7c11987bd054602cc6b9804700820ec447a85db0bb21ffc01d403f803600145a682a3003e001c07a8c19092e00fc1f0968f0d9608ec31d873f06fe1fc420f8c99020e054403d403f803e006c00280f5014100ee0588c651a5a353c6ae8d8117de34fc3b288088063001c5bb8d7319a6082c6c0401b86b6006c88a800480370d7400d402b803a02a44938a6d115a32245108de31bf60da46f7401b806a00ec00d8031055e007c018801b005620f401d80611a7e35742c9808c806300ac1f0801b015a015c1f080308077006c2bf802b806a006c01f87bb0d8200acb57834906be064c193402b86b600aa01bc6e9256d00ae01f813700d600dc00d805d0532007c5bb92b70d9a1ba46b986b30d0600ac6c0892f19a500de01d806b0afa00fc3dd801b12624adc1a686e90dea0fcc01b809b055204c4059403b807e006c2d387bb00764adc06986e901e501ae01f8669003500fe01f83df00361b24903806b01e20d7c2dd823306b6051a009c01319a501ae2dd810706be0f7c119835b0036007cafc81fd1b0a027c6b986ab00fa00ac059857d01520104035895d0e0a28bc3f18a2080fb007c1ad8d851ae657e403e801b05ae127413d836d0a0a21242078cd3010e28141e782e8810f34044ae86ab010e243c3c6892711b6217c45d80910e6e00f421488751042089410483bf155205ac6ae409f87be4cec12040138056004c554408792ba021a048caef1c7a399cac68e82810f243c46d8d85190635ca03dc95d1212227c69f8adb0a2900fe1ad803e80d3165c0fa403f80f6007c00d806100d200fc34180090532021c5028d690ac234fa043c02b12ba249c4518aa9140a34fc1438d5c807f15c401f407b80d24a6c00d406980d2007c0308d7316ee0a644ae8d0114f622a40434069803e0184004829900d201ec10c868312ba35cc22c8d8521fe320a03dc01b00d21ef42d3809f00f6098c1ee809108a612f424d90fb143902463e98301008e0aac54e809a80f71ef400d837f0f2e0d7c10181350fa60aac07481a1258e1ec2034c01b00cf15dc8a6406195a6006a02ed1ff255a174c37b8403039e0eba01fc5a7168d00ce5548a05021634fa00dc35d006a445400d803f0b7608cc26b814d06b600cc00f964b02ae041c048805c807f44541ad8067003e08ec01f815700c22b0400d406180ce08ec10c803f003e00cc05880071832006c6b9874d059e4064054806080cf00fc019801b07c20dfc08c835f00ce0cf440f845f01ae04a420e4067803e006c26b9019006602c4054897b1ae631946bd8d2d1a9e04fc69f403f86b6006c1f0968f0f7a00cc00f803f047608e43658067023a01a48ff85d32cc61bdc43640699832054a033c5a907c230ac1b08882807f006c3de85a907c20dfc08c811306be04d4441803f00ce0ab416383130f61019e019801b07c25a3c4bd86ca806700d4033835b0466445400d84d70066007ca76815680cf) (q (ReplayFast.packedGroup 6 0x121c8e493fc809b00241fb876701ba01a40568abf0bda16749e486b3009a30c41a180fd125626fa026c00901ba186c05c85512536005401d8441009a148205cc00927921acc3b385ed0b3a2afc1fb9289043200e2056c0dd001202b461883430b32022400493c90d661d9c9f183f7251208644918a0b01aa0fd2056c09700d1029e35983d1017102662cd929b2d65025e1ac842f08822162034c00906c62d0408a80dd07ee4f2435980f922521644944822300d102261b18b4080f729f4077405398722f92004c045001100e694d801480131d9c9f18039118e282c02980390a4e1d9c9f183f70cfa15c431086ab00f630c400486c90b4e20bc9fe80c10ac602242f6809901e2496c03540898ef21aac07f4009941601ec61880530ece4f8c33e86210d5600e43aa861507ee5acc004859f103617b400a8563043203ec9fe877901fd01ee0298039117e58fc061405380721d9c9f188c701ba0fdc3b38a0b00a630c4298855f0b325acca208917123a238c044862101ea01ea044c6c90eaa00e43b393e307ee0d24b3487910e5e1b341ed80bd00d6094c0748367118901ee3b385ed07ee510448b8c310d56038a029ca0b01ba00e43b393e30ada4a6c044807b00a60d240728265234902263b3803925365acc2cd86b10ada1d5430a802d27c609ec16b83f70bda005410c822b046a4dcc09d88d511ba236c46b85b321822234467891d12021dbc2b280890c421b0c1a4803f27fa1de4053948d152e01ac366930f0e7102262cd84eb260205e40c285fb0daa1b5c0f28941231500e63b393e3011200e41fb867d21a218840568c3125e2025c355859f01ad025eb59809710b102b604480390b4a1d9c9f190d10aee0412044ca0b00721d9c9f183f70cfa188435580ad18624bc404494410bda245c2d080e389a603f406dc363179902b650580ad00721d9c9f1933d00a6030e2178858815b00e43b393e30cfa18542f680672d6600542d182190c421aac1fb836301e500e63b393e300724344491876727c60d9c042403981ba282c1fb8115288224744718917113a235c30a83d70ece4f8c16b861b015a15f461885310b325acc06183492cd241bc3c887bb0e5e42bc071811327fa1b3420f84e3017a18c428b830d040e00e2061c0dd1862166408a87670afa3b5c1eb862101121aac0fe85ed024a473480681911f4d02b650583f7022a510448a90c107ae1d9c9f180ad0692030cb3487bb0e5e4ff436689770f41030e50583f7022a510448e88e30c2a0f5c3b393e32d661ac406d8219055a094caf88652815b037450583f72882245c46b86150ece4f8c3a686210d564eaca778219083e045c36485ab2692030c2f6806b0b3a09640569248822f01ec00a41159cae0372089c9832499043e13484f0812f025c21e8674820f052c3ed4105890a2162081c61b0d5615a207ac6ab0b32157ca2089171a1a4d2a004c00507ee1d9c07a85a91862282cb5992b30b3e109430a93fd2a9e00242b1836329c103d600283f70ece03d2044c76707ae30c43108a0b25e2206c3b796b3122e235c04440ff937e1d5430a85a107a60bc438b40fd81160f4c09940fb87ee0fe407940f598625acc29880dc80f70f8c00283f70ece1f1c3108a0b2d6618543aa80dd09d603d42a8856d0ede036c48b891d043222243ea807b0ee201aa07ac05301270d940724053812608d403884410236014a072c11501c903ce39c80f9152d03c600293490022123406881f701e1034604c83e30b5e4df406881ae812b16bc04a953881e3211c2ed82c5285d03be69985911a6903a6247842d043d035e41280b6818350d448e87d511c6245c46b87530c2a4dcca4a8d9f22661b4c329865109b6467c277405f8182017a068c0fd1bb5033e3bf83cb11ed02b61658187012e28ac427401580420054056800516420ea44fe40ad8042005417a409b805a0f92030c6e923fd0056067835b019e018400a809b000a326a04dd395002b02b461a801480d32f7c1c98bda802b033c1ad80ad01ba005472b801501ae033a00ac767019e4f8c1fb80ad01ba248c50586150eaa14c4618827b0bda1ac41c0874b01be03442b28945128227e43be879d0f1a4fbc54b809b11c2217c20f84270842088c10e94f506c626a47a5879913ce140c161816b2b1601a41df80150c5618840f281ed2d861b5432940df81aa473206ed33f17bd03464df856517bd02b60b180ad01a2033c3b3804527fa4b943b393e30d620fdc3a580d709521df44918a0b056e4fba06bc76727c61ac41fb8923018a03563be9128805f100401787af0f62175c4a440ad8ece01140678c31015a17b2069c6b727b102b63b393e30d620fdc3a580b70ac6248c4df80ad14150346067835b02c6034435880cf07ee121c2a885a506ce0d942428b1281a31d9c9f180cf2ae200263bc86b10e960fdc24392f1186200244638a0a819f552c3b380051c59031e0b2815f032d02e61119288815b1854004810f015902de2128050811b13ec04640b58446522c20f8d11016902ce37c91fe815b1d1403640a58f021f5a051c77b0d4d02863bd8808813f1ab4a18409b8cc61cca048c557123500ee01d91be811b0f3c1f740878eba102a03ec3650bf901ee35e8179030a0cc4366830500fe11ac240869880ef542cb12826d1c120ac407681a080d72f4c5f240218c76) (ReplayFast.packedGroup 6 0x2ddc01d801e80bb58fc02dc26d06ce21a201fc013012200de0098035117e107c00292e527fa15ac0048d85006e35ec01c86150e6e235486088df2b72527c2d9840c806f231c01ac3630026002401b805b007e00d452391df00f215dc3d640358012004c02d80051af6361401c8d5d00ba36043678035056e1a5a02ec0091a9e004c01b805b007e35746c287bd1af6334c017805d09f61ef42d280050bda05ac2bb8609267a16cc20f858720621cda02ec5a503f2017201fcd4f1af6019c0028d8100da4ff436d8cd3003e00fa033c00527fa353c6bd87611aba171403380918d6e023e3e1872906225772033d3fd0e9a361435586d30b05016e01b80091a9e016c4078009002619e4151840100ce01c60028d5d09f63604669874d2d6601c44ac85ec80e335742418cd310a620ac5bb405b801200146a780130e9a4ff402d8d811aba171427d90db006901b635293fd0eba1d346c286d10d12160a02dc009000a353c9fe875d04da00dc669877f0e9a03ac6c28d5d0d5624242e284fb2a4622ac2c183e70d9a0e5429e865e806f00dc009403f8cfa2dda01dc78705761a34478931f17d100de00280091aba165401ac0672d65008e13687eb072a454c011401386c6004a016cbab00da5aca015c74d0d560112009c009000a00fc6c080370076334c3bf80131a7e007401a802d0f76291c36c966310de033449880732d6600ac15a402d8d4a1d3447b8901122223b44878d7b1b0a00e438b82db0d9e027c5bb96b3005a21ca01fc03b001200146698013003a00d46b488050efe34fc6bd8d850072357401f8561140900fe69f84f70d56185401f40378012334c3bf8013003a00d46bd80371b021a940048d3f1a9e1d84026c6150e9a013a01bc009006a004c01d80a91a9e334c69f801d09ea00146bd877f0c2a016cb5980371b0a00e4355803f809a2fa201dc009006a004c0028d7b27fa1d6c6698d3f003a35a401d803f1aba16e403886b316ee0d2439786cd0f4224dc45a833b2b6e05ac24080110bd901c627b875b0efe3d2a01fc009000a00d4009801d1a7e334c6bd93fd0eb61dfc30a8d690e9a5acc35884251222357427b8ae10e86545a01dcd7b27fa1d6c3a68d850d561b4c49c858280270d8c009861b011e01c436c8a472cc60334437856d00e600fc15a894f0d8600ea038c08f0012001401a8d7b00e21d349fe929b2d6602446c0809581463572048c005011e4a6cb5986b10026002401a8d7b27fa1d6c0388d690e9a1adc6ae85b90b061b34add8108811f004c004808f00e202445588037256e12044038d8081230024002808f0026353c0388d690e9a5acc35888051b0202c44889131281a3572047c009000a353c01a8d7b002601c46b493fd09aa16fc04786b12d662ac421c84812c06357423a84fb217215440f888b7115614ec0a78a04811f00149fe80091ad2353c2df81c50c2a1d3447b85830d9a1b6c5f48d810d6e18943c8872f098e0d245bb401386c6004c0048005006a00e46c286ab0e9a02445f48cd31af61dfc30a87170f1a2a5c20f880d06e60d642f6808f228e3572048c009000a02646b4401386c6002400280350072361435585051ad209ec3a68071140a25e44be8be91a9e334c6bd855b29f6033c3bf86150e2e1f544658a970026088c20a94ff02f206140f781e70b7a12da038c009096900e60658d84806b231c1b18365007243442be8035012900e68688859012e03ac00480b1000a3604352826d0e9a01c40489687056216ac2d683310692086401c409786c600240028be90012025c00e8d850d56281469f8d4f19a61dfcaea403584da01c401a82b0812f434442c8009000a3614355826d0e9a01c404882b3056216ac2d68331043208d44ae8039807217b419b8b76812b0d9c014409184da01c42208bf7056102363a6910112120dcc46c889f048501fe03f8b4b079a2f5203fc3d107962d8a034c7792aa100f64a685288027198430a87610d562a5c01e821d0b0a13f400940458ec21b4c022404f89ea4352026ca9706e60fc2025d1d917b101162df8582807336846dc8ab919c636b42da808c804709b40254009808a1d9c00483f70e9a186c0268069157e17b40488095004630c49e486b3009e00e42d385510ac620bc4df93fd011640e4111877900d62a5c880892722521d1c20f880b0b4e1aec25d8453090201fc3fa82bd032d013e3598c310ece17b455f861b002a5acc10c92430092020c2128ebd220100e63b38487016e4ff402796b2804758fca0281210046093c01c40958ece17b42d185a101275acc94d8c3081231d9c03485ed00122afc02683f727921acc056809318622fbc07e89bf17b6042c0528090812700249e486b3157e0fdc3a6809322521df4484912711b202d4060409380124f243598abf07ee029c5ed875701bd01a6026800907ee1d9c3a685a927921acc0498097186202b403485510ac620bc4df93fd07a2088c3bc89092202449c286837480d302b404b8c31012600249e486b3009a0fdc3b3806916820fe412b93fd0ea6206cb5986bb01d202544274097812e024e00493c907ee1d9c056809317de02e2049c0ad009a02f42a8933d0882024a060c9bf0aba2f6a05ec00927920fdc05cc0a7137e2f6cab28917117a036a056c0ad1862164c89440ad809a1d9c99e84392d66165489440698ece)))) (q (q (ReplayFast.packedGroup 6 0x1abc6c083630d9e18643e88cd280cb5acc5cf801c80531afc80b8449086a00a202dc23d00b5018627b8ae10fea107c223405d809a01660048d72809f17dc9b495b8809b4454004804f009a1502025c04b1631013e026804e80a70ff44c0404f8256002458180ab009e36340048d750256004c6a38039165e49a43ae83e7218a1d445f0404f9b1a00240958d711aea35840558b03180e00c44728d47008a35b2026c7730f1e01f2018c74f0ea22ffa004c35b006200249f140378b3213d43ae85bf006d00469a48011083e12043484031a1d200c2025cbd9074627d2018c35b00620024011403180621dd201dc3a313e500c60188599001215e458c8bd90746188a00bc01714b500c61ad8c070012186c09580230b9e00c45ec803b222a00b201dc74d0eea36342a88bdb09ea1d742df89bf006a00de01b815b029e508c9b8403789ea17e489e88cd02960b9201ac77917a2056c3f1403180620e8c4fa91150746002409585cd0cda008c30d85cf005a00d432087751b1a15444fb83630b7e1d743bc89450e9a53844f38911011a2f440278583218a47ac1f588a7084606ec070867b27a100d63bc83a3044219b44ff861506c6538454b4031801204ac30d85cf16321dcc3dc802d0ef2363458d899b2baa0d8c04e402d96564f2c5f5402b93fe0e8c5f14023963e2f7c1d189fa802f26241d18a70801f16e459b40098012001400780170256008a00bc00f000a002400b802380760f2c5f44017a1d2003c01a801706c6445400294e115421ce41e48c0500620f9c8a9803717ca012c02e87730f22301c6c6802d0056450c0ea858d0402008a025c3c90cc255ac49d87730f1e226201bc00507960dc46648c071b1a012c8b38cc4806300146028aa105ae09ec01c8707006e2f945ef805d00a619846038d8d2146012c030803107662f3201bc36f07962eb44b28963006e332201cc26d0eea0e541b3967f0cb2150c7378140802f0d8c88a803907ce00140078aa1006a01640268005001e30141f394e11542017433086d3235208640878409231e03240ec927f002d0166002800f180a0dbc8d48bad009b231c0094039a22a0014007803505ae2a840268bdf007200140078aa1006a0b5c026805d180a09ec6038d8d00960184979805912b600da030c0051542301402e86d30eb6198430a878900121d3410c810f00c2428c18a870f09ce5194073909e80c31e0c1d6953d17b501760028be2809b003c1b791150796258c4b28cc904f6335401b8bad007309b43ba8013072a150cb3f40378f1219849b986d323524bcc46a88d7062e430448095b90e3e1c842e195cc806b003c0028088805b09b40028367273a049c15840238046056c20340239efe053c7c4401f86ce0202007c00f1b1a003c88a800f21d2007c007812b000a186c60387750aa201ec0168567004500b6608874d020600b449388a3006e00e46b38d531a8a34d436880348073249c45188f7126e00e46f086d1283a14a40ad8d4327f234c201cc8f71152361c6a684111ab61d7427d8aeb17a100de5f28d3b021a0722016cd4117d6360c6a8877b2ba900aea97800510fe0d9ca278eae80471d344fa8a01140e27dc3bd86170eba013a00fc00f222a003c6c6800f21d2007c282800f025600143a680130eea1544011802d0c2a00dc35580390ef21d6c0158d4500f6013a015c6d30eb61aac3a685990056160c2dc8d428073154401b86ab1ad616646a88beb120e575201bcd870eb6359c2cc8d4d17ce13d42df94771136227445388cb2b1100b63a68d7d1ac61de42cc8d790d56242444f8d4929f22f8a011c9ff1406008c4fd86d30eb61aac3a68599144a160a011c6ab0c2a1d345228a310b321d84027877d1471007e00790e9001e04ac00987750af234e46a0807b1a7a34c40158d34802704ac13687750cb60d9c1b190d108e25a1c15880851512008a007c013006e01340078009000a007c0098037009a00b495683ff23fe019c07b402d9a7e02cc0308d7b007218546ae84f70b264acc8e485a70059013601b8009000a007c69f80130e9a4ff4026805d1b021a940338d7b1aba164c2b886db0eb6028c2c180652d65019e463803680bb004c004801f1a7e00dc02686b70ae256cca8886eb044e21ba026c00527fa00246c286ab0ef2231c6bd875b1aba13dc2c98f4a806f0024002801f1a7e004c6a780370f8601746bd8761009a100452391df10de03340698d811aba24c403996b314321544050404d801200dc6a7801f1a7e004c033804d1b01019e00293fd001200dc6a7801f1a7e004c3a686b71aba19f4ad98b770d9a1acc01a405d806e004c02e8401054619e4377894280bb002401b80eb1b02007c69f8d4f002601366ae800527fa171435284f50e9a436cb5985390d9a00d201bc0091a9e00dc6bd8d85003e34fc6ae85930efa1d84355804c807f4ff4369803e806f00240028d4f003e34fc009861b06ca00dc868805d08020d8c151867911d2248c066968705ee0d1caf38d5d0936164c25e807080bb00240028d811b0a1aac6a78d3f0e9a4ff4368803f9aba00d63ae8034806f00240028d85006e203c9fe40378012353c3ae826d0d56007c69f874d0cb21b346ae80358b8a164c2c1401f8026002401a803f1b0200dc02e801f00770d8c669401f800a4b949fe80091af61b6c30b85a50cfa) (q (ReplayFast.packedGroup 6 0x1c3708231000e445401c80310002314c62a8a8118ce1d3c08581eb0ef200acb268bc32c960e5a015ca81035a00ac5a740398b22000462c403380023172018c001139d00b68748006803b00040164007800e0072017c35d080900b61cb89be80571ad4abc4029a17230ec06c40258e9a00c2011c975008d007e14582a11e05002e00580010065002e0f0800102ca056c00f91790082002c0128f92803f053c000801f24be078405d80ed005611cc0128ab71f7e3d147e48fcb05ce0a3c255857b1ef22bfc2288b16803f07848898043048e45e405d8029222a3634874801f12e6008c55b802b08e2053c5658fc91fa63f042f880ae8053010c8bc80bb03c200a4015c001029e05940ad8fd122de3e4a014c04322f202ec123857514ea007c012c575004705140a180bb254d008633686d1214500760008e2c802f154c2df859909ea14a48b98937127a2274467814927e900564d483331405004e588812f163500061ad80008013445400340018002004c026400180264f8c6c6800100121b1c00993e30046014c00a86370eea107c88a8551005a112c025846d0b32007200ac01300464f8c09585cd00a6002400a8001005644543ba802d0aa216fc2e0893d119e53fc562803a802b004c00a812b27c5005600080090d8e004c9f18023002e167400a8637083e44543ba802d0aa2112c0258d8d08da014c00ec6570d9a00f200ac0130046005c2ce85cd27c6000400486c7005636343708053009644542a9802d0da64c1401e4009802600242a040138002004c00e805d00270004b2580091ae636340098001002a007611b8020802b0174009c0132c960002009c01302560162009c0012c96004c87480090a7d004e000964b001214fc012800100121dcc60387751ac235c43dc88e50aa2005400981e109d634940689348802700243b38d611a8e00746b88d750b7e021c02783e7002635b2012c001004a1b1c03e402580120bd46b08d470f96171c00e8015222a14fa00ec5510ab61dd452540158012351c6ba875d1ac216fc6b882f5031217e41f388c9218217046b68d730027004c01c4001804a1d9c00e800900024f8c17a8a53002a015451e870a802b00949e4801d0002002417a876727c6294c31086af07ee016cb488e21046230c4b59859f06c613b402880c5083e134467c4001804a007400482f5000216a400a80290f861afca88857110ce56ca014c0250ece4f8c00482f5002a015450593c927fa0fdc3a5801d0c421b4c01496b30ae25a4451e8c3100d61c1c2cf91292166028c2b183d1137d00a6012876727fa0fdc01f801d00120bd400a802f18624f2435791290b2602242434015800200949e4876727fa1d4c3bc800905ea0fdc00e805b002a5acc35a80290d7e504c04784ed0f3e30c2014c02527921d9c00a96b30d6a4ff41fb801d00120bd402d9435122a43049f186212d2238846188a0b0b3e56e424383d126310056012800904620bd2000c01d004a002417a93c90ece00a4b5986b527fa2afc1fb85ed0b46121c04187790e961e3440680c7002a01244df9691024a022c000405bad224bc2014c0250ece4ff400482f527c60fdc00e86c5007e016c31087c300522abc473853902220d3436684e1019a243409c83e72aad016e01f802500120bd400e87670bda2afc9e493fd0ea61de41fb86af239a1684b488c30807f009400482f5003a1544222803f25e10096012804d0039014e58d8bdb074627da01dcb1700762f5a026d0e927c500ae0158b22804b014c012804d00ab016c03b404d804a007402990e900aa4b9495683f907fe017c8e4804c80bf174c3de85a70d8a2b7c04d87a910da07e40d1805f28150156012801d00a643a45e39691147a535469f8d811af64ff401f96b30b3e025201fc57108b500be2b58444804b014c00e802f14a63884029802f0d7e00743e1805521d253545e388652a222bf4ad98d4f1a7e009427a85f3007e0194b5980672876210442181db2aad019e9fe81f702aa36046228d5c80cb1afcb3e843b1f0900fe118804c805f014c017822f00ed00be00e805321d2353c02a8d3f1af62ddc6c286af29aa2f1c01f87bd04625acc2cf804d0b520d8c669877f00ce00bc35c81f904aa556a026d6b316ee17b40928bab009900fe00e90e91a9e35ec5bb8d850d5e015469f94d5178e00fa02ac0532d220072029c01d001243a46b9404d810600043e9887100920ad200ec01d009a4f8a00ec01d01ba014c15f806480a700741fb804d00aa01940368e21147a0d8c3d58cf90e961884505805300d61d5447b86cf034a24040c2809280db0154039806480ab0194710804d00ca01542cd807100f50156026801d00ca0f5c1fb806d00aa01e403783f70afa3b5c04491cc80f301541eb843f022a1344604810080db019400e83f7009a01e4037806d0afa3b5a03cc3f7087e01b4268836319f101ce00e858f0b325a34618405580aa10ec268805280db0e9c3e093c913ee0f44357839280cb007402ec00905e9007600e804d1ad1007600e82bf00b9007600e804d17d10076032804d0ea2016451e88c706c6013403f8b991b0a2ddc6bd8d8119a61b3c30c82bb0ce2163cb46801c80cb01345f4805d1c42013402e8bc70ea236145bb8d7b0d5e01b4033859b00c901c65cf96b280db134420f843f015234fc5708d5c80cf) (ReplayFast.packedGroup 5 0x9ea1f80068047005432540218042000c4fc4021800a005458e401f870a37fa00dc01b000627d200dc005002a2c6200cd115000d005600c8015000d0066023801f04f600041af8270802b000400f8047002a006c13d9605004600bc1ae804900620e74196804b140e003437280630ee61e3c34d8637140200844fe4015808e0f7c3c9879704f6000400f9605004600bc1ae804900620e7c00a8271065a1a6c3b98d851b125aa46698b770dba360200ac04707be007c106827b0002007cb028047004600bc1ae8019009200c41ce800d1352005480e904d052a4ffc92f8f068033011c00f827b0002473c00c802710c5008e018839d007e00244df401f8062008c1c1827d0516012413d801f202206d4816832129a1007e018839d007e26fc00484c10062008c1c182830516007c889906c804700c41ce803f137e00240118031073a00041ae8405001a4122011c023000e00c41ce803f137e445414b8049006209ec000802906ba404420280ed06a209341ef807506fd00a614e8043222a00c413d8001005a00cc8bc9293222602ec05f89751fee36342f3903d028a17c47e2402384f6008c014801f00620e7401f89bf00020d74006402380620e7c01f8001004601345f440239e02012413d8001222a008a026c009005d01260958006808f00fc00189be807f09ec023402980120076001801c802f2f7c0048b3a8007001c095803500620e640038be70092363488a803f17b62fac00b86cd0da21b4c5f28be30006195c2408bdd089e00a200bc03500620e64003911517d636345ed8049002e50fc5ec404980620e6400380491b1a2f6a024c0310732001c024911517d5012601a803107322f9c5eb84eb0bd61a3c2df804909f62f72025ca03073a318a024c55b1841011e0008396807f154401ec775000d00ee0028b1a803f007c7888289209100e62bc8006806f13ac01ac02d0002373c019802d17bd00ce01689fb000a00c40168334806300b40008c5b005600cc01f80070256001c3ba80370062156c3a680390002318c35580350af2315201bc007222a00ea015c039006200040039115005600ec01b8435173e091462a8bc30ac2010462b85bf0eba53e4023889d029e4f1a01dc00118cd00de01d802b000200dc3a7875118aa1cfc5e1403b8002314a01bc007007200c4000803b029e059401b803d00022f0c00385bf0eba011c3708c54808f383ca7c4037800200c401d8165005600e4b26873f169e315435a804118ae00d601b803480833634003403b807600fe0038001007b363462b403b800e00e401880010ab616fc3ae85f91196233444e88ab0dc2315408393f48057))) (q (ReplayFast.packedGroup 4 0x1ec0208035003201242a88005000e000c00d8a07005227f44f9842526665212003c003000d0006002800304620004003c03b006e27ca000c0070256001c3ba80010af2006a000c007000a00244df800113fa00c401d9115140e00343ba855106e200d46c6800b005100360039115005a00d40028a07001a1aac4df87510eea15440348012801b166c03d802713e500060038005007600244df8751003a000488a802b005a00d4503875f001a27fc0078017002a166c03d8b9f13e5005e35786a313525674500400f800e001401d801d222a00245038001137e00b4015875f001a27fc369836f07a2003c11b89a8802b001c02280139b1a00a2006c0070eea1dcc3c78637001a1b342368656801b001cb2589a90d5e00144df83d10ee61e3c31b9115140e1d4400688fb087e01ea006c0070ee61e3c31b911500ae0032007d4ed0e0e40ea005d37109ea226c45390c10b7e007a004c003000b00040038d8d001200bc00b8015000a266c00a80050026008c0168005001e002c7d891ef25261efc0fe400f804600b400a800902ce2a6ca3293c31fa6003c010402380020024002835d0045005e1b08142801f00240028017001e2cca00bc00506da16d42e28016803f007c3d2402b805600d201dc003140500ce3b98006805327dc00a803b0005) (q (ReplayFast.packedGroup 1 0xd4019878f009215444df80090ef200a400d8a0313fa16fc27a86ab133a262400583d113520044010400b80c20082004c019140d001e016803d0072) (ReplayFast.packedGroup 0 0x300920002001c0050006001c002803d00720094016807b0082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40850 : (runProg 6 (evenMask 217) (s40850,get4 s40850 0) p40850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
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
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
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
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h89 h96 h100 h104 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s40850 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3430,Z7457,(R u1 Z4 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R (R Z4834 u32 32) u76 76) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1598,Z5378,Z1598,Z1598⟩,⟨Z2487,Z5775,Z2487,Z2487⟩⟩,⟨⟨Z263,Z3651,Z7778,Z263⟩,⟨Z974,(R (R Z4953 u32 32) u96 96),Z974,Z974⟩,⟨Z1871,Z5467,Z1871,Z1871⟩,⟨Z2726,Z5844,Z2726,Z2726⟩⟩,⟨⟨(R u65 Z424 65),Z3827,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1126,Z5067,Z1126,Z1126⟩,⟨(R u57 Z2100 57),Z5568,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2866,Z6807,Z2866,Z2866⟩⟩,⟨⟨Z653,Z4713,Z653,Z653⟩,⟨Z1341,Z5262,Z1341,Z1341⟩,⟨Z2310,(R (R Z5648 u32 32) u96 96),Z2310,Z2310⟩,⟨(R u62 Z3182 62),Z7059,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3495,(R Z7520 u116 116),(R u65 Z27 65)⟩,⟨Z879,(R Z4866 u76 76),Z879,Z879⟩,⟨Z1718,(R Z5396 u109 109),Z1718,Z1718⟩,⟨Z2567,(R Z5792 u109 109),Z2567,Z2567⟩⟩,⟨⟨(R Z297 u69 69),Z3712,Z7795,(R Z297 u69 69)⟩,⟨(R u28 Z990 28),(R (R Z4985 u32 32) u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1927,Z5488,Z1927,Z1927⟩,⟨Z2772,Z5862,Z2772,Z2772⟩⟩,⟨⟨(R Z487 u76 76),Z3866,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u71 Z1163 71),(R (R Z5121 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2186 u105 105) u122 122),(R (R (R Z5600 u32 32) u96 96) u109 109),(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨(R Z2900 u64 64),Z6885,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z691,(R Z4762 u76 76),Z691,Z691⟩,⟨(R u28 Z1404 28),(R Z5289 u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u62 Z2367 62),Z5723,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3232 u64 64),(R Z7158 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3550,Z7597,(R u65 Z63 65)⟩,⟨Z908,(R Z4886 u76 76),Z908,Z908⟩,⟨(R u100 Z1753 100),Z5414,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2613,Z5811,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z327 71),Z3752,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1049,Z5015,Z1049,Z1049⟩,⟨(R Z1974 u104 104),(R (R Z5510 u32 32) u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2812 126),(R Z6151 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z3997 u32 32) u76 76) u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1209,(R (R Z5195 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2222,(R (R Z5616 u32 32) u96 96),Z2222,Z2222⟩,⟨(R u57 Z2940 57),Z6905,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4789 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u89 Z1484 89),Z5312,(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨Z2409,Z5740,Z2409,Z2409⟩,⟨(R u126 Z3302 126),Z7218,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3602,(R Z7679 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,(R Z4913 u109 109),Z942,Z942⟩,⟨(R u100 Z1794 100),(R (R Z5439 u32 32) u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2667,(R Z5827 u109 109),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z343 7),Z3787,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1082,Z5041,Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z5539,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2847,Z6731,Z2847,Z2847⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4319 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 (R u89 Z1271 89) 121),Z5232,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨Z2255,(R (R Z5632 u32 32) u96 96),Z2255,Z2255⟩,⟨(R u57 Z3032 57),Z6983,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z758,(R Z4810 u76 76),Z758,Z758⟩,⟨(R u126 Z1545 126),(R (R Z5346 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2449 u109 109),Z5757,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3357,Z7287,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R (R Z7481 u104 104) u116 116),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R (R Z4851 u76 76) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1603 u96 96),(R Z5382 u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2501 u104 104),Z5779,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨Z270,Z3672,(R Z7782 u104 104),Z270⟩,⟨(R u28 Z978 28),Z4960,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1897,Z5471,Z1897,Z1897⟩,⟨Z2738,Z5848,Z2738,Z2738⟩⟩,⟨⟨Z452,Z3833,Z452,Z452⟩,⟨(R u7 Z1132 7),(R Z5080 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2141,Z5574,Z2141,Z2141⟩,⟨Z2873,(R Z6834 u104 104),Z2873,Z2873⟩⟩,⟨⟨Z657,(R (R (R Z4738 u32 32) u76 76) u96 96),Z657,Z657⟩,⟨(R u28 Z1351 28),Z5267,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2319,(R (R Z5652 u32 32) u96 96),Z2319,Z2319⟩,⟨(R u62 Z3192 62),Z7079,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3505,Z7535,(R (R u65 Z34 65) u69 69)⟩,⟨Z888,(R Z4870 u76 76),Z888,Z888⟩,⟨(R Z1734 u36 36),Z5400,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2576,Z5796,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z306 7),Z3718,(R Z7828 u116 116),(R u7 Z306 7)⟩,⟨Z1008,(R (R Z4989 u32 32) u96 96),Z1008,Z1008⟩,⟨Z1936,Z5494,Z1936,Z1936⟩,⟨(R u62 Z2781 62),Z5867,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z491,Z3875,Z491,Z491⟩,⟨(R u71 Z1171 71),(R (R Z5125 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,(R (R Z5604 u32 32) u96 96),Z2194,Z2194⟩,⟨Z2913,Z6889,Z2913,Z2913⟩⟩,⟨⟨Z699,(R (R (R Z4771 u32 32) u76 76) u96 96),Z699,Z699⟩,⟨(R u28 Z1414 28),Z5295,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u126 Z2390 126),(R Z5727 u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3245,Z7169,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3570,(R Z7603 u116 116),(R u65 Z67 65)⟩,⟨Z912,(R Z4891 u76 76),Z912,Z912⟩,⟨Z1757,(R (R Z5418 u32 32) u96 96),Z1757,Z1757⟩,⟨Z2621,Z5815,Z2621,Z2621⟩⟩,⟨⟨(R u71 Z331 71),Z3758,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1056,Z5019,Z1056,Z1056⟩,⟨(R u7 Z1981 7),(R (R Z5514 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),Z6209,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z547,(R Z4023 u76 76),Z547,Z547⟩,⟨Z1221,Z5205,Z1221,Z1221⟩,⟨(R (R Z2238 u105 105) u123 123),(R (R Z5620 u32 32) u96 96),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,⟨(R u57 (R Z2948 u25 25) 57),Z6911,(R u57 (R Z2948 u25 25) 57),(R u57 (R Z2948 u25 25) 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4796 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1500,Z5323,Z1500,Z1500⟩,⟨Z2417,Z5744,Z2417,Z2417⟩,⟨Z3318,Z7239,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3611,Z7698,(R Z163 u36 36)⟩,⟨Z948,Z4931,Z948,Z948⟩,⟨Z1805,Z5454,Z1805,Z1805⟩,⟨Z2675,(R Z5831 u109 109),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z363 71),Z3799,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1098,Z5045,Z1098,Z1098⟩,⟨Z2038,Z5544,Z2038,Z2038⟩,⟨Z2853,Z6749,Z2853,Z2853⟩⟩,⟨⟨Z599,(R (R Z4431 u32 32) u96 96),Z599,Z599⟩,⟨(R u121 (R u89 Z1279 89) 121),(R (R Z5238 u32 32) u96 96),(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨(R Z2267 u36 36),(R (R Z5636 u32 32) u96 96),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u28 Z3080 28),Z7002,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z769,(R Z4815 u76 76),Z769,Z769⟩,⟨Z1566,(R (R Z5350 u32 32) u96 96),Z1566,Z1566⟩,⟨(R Z2453 u109 109),(R Z5762 u109 109),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3375,Z7303,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3471,Z7490,(R u1 Z16 1)⟩,⟨(R u89 (R u65 Z845 65) 89),(R Z4857 u76 76),(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨(R u1 Z1663 1),Z5388,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u104 104),Z5783,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨Z289,Z3690,(R Z7787 u104 104),Z289⟩,⟨Z982,Z4975,Z982,Z982⟩,⟨Z1909,Z5475,Z1909,Z1909⟩,⟨Z2744,Z5852,Z2744,Z2744⟩⟩,⟨⟨Z461,Z3840,Z461,Z461⟩,⟨(R u7 Z1141 7),(R (R Z5089 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2159,Z5581,Z2159,Z2159⟩,⟨Z2877,(R Z6854 u116 116),Z2877,Z2877⟩⟩,⟨⟨Z664,(R Z4745 u76 76),Z664,Z664⟩,⟨(R u89 Z1381 89),Z5275,(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨(R u62 Z2351 62),Z5712,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3202 126),Z7137,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,Z7539,(R u1 Z38 1)⟩,⟨Z897,(R Z4875 u76 76),Z897,Z897⟩,⟨(R u100 Z1741 100),Z5405,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2584,Z5800,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z314 7),Z3732,(R Z7849 u116 116),(R u7 Z314 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5005,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1949,Z5499,Z1949,Z1949⟩,⟨(R u62 Z2789 62),Z5871,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z514,Z3879,Z514,Z514⟩,⟨Z1182,Z5151,Z1182,Z1182⟩,⟨Z2204,(R (R Z5608 u32 32) u96 96),Z2204,Z2204⟩,⟨(R Z2928 u104 104),Z6894,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z703,(R (R Z4776 u76 76) u109 109),Z703,Z703⟩,⟨Z1447,Z5301,Z1447,Z1447⟩,⟨(R Z2396 u109 109),Z5732,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨(R (R Z3259 u123 123) u125 125),Z7193,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3585,(R Z7641 u116 116),(R u65 Z71 65)⟩,⟨Z916,(R Z4896 u76 76),Z916,Z916⟩,⟨Z1779,Z5430,Z1779,Z1779⟩,⟨Z2634,(R Z5819 u109 109),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z335 7),Z3763,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1073 u69 69),(R Z5032 u109 109),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1990 7),(R (R Z5518 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2827,Z6589,Z2827,Z2827⟩⟩,⟨⟨Z553,Z4179,Z553,Z553⟩,⟨(R Z1230 u96 96),Z5216,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2242,(R (R Z5624 u32 32) u96 96),Z2242,Z2242⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6937,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4802 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 Z1518 62),Z5334,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2432,Z5748,Z2432,Z2432⟩,⟨Z3326,Z7261,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3633,Z7769,(R u100 Z183 100)⟩,⟨Z964,(R (R Z4939 u32 32) u96 96),Z964,Z964⟩,⟨(R u100 Z1853 100),Z5459,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2684,(R Z5835 u109 109),Z2684,Z2684⟩⟩,⟨⟨(R Z386 u104 104),Z3805,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1103,Z5051,Z1103,Z1103⟩,⟨(R Z2055 u36 36),(R Z5551 u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2857,(R Z6762 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z625,(R (R Z4451 u32 32) u96 96),Z625,Z625⟩,⟨(R u28 Z1300 28),(R (R Z5242 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u100 Z2273 100),(R (R Z5640 u32 32) u96 96),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u123 123),(R Z7007 u116 116),(R (R (R Z3118 u116 116) u122 122) u123 123),(R (R (R Z3118 u116 116) u122 122) u123 123)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4824 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1576 u32 32),Z5369,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2463,(R Z5767 u109 109),Z2463,Z2463⟩,⟨Z3386,Z7369,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z7508,(R u65 Z22 65)⟩,⟨Z864,(R Z4862 u76 76),Z864,Z864⟩,⟨(R u65 Z1692 65),(R Z5392 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z5787,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z293,Z3696,Z7791,Z293⟩,⟨Z986,(R (R Z4981 u32 32) u96 96),Z986,Z986⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5481 u109 109),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R (R Z2766 u113 113) u125 125),Z5858,(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩⟩,⟨⟨Z483,Z3860,Z483,Z483⟩,⟨(R u7 Z1148 7),(R (R Z5117 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2175,Z5585,Z2175,Z2175⟩,⟨Z2888,(R Z6869 u104 104),Z2888,Z2888⟩⟩,⟨⟨Z679,(R Z4753 u76 76),Z679,Z679⟩,⟨(R u28 Z1397 28),Z5281,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 Z2360 62),Z5716,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3209 126),Z7148,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R Z7558 u104 104),(R u1 Z43 1)⟩,⟨Z904,(R (R Z4882 u76 76) u109 109),Z904,Z904⟩,⟨(R u100 Z1749 100),Z5409,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2608 u113 113) u116 116) u122 122),Z5806,(R (R (R Z2608 u113 113) u116 116) u122 122),(R (R (R Z2608 u113 113) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z3738,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1027,Z5010,Z1027,Z1027⟩,⟨Z1960,Z5503,Z1960,Z1960⟩,⟨(R u126 Z2803 126),Z6041,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z531,Z3883,Z531,Z531⟩,⟨(R Z1204 u32 32),Z5172,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2210,(R (R Z5612 u32 32) u96 96),Z2210,Z2210⟩,⟨(R u57 Z2935 57),Z6898,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4782 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1461,Z5308,Z1461,Z1461⟩,⟨Z2404,Z5736,Z2404,Z2404⟩,⟨(R u126 Z3291 126),Z7202,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3593,Z7657,(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,(R Z4903 u76 76),Z935,Z935⟩,⟨(R Z1790 u36 36),(R (R (R Z5435 u32 32) u96 96) u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z2661 u113 113) u116 116) u123 123),(R Z5823 u109 109),(R (R (R Z2661 u113 113) u116 116) u123 123),(R (R (R Z2661 u113 113) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z339 7),Z3778,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1077,Z5036,Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z5533,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2833,Z6713,Z2833,Z2833⟩⟩,⟨⟨Z557,(R (R Z4262 u32 32) u96 96),Z557,Z557⟩,⟨(R Z1234 u96 96),Z5221,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2248,(R (R (R Z5628 u32 32) u96 96) u109 109),Z2248,Z2248⟩,⟨(R u57 Z3022 57),Z6956,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4806 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1533 126),(R (R Z5342 u32 32) u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2437,Z5752,Z2437,Z2437⟩,⟨Z3351,Z7266,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3644,(R Z7774 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,Z4946,Z969,Z969⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5463,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R Z2691 u36 36),Z5840,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u1 Z398 1),Z3823,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1118,Z5055,Z1118,Z1118⟩,⟨(R u57 Z2093 57),(R Z5562 u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2862,Z6790,Z2862,Z2862⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R Z4461 u32 32) u96 96),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u89 Z1320 89),(R (R Z5246 u32 32) u96 96),(R u89 Z1320 89),(R u89 Z1320 89)⟩,⟨(R u100 Z2282 100),(R (R Z5644 u32 32) u96 96),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7038,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z799,(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109),Z799,Z799⟩,⟨Z1592,Z5373,Z1592,Z1592⟩,⟨(R Z2477 u64 64),Z5771,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3422,Z7435,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,Z7458,(R u1 Z5 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R Z4835 u32 32) u76 76) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1600 u96 96),Z5379,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2490,Z5776,Z2490,Z2490⟩⟩,⟨⟨Z267,Z3661,Z7779,Z267⟩,⟨(R u28 Z975 28),Z4955,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1879,Z5468,Z1879,Z1879⟩,⟨Z2729,Z5845,Z2729,Z2729⟩⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z3828,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨Z1127,Z5069,Z1127,Z1127⟩,⟨(R u57 Z2102 57),Z5569,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2868,Z6809,Z2868,Z2868⟩⟩,⟨⟨Z654,(R Z4734 u76 76),Z654,Z654⟩,⟨(R u28 Z1346 28),Z5264,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2313,(R (R Z5649 u32 32) u96 96),Z2313,Z2313⟩,⟨(R u62 Z3183 62),Z7064,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,Z7531,(R u65 Z31 65)⟩,⟨Z882,(R Z4867 u76 76),Z882,Z882⟩,⟨Z1720,Z5397,Z1720,Z1720⟩,⟨Z2570,(R Z5793 u109 109),Z2570,Z2570⟩⟩,⟨⟨(R Z298 u69 69),Z3713,(R Z7796 u116 116),(R Z298 u69 69)⟩,⟨Z997,(R (R Z4986 u32 32) u96 96),Z997,Z997⟩,⟨Z1928,Z5490,Z1928,Z1928⟩,⟨(R u62 Z2774 62),Z5864,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z488 u76 76),Z3868,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u71 Z1165 71),(R (R Z5122 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2187 u105 105) u122 122),(R (R Z5601 u32 32) u96 96),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨(R Z2902 u64 64),Z6886,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z692,(R Z4765 u76 76),Z692,Z692⟩,⟨(R u28 Z1408 28),(R Z5290 u109 109),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u62 Z2368 62),Z5724,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R Z3233 u64 64),Z7159,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3551,(R Z7600 u104 104),(R u65 Z64 65)⟩,⟨Z909,(R Z4887 u76 76),Z909,Z909⟩,⟨(R u100 Z1754 100),Z5415,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2616,Z5812,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z328 71),Z3754,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1051,Z5016,Z1051,Z1051⟩,⟨Z1975,(R (R Z5511 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u126 Z2813 126),Z6159,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z3998 u32 32) u76 76) u96 96),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1212,Z5197,Z1212,Z1212⟩,⟨Z2224,(R (R (R Z5617 u32 32) u96 96) u109 109),Z2224,Z2224⟩,⟨(R u57 Z2942 57),Z6906,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4790 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,(R (R Z5314 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2411,Z5741,Z2411,Z2411⟩,⟨(R u126 Z3304 126),Z7223,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3606,(R Z7683 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,Z4914,Z943,Z943⟩,⟨(R u100 Z1796 100),(R (R Z5440 u32 32) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2668,(R Z5828 u109 109),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z344 7),Z3789,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1084,Z5042,Z1084,Z1084⟩,⟨(R u71 Z2021 71),Z5540,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2848,Z6733,Z2848,Z2848⟩⟩,⟨⟨Z564,(R (R Z4369 u32 32) u96 96),Z564,Z564⟩,⟨(R u121 (R u89 Z1274 89) 121),Z5233,(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨Z2258,(R (R Z5633 u32 32) u96 96),Z2258,Z2258⟩,⟨(R u57 Z3033 57),Z6988,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z759,(R Z4811 u76 76),Z759,Z759⟩,⟨(R u126 Z1546 126),(R (R Z5347 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2450 u109 109),Z5759,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3359,(R Z7288 u116 116),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3456,Z7483,(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z4853 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1604 u96 96),Z5383,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2502 u104 104),Z5780,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨Z272,Z3675,Z7783,Z272⟩,⟨(R u28 Z979 28),Z4963,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1898,Z5472,Z1898,Z1898⟩,⟨Z2740,Z5849,Z2740,Z2740⟩⟩,⟨⟨Z453,Z3835,Z453,Z453⟩,⟨(R u7 Z1135 7),Z5082,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,Z5575,Z2145,Z2145⟩,⟨Z2874,(R Z6837 u116 116),Z2874,Z2874⟩⟩,⟨⟨Z658,(R Z4741 u76 76),Z658,Z658⟩,⟨Z1358,Z5270,Z1358,Z1358⟩,⟨Z2320,(R Z5709 u109 109),Z2320,Z2320⟩,⟨(R u62 Z3193 62),Z7081,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z7536,Z35⟩,⟨Z891,(R Z4871 u76 76),Z891,Z891⟩,⟨(R Z1735 u36 36),Z5401,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2579,Z5797,Z2579,Z2579⟩⟩,⟨⟨(R u7 Z308 7),Z3719,(R Z7832 u116 116),(R u7 Z308 7)⟩,⟨(R Z1017 u92 92),(R (R Z4990 u32 32) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1937,Z5495,Z1937,Z1937⟩,⟨(R u62 Z2783 62),Z5868,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z492 u76 76),Z3876,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u71 Z1172 71),(R (R Z5126 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,(R (R Z5605 u32 32) u96 96),Z2196,Z2196⟩,⟨(R (R Z2925 u104 104) u116 116),Z6890,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z700,(R Z4773 u76 76),Z700,Z700⟩,⟨(R (R u28 Z1415 28) u32 32),Z5296,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u126 Z2391 126),(R Z5728 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3246,Z7173,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R Z7616 u116 116),(R u65 Z68 65)⟩,⟨Z913,(R Z4892 u76 76),Z913,Z913⟩,⟨Z1758,Z5420,Z1758,Z1758⟩,⟨Z2623,Z5816,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z332 71),Z3759,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1058,Z5020,Z1058,Z1058⟩,⟨(R u7 Z1984 7),(R (R Z5515 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2821,Z6313,Z2821,Z2821⟩⟩,⟨⟨(R u28 Z549 28),(R Z4030 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1224,Z5206,Z1224,Z1224⟩,⟨(R (R Z2239 u105 105) u123 123),(R (R Z5621 u32 32) u96 96),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6912 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4797 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1507 62),Z5324,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2418,Z5745,Z2418,Z2418⟩,⟨Z3321,Z7257,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3613,Z7701,(R Z164 u36 36)⟩,⟨Z950,Z4933,Z950,Z950⟩,⟨Z1817,(R Z5456 u109 109),Z1817,Z1817⟩,⟨Z2677,(R Z5832 u109 109),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z365 71),Z3800,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1100,Z5046,Z1100,Z1100⟩,⟨Z2044,Z5545,Z2044,Z2044⟩,⟨Z2854,Z6755,Z2854,Z2854⟩⟩,⟨⟨Z609,(R (R (R Z4437 u32 32) u96 96) u109 109),Z609,Z609⟩,⟨(R u121 (R u89 Z1280 89) 121),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨Z2269,(R (R Z5637 u32 32) u96 96),Z2269,Z2269⟩,⟨(R u28 Z3081 28),(R Z7004 u104 104),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z771,(R Z4816 u76 76),Z771,Z771⟩,⟨Z1568,(R (R Z5351 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2454,(R Z5764 u109 109),Z2454,Z2454⟩,⟨Z3382,Z7366,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3472,Z7492,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z4859 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),Z5389,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2506 u104 104),Z5784,(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨Z290,Z3691,(R Z7788 u104 104),Z290⟩,⟨Z983,Z4976,Z983,Z983⟩,⟨(R (R Z1919 u69 69) u109 109),Z5476,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2745,Z5855,Z2745,Z2745⟩⟩,⟨⟨Z472,Z3854,Z472,Z472⟩,⟨(R u7 Z1143 7),Z5098,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2160,Z5582,Z2160,Z2160⟩,⟨Z2878,Z6855,Z2878,Z2878⟩⟩,⟨⟨Z675,(R Z4747 u76 76),Z675,Z675⟩,⟨Z1384,(R Z5277 u109 109),Z1384,Z1384⟩,⟨(R u62 Z2354 62),Z5713,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3203 126),Z7141,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,(R Z7541 u104 104),(R u1 Z39 1)⟩,⟨Z901,(R (R Z4876 u76 76) u109 109),Z901,Z901⟩,⟨Z1743,Z5406,Z1743,Z1743⟩,⟨Z2585,Z5801,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z315 7),Z3733,(R Z7851 u116 116),(R u7 Z315 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5006,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1955,Z5500,Z1955,Z1955⟩,⟨(R u62 Z2790 62),Z5872,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z515,Z3880,Z515,Z515⟩,⟨Z1195,Z5158,Z1195,Z1195⟩,⟨Z2206,(R (R (R Z5609 u32 32) u96 96) u109 109),Z2206,Z2206⟩,⟨(R (R Z2929 u104 104) u116 116),Z6895,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z704,(R Z4777 u76 76),Z704,Z704⟩,⟨Z1449,Z5302,Z1449,Z1449⟩,⟨Z2401,Z5733,Z2401,Z2401⟩,⟨(R (R Z3260 u123 123) u125 125),Z7198,(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨Z87,Z3586,Z7652,Z87⟩,⟨Z917,(R Z4898 u76 76),Z917,Z917⟩,⟨(R Z1787 u36 36),(R (R Z5432 u32 32) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2635,(R Z5820 u109 109),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z336 7),Z3764,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1074 u69 69),(R Z5033 u109 109),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1992 7),(R (R Z5519 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2830,Z6597,Z2830,Z2830⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4201 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1231,Z5218,Z1231,Z1231⟩,⟨Z2243,(R (R (R Z5625 u32 32) u96 96) u109 109),Z2243,Z2243⟩,⟨(R u57 Z3019 57),Z6943,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4803 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 Z1519 62),Z5336,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2433,Z5749,Z2433,Z2433⟩,⟨Z3328,Z7262,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3635,(R Z7771 u104 104),(R u100 Z186 100)⟩,⟨Z966,Z4942,Z966,Z966⟩,⟨(R u100 Z1859 100),Z5460,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2687 u36 36),(R Z5836 u109 109),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨Z387,Z3806,Z387,Z387⟩,⟨Z1105,Z5052,Z1105,Z1105⟩,⟨(R Z2056 u36 36),Z5555,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2858,Z6775,Z2858,Z2858⟩⟩,⟨⟨Z631,(R (R Z4453 u32 32) u96 96),Z631,Z631⟩,⟨(R u28 Z1302 28),(R (R Z5243 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2274,(R (R Z5641 u32 32) u96 96),Z2274,Z2274⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123),Z7008,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123)⟩⟩,⟨⟨Z780,(R (R (R Z4827 u32 32) u76 76) u96 96),Z780,Z780⟩,⟨(R Z1578 u32 32),Z5370,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2469,Z5768,Z2469,Z2469⟩,⟨Z3388,(R Z7381 u116 116),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R Z7510 u116 116),(R u65 Z23 65)⟩,⟨Z871,(R Z4863 u76 76),Z871,Z871⟩,⟨(R u65 Z1698 65),(R Z5393 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z5788,Z2560,Z2560⟩⟩,⟨⟨(R Z294 u69 69),Z3707,(R Z7792 u116 116),(R Z294 u69 69)⟩,⟨(R u28 Z987 28),(R (R Z4982 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1923 u69 69) u109 109),(R Z5483 u109 109),(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨(R (R Z2767 u113 113) u125 125),Z5859,(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩⟩,⟨⟨Z484,Z3861,Z484,Z484⟩,⟨(R u7 Z1149 7),(R (R Z5118 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,Z5586,Z2177,Z2177⟩,⟨Z2890,(R (R Z6876 u104 104) u116 116),Z2890,Z2890⟩⟩,⟨⟨Z683,(R (R (R Z4755 u32 32) u76 76) u96 96),Z683,Z683⟩,⟨(R u28 Z1398 28),Z5284,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2362 62),(R Z5717 u109 109),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),Z7149,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R Z7560 u104 104),(R u1 Z44 1)⟩,⟨Z905,(R Z4883 u76 76),Z905,Z905⟩,⟨(R u100 Z1750 100),Z5410,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2610 u113 113) u116 116) u122 122),Z5807,(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R (R Z2610 u113 113) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z3739,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1032,Z5011,Z1032,Z1032⟩,⟨(R Z1971 u104 104),Z5506,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2806 126),Z6043,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z535,Z3884,Z535,Z535⟩,⟨Z1205,Z5177,Z1205,Z1205⟩,⟨Z2212,(R (R Z5613 u32 32) u96 96),Z2212,Z2212⟩,⟨(R u57 Z2936 57),(R Z6899 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4783 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1469 u25 25),Z5309,(R Z1469 u25 25),(R Z1469 u25 25)⟩,⟨Z2405,Z5737,Z2405,Z2405⟩,⟨(R u126 Z3292 126),Z7203,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3594,(R Z7658 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,(R (R Z4908 u32 32) u96 96),Z938,Z938⟩,⟨Z1791,(R (R Z5436 u32 32) u96 96),Z1791,Z1791⟩,⟨(R (R (R Z2663 u113 113) u116 116) u123 123),(R Z5824 u109 109),(R (R (R Z2663 u113 113) u116 116) u123 123),(R (R (R Z2663 u113 113) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z340 7),Z3780,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1078,Z5038,Z1078,Z1078⟩,⟨(R u7 Z1997 7),(R Z5534 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2836,Z6723,Z2836,Z2836⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4263 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 (R u89 Z1265 89) 121),(R (R Z5222 u32 32) u96 96),(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨Z2249,(R (R (R Z5629 u32 32) u96 96) u109 109),Z2249,Z2249⟩,⟨(R u57 Z3029 57),(R Z6957 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4807 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1535 126),(R (R Z5343 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2444,(R Z5753 u109 109),Z2444,Z2444⟩,⟨Z3352,(R Z7267 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3645,Z7775,(R u7 (R u1 Z206 1) 7)⟩,⟨Z970,Z4948,Z970,Z970⟩,⟨(R (R u100 Z1868 100) u116 116),Z5464,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2692 u36 36),Z5841,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u65 Z415 65),Z3824,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1123,Z5056,Z1123,Z1123⟩,⟨(R u57 Z2095 57),(R Z5564 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2863,(R Z6791 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z4462 u32 32) u96 96),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u89 Z1322 89),Z5258,(R u89 Z1322 89),(R u89 Z1322 89)⟩,⟨(R u100 Z2285 100),(R (R Z5645 u32 32) u96 96),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7044,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R (R Z4831 u32 32) u76 76) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1594,(R Z5374 u109 109),Z1594,Z1594⟩,⟨(R Z2478 u64 64),Z5772,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3425,Z7453,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3443,(R Z7459 u116 116),(R u1 Z6 1)⟩,⟨Z811,(R (R (R Z4836 u32 32) u76 76) u96 96),Z811,Z811⟩,⟨(R Z1601 u96 96),Z5380,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2493,Z5777,Z2493,Z2493⟩⟩,⟨⟨Z268,Z3663,(R Z7780 u116 116),Z268⟩,⟨Z976,Z4956,Z976,Z976⟩,⟨Z1893,Z5469,Z1893,Z1893⟩,⟨Z2731,Z5846,Z2731,Z2731⟩⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z3829,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨Z1128,Z5070,Z1128,Z1128⟩,⟨Z2136,Z5572,Z2136,Z2136⟩,⟨Z2869,(R Z6816 u116 116),Z2869,Z2869⟩⟩,⟨⟨Z655,(R Z4736 u76 76),Z655,Z655⟩,⟨(R u28 Z1347 28),Z5265,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2316,(R (R Z5650 u32 32) u96 96),Z2316,Z2316⟩,⟨(R u62 Z3190 62),Z7067,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,Z7532,(R u65 Z32 65)⟩,⟨Z885,(R (R Z4868 u76 76) u109 109),Z885,Z885⟩,⟨Z1729,Z5398,Z1729,Z1729⟩,⟨Z2572,(R Z5794 u109 109),Z2572,Z2572⟩⟩,⟨⟨(R u7 Z304 7),Z3715,(R Z7806 u116 116),(R u7 Z304 7)⟩,⟨Z999,(R (R Z4987 u32 32) u96 96),Z999,Z999⟩,⟨Z1931,Z5491,Z1931,Z1931⟩,⟨(R u62 Z2777 62),Z5865,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z489 u76 76),Z3873,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u71 Z1167 71),(R (R Z5123 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2188 u122 122),(R (R Z5602 u32 32) u96 96),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2904 u64 64),Z6887,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z693,(R Z4769 u76 76),Z693,Z693⟩,⟨(R u28 Z1409 28),Z5292,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2386 126),(R Z5725 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3234 u64 64),(R Z7163 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,Z7601,(R u65 Z65 65)⟩,⟨Z910,(R Z4888 u76 76),Z910,Z910⟩,⟨Z1755,Z5416,Z1755,Z1755⟩,⟨Z2619,Z5813,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z329 71),Z3756,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1053,Z5017,Z1053,Z1053⟩,⟨(R Z1976 u104 104),(R (R Z5512 u32 32) u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2815 126),Z6173,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z3999 u32 32) u76 76) u96 96),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1215,Z5202,Z1215,Z1215⟩,⟨Z2233,(R (R Z5618 u32 32) u96 96),Z2233,Z2233⟩,⟨(R u57 Z2943 57),Z6908,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4792 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u89 Z1490 89),Z5318,(R u89 Z1490 89),(R u89 Z1490 89)⟩,⟨Z2413,Z5742,Z2413,Z2413⟩,⟨(R Z3315 u96 96),Z7224,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨Z141,Z3609,Z7686,Z141⟩,⟨Z945,Z4915,Z945,Z945⟩,⟨(R u100 Z1797 100),(R (R Z5441 u32 32) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2670,(R Z5829 u109 109),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z361 71),Z3793,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1087,Z5043,Z1087,Z1087⟩,⟨(R u71 Z2022 71),Z5542,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2850,Z6739,Z2850,Z2850⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4371 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 (R u89 Z1276 89) 121),(R (R Z5236 u32 32) u96 96),(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨Z2261,(R (R Z5634 u32 32) u96 96),Z2261,Z2261⟩,⟨(R u57 Z3034 57),(R Z6990 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z762,(R Z4812 u76 76),Z762,Z762⟩,⟨(R Z1547 u96 96),(R (R Z5348 u32 32) u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2451 u109 109),Z5760,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3372,(R Z7292 u116 116),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3458,(R Z7484 u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z4855 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1605,Z5384,Z1605,Z1605⟩,⟨Z2503,Z5781,Z2503,Z2503⟩⟩,⟨⟨Z286,Z3677,Z7784,Z286⟩,⟨Z980,(R (R Z4966 u32 32) u96 96),Z980,Z980⟩,⟨Z1900,(R Z5473 u109 109),Z1900,Z1900⟩,⟨Z2741,Z5850,Z2741,Z2741⟩⟩,⟨⟨Z456,Z3837,Z456,Z456⟩,⟨(R u7 Z1137 7),Z5084,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z5577,Z2151,Z2151⟩,⟨Z2875,Z6852,Z2875,Z2875⟩⟩,⟨⟨Z660,(R (R Z4743 u76 76) u109 109),Z660,Z660⟩,⟨(R Z1367 u25 25),Z5271,(R Z1367 u25 25),(R Z1367 u25 25)⟩,⟨Z2321,Z5710,Z2321,Z2321⟩,⟨(R (R u62 Z3194 62) u64 64),Z7103,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3519,(R Z7537 u116 116),(R u1 Z36 1)⟩,⟨Z892,(R Z4873 u76 76),Z892,Z892⟩,⟨(R u100 Z1739 100),Z5402,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2581,Z5798,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z309 7),Z3722,(R Z7838 u116 116),(R u7 Z309 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5002,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1945,Z5496,Z1945,Z1945⟩,⟨(R u62 Z2786 62),Z5869,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z493,Z3877,Z493,Z493⟩,⟨(R u71 Z1174 71),Z5138,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,(R (R Z5606 u32 32) u96 96),Z2198,Z2198⟩,⟨(R Z2926 u116 116),Z6892,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z701,(R Z4774 u76 76),Z701,Z701⟩,⟨(R (R u28 Z1416 28) u32 32),Z5299,(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u126 Z2393 126),(R Z5730 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3257,Z7179,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3581,Z7634,(R u65 Z69 65)⟩,⟨Z914,(R Z4894 u76 76),Z914,Z914⟩,⟨Z1763,Z5425,Z1763,Z1763⟩,⟨Z2630,(R Z5817 u109 109),Z2630,Z2630⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3760,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1070 u69 69),(R Z5029 u109 109),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1986 7),(R (R Z5516 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,Z6315,Z2825,Z2825⟩⟩,⟨⟨Z551,(R (R Z4138 u32 32) u96 96),Z551,Z551⟩,⟨Z1227,Z5207,Z1227,Z1227⟩,⟨(R Z2240 u123 123),(R (R Z5622 u32 32) u96 96),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6920,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4799 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 Z1509 62),(R (R Z5327 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2423,Z5746,Z2423,Z2423⟩,⟨Z3322,Z7258,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3620,(R Z7703 u116 116),(R Z165 u36 36)⟩,⟨Z952,Z4934,Z952,Z952⟩,⟨(R u100 Z1846 100),Z5457,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2679,(R Z5833 u109 109),Z2679,Z2679⟩⟩,⟨⟨(R u71 Z366 71),Z3801,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1101,Z5048,Z1101,Z1101⟩,⟨(R Z2052 u36 36),Z5547,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2855,Z6760,Z2855,Z2855⟩⟩,⟨⟨Z620,(R (R (R Z4439 u32 32) u96 96) u109 109),Z620,Z620⟩,⟨Z1288,(R (R Z5240 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u100 Z2270 100),(R (R Z5638 u32 32) u96 96),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u28 Z3091 28),Z7005,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z773,(R (R Z4818 u76 76) u109 109),Z773,Z773⟩,⟨Z1571,(R Z5365 u109 109),Z1571,Z1571⟩,⟨Z2459,(R Z5765 u109 109),Z2459,Z2459⟩,⟨Z3384,Z7367,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3473,(R Z7499 u116 116),(R u1 Z18 1)⟩,⟨(R u89 (R u65 Z851 65) 89),(R (R Z4860 u76 76) u109 109),(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨(R u1 Z1672 1),(R Z5390 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z5785,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z291,Z3692,(R (R Z7789 u104 104) u116 116),Z291⟩,⟨(R u28 Z984 28),Z4977,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1920 u69 69),Z5479,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2748,Z5856,Z2748,Z2748⟩⟩,⟨⟨Z473,Z3858,Z473,Z473⟩,⟨(R u7 Z1145 7),(R (R Z5102 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2161,Z5583,Z2161,Z2161⟩,⟨Z2884,Z6857,Z2884,Z2884⟩⟩,⟨⟨Z677,(R Z4749 u76 76),Z677,Z677⟩,⟨(R (R Z1392 u92 92) u123 123),Z5278,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u62 Z2356 62),Z5714,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3207 126),(R Z7143 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,Z7543,(R u1 Z41 1)⟩,⟨Z902,(R (R Z4879 u76 76) u109 109),Z902,Z902⟩,⟨Z1744,Z5407,Z1744,Z1744⟩,⟨Z2586,Z5803,Z2586,Z2586⟩⟩,⟨⟨(R u7 Z316 7),Z3735,(R Z7852 u116 116),(R u7 Z316 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5007,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1957,Z5501,Z1957,Z1957⟩,⟨(R u62 Z2792 62),Z6029,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z518,Z3881,Z518,Z518⟩,⟨Z1198,Z5159,Z1198,Z1198⟩,⟨Z2207,(R (R Z5610 u32 32) u96 96),Z2207,Z2207⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z6896 u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z705,(R Z4778 u76 76),Z705,Z705⟩,⟨Z1450,Z5305,Z1450,Z1450⟩,⟨Z2402,Z5734,Z2402,Z2402⟩,⟨(R Z3261 u125 125),Z7199,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3589,Z7653,(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,(R Z4899 u76 76),Z924,Z924⟩,⟨(R Z1788 u36 36),(R (R Z5433 u32 32) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2658,(R Z5821 u109 109),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z337 7),Z3775,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1075 u69 69),(R Z5034 u109 109),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1993 7),(R (R Z5520 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2831,(R Z6677 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z555,Z4245,Z555,Z555⟩,⟨(R Z1232 u96 96),Z5219,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2245,(R (R (R Z5626 u32 32) u96 96) u109 109),Z2245,Z2245⟩,⟨(R u57 Z3020 57),Z6950,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4804 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 Z1520 62),Z5338,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2434,Z5750,Z2434,Z2434⟩,⟨Z3335,(R Z7263 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3639,Z7772,(R Z188 u76 76)⟩,⟨Z967,(R Z4944 u109 109),Z967,Z967⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5461,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R Z2689 u36 36),(R Z5837 u109 109),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u1 Z389 1),Z3808,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1108,Z5053,Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R Z5559 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2859,Z6784,Z2859,Z2859⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4455 u32 32) u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1313 u25 25),(R (R Z5244 u32 32) u96 96),(R Z1313 u25 25),(R Z1313 u25 25)⟩,⟨(R u100 Z2276 100),(R (R Z5642 u32 32) u96 96),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123),(R (R Z7029 u104 104) u116 116),(R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123),(R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123)⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4828 u32 32) u76 76) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1579,Z5371,Z1579,Z1579⟩,⟨Z2472,Z5769,Z2472,Z2472⟩,⟨Z3390,(R (R Z7390 u104 104) u116 116),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,Z7513,(R u65 Z25 65)⟩,⟨Z873,(R Z4864 u76 76),Z873,Z873⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z5394 u109 109),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2563,(R Z5790 u109 109),Z2563,Z2563⟩⟩,⟨⟨(R Z295 u69 69),Z3708,Z7793,(R Z295 u69 69)⟩,⟨(R u28 Z988 28),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1924,(R Z5485 u109 109),Z1924,Z1924⟩,⟨(R (R Z2770 u113 113) u125 125),Z5860,(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩⟩,⟨⟨Z485,Z3862,Z485,Z485⟩,⟨(R u71 Z1158 71),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2183 u105 105) u122 122),(R (R Z5598 u32 32) u96 96),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z2897,(R Z6879 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z685,(R Z4759 u76 76),Z685,Z685⟩,⟨(R u28 Z1402 28),(R Z5286 u109 109),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u62 Z2364 62),Z5718,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3211,Z7151,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R Z7583 u104 104),(R u1 Z45 1)⟩,⟨Z906,(R Z4884 u76 76),Z906,Z906⟩,⟨(R u100 Z1751 100),Z5412,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2611 u113 113) u122 122),Z5809,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z3741,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1044,(R Z5013 u109 109),Z1044,Z1044⟩,⟨(R Z1972 u104 104),Z5507,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2807 126),Z6071,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z538,Z3885,Z538,Z538⟩,⟨(R Z1207 u32 32),Z5189,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2215,(R (R Z5614 u32 32) u96 96),Z2215,Z2215⟩,⟨(R u57 Z2938 57),Z6900,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4785 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1470 u25 25),Z5310,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2406,Z5738,Z2406,Z2406⟩,⟨(R u126 Z3293 126),Z7204,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3595,Z7659,(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,Z4910,Z940,Z940⟩,⟨(R u100 Z1792 100),(R (R Z5437 u32 32) u96 96),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z5825 u109 109),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z341 7),Z3782,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1079,Z5039,Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z5535,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2839,Z6725,Z2839,Z2839⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4317 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 (R u89 Z1268 89) 121),Z5229,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨Z2252,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2252,Z2252⟩,⟨(R u57 Z3030 57),Z6978,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4808 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1536 126),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2446,Z5754,Z2446,Z2446⟩,⟨Z3353,(R Z7278 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3647,Z7776,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z972 28),Z4949,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5465 u109 109),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2719,Z5842,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z418 65),Z3825,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1124,Z5058,Z1124,Z1124⟩,⟨(R u57 Z2097 57),(R Z5565 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2864,Z6793,Z2864,Z2864⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z4463 u32 32) u96 96),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1331,(R Z5260 u109 109),Z1331,Z1331⟩,⟨(R Z2291 u76 76),(R (R Z5646 u32 32) u96 96),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7049,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R (R Z4832 u32 32) u76 76) u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1595,Z5375,Z1595,Z1595⟩,⟨(R Z2480 u64 64),Z5773,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3427,Z7454,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3451,Z7460,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4837 u32 32) u76 76) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1602 u96 96),Z5381,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2499,Z5778,Z2499,Z2499⟩⟩,⟨⟨Z269,Z3671,Z7781,Z269⟩,⟨Z977,Z4959,Z977,Z977⟩,⟨Z1894,Z5470,Z1894,Z1894⟩,⟨Z2735,Z5847,Z2735,Z2735⟩⟩,⟨⟨Z440,Z3830,Z440,Z440⟩,⟨Z1129,(R (R Z5075 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2138,Z5573,Z2138,Z2138⟩,⟨Z2872,Z6830,Z2872,Z2872⟩⟩,⟨⟨Z656,(R Z4737 u76 76),Z656,Z656⟩,⟨(R u28 Z1349 28),Z5266,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2318,(R (R Z5651 u32 32) u96 96),Z2318,Z2318⟩,⟨(R u62 Z3191 62),Z7073,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3503,(R Z7534 u104 104),(R u65 Z33 65)⟩,⟨Z887,(R Z4869 u76 76),Z887,Z887⟩,⟨Z1731,Z5399,Z1731,Z1731⟩,⟨Z2573,(R Z5795 u109 109),Z2573,Z2573⟩⟩,⟨⟨(R u7 Z305 7),Z3716,(R Z7817 u116 116),(R u7 Z305 7)⟩,⟨Z1002,(R (R Z4988 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1934,Z5492,Z1934,Z1934⟩,⟨(R u62 Z2780 62),Z5866,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z490 u76 76),Z3874,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u71 Z1169 71),(R (R Z5124 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,(R (R Z5603 u32 32) u96 96),Z2189,Z2189⟩,⟨Z2908,Z6888,Z2908,Z2908⟩⟩,⟨⟨Z696,(R Z4770 u76 76),Z696,Z696⟩,⟨(R u28 Z1410 28),Z5294,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2388 126),(R Z5726 u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3235 u64 64),(R Z7168 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3568,Z7602,(R u65 Z66 65)⟩,⟨Z911,(R Z4890 u76 76),Z911,Z911⟩,⟨Z1756,Z5417,Z1756,Z1756⟩,⟨Z2620,Z5814,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z330 71),Z3757,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1054,Z5018,Z1054,Z1054⟩,⟨Z1977,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1977,Z1977⟩,⟨(R u126 Z2816 126),Z6175,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z545,(R Z4021 u76 76),Z545,Z545⟩,⟨Z1220,Z5204,Z1220,Z1220⟩,⟨(R (R Z2236 u105 105) u123 123),(R (R Z5619 u32 32) u96 96),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨(R u57 Z2945 57),Z6909,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4793 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1497 u125 125),Z5320,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2415,Z5743,Z2415,Z2415⟩,⟨Z3317,Z7227,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z162,Z3610,Z7697,Z162⟩,⟨Z947,(R (R Z4924 u32 32) u96 96),Z947,Z947⟩,⟨(R u100 Z1799 100),(R (R Z5442 u32 32) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2671,(R Z5830 u109 109),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z362 71),Z3795,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1088,Z5044,Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z5543 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2852,Z6744,Z2852,Z2852⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4429 u32 32) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 (R u89 Z1277 89) 121),(R (R Z5237 u32 32) u96 96),(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨(R Z2264 u36 36),(R (R Z5635 u32 32) u96 96),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3071,Z7001,Z3071,Z3071⟩⟩,⟨⟨Z765,(R (R (R Z4813 u32 32) u76 76) u96 96),Z765,Z765⟩,⟨Z1553,(R (R Z5349 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2452,(R Z5761 u109 109),Z2452,Z2452⟩,⟨Z3373,Z7298,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R Z7488 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z4856 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z5386,Z1659,Z1659⟩,⟨(R Z2504 u104 104),Z5782,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨Z287,Z3689,(R Z7785 u116 116),Z287⟩,⟨(R u28 Z981 28),Z4969,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1903,Z5474,Z1903,Z1903⟩,⟨Z2743,Z5851,Z2743,Z2743⟩⟩,⟨⟨Z459,Z3839,Z459,Z459⟩,⟨(R u7 Z1139 7),Z5088,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2157,Z5579,Z2157,Z2157⟩,⟨Z2876,Z6853,Z2876,Z2876⟩⟩,⟨⟨Z663,(R Z4744 u76 76),Z663,Z663⟩,⟨(R u89 Z1378 89),Z5274,(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨Z2348,Z5711,Z2348,Z2348⟩,⟨(R u126 Z3201 126),Z7124,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,Z7538,(R u1 Z37 1)⟩,⟨Z894,(R Z4874 u76 76),Z894,Z894⟩,⟨(R u100 Z1740 100),Z5404,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2582,Z5799,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z310 7),Z3729,(R (R Z7844 u104 104) u116 116),(R u7 Z310 7)⟩,⟨(R Z1019 u116 116),(R Z5004 u109 109),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1948,Z5497,Z1948,Z1948⟩,⟨(R u62 Z2787 62),Z5870,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z503,Z3878,Z503,Z503⟩,⟨(R u71 Z1175 71),Z5141,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2200,(R (R Z5607 u32 32) u96 96),Z2200,Z2200⟩,⟨(R (R Z2927 u104 104) u116 116),Z6893,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z702,(R Z4775 u76 76),Z702,Z702⟩,⟨(R (R u28 Z1419 28) u32 32),Z5300,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u126 Z2394 126),(R Z5731 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R (R Z3258 u123 123) u125 125),Z7184,(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3583,Z7639,(R u65 Z70 65)⟩,⟨Z915,(R Z4895 u76 76),Z915,Z915⟩,⟨Z1765,Z5428,Z1765,Z1765⟩,⟨Z2632,(R Z5818 u109 109),Z2632,Z2632⟩⟩,⟨⟨Z334,Z3762,Z334,Z334⟩,⟨(R Z1072 u69 69),(R Z5030 u109 109),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1987 7),(R (R Z5517 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2826,Z6457,Z2826,Z2826⟩⟩,⟨⟨(R u28 Z552 28),Z4177,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1229 u96 96),(R (R Z5209 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2241 u105 105) u123 123),(R (R Z5623 u32 32) u96 96),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6923,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 Z1510 62),Z5330,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2426,Z5747,Z2426,Z2426⟩,⟨Z3325,(R Z7260 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3632,(R Z7728 u116 116),(R Z166 u36 36)⟩,⟨Z961,Z4935,Z961,Z961⟩,⟨(R u100 Z1848 100),Z5458,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2681,(R Z5834 u109 109),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z368 71),Z3803,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1102,Z5049,Z1102,Z1102⟩,⟨(R Z2053 u36 36),Z5549,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2856,Z6761,Z2856,Z2856⟩⟩,⟨⟨Z621,(R (R Z4441 u32 32) u96 96),Z621,Z621⟩,⟨(R u28 Z1299 28),(R (R Z5241 u32 32) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2271,(R (R Z5639 u32 32) u96 96),Z2271,Z2271⟩,⟨(R Z3092 u64 64),Z7006,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z776,(R Z4822 u76 76),Z776,Z776⟩,⟨(R Z1574 u32 32),Z5366,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2461,(R Z5766 u109 109),Z2461,Z2461⟩,⟨Z3385,(R Z7368 u116 116),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,Z7504,(R u65 Z21 65)⟩,⟨(R u89 (R u65 Z854 65) 89),(R Z4861 u76 76),(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨(R u65 Z1689 65),(R Z5391 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z5786,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z292,Z3694,(R Z7790 u104 104),Z292⟩,⟨(R u28 Z985 28),(R (R Z4980 u32 32) u96 96),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z1921 u69 69) u109 109),Z5480,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2761,Z5857,Z2761,Z2761⟩⟩,⟨⟨Z476,Z3859,Z476,Z476⟩,⟨(R u7 Z1146 7),(R (R Z5116 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2162,Z5584,Z2162,Z2162⟩,⟨Z2885,(R Z6858 u104 104),Z2885,Z2885⟩⟩,⟨⟨Z678,(R Z4750 u76 76),Z678,Z678⟩,⟨(R u28 Z1396 28),Z5279,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 Z2358 62),Z5715,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3208 126),Z7144,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3534,Z7545,(R u1 Z42 1)⟩,⟨Z903,(R (R Z4881 u76 76) u109 109),Z903,Z903⟩,⟨Z1746,Z5408,Z1746,Z1746⟩,⟨(R (R (R Z2607 u113 113) u116 116) u122 122),Z5805,(R (R (R Z2607 u113 113) u116 116) u122 122),(R (R (R Z2607 u113 113) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z3737,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1023,Z5009,Z1023,Z1023⟩,⟨Z1959,Z5502,Z1959,Z1959⟩,⟨(R u126 Z2800 126),Z6031,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z519,Z3882,Z519,Z519⟩,⟨(R Z1203 u32 32),Z5164,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2209,(R (R Z5611 u32 32) u96 96),Z2209,Z2209⟩,⟨(R u57 Z2933 57),Z6897,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4781 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1455,Z5307,Z1455,Z1455⟩,⟨Z2403,Z5735,Z2403,Z2403⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7200 u116 116),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,Z7656,(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,(R Z4901 u76 76),Z926,Z926⟩,⟨(R Z1789 u36 36),(R (R Z5434 u32 32) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2660 u113 113) u116 116) u123 123),(R Z5822 u109 109),(R (R (R Z2660 u113 113) u116 116) u123 123),(R (R (R Z2660 u113 113) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z338 7),Z3776,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1076,(R Z5035 u109 109),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z5532,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2832,(R Z6695 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4261 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1233 u96 96),Z5220,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2246,(R (R (R Z5627 u32 32) u96 96) u109 109),Z2246,Z2246⟩,⟨(R u57 Z3021 57),Z6955,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4805 u76 76) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1521 u32 32),(R (R Z5341 u32 32) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2435,Z5751,Z2435,Z2435⟩,⟨Z3337,Z7264,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3642,Z7773,(R u7 (R u1 Z195 1) 7)⟩,⟨Z968,Z4945,Z968,Z968⟩,⟨(R (R u100 Z1866 100) u104 104),Z5462,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R Z2690 u36 36),Z5839,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u1 Z392 1),Z3818,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1114,Z5054,Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z5560 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2860,Z6789,Z2860,Z2860⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z4457 u32 32) u96 96),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u89 Z1319 89),(R (R Z5245 u32 32) u96 96),(R u89 Z1319 89),(R u89 Z1319 89)⟩,⟨(R u100 Z2279 100),(R (R Z5643 u32 32) u96 96),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u122 122),(R Z7032 u116 116),(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z788,(R (R (R Z4829 u32 32) u76 76) u96 96),Z788,Z788⟩,⟨Z1591,Z5372,Z1591,Z1591⟩,⟨(R Z2475 u64 64),Z5770,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3413,Z7412,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,Z7518,(R u65 Z26 65)⟩,⟨Z877,(R Z4865 u76 76),Z877,Z877⟩,⟨Z1712,(R Z5395 u109 109),Z1712,Z1712⟩,⟨Z2564,(R Z5791 u109 109),Z2564,Z2564⟩⟩,⟨⟨(R Z296 u69 69),Z3710,(R Z7794 u116 116),(R Z296 u69 69)⟩,⟨Z989,(R (R Z4984 u32 32) u96 96),Z989,Z989⟩,⟨Z1925,(R Z5486 u109 109),Z1925,Z1925⟩,⟨(R (R Z2771 u113 113) u125 125),Z5861,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩⟩,⟨⟨Z486,Z3863,Z486,Z486⟩,⟨(R u71 Z1161 71),(R (R Z5120 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2185 u105 105) u122 122),(R (R Z5599 u32 32) u96 96),(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨(R Z2899 u64 64),Z6884,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z689,(R Z4761 u76 76),Z689,Z689⟩,⟨(R u28 Z1403 28),(R Z5288 u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 Z2365 62),Z5721,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3231,Z7154,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3548,(R Z7586 u116 116),(R u65 Z62 65)⟩,⟨Z907,(R Z4885 u76 76),Z907,Z907⟩,⟨(R u100 Z1752 100),Z5413,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2612 u116 116) u122 122),Z5810,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z3750,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1046,Z5014,Z1046,Z1046⟩,⟨(R Z1973 u104 104),Z5508,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2809 126),Z6111,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z3979 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1208 u32 32),Z5190,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2220,(R (R Z5615 u32 32) u96 96),Z2220,Z2220⟩,⟨(R u57 Z2939 57),Z6903,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4786 u32 32) u76 76) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1472 u25 25),Z5311,(R Z1472 u25 25),(R Z1472 u25 25)⟩,⟨Z2407,Z5739,Z2407,Z2407⟩,⟨(R u126 Z3301 126),Z7206,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3596,(R Z7665 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z941,Z4911,Z941,Z941⟩,⟨(R u100 Z1793 100),(R (R Z5438 u32 32) u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2665 u113 113) u123 123),(R Z5826 u109 109),(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨(R u7 Z342 7),Z3784,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1081,Z5040,Z1081,Z1081⟩,⟨(R u71 Z2018 71),Z5536,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2846,(R Z6726 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4318 u32 32) u96 96),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 (R u89 Z1270 89) 121),Z5231,(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨Z2254,(R (R (R Z5631 u32 32) u96 96) u109 109),Z2254,Z2254⟩,⟨(R u57 Z3031 57),(R Z6980 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z754,(R Z4809 u76 76),Z754,Z754⟩,⟨(R u126 Z1544 126),(R (R Z5345 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2448 u109 109),Z5756,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3355,(R (R Z7285 u104 104) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z247,Z3649,(R Z7777 u104 104),Z247⟩,⟨Z973,Z4951,Z973,Z973⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5466,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2720,Z5843,Z2720,Z2720⟩⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z3826,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨Z1125,(R (R Z5060 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u57 Z2099 57),Z5566,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2865,(R Z6804 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z652,Z4541,Z652,Z652⟩,⟨(R (R Z1340 u92 92) u122 122),Z5261,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2304,(R (R Z5647 u32 32) u96 96),Z2304,Z2304⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7050,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z808 u96 96),(R (R (R Z4833 u32 32) u76 76) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1597,Z5376,Z1597,Z1597⟩,⟨Z2486,Z5774,Z2486,Z2486⟩,⟨Z3428,(R Z7456 u104 104),Z3428,Z3428⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40850 ok40850)
