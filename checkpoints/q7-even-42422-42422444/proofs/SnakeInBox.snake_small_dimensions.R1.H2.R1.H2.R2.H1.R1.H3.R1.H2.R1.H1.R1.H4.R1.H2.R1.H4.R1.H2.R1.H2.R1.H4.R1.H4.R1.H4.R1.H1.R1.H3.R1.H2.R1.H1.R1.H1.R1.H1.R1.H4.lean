import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27184 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1053954470104891403) (lf 57349) (lf 57349)) (node (lf 125906229436579) (lf 8412634131997808754742) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979639883) (lf 7453232278088559411208) (lf 58829979639883) (lf 58829979639883)) (lf 1728691)) (node (node (lf 1155211) (lf 128654940913716) (lf 1155211) (lf 1155211)) (node (lf 1351106279510409228) (lf 8634103159368411021388) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119311307530437) (lf 828739302619283468) (lf 119311307530437) (lf 119311307530437)) (lf 3293463)) (node (node (lf 12013723795) (lf 15302656100) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 1103475377126588436) (lf 101716973740197) (lf 101716973740197)) (node (lf 8265136760400524181660) (lf 720660608143589402) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3342667)) (node (node (lf 86322065875085) (lf 1026932871938015272) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 1130514568956166192) (lf 1728707) (lf 1728707)) (node (lf 16644882632) (lf 7453367412465659838520) (lf 16644882632) (lf 16644882632)) (lf 1138728))) (node (node (node (lf 1597573) (lf 1053967664244621323) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 1117004870256787514) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 7453367386077380771848) (lf 44535388872717) (lf 44535388872717)) (lf 17114783927)) (node (node (lf 7527046280383705464964) (lf 15033909306) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1117021365078933594) (lf 1433647) (lf 1433647)) (node (lf 16577667287) (lf 6789140490831622602772) (lf 16577667287) (lf 16577667287)) (lf 3162407)) (node (node (lf 810733704834072708) (lf 6862963500321660567580) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 1130534358420930582) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772459235) (lf 7231862355198526914592) (lf 15772459235) (lf 15772459235)) (lf 3539285)) (node (node (lf 6375596059) (lf 1144013272941756460) (lf 6375596059) (lf 6375596059)) (node (lf 117111747322053) (lf 16845094992) (lf 117111747322053) (lf 117111747322053)) (lf 9224435015574619766954) (lf 15301640203))) (node (node (node (lf 4630683653) (lf 15033663516) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 981901279884951636) (lf 31338833158153) (lf 31338833158153)) (node (lf 6376005711) (lf 666609716033650700) (lf 6376005711) (lf 6376005711)) (lf 137455329968348)) (node (node (lf 1695883) (lf 15034024008) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 1130491476527284232) (lf 16040452263) (lf 16040452263)) (node (lf 136903762043081) (lf 7231952420594004721684) (lf 136903762043081) (lf 136903762043081)) (lf 3522861)) (node (node (lf 117659959222418) (lf 1117004868243521564) (lf 117659959222418) (lf 117659959222418)) (node (lf 136902151184567) (lf 1130500274231050272) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789605) (lf 6789194542823244169252) (lf 15369789605) (lf 15369789605)) (lf 3342687)) (node (node (lf 106113677893777) (lf 1117004869317263404) (lf 106113677893777) (lf 106113677893777)) (node (lf 13893181635) (lf 6272559592575707807752) (lf 13893181635) (lf 13893181635)) (lf 140203773485263) (lf 16643325963))) (node (node (node (lf 1122313) (lf 98967589650476) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 17047683264) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698586323) (lf 6051252709085342334988) (lf 14698586323) (lf 14698586323)) (lf 3195149)) (node (node (lf 9731940489) (lf 125358553464916) (lf 9731940489) (lf 9731940489)) (node (lf 12550840499) (lf 1130491476795719692) (lf 12550840499) (lf 12550840499)) (node (lf 120410684874907) (lf 6272640665065582018582) (lf 120410684874907) (lf 120410684874907)) (lf 3522875)) (node (node (lf 6862900449933387776138) (lf 123157382332456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732412989545260630046) (lf 1103483074916057126) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16040911015) (lf 7453313359374526644262) (lf 16040911015) (lf 16040911015)) (lf 3285391)) (node (node (lf 12013838499) (lf 8486421107193269551156) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 7231817306008113594376) (lf 48933703852041) (lf 48933703852041)) (lf 679987) (lf 15033958411)))) (node (node (node (node (lf 548869) (lf 123159530078219) (lf 548869) (lf 548869)) (node (lf 125906229436549) (lf 8634058111277509328950) (lf 125906229436549) (lf 125906229436549)) (node (lf 129206509478091) (lf 6494019600652427411464) (lf 129206509478091) (lf 129206509478091)) (lf 2007253)) (node (node (lf 1155085) (lf 109963377180726) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 136354475966548) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237781) (lf 6124994653782087483412) (lf 121510599237781) (lf 121510599237781)) (lf 3244315)) (node (node (lf 7748434236364146507923) (lf 126459138850916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 1130514567077117972) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12913148743045081579550) (lf 7453223280784909303834) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490125)) (node (node (lf 720662262378037388) (lf 136354072313896) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 138001057824824) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098570) (lf 1071957873766563896) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 12080734260))) (node (node (node (lf 1335443) (lf 139653412601867) (lf 1335443) (lf 1335443)) (node (lf 126455515504802) (lf 1144034164602519610) (lf 126455515504802) (lf 126455515504802)) (node (lf 112713566560397) (lf 1071931485487497224) (lf 112713566560397) (lf 112713566560397)) (lf 16712130745)) (node (node (lf 139271) (lf 13691781196) (lf 139271) (lf 139271)) (node (lf 7449485359) (lf 136354878718054) (lf 7449485359) (lf 7449485359)) (node (lf 1108004270019068054) (lf 738671708118220820) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3309863)) (node (node (lf 7822230220957683957892) (lf 7527091322972686172188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 828762948696850582) (lf 1130496975293464602) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15504007363) (lf 7231871362397781671968) (lf 15504007363) (lf 15504007363)) (lf 3277145)) (node (node (lf 10805829787) (lf 864793394579718188) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853765) (lf 5682227753418909384712) (lf 117111478853765) (lf 117111478853765)) (lf 15906726061) (lf 2031755))) (node (node (node (lf 11074084997) (lf 17046929436) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 981902379396579414) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 5682272791614206427148) (lf 7449862223) (lf 7449862223)) (lf 17114808558)) (node (node (lf 927837191354318986) (lf 16644636744) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 106114751783085) (lf 1130500272620437512) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930377) (lf 7969876226739257507860) (lf 136904298930377) (lf 136904298930377)) (lf 3309873)) (node (node (lf 50029859676187) (lf 8043744272225569259548) (lf 50029859676187) (lf 50029859676187)) (node (lf 136352328261814) (lf 137999447474208) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369543845) (lf 828752496758816804) (lf 15369543845) (lf 15369543845)) (lf 3457381)) (node (node (lf 864779649745649808) (lf 1026943871886327852) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15503909065) (lf 666607517010395144) (lf 15503909065) (lf 15503909065)) (lf 1144045712696983758) (lf 954857684640038923))) (node (node (node (lf 79791760605864921497911300) (lf 119858310889516) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 1117010368754532424) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134467) (lf 720652911562194956) (lf 14430134467) (lf 14430134467)) (lf 3162383)) (node (node (lf 11879456905) (lf 17047388244) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 1130496974353940492) (lf 12282388643) (lf 12282388643)) (node (lf 9224362949183415074970) (lf 7453313350578433622038) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277119)) (node (node (lf 8043618172539877081226) (lf 918834384642424872) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953518256) (lf 137999850012710) (lf 12953518256) (lf 12953518256)) (node (lf 16040911075) (lf 8781478932684030279718) (lf 16040911075) (lf 16040911075)) (lf 3391859)) (node (node (lf 15235080355) (lf 1144039661758087220) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 6493992579054663139336) (lf 13490495625) (lf 13490495625)) (lf 2007267) (lf 918844280247222283)))) (node (node (node (node (lf 155659) (lf 136353803845643) (lf 155659) (lf 155659)) (node (lf 1026919682161262724) (lf 136354475720758) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634004080183119200394) (lf 6789194527430081380360) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7986798647)) (node (node (lf 80999653353768227677749252) (lf 119858981978166) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 1117012568717344854) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002018649834406036) (lf 6789095454835348815892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3490077)) (node (node (lf 10182981046450943836164) (lf 17047535718) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1098979476296204436) (lf 1130493676490096662) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101296800) (lf 7231871359099246788634) (lf 15101296800) (lf 15101296800)) (lf 3244369)) (node (node (lf 990879889489035404) (lf 136354743484456) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042086981) (lf 138001863180350) (lf 55531042086981) (lf 55531042086981)) (lf 131407546245347) (lf 13691347020))) (node (node (node (lf 1089541) (lf 17047683083) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 1144040761672384570) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970472097464516) (lf 6051198665889813790732) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2056427)) (node (node (lf 647215) (lf 1835200) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 139654621593700) (lf 4228243495) (lf 4228243495)) (node (lf 1549287205854937160) (lf 6789149498030877360148) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3162411)) (node (node (lf 10256632915856606773254) (lf 7527109337371195686940) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107986675685179542) (lf 1130511268944838682) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8634112179769926238370) (lf 6494001601647080685604) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473755)) (node (node (lf 1318945) (lf 900825490133680172) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 630578718783406088) (lf 125907840311429) (lf 125907840311429)) (lf 1067481769849749676) (lf 94560953106443))) (node (node (node (lf 13221601413) (lf 12482723880) (lf 13221601413) (lf 13221601413)) (node (lf 58827831861283) (lf 136354073149530) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436448841) (lf 675616915288408076) (lf 5436448841) (lf 5436448841)) (lf 3318163)) (node (node (lf 3288473613) (lf 15034056780) (lf 3288473613) (lf 3288473613)) (node (lf 97318457409680) (lf 1130514566271811592) (lf 97318457409680) (lf 97318457409680)) (node (lf 1117012018962530504) (lf 6051225692985136201750) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3473717)) (node (node (lf 85232590831888008332066826) (lf 819749693805658152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 1130500274499485732) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1612353545167495266) (lf 6789167522324991524902) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3408231)) (node (node (lf 1008911880453079184) (lf 8412535051706494795828) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 126457663258818) (lf 6124994647185017716744) (lf 126457663258818) (lf 126457663258818)) (lf 1144045712428351662) (lf 136350985707564))) (node (node (node (lf 109960827576452) (lf 17047060524) (lf 109960827576452) (lf 109960827576452)) (node (lf 1417261) (lf 1144042961635197000) (lf 1417261) (lf 1417261)) (node (lf 8043744303020015894674) (lf 7969732107153134878732) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293455)) (node (node (lf 1543675923) (lf 128657222615126) (lf 1543675923) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 137998105182220) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832853197) (lf 82469680824342) (lf 14832853197) (lf 14832853197)) (lf 3178821)) (node (node (lf 15944730714125) (lf 139650459451432) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115221553312) (lf 1130504672948715562) (lf 106115221553312) (lf 106115221553312)) (node (lf 16577781927) (lf 7969876236634862157862) (lf 16577781927) (lf 16577781927)) (lf 3449251)) (node (node (lf 1351717) (lf 8633913996089433210934) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 738665111048454152) (lf 14564270277) (lf 14564270277)) (lf 2023651) (lf 123158724673547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139652607197191) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239321546787) (lf 1053947878404079674) (lf 30239321546787) (lf 30239321546787)) (node (lf 1679437) (lf 828737102388068360) (lf 1679437) (lf 1679437)) (lf 16712130775)) (node (node (lf 112711552835717) (lf 16644489270) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907620) (lf 1053965472737607770) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761367) (lf 720657309608706068) (lf 1761367) (lf 1761367)) (lf 3244321)) (node (node (lf 99516339626117) (lf 774704900767809564) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 1130504671606538262) (lf 31339772698647) (lf 31339772698647)) (node (lf 6913040483) (lf 765696603209416730) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 4228128799) (lf 6715425585324827770924) (lf 4228128799) (lf 4228128799)) (node (lf 125907571876035) (lf 138004682096702) (lf 125907571876035) (lf 125907571876035)) (lf 131407411765419) (lf 14630469643))) (node (node (node (lf 4630585349) (lf 12886179868) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 139651400073288) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 6789068428839538032652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056413)) (node (node (lf 1433745) (lf 2080960) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 1130480481410842632) (lf 11879702695) (lf 11879702695)) (node (lf 119311441764553) (lf 7969741118750436147220) (lf 119311441764553) (lf 119311441764553)) (lf 3375405)) (node (node (lf 118209782145171) (lf 139650862907420) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405154423445291048) (lf 1130534358689366042) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1603336999258325028) (lf 747687703466000420) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211615)) (node (node (lf 158331889238032) (lf 136352328155180) (lf 158331889238032) (lf 158331889238032)) (node (lf 8412634141899923931268) (lf 5682263782215928414216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13503516619794991923246) (lf 125351036780555))) (node (node (node (lf 7231862348606289805445) (lf 14630469672) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102816082665643) (lf 17047486656) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107619411) (lf 6789095450437302304780) (lf 6107619411) (lf 6107619411)) (lf 3260681)) (node (node (lf 5435957257) (lf 16644669516) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 1103463281961631756) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 693636812295585814) (lf 52232909840411) (lf 52232909840411)) (lf 3359035)) (node (node (lf 102814874558611) (lf 123156845396008) (lf 102814874558611) (lf 102814874558611)) (node (lf 137451504287898) (lf 137999715909668) (lf 137451504287898) (lf 137451504287898)) (node (lf 1892579) (lf 7969786164642314584102) (lf 1892579) (lf 1892579)) (lf 3457387)) (node (node (lf 2885984291) (lf 981890283963367476) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 5903651732698609958920) (lf 1646665) (lf 1646665)) (lf 7449747505) (lf 136351656099851))) (node (node (node (lf 106507) (lf 117659824472116) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 1117012568046256204) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 7969759128750899150860) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3162391)) (node (node (lf 10403094675) (lf 125358956118106) (lf 10403094675) (lf 10403094675)) (node (lf 1387139475112869908) (lf 1130488178797658132) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 15101304989) (lf 909809593470238742) (lf 15101304989) (lf 15101304989)) (lf 3408201)) (node (node (lf 1279038238836817932) (lf 1026930672914726952) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 138000118448170) (lf 13624713411) (lf 13624713411)) (node (lf 16711983305) (lf 7453313364872084783152) (lf 16711983305) (lf 16711983305)) (lf 3383707)) (node (node (lf 55528894341157) (lf 954868686333313078) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 6494001586253917896712) (lf 1663051) (lf 1663051)) (lf 2056403) (lf 954875276826345483))))) (node (node (node (node (node (lf 90117) (lf 136353132675083) (lf 90117) (lf 90117)) (node (lf 99517413499013) (lf 1117004869988352054) (lf 99517413499013) (lf 99517413499013)) (node (lf 99739700883462732043010058) (lf 747672310303211528) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 9224480056518695862450)) (node (node (lf 1269899) (lf 16644472884) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 139654621397068) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530389) (lf 7969903243938975268876) (lf 119311307530389) (lf 119311307530389)) (lf 3326231)) (node (node (lf 14161207443) (lf 15705309290) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 1130496974890811412) (lf 101716973740181) (lf 101716973740181)) (node (lf 12913148743045081579550) (lf 6125057707475405668378) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375437)) (node (node (lf 88521223348365) (lf 1026937269984591912) (lf 88521223348365) (lf 88521223348365)) (node (lf 1859779) (lf 138000521101360) (lf 1859779) (lf 1859779)) (node (lf 16644866248) (lf 882806687403638840) (lf 16644866248) (lf 16644866248)) (lf 11543085067))) (node (node (node (lf 1204363) (lf 136354743484427) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1144030866067587130) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495239061920104516) (lf 882780299124572168) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16577781975)) (node (node (lf 7527046286980976582794) (lf 16644522042) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 1144042962843156570) (lf 3288719403) (lf 3288719403)) (node (lf 14564384919) (lf 738671706910261268) (lf 14564384919) (lf 14564384919)) (lf 3211559)) (node (node (lf 954848892909928580) (lf 7527046286976412385308) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 1130491477735243802) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789635) (lf 7453223284083444187168) (lf 15369789635) (lf 15369789635)) (lf 3178841)) (node (node (lf 4228112407) (lf 864791195556429868) (lf 4228112407) (lf 4228112407)) (node (lf 125907840344261) (lf 138004682096720) (lf 125907840344261) (lf 125907840344261)) (lf 9224444022773874507946) (lf 15436177510))) (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061833) (lf 1053958873923010644) (lf 31339370061833) (lf 31339370061833)) (node (lf 7449747535) (lf 7969660049559096819724) (lf 7449747535) (lf 7449747535)) (lf 140204511772910)) (node (node (lf 1433759) (lf 125357748158536) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 1130493675550572552) (lf 1450033) (lf 1450033)) (node (lf 123709622493385) (lf 828743700665794580) (lf 123709622493385) (lf 123709622493385)) (lf 3178801)) (node (node (lf 117659959279767) (lf 7896161312436369653788) (lf 117659959279767) (lf 117659959279767)) (node (lf 136902151184565) (lf 137999447212064) (lf 136902151184565) (lf 136902151184565)) (node (lf 125909316706469) (lf 792723699739787300) (lf 125909316706469) (lf 125909316706469)) (lf 3514795)) (node (node (lf 123705863938193) (lf 8043744281021662281772) (lf 123705863938193) (lf 123705863938193)) (node (lf 14430052547) (lf 6493920521460625080328) (lf 14430052547) (lf 14430052547)) (lf 140203773485231) (lf 105564659351563))) (node (node (node (lf 40134926016521) (lf 12886310956) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167055019) (lf 7822338331533634011208) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916739) (lf 6125039685380314759180) (lf 14295916739) (lf 14295916739)) (lf 3244301)) (node (node (lf 10805715085) (lf 126458065109076) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 1130493675819008012) (lf 12148170915) (lf 12148170915)) (node (lf 1126020867820241098) (lf 6789149499130388987926) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3162431)) (node (node (lf 8043492070650799079562) (lf 139650056749096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1432179320012783646) (lf 1130504672680280102) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 2023655) (lf 828753596270444582) (lf 2023655) (lf 2023655)) (lf 3309935)) (node (node (lf 15235063971) (lf 1026943872423198772) (lf 15235063971) (lf 15235063971)) (node (lf 1477229061658452036) (lf 720650712538939400) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 1666396739890462770) (lf 125357211287563)))) (node (node (node (node (lf 155655) (lf 1026937269984591883) (lf 155655) (lf 155655)) (node (lf 810742502000967812) (lf 1117012566569861174) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129206375243971) (lf 6789167505832317108232) (lf 129206375243971) (lf 129206375243971)) (lf 2007221)) (node (node (lf 42333143965709) (lf 112162400469046) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125925) (lf 139653010849876) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307415701) (lf 6051225691885624573972) (lf 119311307415701) (lf 119311307415701)) (lf 3277083)) (node (node (lf 1220629) (lf 16644866148) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 1130534358286712852) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709890961569) (lf 738675006653104154) (lf 123709890961569) (lf 123709890961569)) (lf 3539277)) (node (node (lf 990879889489084564) (lf 125359358771240) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734412161093) (lf 1130514569493037112) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545429098538) (lf 107757508788286) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 12214951990))) (node (node (node (lf 1597587) (lf 136355146186763) (lf 1597587) (lf 1597587)) (node (lf 126456052375714) (lf 136354475753530) (lf 126456052375714) (lf 126456052375714)) (node (lf 121509793849485) (lf 5534689831825006821388) (lf 121509793849485) (lf 121509793849485)) (lf 16711884985)) (node (node (lf 647185) (lf 14228652116) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 139653413601382) (lf 3154468903) (lf 3154468903)) (node (lf 1777753) (lf 7969732111551181389844) (lf 1777753) (lf 1777753)) (lf 3408169)) (node (node (lf 954862087519248516) (lf 8412535038512355262492) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1107986675685277862) (lf 1130500273828397082) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15504007331) (lf 7453232291282698944544) (lf 15504007331) (lf 15504007331)) (lf 3342681)) (node (node (lf 10805829783) (lf 7527109346167288709164) (lf 10805829783) (lf 10805829783)) (node (lf 125907571875973) (lf 5903588682303826657288) (lf 125907571875973) (lf 125907571875973)) (lf 15906676941) (lf 954848888546885643))) (node (node (node (lf 13221568645) (lf 11543085096) (lf 13221568645) (lf 13221568645)) (node (lf 58827026571307) (lf 136353804714070) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695947) (lf 6051207673089068548108) (lf 1695947) (lf 1695947)) (lf 3162371)) (node (node (lf 1187857) (lf 17047289928) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 1130504670667014152) (lf 106114751766673) (lf 106114751766673)) (node (lf 9150593986187843240136) (lf 909808493958610964) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3375413)) (node (node (lf 50029725442067) (lf 1144034162589253660) (lf 50029725442067) (lf 50029725442067)) (node (lf 136352328261812) (lf 1130534359092019232) (lf 136352328261812) (lf 136352328261812)) (node (lf 130307497435301) (lf 882795692287361060) (lf 130307497435301) (lf 130307497435301)) (lf 3506533)) (node (node (lf 1008894837821505680) (lf 139653010522156) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503909059) (lf 8781316786604770230280) (lf 15503909059) (lf 15503909059)) (lf 1144045712696983726) (lf 1026915279751708683))) (node (node (node (lf 9740205152083120300038) (lf 125355869110316) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8633913991695816810634) (lf 1144031966518755400) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14430134419) (lf 7231862344203410636812) (lf 14430134419) (lf 14430134419)) (lf 3211535)) (node (node (lf 11879587985) (lf 15034138710) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 1130500272888872972) (lf 12282388627) (lf 12282388627)) (node (lf 1126020317460381850) (lf 828744800177422358) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3309887)) (node (node (lf 1286173) (lf 981884780365135912) (lf 1286173) (lf 1286173)) (node (lf 12953518240) (lf 137999850127398) (lf 12953518240) (lf 12953518240)) (node (lf 15504007335) (lf 909818389160509478) (lf 15504007335) (lf 15504007335)) (lf 3424627)) (node (node (lf 12013887651) (lf 864793395250806838) (lf 12013887651) (lf 12013887651)) (node (lf 1777865) (lf 6789140484234552836104) (lf 1777865) (lf 1777865)) (lf 2007251) (lf 954873077803057163)))) (node (node (node (node (lf 286731) (lf 1053962166686400523) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 1144039661892304950) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634058124478226456714) (lf 7453277314084833198088) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7986667575)) (node (node (lf 81000833945388945089052676) (lf 125356540198966) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 1144034166481567830) (lf 130304007577741) (lf 130304007577741)) (node (lf 9002984002601856041108) (lf 693635711844433940) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3522845)) (node (node (lf 99516339626131) (lf 16644915306) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 1130494776001740822) (lf 1499191) (lf 1499191)) (node (lf 15101264032) (lf 7969741122048971030554) (lf 15101264032) (lf 15101264032)) (lf 3260753)) (node (node (lf 1302559) (lf 139653278367784) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 138002265882686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 130307900137643) (lf 14227767307))) (node (node (node (lf 872488965) (lf 10469310492) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 1144042960695672890) (lf 31338833174565) (lf 31338833174565)) (node (lf 990904631520952460) (lf 6124985642184786214924) (lf 990904631520952460) (lf 990904631520952460)) (lf 2056411)) (node (node (lf 81605370723245044590002182) (lf 15302393956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 1144042963648462950) (lf 7449468967) (lf 7449468967)) (node (lf 189121973370952) (lf 747678906165018644) (lf 189121973370952) (lf 189121973370952)) (lf 3195179)) (node (node (lf 10256777031044682629126) (lf 8043618171436002656284) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107986125593821334) (lf 1130514567479771162) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1876069) (lf 6789149506826970382372) (lf 1876069) (lf 1876069)) (lf 3490139)) (node (node (lf 1297054836638056464) (lf 954868685662224428) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 125908377182341) (lf 7231754255613330292744) (lf 125908377182341) (lf 125908377182341)) (lf 1957999) (lf 100059182333963))) (node (node (node (lf 11074183301) (lf 1572904) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 139652608032858) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396576851988690042896) (lf 6051225687487578062860) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3178761)) (node (node (lf 5435957261) (lf 125358016593996) (lf 5435957261) (lf 5435957261)) (node (lf 105564995960976) (lf 137997836746760) (lf 105564995960976) (lf 105564995960976)) (node (lf 1117015867454570696) (lf 6125012669280108625942) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3506485)) (node (node (lf 85232590957989897477251082) (lf 918828887084204072) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414162721943142426) (lf 1130504672546062372) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13208400242012121219110) (lf 765703200279183398) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359083)) (node (node (lf 1008911880453062800) (lf 1144016572013559860) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 126458200129730) (lf 6272568599774962565128) (lf 126458200129730) (lf 126458200129730)) (lf 9372022478413690945710) (lf 139649519812619))) (node (node (node (lf 13422895236) (lf 100067638165556) (lf 13422895236) (lf 13422895236)) (node (lf 26941055131685) (lf 8486457149184428113996) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 6789149493632830849036) (lf 1744981) (lf 1744981)) (lf 3326223)) (node (node (lf 1812111379) (lf 16644751446) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 137998105296908) (lf 1482805) (lf 1482805)) (node (lf 14832853149) (lf 1071939182068744214) (lf 14832853149) (lf 14832853149)) (lf 3195205)) (node (node (lf 18143888187405) (lf 119859653066792) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 138000118300714) (lf 1597507) (lf 1597507)) (node (lf 16711999717) (lf 972868784883367974) (lf 16711999717) (lf 16711999717)) (lf 3187075)) (node (node (lf 29140078370853) (lf 1144016572147777590) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502109321) (lf 7969732104954111623176) (lf 119310502109321) (lf 119310502109321)) (lf 2023635) (lf 1026930672914726923)))) (node (node (node (node (lf 1138821) (lf 125359358771211) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 139650863153210) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921925) (lf 7453313342881852227592) (lf 44535388921925) (lf 44535388921925)) (lf 16712130743)) (node (node (lf 112711552966797) (lf 17047142454) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907596) (lf 136354476015706) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 6125057704176870785044) (lf 52232775720983) (lf 52232775720983)) (lf 3277089)) (node (node (lf 117108525670533) (lf 918820090991149084) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 137998776123414) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181475939) (lf 84668704079898) (lf 7181475939) (lf 7181475939)) (lf 3424597)) (node (node (lf 6375612447) (lf 7527082324569524437036) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 138002265931850) (lf 117111747289283) (lf 117111747289283)) (lf 9224444023324234498250) (lf 14630871130))) (node (node (node (lf 1409392645) (lf 109961632350236) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174537) (lf 123158994092108) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472097415308) (lf 666609714825691148) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007277)) (node (node (lf 1695889) (lf 112163608428616) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 1130484879457419272) (lf 16040468655) (lf 16040468655)) (node (lf 136903762043093) (lf 6494019607249497178132) (lf 136903762043093) (lf 136903762043093)) (lf 3440941)) (node (node (lf 118209782210711) (lf 1144024266984456220) (lf 118209782210711) (lf 118209782210711)) (node (lf 171527639580712) (lf 1130493677161185312) (lf 171527639580712) (lf 171527639580712)) (node (lf 195719848296484) (lf 7969741127546529169444) (lf 195719848296484) (lf 195719848296484)) (lf 3244383)) (node (node (lf 106113677910173) (lf 139650863038508) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670170696942895236) (lf 5903624711100845686792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203773485287) (lf 126453166161960))) (node (node (node (lf 73735) (lf 15301640232) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 136354878455910) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107586627) (lf 693631312589963276) (lf 6107586627) (lf 6107586627)) (lf 3293449)) (node (node (lf 3288604689) (lf 117661971955796) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 1130484879725854732) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224209946) (lf 6125057705276382412822) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3440955)) (node (node (lf 120409073885339) (lf 139649519812648) (lf 120409073885339) (lf 120409073885339)) (node (lf 137451504222362) (lf 1130534359360454692) (lf 137451504222362) (lf 137451504222362)) (node (lf 15504007335) (lf 8781442903887011250214) (lf 15504007335) (lf 15504007335)) (lf 3506539)) (node (node (lf 2886000675) (lf 1053947878001426484) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 6051225685288554807304) (lf 48933703852101) (lf 48933703852101)) (lf 663601) (lf 136351924568075))) (node (node (node (lf 221195) (lf 119858847760436) (lf 221195) (lf 221195)) (node (lf 1351106279510458404) (lf 1026943874033811532) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1531272257522515988) (lf 7969786150348663422988) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3211543)) (node (node (lf 12013707411) (lf 126458467762266) (lf 12013707411) (lf 12013707411)) (node (lf 11363446580124630417428) (lf 1130491477332590612) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14832804045) (lf 6051252716781923729434) (lf 14832804045) (lf 14832804045)) (lf 3162443)) (node (node (lf 1279039888305586188) (lf 139651399090216) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 138000118562858) (lf 14161584323) (lf 14161584323)) (node (lf 136354878750920) (lf 8781478938181588418608) (lf 136354878750920) (lf 136354878750920)) (lf 10469212171)) (node (node (lf 88255274414891845003001860) (lf 981890284097585206) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 50032947060803) (lf 6789149491433807593480) (lf 50032947060803) (lf 50032947060803)) (lf 2056371) (lf 981896874993221643))))) (node (node (node (node (node (lf 155653) (lf 136353133191244) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 1117010367546572854) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 7969741112153366380552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2040053)) (node (node (lf 1400971) (lf 17047126068) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 1117010369559838804) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 5682272796012252938260) (lf 117112149942421) (lf 117112149942421)) (lf 3162395)) (node (node (lf 12013756563) (lf 2031840) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1130504671472320532) (lf 99517816152213) (lf 99517816152213)) (node (lf 1576312102422429726) (lf 6493992588950267789338) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3440973)) (node (node (lf 121506840682637) (lf 139652204494888) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161633475) (lf 138000521216048) (lf 14161633475) (lf 14161633475)) (node (lf 1925227) (lf 909828285167910968) (lf 1925227) (lf 1925227)) (lf 11543863340))) (node (node (node (lf 1335435) (lf 139653278367755) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 1008926175781404730) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104460) (lf 8781532959386884407304) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16577781943)) (node (node (lf 7527046286980775231620) (lf 17047175226) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 136354744500324) (lf 3288719399) (lf 3288719399)) (node (lf 14430134423) (lf 7231862348601457147924) (lf 14430134423) (lf 14430134423)) (lf 3227943)) (node (node (lf 954862087519248530) (lf 7379508363183486566428) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 100617327796375) (lf 1130493676758532122) (lf 100617327796375) (lf 100617327796375)) (node (lf 15369789603) (lf 738678305187987488) (lf 15369789603) (lf 15369789603)) (lf 3211609)) (node (node (lf 6375596055) (lf 8043600165833586163756) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342661) (lf 138004682096734) (lf 112713432342661) (lf 112713432342661)) (lf 15906726117) (lf 15704342539))) (node (node (node (lf 9463472261) (lf 126454307012636) (lf 9463472261) (lf 9463472261)) (node (lf 10920724719606218145828) (lf 136353670496340) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 6375989323) (lf 666609716973174796) (lf 6375989323) (lf 6375989323)) (lf 140204511772910)) (node (node (lf 1695903) (lf 126457259802696) (lf 1695903) (lf 1695903)) (node (lf 3288703017) (lf 1130494775062216712) (lf 3288703017) (lf 3288703017)) (node (lf 136904298930389) (lf 7453367392674450538516) (lf 136904298930389) (lf 136904298930389)) (lf 3244337)) (node (node (lf 963870386419851410) (lf 8043735265026314502172) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105565532897460) (lf 1130514567882424352) (lf 105565532897460) (lf 105565532897460)) (node (lf 15906676933) (lf 7969786163542802956324) (lf 15906676933) (lf 15906676933)) (lf 3375461)) (node (node (lf 123708011454621) (lf 8412679162496524402732) (lf 123708011454621) (lf 123708011454621)) (node (lf 14430101705) (lf 6789068426640514777096) (lf 14430101705) (lf 14430101705)) (lf 140203773452495) (lf 900814488306286603))) (node (node (node (lf 9740061023700435124228) (lf 109962706092076) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167022243) (lf 1008918480139419720) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295916691) (lf 7231844329804901122060) (lf 14295916691) (lf 14295916691)) (lf 3260685)) (node (node (lf 11879456909) (lf 128657088397396) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 1130494775330652172) (lf 12148170899) (lf 12148170899)) (node (lf 1126020867820241050) (lf 7453232285785140805654) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3211583)) (node (node (lf 8043618172539944263818) (lf 837769590141796392) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1432179319744348190) (lf 137999849865254) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 16577781927) (lf 7969822193439333613606) (lf 16577781927) (lf 16577781927)) (lf 3482023)) (node (node (lf 11476983971) (lf 139653010587700) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 6125057697579801018376) (lf 14564270277) (lf 14564270277)) (lf 2023669) (lf 16644571147)))) (node (node (node (node (lf 286727) (lf 1053958868151468043) (lf 286727) (lf 286727)) (node (lf 1026919682631049378) (lf 1144034164334084150) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 129207314768067) (lf 7231889363602151653384) (lf 129207314768067) (lf 129207314768067)) (lf 2023543)) (node (node (lf 42333143932933) (lf 116560447045686) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739125901) (lf 1144039663905570900) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510330671253) (lf 6125012668180596998164) (lf 121510330671253) (lf 121510330671253)) (lf 3375389)) (node (node (lf 46732801187861) (lf 17047519332) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 1130488178931875862) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101296856) (lf 6272640667264605274138) (lf 15101296856) (lf 15101296856)) (lf 3178833)) (node (node (lf 990879889489084556) (lf 16644833320) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505183301) (lf 1130522266074546232) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545428901930) (lf 972885277557784644) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 12483387450))) (node (node (node (lf 1597603) (lf 136355146457194) (lf 1597603) (lf 1597603)) (node (lf 126456052433063) (lf 139653010636858) (lf 126456052433063) (lf 126456052433063)) (node (lf 121509793800333) (lf 5682263784414951669772) (lf 121509793800333) (lf 121509793800333)) (lf 1121531563521802424)) (node (node (lf 385035) (lf 14362869846) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 139653682036842) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603593) (lf 6272640663966070390804) (lf 48934106603593) (lf 48934106603593)) (lf 3457321)) (node (node (lf 1237015) (lf 8633895967397272535068) (lf 1237015) (lf 1237015)) (node (lf 1107986675685277846) (lf 1130504671874973722) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15772442819) (lf 747685504442744864) (lf 15772442819) (lf 15772442819)) (lf 3359067)) (node (node (lf 10671579287) (lf 8043618180232095678508) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 6051162634893771505672) (lf 125908377247941) (lf 125908377247941)) (lf 15906676909) (lf 136349911056395))) (node (node (node (lf 10000375941) (lf 12080021544) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 123159933616218) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 7231799293808627335180) (lf 16040714443) (lf 16040714443)) (lf 3187075)) (node (node (lf 1140957193) (lf 116561923440716) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 137997836599304) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008925627905638600) (lf 972858889278717972) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3391797)) (node (node (lf 50031738724379) (lf 136354475507740) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1130494776941264932) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 972867685371740196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539301)) (node (node (lf 1008911880453079196) (lf 1117018063456993324) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15503909071) (lf 5682272789415183171592) (lf 15503909071) (lf 15503909071)) (lf 1076488969238724782) (lf 1053936877918584843))) (node (node (node (lf 9664798852) (lf 126455380754476) (lf 9664798852) (lf 9664798852)) (node (lf 8633913990596238000266) (lf 136354475868232) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698569923) (lf 7453223273088327909388) (lf 14698569923) (lf 14698569923)) (lf 3244303)) (node (node (lf 792721505079361672) (lf 125358687682646) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550824099) (lf 137998105034764) (lf 12550824099) (lf 12550824099)) (node (lf 15101305051) (lf 8781478923887937257494) (lf 15101305051) (lf 15101305051)) (lf 3350935)) (node (node (lf 18143888236565) (lf 1026920777309929512) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953452704) (lf 1130534359494672422) (lf 12953452704) (lf 12953452704)) (node (lf 16577847527) (lf 1071947978161766438) (lf 16577847527) (lf 16577847527)) (lf 3473779)) (node (node (lf 15235113123) (lf 8043618185729653817398) (lf 15235113123) (lf 15235113123)) (node (lf 14564270217) (lf 7231862342004387381256) (lf 14564270217) (lf 14564270217)) (lf 2007219) (lf 963880277192015879)))) (node (node (node (node (lf 286739) (lf 136354072313867) (lf 286739) (lf 286739)) (node (lf 1026919682631049348) (lf 1117019163639726134) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8634058123378647646346) (lf 7969786148149640167432) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 17114800375)) (node (node (lf 81000834017446539126980612) (lf 126456051843126) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 136354475982934) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 6051252713483388846100) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178785)) (node (node (lf 117108525670547) (lf 17047568490) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638441930791) (lf 1130496975025029142) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709823844512) (lf 747682206847385626) (lf 123709823844512) (lf 123709823844512)) (lf 3342673)) (node (node (lf 2214846491) (lf 139653681070120) (lf 2214846491) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 16844980286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407411962059) (lf 14228217940))) (node (node (node (lf 1409359877) (lf 94568469331996) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 963880284305670216) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062962225558880396) (lf 6272559594774731063308) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2056379)) (node (node (lf 1187979) (lf 15705047146) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 139654621610086) (lf 7449600047) (lf 7449600047)) (node (lf 189121973354568) (lf 7231871355800711905300) (lf 189121973354568) (lf 189121973354568)) (lf 3260715)) (node (node (lf 10256777044239291965446) (lf 1144016570402947100) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1515577) (lf 137999044706330) (lf 1515577) (lf 1515577)) (node (lf 195719848542276) (lf 747687702258040868) (lf 195719848542276) (lf 195719848542276)) (lf 3539291)) (node (node (lf 1297054836638056464) (lf 981890283426496556) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 8412670172896167502018) (lf 7453115184498247565320) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449960551) (lf 112155286634507))) (node (node (node (lf 13221666949) (lf 13422362664) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 125359359524964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 6125012663782550487052) (lf 5839167571) (lf 5839167571)) (lf 3211529)) (node (node (lf 2214731785) (lf 126457528238156) (lf 2214731785) (lf 2214731785)) (node (lf 105564995944592) (lf 137997836861448) (lf 105564995944592) (lf 105564995944592)) (node (lf 1117015867454554312) (lf 6272586621870053474326) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3522869)) (node (node (lf 85232590957989897410068490) (lf 954857684640038952) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 137999715647524) (lf 102816351084699) (lf 102816351084699)) (node (lf 1612353544697692198) (lf 6789194543922755797030) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3391851)) (node (node (lf 1335331) (lf 900825490670551092) (lf 1335331) (lf 1335331)) (node (lf 126458200178888) (lf 7453160220494521352200) (lf 126458200178888) (lf 126458200178888)) (lf 909393) (lf 136351521865739))) (node (node (node (lf 13422952585) (lf 109963242962996) (lf 13422952585) (lf 13422952585)) (node (lf 26941055131661) (lf 8634031101774372962380) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 7231871351402665394188) (lf 46734814781461) (lf 46734814781461)) (lf 3195157)) (node (node (lf 1812127763) (lf 17047404630) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 1130534357749841932) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101305045) (lf 7453367393773962166294) (lf 15101305045) (lf 15101305045)) (lf 3227973)) (node (node (lf 1279039888305635348) (lf 918844280247222312) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033730115) (lf 1130511270018580522) (lf 5033730115) (lf 5033730115)) (node (lf 15504023753) (lf 6789194546121779052586) (lf 15504023753) (lf 15504023753)) (lf 3219847)) (node (node (lf 55528357437477) (lf 900825490804768822) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490495625) (lf 8781388844198808289288) (lf 13490495625) (lf 13490495625)) (lf 2023603) (lf 1053952271081603083)))) (node (node (node (node (lf 1204357) (lf 128657893703691) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1144024268997722170) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 828737103596027912) (lf 44535388921869) (lf 44535388921869)) (lf 17114783975)) (node (node (lf 6346382602072256233604) (lf 109963645616186) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 139653010899034) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564384979) (lf 6272631656766815633428) (lf 14564384979) (lf 14564384979)) (lf 3326241)) (node (node (lf 117110136348821) (lf 123155771621404) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957927) (lf 1130514567211335702) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181492323) (lf 6125057710773940551712) (lf 7181492323) (lf 7181492323)) (lf 3473749)) (node (node (lf 2080595991) (lf 8043591158634331406380) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 138002266046538) (lf 125907840311491) (lf 125907840311491)) (lf 9224444023324234498218) (lf 1835019))) (node (node (node (lf 2483134469) (lf 116558702215196) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061861) (lf 136353133625420) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695823) (lf 7231790286609372577804) (lf 1695823) (lf 1695823)) (lf 2007261)) (node (node (lf 1302667) (lf 116561655005256) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 1130485978969063432) (lf 11745452199) (lf 11745452199)) (node (lf 123709622509769) (lf 7453250299084138692628) (lf 123709622509769) (lf 123709622509769)) (lf 3457325)) (node (node (lf 100066162565266) (lf 8412634117704157593628) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115288719541) (lf 1130494776672829472) (lf 106115288719541) (lf 106115288719541)) (node (lf 15906676963) (lf 8781397866791225835556) (lf 15906676963) (lf 15906676963)) (lf 3277151)) (node (node (lf 123705863954589) (lf 8043681230626878980140) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172895966150788) (lf 6051198663690790535176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407411994831) (lf 128649974317067))) (node (node (node (lf 188423) (lf 2031656) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 136355146891370) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107586579) (lf 7453178237092054122508) (lf 6107586579) (lf 6107586579)) (lf 3326217)) (node (node (lf 5436088337) (lf 119860995244116) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 1130485979237498892) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 6789140491931134230550) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473723)) (node (node (lf 120409073901723) (lf 819754091852234792) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126002723126591642) (lf 1130496976098770982) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16577847527) (lf 828753595062485030) (lf 16577847527) (lf 16577847527)) (lf 3539307)) (node (node (lf 11208532131) (lf 136352328220724) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 6125012661583527231496) (lf 44535120437257) (lf 44535120437257)) (lf 811091) (lf 109964048269323))) (node (node (node (lf 352267) (lf 125356405981236) (lf 352267) (lf 352267)) (node (lf 1351106279510458380) (lf 136354475901004) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1531270608053633044) (lf 7231952416195958210572) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227927)) (node (node (lf 14161191059) (lf 16644784218) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 1103472078591655956) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832803997) (lf 6125039693076896153626) (lf 14832803997) (lf 14832803997)) (lf 3195211)) (node (node (lf 88521223397525) (lf 954875276826345512) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 1130534359763107882) (lf 15235326147) (lf 15235326147)) (node (lf 16644882660) (lf 909828284765159480) (lf 16644882660) (lf 16644882660)) (lf 10470121500)) (node (node (lf 99517413499043) (lf 136352328237110) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829040083011) (lf 747672309095251976) (lf 58829040083011) (lf 58829040083011)) (lf 1859795) (lf 123158993141771))))) (node (node (node (node (node (lf 286725) (lf 139651667558411) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 8412697182392592056374) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 8781397851398063046664) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2007269)) (node (node (lf 1663115) (lf 102266795671606) (lf 1663115) (lf 1663115)) (node (lf 130304007577771) (lf 1117012568583127124) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510599237829) (lf 6051207677487115059220) (lf 121510599237829) (lf 121510599237829)) (lf 3195163)) (node (node (lf 14161240211) (lf 2080992) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 137998641905684) (lf 101716973625493) (lf 101716973625493)) (node (lf 1576312102153994270) (lf 7231862351899992031258) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3457357)) (node (node (lf 121506572181645) (lf 139652338729000) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 1130534360165761072) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 101161378644024) (lf 61030076604459) (lf 61030076604459)) (lf 12080021515))) (node (node (node (lf 1597579) (lf 136354877718539) (lf 1597579) (lf 1597579)) (node (lf 100067236438178) (lf 8634058113476532584506) (lf 100067236438178) (lf 100067236438178)) (node (lf 1495237412451287052) (lf 909801896888844296) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16577650871)) (node (node (lf 139275) (lf 13423345736) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 139653279383652) (lf 4228259887) (lf 4228259887)) (node (lf 16577650839) (lf 7453223277486374420500) (lf 16577650839) (lf 16577650839)) (lf 3260711)) (node (node (lf 954862087049461892) (lf 7527082315773431414812) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968320663) (lf 1130494776270176282) (lf 135801968320663) (lf 135801968320663)) (node (lf 15772475619) (lf 6789149504627947126816) (lf 15772475619) (lf 15772475619)) (lf 3227993)) (node (node (lf 6375858207) (lf 8412535047308448284716) (lf 6375858207) (lf 6375858207)) (node (lf 125908377215173) (lf 5460866824533992112136) (lf 125908377215173) (lf 125908377215173)) (lf 15906726093) (lf 2031623))) (node (node (node (lf 10000343173) (lf 16644276252) (lf 10000343173) (lf 10000343173)) (node (lf 10920724719606218129416) (lf 139652205379668) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7449731147) (lf 8781316788803793485836) (lf 7449731147) (lf 7449731147)) (lf 17114808566)) (node (node (lf 1695919) (lf 128656283091016) (lf 1695919) (lf 1695919)) (node (lf 11215841098488869093392) (lf 1130496974085505032) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136903762026697) (lf 882786896194338836) (lf 136903762026697) (lf 136903762026697)) (lf 3260721)) (node (node (lf 1269787) (lf 1008922875233206300) (lf 1269787) (lf 1269787)) (node (lf 136351858475188) (lf 137999447359520) (lf 136351858475188) (lf 136351858475188)) (node (lf 15906676901) (lf 828752495550857252) (lf 15906676901) (lf 15906676901)) (lf 3424613)) (node (node (lf 123708011454609) (lf 1117012565898772524) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503843529) (lf 666607515802435592) (lf 15503843529) (lf 15503843529)) (lf 140203773452463) (lf 918828887084204043))) (node (node (node (lf 9740205138888510980100) (lf 116559775957036) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 8043744296414825070664) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698602707) (lf 7453205258689818394636) (lf 14698602707) (lf 14698602707)) (lf 3326221)) (node (node (lf 10805715081) (lf 16644735060) (lf 10805715081) (lf 10805715081)) (node (lf 12550856883) (lf 1103475376589717516) (lf 12550856883) (lf 12550856883)) (node (lf 1126020867820175514) (lf 8781397859094644441110) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3244351)) (node (node (lf 8043618171440365453450) (lf 105565330522152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115288670369) (lf 1130514568285077542) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892519) (lf 828753597209968678) (lf 1892519) (lf 1892519)) (lf 3359091)) (node (node (lf 12013854883) (lf 1117018063993864244) (lf 12013854883) (lf 12013854883)) (node (lf 1646789) (lf 6272631650169745866760) (lf 1646789) (lf 1646789)) (lf 2056437) (lf 17047224331)))) (node (node (node (node (lf 548871) (lf 136353669611531) (lf 548871) (lf 548871)) (node (lf 1026915284114751620) (lf 1026943872557416502) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 765686708812726280) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7986798679)) (node (node (lf 42334217805837) (lf 117659958689846) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 1144042962440503380) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 6493947549655459119124) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3440925)) (node (node (lf 10182836931262867980292) (lf 16644882534) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098977826827436180) (lf 1130491477466808342) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709823844512) (lf 6789149501329412243482) (lf 123709823844512) (lf 123709823844512)) (lf 3211601)) (node (node (lf 990878240020267148) (lf 17047486504) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 1130534360702631992) (lf 55531042054213) (lf 55531042054213)) (lf 1630361895557480490) (lf 1572875))) (node (node (node (lf 873787397950750852) (lf 139653681340522) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1035927981531652258) (lf 1144039662160740410) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 130305886822541) (lf 5903624713299868942348) (lf 130305886822541) (lf 130305886822541)) (lf 2089211)) (node (node (lf 385055) (lf 14631305306) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 17047683296) (lf 7449468971) (lf 7449468971)) (node (lf 1549287205854937160) (lf 6494001592850987663380) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3522857)) (node (node (lf 47832447049751) (lf 1116992773615435804) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 137999044558874) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772442787) (lf 6272640672762163413028) (lf 15772442787) (lf 15772442787)) (lf 3440987)) (node (node (lf 87971601793174) (lf 1144016571476688940) (lf 87971601793174) (lf 87971601793174)) (node (lf 117111747289221) (lf 6124949611188743929864) (lf 117111747289221) (lf 117111747289221)) (lf 15906480301) (lf 136349911965724))) (node (node (node (lf 11074117765) (lf 12214255656) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 1053962172457893978) (lf 58827831894059) (lf 58827831894059)) (node (lf 1958095) (lf 7453160222693544607756) (lf 1958095) (lf 1958095)) (lf 3195139)) (node (node (lf 2214731789) (lf 117661435084876) (lf 2214731789) (lf 2214731789)) (node (lf 105564995961004) (lf 1130511267736879112) (lf 105564995961004) (lf 105564995961004)) (node (lf 1117015867454570708) (lf 5903651740395191353366) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3424565)) (node (node (lf 85231410240267290920763402) (lf 1144039660147474460) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 1130496975964553252) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 6494019617145101828134) (lf 1892455) (lf 1892455)) (lf 3359079)) (node (node (lf 8265006124671624773776) (lf 1144042959756148780) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117661570236610) (lf 6051207670890045292552) (lf 117661570236610) (lf 117661570236610)) (lf 1144045712696787118) (lf 136350984929291))) (node (node (node (lf 109960827576452) (lf 16644407340) (lf 109960827576452) (lf 109960827576452)) (node (lf 8633913991695749628042) (lf 1144040762611908680) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698569875) (lf 738667310071709708) (lf 14698569875) (lf 14698569875)) (lf 3260687)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1130514566540247052) (lf 12550824083) (lf 12550824083)) (node (lf 14832853205) (lf 909809593067487254) (lf 14832853205) (lf 14832853205)) (lf 3547567)) (node (node (lf 18143888236557) (lf 139650190983208) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115221553312) (lf 1130500274902138922) (lf 106115221553312) (lf 106115221553312)) (node (lf 16040911015) (lf 882796791798988838) (lf 16040911015) (lf 16040911015)) (lf 3252619)) (node (node (lf 8338730055520019054755) (lf 8412553067204515938358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646729) (lf 7453223270889304653832) (lf 1646729) (lf 1646729)) (lf 2056439) (lf 123158724673543)))) (node (node (node (node (lf 548883) (lf 136354072715354) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 981890284366020666) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 8781442887394336833544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712130791)) (node (node (lf 112711552868493) (lf 128655075131446) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 1117019165787209814) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834291348) (lf 6125039689778361270292) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211553)) (node (node (lf 117110136283283) (lf 2081016) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930775) (lf 1130500273559961622) (lf 34638441930775) (lf 34638441930775)) (node (lf 1859683) (lf 6789167515727921758234) (lf 1859683) (lf 1859683)) (lf 3375445)) (node (node (lf 2214846487) (lf 17047683112) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853827) (lf 16845094974) (lf 117111478853827) (lf 117111478853827)) (lf 131407411962027) (lf 14362435670))) (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061863) (lf 1053952276853243976) (lf 31339370061863) (lf 31339370061863)) (node (lf 1062970472097464460) (lf 6493920523659648335884) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2056429)) (node (node (lf 1302673) (lf 2031808) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 139654621642858) (lf 11879702699) (lf 11879702699)) (node (lf 123709622509781) (lf 747678907372978196) (lf 123709622509781) (lf 123709622509781)) (lf 3309867)) (node (node (lf 84023517546408279781031942) (lf 981890282352754716) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339772813353) (lf 137999044821018) (lf 31339772813353) (lf 31339772813353)) (node (lf 195719848542244) (lf 7453232293481722200100) (lf 195719848542244) (lf 195719848542244)) (lf 3162463)) (node (node (lf 1297054836638056464) (lf 1053947877464555564) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 7822338331541218279556) (lf 630578719991365640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 61030076833871) (lf 15032713227))) (node (node (node (lf 13221798021) (lf 14227767336) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 16644833472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 6272586616372495335436) (lf 6107603027) (lf 6107603027)) (lf 3227913)) (node (node (lf 3288473609) (lf 128656551526476) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 1130534357481406472) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 693636810148102166) (lf 1794139) (lf 1794139)) (lf 3277113)) (node (node (lf 102815008792731) (lf 981879282806915112) (lf 102815008792731) (lf 102815008792731)) (node (lf 137451504287914) (lf 1130514568150859812) (lf 137451504287914) (lf 137451504287914)) (node (lf 16040911075) (lf 7453277330577507614758) (lf 16040911075) (lf 16040911075)) (lf 3441003)) (node (node (lf 2617548835) (lf 954868686199095348) (lf 2617548835) (lf 2617548835)) (node (lf 126458200178882) (lf 8781325793804024987656) (lf 126458200178882) (lf 126458200178882)) (lf 909361) (lf 105565330522123))) (node (node (node (lf 109960827576452) (lf 116560312827956) (lf 109960827576452) (lf 109960827576452)) (node (lf 24741897609229) (lf 8412679180088710447180) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 747674509326467084) (lf 48933972254741) (lf 48933972254741)) (lf 3227925)) (node (node (lf 10134659219) (lf 15034171482) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112869924) (lf 1130485979774369812) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 15101305037) (lf 882787995705966614) (lf 15101305037) (lf 15101305037)) (lf 3342661)) (node (node (lf 1279039888305635340) (lf 954873077803057192) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1614019) (lf 1130514568553513002) (lf 1614019) (lf 1614019)) (node (lf 16711999689) (lf 7969786166841337839658) (lf 16711999689) (lf 16711999689)) (lf 3416479)) (node (node (lf 55528894308389) (lf 918839889314283574) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270217) (lf 6272640657369000624136) (lf 14564270217) (lf 14564270217)) (lf 2056419) (lf 136352864206859)))) (node (node (node (node (lf 1335429) (lf 16644833291) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 8043699252721969889338) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 8781478916191355863048) (lf 42336231399437) (lf 42336231399437)) (lf 17114783959)) (node (node (lf 7526974222789667537028) (lf 112162668904506) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693858444) (lf 1144040763819868250) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311441748119) (lf 6493992585651732906004) (lf 119311441748119) (lf 119311441748119)) (lf 3195173)) (node (node (lf 117110136283269) (lf 139648446038044) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957911) (lf 137998776385558) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504023779) (lf 738678303980027936) (lf 15504023779) (lf 15504023779)) (lf 3490133)) (node (node (lf 4228112411) (lf 1008905284120641580) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 1130534361910591562) (lf 125908377182403) (lf 125908377182403)) (lf 9224444023324234301610) (lf 1835147))) (node (node (node (lf 4630618117) (lf 119857237147676) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 963886881375436884) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 7453151215494289850380) (lf 5436465227) (lf 5436465227)) (lf 1941725)) (node (node (lf 1433739) (lf 119860189937736) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 1130488177992351752) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930391) (lf 7453277320681902964756) (lf 136904298930391) (lf 136904298930391)) (lf 3506477)) (node (node (lf 117658348609682) (lf 8486421093999130017820) (lf 117658348609682) (lf 117658348609682)) (node (lf 136901614297269) (lf 1130496975696117792) (lf 136901614297269) (lf 136901614297269)) (node (lf 15369789637) (lf 7969759141945038684196) (lf 15369789637) (lf 15369789637)) (lf 3318163)) (node (node (lf 123708011454623) (lf 8043699245025388494892) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172896167501956) (lf 6124985639985762959368) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407411994799) (lf 128652189450280))) (node (node (node (lf 319495) (lf 2080808) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 139653681774698) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430150867) (lf 693631313797922828) (lf 14430150867) (lf 14430150867)) (lf 3178765)) (node (node (lf 5436219409) (lf 15034122324) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 1130488178260787212) (lf 12282405043) (lf 12282405043)) (node (lf 121510733373595) (lf 738672806421889046) (lf 121510733373595) (lf 121510733373595)) (lf 3506491)) (node (node (lf 120409073868947) (lf 981883680853491752) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576148527) (lf 1130500274633703462) (lf 34638576148527) (lf 34638576148527)) (node (lf 1958119) (lf 7231952430489609371686) (lf 1958119) (lf 1958119)) (lf 3162479)) (node (node (lf 11476967587) (lf 1144024268595068980) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 693629113566707720) (lf 48933166948361) (lf 48933166948361)) (lf 811059) (lf 116561118134283))) (node (node (node (lf 614411) (lf 126455917625396) (lf 614411) (lf 614411)) (node (lf 1351104630041640972) (lf 8486529206778466173004) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1531272257522401300) (lf 7453313345080875483148) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3277079)) (node (node (lf 10403111059) (lf 17047437402) (lf 10403111059) (lf 10403111059)) (node (lf 1387139475112755220) (lf 1130494775867523092) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14832738461) (lf 6789122479731647971354) (lf 14832738461) (lf 14832738461)) (lf 3244363)) (node (node (lf 88521223397517) (lf 123158993141800) (lf 88521223397517) (lf 88521223397517)) (node (lf 1663171) (lf 138000520953904) (lf 1663171) (lf 1663171)) (node (lf 15436906696) (lf 101160438972472) (lf 15436906696) (lf 15436906696)) (lf 327691)) (node (node (lf 125905692565667) (lf 139650863120438) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 7231871349203642138632) (lf 58829979623499) (lf 58829979623499)) (lf 1859763) (lf 1026932871938015243))))))
set_option maxRecDepth 524288 in
private def p27184 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c05982230a9e16dc2e98e489c97032c06a80cd16462b7c1b38ef49c8b00640598e450c9d1ade39f86b696a318c431a8b5116de02147254f2383b619c61b2862f0c621b9c375876f0e7e1a9433882230166153c2248e130576174a790cf2116713c4e0ef8f129e430d3c5be46f58ede1bd278fc0810c6218d4142826a9e3b0aec2e74f1b9d0202ca78cc66b01653b1606a80cd167a3b145724f1781e603c4593821516253c560428ef29e2718c431a8085050609b2788c05b019a02440338f0f8cae198a786c0f502613c2e1a7825282cb020c31c86330c6a0ae416680b701ca0594784ce0b01f20642783c0830c7218cc31a801d00a6013c0b3816903520642782c6370c6218d414f829d1e070adc1374ef38c6218d47794f0180b603540cb81b30262398c34c4eff8ec21ad277ec0471b653abe2b082c11d5d3bee14782d09df31c5437686669def0204072828f1d093bd614782d49de7079415e826e9de30774777c56704513bb615c82269dd71b44356c7650d593ba600e80451dcf06440b34ee5816e39a2771c5cf16413b8615c8e0e9dbf15841164edd8ace08b276dc62f0c62245276cc67101653b5e597821516351c663bb87189dab0b6c17c4ed385b60d42768c26f16e53b3e02f86310c6a387c10e8e7916513b360e2836c9d97153c2e44ec985b60bda763c0830c6218d4136826b0052030c7054ec583523952761ce1506e108560d682149d7f020c31986351d7d3b0604186330c6a00cc01a8aed160e3afe07c818102cd38560718e149d7b2ca42c38b329b47368c55f4ebb8c5e18c42b085ca9d33111474c4eb9847e2d3275bc0e11cfd3ad631786310b9d3ace7598eb515b605b456f4eb582e605bc57c4eb395f62c8c0b88ae09d6302ec2e74eaf8c5e18c42e54ead818a173a755c30704153a5616d8e949d3f02cc72286b28d631dcc3584e8b9d3e3a2c5744de180923782754c6330c6237745bb4ea78ede1a92752c13116293a8e06b80d115713a86118823915853a7e13c8275169d3a7634c86578ede195a729c05f0472394a74dc4d916d53a666ee8b669d2f01740598e61026d3a5617b8df906a11b663bc86d89d2718cc3188ddc9d23036c06b8ac09d1f18c43178a5e9d1b13645bd4e8b84e62b8a744c7750cc13a1e251850c9c53178c71487449d0b013c04e4e838eea1aca364c6c90d4939de02f8e769d0319a43b9865e9cff0204022809c80df01bc73ec639008a011c0c74e7b8cda02ca73cc1d504dd39de0ed821e9ceb00a41374e739caa2d02738cddd170108560418214801b01f413a80d100191b0e02e86c29cdf37745994e6d81ce38aa735c065000a04c2734c04700d9399e02e81309ba3011c6e84e659cc202ca361c6c30165398e3b7867c9cc319f4364c76f0cd91b0e3378dcf0261194632886c88c9b06740d08b1e801b0aa43198631058e386c361800d00ba193458a86b11bba09542c38b1c9cbf01ec03e8b289c2b02040c18e148cf31dcc33c4e5d80ba00dc06a8e1980ca02cc70c86529cb71d843454e2f844e0c4c09846a19c5e1a8272cce491c35395e0ce81309cab05fc71e4e53806a0192728c7730d41393e3ba86869c9b0a7c725c1df04dd39267098ba49c8f02cc3438e458eea19aa721c695036939060d980b31c7f386434a4e3d8c6a18cc71dc08302c9385e70b816f01022bd271cc0e100d938de07b813c9c6b19fc3b086a69c6704c40328e318cf238be3b986529c5b1a5c33ac7750ce938ae024806c9c531de43b34e278ca21aa2712c04500d91d563bb87549c3b1aa405986510ce1085631a86331c390836106801f0429388e1f980729c43020c70e4e1f83b6087270ec0ff02d1386e16380b30d8638663b986689c2f05ac0b6816f16162bd470ac04d0139384e3198631088a38466ee8b9e9c1f07741134e0d8c7217e42f383a7091d382e31a86331c13020c0b44e078c120e8427d848e9bf337e436c4e058c1212ec3164e0383ce07a43014e01829a05d2366c7770d9937fe30582df061537f630d8605068218b26fdcdc5005d37e63bc86ca8ed7115c23d472d8ed6178a38dc7710e351a3639687790d19191631786150c8937de31585148e2f1c5c6fac7790e5937ce0e285149be318d41ac835b05da09a26f7c68f0d9f1dc43674ded805200ac2984deb83da0afc1344de9857a09a26f3c4fb0b560eb4218464b88ae11741c980190de21dcc3254de5895a115423c4de381d201b26f0c3f700e5377e18280fb024136961bf8da49bbb021c225837f082d376e07b81209bb315643014dd7824200a4108435d8c6a0d72371c7730dc5375631786409ba702ec06281ca9ba3039c0374dcf8ec219fa6e6c3d11b9715642b186029b930b841844dc7818200ba6e2c1e103c6180a6e1c62308960f426e0c44b079d36fe18381209b7b039c0d581c89b7713dc21b4db98be217f42544db781ce36d60d581ca9b67039c03647378ee61cda6d8c0f70245074e27b843a839b074c05b81cc9b5f181430a862c9b5b160c2bf86170c5936ae1fa80709b530d9c1694da7857617426d2c0870896103a6d1cad109b22b526d0c46908d618042f583091b3f0824100802e9b3b13fc3204d9b857e09aa6ccc1e504cd365e2fc85eb0b5e365627b86409b270ffc26e4d91820e058a232c46308ca00ba6c7c1e5057a08ba53ec45114f9) (q (ReplayFast.packedGroup 6 0x9ac5b9800d04e62bb47428b548eef02dc06182d316fd1da61e883d900d11aa63bb87690bc51996332819300b62bec354821c95f70314061862f0c620acc57d46a98d521cfc3408f0c910f18d44434b4d818603143178631169a3ce26dfc6330c5e294a5a6cb6502ca2c9c3178635169a2d741a788a4969b16dc59e8b6b018604b45b282b51d3217ec2f7833302ca2c9c03d8193018a02f402d86330c5e18c431a826f04d600b40ef8271082e2d345b384d914a6283418b8b6306ce2d7c06b8f4095ff014c6df4af780b608d401b806495c70d3c1b04ae1818a030c75a46c58cae1b12332c0c3017a18c431a81d503b63b422dbc1b1025a05940d74217806605bc04841658326031406180bd0c6618c431a81a9042e2bdc2db8165167a3cfc5ae8ec704de09c4014802d02ce105c0b58b6700fe3cc476281b31e021a6c78b876115fe199475f809115c9059678a8f4515c23cac0b24ae180fa01fc75441659e2a06a40c9805b02ca2dcc59f80d515c62b840594ae39e2a0314061862f0c620ad42e78b7c95c32bdc0d48f15167e03542db8f4682cb39242db8af70326016c0b280051d8204c41568e6482cb39242db8af70326030c05e805b0c6618d40b28167005203bc098867f0ec219bc05982ad055e08a42b78b9882cb06a4030816515c60594755816b0352064c02d80b30cd22b843b98f490d2a09d40da8b409d570ab41518b7e82cb064c06280c300b618bc31881651c922b8405982ad055e2bee2e78b9895c316dc57b81a90326016c334866d0ee61dbc34a867d026203c47948ae11d7e2bea724c1a90497035406c8b4682cb05ac76d81a90326016c31c8089019a06447a48271049609dc05986690ee61a540b28e4906d607747838eaa9e9303342db8af70326031402d80911e22198c33083d90ede1dd433e866b026a02cc24c82ad055e2e642b783d49e8b3c542db8af70352064c02d8b9716922dec06a807d055a3d140598f478cd219b43b9876f0d2a19f47944f458c6618c434bc6971e8737745ce4697818a030c3178631088e08645d245b78d2e0c4c10b8b6b1e2a2dec76d80c5018602f43198631044e00b42db8417174a161c5ce4697842e06a40c980c5018602f402d86330c6218d45878ec516ca2cf474c8f311e7e2d74763826f04e200a401681df02ce105c5a6816b16ce01fc34b87750cc202445728f1f16be0a9c7a0c23f1c351a5e34b81b29e7f085c76d80c5018618bc3188e9316ce161c79ccb6d0abe174a798c033006a2b9475f8afe9d3318cc3188e989e5711242db8e129df70ad45be4ef596e60c5c5b84e7997260c5c5c54b0f8626030c76e4af7842e3b6c10a8b131e2a2c547498b1d0b0e16dc590467183260d922dbc0c501860ff63178631043315842e942179db606a410a8193018602f402d86330bf617bc3178635042e0ccc10c85b7161e2c6c58f80d505623cb43388f311dea02cc56e86690cd619b401987730eea1dbc32f864f0d4a2bdc11a8b111e262c540ed83fd02ce05ac048824d13e52bde06180bd0c6218d470f821d1cf22c52338c2150b6e2c6c15881a9161e035410c85fb0bde085c1998edb00b60db458b82390fae2bda2dbc1a900c219c42db8ae381aa3a445a045b78ce2086476d81a903260314061805b1df608e411a8b4116a22b8c2db4efb8432064c77d82b11c6539ae06180bd0c6218d470f821d1cf22cfa719c05b1cd61cfc354821d002a001c7194e6b80b6196c3408e6a8d93112470946718ce2086410a85fb0bde085c199862f12dd088636482209df708640d4805b1d822d0c06a80650cb22b8e3b0869b0cfe3ca2338c1a9046a3bec10c8193018a030c05e805b0c6218d479582b11e723cfc5a78b591e3e09bc57181d500f219c279fcf1316f63c4c0c980c5016e030c317863105a2173c1478b7d15d2112403c8f3d81660d943378f3b8ec21ba259dcb3f1e262cea77dc0b7018603540668b3b1df62b8279cc2b104323b6c0c980c50186016c2db87610dd20d92794c193017a016c31986351e513cae10c8edb0352064c06280c3017a016c319863516862d5406a8f1316e616dc3b0867f0d363ca609881b301de3caa10ccedb018a030c319862f0c62086418d8f29047208d45bf8b551e262dcc2e78b991e6f161c79acddd172538fe0598e3f03713cce05b80c305a5086676d81a9042a016c3178b0f16360354158821906da3c9411c87e715ef085458f8f2d032618bc31a8e1b04e23b1c58a824d1435086610a8ef515ba00cc58f8f2d16360ac40d48b0f01aa064c02d80c31e6202cc33587750c9e19a43b986950ca6197c76d80bd0c6618d4032821907fa059c0b581b287fb08540d48b0f018a02f43198631005603bc07c841700322bdc58e83fd02e6024a77ac215163e3cb458d82b103522c3c06a819300b6030c79880b30cd21dcc34a86531d7e2bdc01a8065046a2c4477a8ef69e6301f403c8b151e5f3c7c56e4f2d8c6618c42228ddd16393ca60d480c3017a016c31986310c6a0c6c7608b4301aa019432986550ee61dd433486611e5202b415282ab16fe2dcc7638f1f04de09c4576802901223cae0b581669e5306a45a180d5172e064c02d86330c6237745c9807f1e4f11140594f2596fe0c6c58b4ef582d606a410a819303662c3a724c19303662cea2dbc2ab03b601f431786310cde) (ReplayFast.packedGroup 6 0x27fc3b48b77055e02cc33787610dd20d8a5a8c5d917012d3631c862f0c6a1444516436386c62e4a3b4c05b0c6218d40428ef304de2d9c01681d503be0acc5ab80b3046a00dc3b449ff89b22e6c06c85d3173e1b240d0807b00b627fc5bb82af016619bc3b086e916462d0e26c8b9f06c70d3c0d082af06c528a674381d093ff03042e984d9173e1b240d0807b001a016c31886351de609bc5b3802903aa077c1598b57016608d4336876f0d4a0874189813d167a0c6c5c945d38c6618c46ee89ff173a01ec02d862f0c622e8406c843f0ba6031c15082bb05820afc5c28b6b172e2dec11c81db033e28a2596c0d7019a2baa4ffc5d305820aec15080c709b2068403d86330c6227fc6ee8b2c82cb05940594b2d80b618bc3188b9b17022d9c06c844103b608e4514cecb043d27fe2e982bf09b23aa22dbc2750b6d174e3178631089e173a1fec54f089e174a125c2bf0b9d0596336865700d100360b2824b01b22cd41fe86330c5e18d4514824b01b200341a78b94801b003412580d91e2a2de21fec24b01b23a4c5cd80c3018a003475a8b2d1e2a2c443f38b228497003406280c30c6618c41258ddd07fa27fa125c24b0d2d2cee319862f0c6a0d3c51446978c6618bc47f46738ce602ca125c165001a3c5472f8193018a030c02d8b2316762c4434b80b30cde1d84374824a8fcf0d3c31786310c6a1f9a59ecb1f09b22c72596cba509b22cb259dcb3b055a0abc1fe8b9896773c545b983fd12c91a5e06280c30c6618c475a86c90d2d2cb631986311c212c8e3198631172e377426c8b9296233a347544afb84e20b42551c0b71467030c16849ff801a3c540b289a99db63af459c494b8c6618bc26c894a92cb0ab477d48878cae1c423f3c5871465199633480b28b6f0d3c4d442179d560a9c5b9400d818a030c31786310b9e00320a9c6330c621114737400d801a04b609682b3056a2d92096cb6d05622e62006c12d001a06ac0b28193018602f402d86310c6a085c5b68b3916962e645d28e1300f602cc33487730ca6054c5be826f03be2bdc5ad415382ca2ce403d819300b6384c059866b0eea1acc34380b70c6618c41a781db04a609c470b815309b2384210bc12d02ca18cc318821716d62e5c59b85b716f60d3c33284471e8519962db8b7b03b6059459b807b0326016c3198631016619ac3ba86b304ae161c7a145b782ca2cdc03d8193018a030c05e805b0c6618c431a826f005a07540ef841716b22e7411a8037088e221a10bc00d035618cc317821706da16dc3f3866512ca27fc5b3496581862a8c4b28239046a2d42551c1ab06da030c05e86330c5e18c431a81d504de2ddc4ffc4d914a525960c981ab06da25924b9c4990a11259603d84490c6618bc5298afb09b22e023f3c00d03560db422481650326030c05e862f0c6218d45938b2b165208e413787e703aa2bea2dbc00d0356085c1b6844902ca064c03e85b7164e2cac0ed823915f5085e224812d02ca18cc31882171db62c9c4b28ddd1d7925960b28193018a030c05e805b0c6218d41378f1f1e2600b40ea8adf164a01e40198235110f02cc3b4c21f0cd2153c3b986530ed1085e224812d001a06ac0c980c3017a016c318863500f602cc336866f0ede1d84352873d0b6e199410b8b3d168a2cfc59d84d904de08d428480291cd612641898140842f1124096819300b601ec05985b70cca19bc3b0873d0cd21dcc32f80c3017a18c431a888709b22ddc1358f1f04e2085c577488783261412332c0c5018602f431986310c6a0fe420b802d04de3aa22dbc449025a064c02d807b016619bc3b086e90c6618c46ee81930c6618bc318824b0b6e2e4a125c34f06c504b600681ab0495003600681650326030c05e805b0c6218d45868b13163e01ec0968f2d0cca2c54137802d03be2c4411a8ae116420acc443821f01ae03347978b16910f03142f785f90a9e0f5c1e887d787d612a2373c62f0b9d087e70e821e8ccb003406280c30c5e18c4771800d163e059458686330c5e18c47498b1d0b6f13642c38aa2825b030c05e86310c6a07540ed826f162900362fd85ef025a16dc5a6800d06360ccc33287d712ca25cc066812d02ca06bc18d82b1018602f402d862f0c6218d4443834f0dce08740ea81d704de2d445a78ae91dee06ec4ff46e783261b9a4b9c31b0cca0ac40c98e3292cb16dc5a6800d063604b42fd85ef066619943eb805b01ae2b844b98ba500f60ac431a8b2316f60d3c4b24b238326031406180bd0c6618c431a826f04d600b413884171c36111c5ce497380b60ac418d866501ae2b843eb807b02ca064c06180bd110e25cc2248f3c92e718c431a8e591e4209c413547d7856205940c980c3017a3b3c373c6a50ede1b9c1b2466586360ac40b28193018a016c11d8239046a19945918b37165a2cac59283671e26392c3eb8f231651199611a8239063618bc31a866516822cec3bbc34f13e5199611a823904760c6c061862f110e0d3c5a8866506ce27fa332cb711e262d4a006cb4d0b6e2d0c006823b04722e245bf83670eed00360b28b2f0b6e2d0c5a6812d172e199418c8b89001a059459786330c6237745c984d912e52bee159805b01ae02cc336876f0d4a087c2da8e8e801b0594597807b032602dc06180bd00b618c431a81bb06ce3c9406b82a515c22e642248e1b04e2))) (q (q (ReplayFast.packedGroup 6 0x2c463f38b6c96170d8c4d485fb0bde08841998b7314532d7458a831b0c6618bc5888a0c944f2c4c18a8b18844318e411083631352289c0748b2912ca2c2c5144b2984420d8c4d48b2917262cb65918b990b0e2a6631c86330c62144454c4b2993520d3c5a64af195e236f2585c5fb0bde2c2a586ce7d00d9289e00686330c6218d45668ad115ae0d3c2c38da3144d2c2e1b3832b0cff19fc09e4af19cfa36ca4b2c13f0cff00746d94413801a2b0406e8ad284432ddc5948b7b0433136434b4077809601da096c0451c71006615d82d2801b18cc318812d1e6a00640968ed7165e18cc31a8083001a05a40778029082619fc76d807f04422d9478a8b73042e161c5cc82c10432259402d8af10165086621e821895e3016c336876f0cfa38ba110c019025a3b5c1108965834a2e5a110c413025a2dfc00c8b2f0c6618d4041800d02d203e4583867f1ca6194c3b98669054a01fc02d80b3088a2e5a096c6310c66377476d8b59025a3c545cd82151d822d640968f15173618cc31a8083001a05a407c80ef005600a4209867f042a259402d8221163a2c245bb803500fa2bc405986c917392bc602d86690cda1dcc3b786530cfa019c099813107b212641898af084432d640968f15173618cc31a8083001a05a407c80ef005600a4209867f042a259402d807f04422d0c05942219db63c54596805b0cd219b43b9876f0ca619f4110858716063a9401a831300ce04cc1ec849915e3089c06383ce844319b43b7867d0cd21dcc329805b161600d4033813307b212642b383d2825b006458f841316b204b4110867f042a2c345788e70961b2d64096841304422c345988b43888a111c5d24b319d8e09c403f86330c6a020c006816901de38f40b5867f042a016c05986690cda1dcc3b7865f0ca619f45988b431e620244572806505123ae25a1c07f00b609c47474b3180b62c5c75a8b5e961b2df45a5422180322ce45cd8b2b16662c9c03f8447163e08e406b80191db6016c05986690ee6194c5988b0d063616d41104b318472035c00c8b3101ee394c57c4b31810a006402d8af700ca2c94018803903be00bc1bb8b30965b3aec5904af196ce2d4458e467f801a035406b8e731659105e2b08228842f3aac10b8b6e88273b6c319863106c6104c5cc8f37082639d415b8b7288270d8c00686390c6618dc3188af10cfe3c5415c8ba31736021c209841716862e7a33fc6330c6237741b1812d15e200347308ba3056e18cc31a8083001a05a4077821500323b6c02d8b1f16962df47548b67163a076c18d81310cfe1d8435385b504452df63198635010600340b480ef042a3b6c02d807f088e161c5ae8b15063604c433f87610cde02cc06a80cd167e39545744b4b80322c7c3198635010600340b480ef042a016c5be8ba51d2601f4364867f0ec219bc5a580b29cc3006476d805b16722c9c5998b9b00fe111c789814b164a2b7c58f81d7046a03342da821e969703540668b4a974718e431986351d312e6e00c89a895e33b6c31986311d022bc478a8ba316f2161c6ee8b9a95e300647408b1f018e03041b1800d0c6618c431a812d166a08540b4802901de09bc6ee8af11cc13a0606380c106c6006400686330c6a2c7c75e8f1512ca3a040b480291ddd3af600c8b1f06c604b406c80c70182003431986310c6a3a0410a8169005203bc1378ddd1cc310f476d805b1cc201f4059866d0ede19f4749858716ce3ad458e4e9380b62c8475a8b6c9cc310f406380c100b63a4c5ae8b1500fe0c6c0598e611d493a0606c843d018e030400c8edb00b618cc31886351672377475e8b331e26052c135807f164a2b7c13880b3006e107474080949d83068c5908b1d1d77161c58a4eb5863604c25a5cb4b1caa2bd274cc0831c7a05a407c8e9901910d8e227836295e3006400680d5019a03645a38af11caa2cd274cc0e501d6064273ac019001a18cc3188635165e2dcc0418e749d27006400686330c6218d45998b771ceb39d40b44b1f8346069c58f8215166d0fee21e83fa9ce318cc3188e709d1f08e470d4b59889e18bc3188b589d1b1544743c6a90ea12e8e2278ba29d0b0ae475d4221844202ca70fc2ab1c3d39ae0b7894a87fb18bc31883fc8dfb1dd437e4e5f810a0adc0644e59810e104a725c6330c62110421f8f429c93128c09f401980321a5a719c05b016619a43b9865300d2001c10f4e1d81d6072a70bc0b31cc204ca709c6330c6238460438416973f0ae40644b9587ba114a1b1c62f06c50866317863104312d662af85c896a702ec06382d084330b0410c4b518472193e18d8e328ba70a9c1588b5e87f718bc318824a86c718c478e40198c6218cc6ee8363003203645d0414b856e3c7a00cc363173a2e5c2e98363174a006478a87e716f500662e98363174a111c03d819f00b60ad4059866b0eea1acc5b5801916f6161c1a781db04ad00661b185d3174a111c03d819f00b60ad405980190bae2e1200cc0850cd61dd432786690ee6197c1b1807b00b618c431a82b71e3e09ac1378af304e2075401989ff01220fec0a5801896870de4072843a86c718c43198ddd06c527fe01980948ed302ec16943638ba6136436481a100f6016c5cd80d906c60a84059866f0ec21ba43b48b7716862e4a3b4cb9b173e0adc5a8436389b22e6c06c85d3173e1b240d0807b00b6) (ReplayFast.packedGroup 6 0x19a21b1c15306da01bc78a836316ee0d3c3bb43fb83ba083a1b1c06f02a60db478a836282a701bc78a815317262dcc7578b2c83933a7c12b415380de3c540a989ed01d20ae478a863705a206be712829c82a700340e48ac680df0fec0378b3300fe06bc5978b270ba62cbc58f8b2b00be2cdc0a9800d157e39b459282310cde04b456f4687810a366a1fdc1af00de0db40068abf16663b6c31c86330c6e144452683ff147604b421b406f835e01bc5c9868716ca2e5c26c8b7f001a2b347368b5504620fec5bf8b550c6618dc5b9829904e6255a343c06f035e2e4c334cb9709b20db431c8633126514263188635069e27ca1fdc0e7010a18c431a8e6d0d6601b210cc00d158e368c59d406f84320fec0d785d3033e01ec006806f15a22d9c5c08b9d1cda017c3648b57046219bc0968aee80df06bc10c83fb001a18cc317806f0cd21a1c5628b6b09b2206409685088d0f19a402f85090dce00346d186968a13111c34380850ba6067c03d86370c6218d413580b901861424736829f125a09b2337c27901a2386a284c00d1b462b5475180b30cde1d84374873d06ca14241898499028628a2334c6870ba6067c03d800d15ae2e9473686c90cd204b457a466996b6034413c86688d0f021400686310c6a2b240738e6d0d0e1ace00f80451e0a09b2343c00d00da2b22334cb6d16b6017c1188e1a843306bc1b683fb0ba608645b38b81168a017c06d8b9d168a067c03d86330c5e18d436480b314a6286c334814d0ee6390a10cc687035e0db410c812d001a18cc3178da314a508661b68639031a09ac05c82190c7206343598b49129639a475942198c5e0864579816f12711ace0068ac1161a2b52135c0850c6e18c431a8e4d04d5094e1a7807b0d661f9c129827515e90fee1fd863112620afc3178eac87f718dc0d786311262021415f863504d609bc0ef829f07f6038c22780c887f724c431a82bf0c62021413781df04d609c40d785d3033e01ec49b8b6717022d5c5a2805f0462036c1fd8e1a926f06bc49886370c62021415f863504d609bc0ef829f003e09c41fd836d0ba6067c03d89371c7200345628e911d42017c70d49378c7218cc5c284d91267144452645cf818a030c2e74931835e00340378ad116ee0d3c49886e716ee2e0431786370c6a0a6c5778275135d24c65bb834f06da1dde31a862f143516de33780b286c70d8c09686390c6e18d414d818d0eee0d3c498893309b216dc57949338c6618d450b49318c6618d45a08aeb170a05bc26c89328eef18cc5748b3f16f605bc26c893686c700343198635158e368c1a78a1680df06bc1b1806f16ba0d3c34386e716be2d745b486390c6e18d414d843715ca107413a89aa8d0f01bc5ae834f035e18cc31a836d1d36285a037c1af06c601bc34386e7808a36ca343c6390c6618dc31a829b086e1b9c1a786870eee2e0c5d0827509b226b2343c637053618cc31a8aeb15e6136434389ac8eef18cc31a841d1356287c13a84d917091b9e31b829b0c662dbc5748b7b16f2136420e89bf0d0f39b4745406f835e0d8c2e9836d0d0e017c0cf807b0dce0d3c0ed87770cd61dd4359825304e201ba3bbc77717062d1c5d080db1e4d1dde21f80b301be03745a0406f808a038404086390c6e39fc050806f07d210c2373c6390a2218cc5bd84d914991a1e0d7836d0c7218dc21b818d0c7218cc31a85110d0e0d3c37384d914491a1e31c851115d22de420e8a3a86c7174c0cf807b001a2b145698ac71592017c06f843f069e076c059866b0eea1a1c359825304e209d41398ab91586020402781c91c2a038c55d809d01e605ac0a741c9869e0d8a0d7c6310c6a072405e80c3032606bc5978b33164e01fc02f82b115c226a459c8f13029609ac2238b2515be09c401e87770442034c59a4777883a2cd20d7c1c9018602f400686310c6a1ddc56681af15322dca0d7c77712622e640e48b65172617ec2f7858713e20ccc58d800d159a02dc2f386330bf618c40d78b2314120c645c4836700da3b941a28049061d27c60d589f093db01246f147778392030c05e800d0bf617bc318863513da2b445b38a9d06662c7418d877715322dda3bbc62f0c6a1dda4f9c587143127b62fd85ef153a0ccc49881c9018602f4318863513da09bc4f98a29801a18cc3178ac5157a368c18d8a0c93db28a41a78b2913d92c367358ab8953b07240d58a9d016e2c2a54ec6390a220034319862f1b462a72585c3ef00e924c657081c88dcf18d45798b49174205bc20e893086c718e4288800d0c6618d46d18a24839307240068b0b157d07260e4800d16162b320e4c07b0dce18d40e48631010a0adc135827102963c4c0cf8b0b001a0d8c5684b0b8392021431a8631056e2a664f9826e86c7003456b8447158a017c1b149f381d224b2373c1c9089e18c415b86e6925b007c0364363801a2b145698ac315720ac401e841d01a6088678d8094839300342fd85ef04420ccc1b189a9161627cc5668b9316ca2e6458d80e90b0e24b418c8b89039227c65918a98839303a41b38b0d039124b60068acd0c6618c431a89f114120534586892c96230fbc03849f38bf617bc199862f0c6a0d3c5888b67163a0c6c4f94b118bf617bc1998b1916220c6c3f38b2096532cec26c8b3d06362daa58cc34f13db18cc318863513da27c426c85871749)) (q (ReplayFast.packedGroup 6 0x259e02f8e1e929703d402e8e56927318647024937810a37aa499c0851bd124c60298dde881f021c20740a581020292050c08101410c36305830c861f182c1874411810e104220ac08708291676318859c84df02141374267810a099a134c08504d124860428d9884db021413646498c5e19221acc63506b1190e31786428c8f18bc32344918c121242272c63309c9168631885a089cf18cc27344e98c6613a2271c63309c5027e040809e813b020404e40a38102028a2a6c6070a99125e304849689271824249448f8c12123a24ac6090929167e318859e8b4718c42d1459b8c62166a185c60b06150c4630583108613182c184462d8c0a18b21adc63506b50d5e31a83569033020c6c841638106058a0b0c08302c1059e041816689d718cc27547e787f201ba1a5c08506951dde3058dc88e030dfc6e046eb801a2b5a374c00d15a91b960068ad28d93003456846bd801a2b3a352c00d15951a5e0068ac88d1700345634685801a2b1233fc00d158519f60068abc8cdb003455d466b801a2ae2330c00d157d179e0d58e368ba714b401745098b4e1902209c7650d790ff60d5813c868f16bc14c42f5854e036c163421580fa067c1a78215029d094e0d5867e843316bc218421780560f4210ac2571dfe1a2a0d7c73f0dd505a611b823b1825052e0a58ce5062e35820a5c31b062a33a2098c6ed0e0102ce3b9868480df00342f385fb0bde18dc31a806f042a052c0598369065a3b6c0988ad1163a39e44f581691e2a2ddc12689a305360a6475f804501c20774185822b00e215d410841698bf617bc037821501660cb40a5836902622c745c08b8b035e2d9a098cedb02d204c478a8b730b0e3abc5cc413182d22d9405981691712052c5bf823700de051c76b83190c6604c40d48e550bf617bc10a832d1db6085c4b583ff12d105a60378215029602cc1b48131035239542fd85ef065a3b6c10c8f1505ea18cc31a808302d200a410b822704a60b0418b8ef50b0e2e3a17ac6371e2a0a6c3178b1715ba0ff458a421980de17ec2f7821501660cb476d814b06d204c40d48e550c7218dc10c843704a506be18c823712cd04c6037814b035e04c210bc6390c6e10da098c00d159a2b2415384128167052c0378083001a18cc31a8131035205a400e8db315a22b3403f81a91c7a05f40b58e55042a00345648abd1d462ae455d82a700ba068c01d8217012219843ba866b0165085e006827104ea3b1c563413180de00341a3806f001a0bd40a581311e2a085c03781af082701fc10a800d15923a4455e8ac100ba068c56a84451c7d100634a81b8816702cc2228ad487fb09d44dd413180de00340988347835e2b32098c06f001a04c417ac1af15a104c603782150bf617bc199814b06da04c40d7c1af068e18e40368e39016e0bd20d7c0f91dca382a098cdbf1db6100403f85d3042a054c0068ac515923a4455e831b034602cc4b3866d1d421dbc33e813115760c1c1a2413181e204c20a5c14b057201bc10a80830c6617ec2f78635035e06a4075816900523bb46d4832c835f01bc0d7814b1e2a00345688ac71d0a2b5c2c38eda869718c431a8f02829718cc31a806f0106052c0d48169003a03ac10a85fb0bde0ccc006834b00da2b321a5c6330c6a020c0d48169003a03ac72a8edb042a01b41a5425384a636fa10cc219144d0d2e00686390c6618dc5628ad1157a0c6c44883ff086e222a0a5c06f029600340d78acc868f011c04186390c6618d477442f5832238f20a5c06f042a17ec2f783330295094e1ff89f684330c5c18d8b628297052c0d7c0e9010618e4319863500da389400e80471dcd054e02e805f1625052e76d821501060034319862f158a2b445608abd00be0ac403f81990636054c56b84470b0e2b1c7638f13029609c45618ab9019e00f411083ff1419054e03f805f001a18c431a82bb15a6104c21f80b30cda1dbc3528153044607540ed826f158d054e15d83fc80df01bc78a81531d5e26a20a9c21900de054c0d78b7f001a2b340738f1516e62e4c31c86371cda01b45aa8299008e011473e804b04e62c1c57682f5172106be0068acd01ce3c5431b81ae84331a5c1a7815300de17ec2f786350432094c1a38af1065a1b24372850906962c72372c635171e2c8418b89ea8d930b042fd85ef065a3b7a1a5ce7913d50d1e07386390bce17ec736807500da011c73e830f039a0d2c166c4c90a19094e0a9821901ce1a5c1a7806f1e2a0b3410b819f0bce17ec31b863506d239b403a806d0532007c02380451cfa0c3c364834706262b8c372877504a62e045848aef1d1605c449042538fce2e1c5ad81d904a50d1e1a3857704551b2610c806f02a6039c036801f0d6508660378f1504311ace16084168d2f0b340378f1502a6003456380e716ee2dbc31c86371cda01b414c8047008a39f40258b0315d23a2c5ba82f5887205c420f8922859b054c0378f150c6e03ac34b82cd05ea06be73681af06c703ac15c82d085eb003456887e715ad0b360a980eb00de3c540068ac71c4a01bc0a9800d1e2a2b1c73680eb057218dc166806f1e2a2ba40068ac716ee054c31c85e70bf618dc1b38b711cda2d3c1848363008e39f40258b0316ea10e40b882f5083e249a34bce8500dd0b3614e82cc8cdf06ac0644669805a0ef21b1c0eb00d9054e1b18b9302a6) (ReplayFast.packedGroup 6 0x2b2c0608027003604841a8877d13461e2c3ca802300360d0c09080b500da0cd405e87890f1a1e043cd814d0f2e1e8c5ee8d1317be13140e58cfe8f471e0405a801b00da00940418cd3179a086c11a87a319a215cc1084d13816a006c036833501062f745ef8d13093634525efc31b046a3a525eec08317ba0c6c5ef49a38976181422f8b43168e18e44d14795810e020c2778d6a86a30d0c3ca83510f151e563be8789021a1e521a8c77d0f1a008c00d8343024202fc0128227066a2b2c6cd82dd01061e243cd82f9029a1b2c6428c8d0db20c6c1a84d9b810e020c27384ed0f3d366623d8d9185f235f636a87208ee30204011801b01061dc40c44d6b88c213a268dc4591b252b2e05e8aca99ff02040418cfd191a05cc62a46dd849a0d4c2c587590db933c63a4853499df146c29b4c918102020c67f8c5902e63242674c60b0c81339601980671e1e1d1a66cc6190c59317e0b9816d18bd335e15e81e50451304e7188e6697af0ae45ea498380a202824bbc98312fa0e344bb41ed83d607b43014bd583ba08a2567c377159d2e962088e1109e22da25d1c2b1034e39ea5d0c0e5050a02825cec44f07a92e6e15b82d097330adc1418b9783be099a59bc467166d2e5628d85389727107420d8c3c9723168c2d3840e971f13e42864b8b889e190a5c4c033083a024a5c3c053024d053e0ce80f5029d27ce02089f2970b37746d285a70b392e0e07880f518592e061bb8051085e02842d683bc96ff2f5c2c38bd496fb017470b4b7b8c4a180a5bcc54d0b5616b40524b77818e02ec114801f00e105160d680ff02890efe22583be96eb065c732813496e7186c19f862c897b12dc25e83b685ab0a4c07280a0859f0b5405c82ce96e30b9c1ab4b6f89fe026c0c84b6d8a3214da5b5c4f5091d2da623384e4825703e40b04125825600740924b6788c2381a5b2c461091d2d7e2628b58877f0dfc1e843b5876a00841df4b5d80a210a41bc83b696b71b5417b48298bfe1532413c82710512d66277846109212d5e170835c96ab118424a4b51840a0c3a5a7c2e1061d2d361d684949697189c1964b49874e2d1e22f8492968b0e9c24b4b4388be12425a0c3ad0a992cfe6fc8ed4967b14842cd4b3b838a0daa59cc4f3166f056c2724b3580f601fc59084570e5e1c6c23d4b338a4a148c0174b3188c2138a0e1c07f00fa16320dec1c3037a0322597c10d02f1209e4138646965b17cc3234b2b896e1432594c2610b392c9e1308356964b0b6c1a94b23857e2bfe0ef826895ef01fc03e858e82972bfc0a58af71ad5209e30a88268b1f146c2c74b2188ae137258fc08101c6032258ec01d04152c6e1bb83e5079d2c667438552962f014404f4b15860e014c1084b13962a06745894b15962a335c0d28d1a962b068c0cf81a719b12c4e0d0819f19e12c3633c865e9613149c2cd4b0789f20642581c045013d2bfe0a58cee95ef0c6c18c8d7c95eb06b407f816095e716bc21c4af181d22bbe0258daa95db06b409e4aeb83460c6c7334ae988ce13b42714ae581f206a40be816095c7083410782e306152b86069803f0842025251dc5a514752b7e0b08e3b020e138a2e9c52f0ba515b601580fb01fa0f5c2b4c5690ada180a56ec5310c050a3e1b380eb1c2a060c0268293051e027c55c8ad789f618243204ad589fa19021c1c6210c850e061c183810c05072603e82ad069e0722350c1d715ee1a8410e4ad385be0c22568c3ed00e12b3e1f383d0959b11043324acb804604f2564c02902412b1e30f8646958b00cc1ee842100ce2b0e78780929583169c2d04abf8cf2390a55ec2bb05a12aee1578e7a9573048c09580fb06112a7629385a0953312e422f8e0694a716a414e4a4d86f60eea51dc5210b4128a644384528d4f1b5c3534a278842024a512c4fb0921287e1dd85ab1b7528660168210942f04cc71a8222941b0ddc1db4a09805a0ee24ffcdc5041d27de302864093e711dc08849f18932153c1eb49eb869a053a4d7c65700d126b6227837707a126a61bb83e70775268e1f38dcc92d7195c035476f86ee0eea1bec0910ede198a0c2c1850c810dee1be837b0c051de60278295085e02823bac1a10cc91dce30f86428ee3049c27e818c866303dc57f4329865217d4198476f8cae0192110c0790441087e02f821e8c97116c325476d832e39723b3cdc30951085615682148ecb01f4785476381b22e523b0c0791e211d7e0298dd68e8f01e44ff406980b601a2032c05b00c9019e02d806680d7016c035414f80f6053a10ec05f0439025603c809484ab01f412a415180f605420aac07b02a9024603c8090880b01fc202422380be088a09bc05d026d04ce02e8132826b017409a440380fe100a203c07f080d024e03c809284af01f412b472d8ee21cb23a1c7710e8d1c9e3b787268cef1dbc33b46658ee6199237dc7730ebd1bbe3b986fa8dc31bbc37046d58dde1b52360c6ef0d811abe37786ae8d271bbc34947338e861cca38fc7430e3d1c263a187088d231d0c34847598eca1d62383c7650e0d1d263b287488ea71de43b3474f8ef21d4a3a0c7790e9d1bb637687408e571bb439547158dda1c5237bc6ed0ded1cfe39f87628e7b1d8439e47298ec21ca236bc7610dad1a6e3b0869a8de71dd4379469f8eea1a7a2f1c76d0bc51d9e3b385e292d30d3c0cf82ad06c1)))) (q (q (ReplayFast.packedGroup 6 0x16360e28aca84fb1ec413e807f00fa175c57b858d102e16cc4138ced0fa616b441245d78f6201fc03c875b0e121094228842707121d74349827d0c7e01ec2eb87570fee208c3f2881f0722203c26184970a2a042c0e281790f591d5e03f80790eb61c242128451084e1d5c3a187b50a1a206c28d87fb0f6d1ed63da881b0fe20e4426388088f6b132426287f307221faa2ebc5ad0f8a15e43e7427d80fe01e403e85d70b1a1d743ad86c10e123ba413e45d780f201f43da85d704f91ed603f80790d7e1c242ea84248f6301fc03e87b10b4a16b42d588010f8e1ed42c688170b661f3440347b580f201f43ae86c104fa0b143da47b18f6201e403e87ff0b5e169c3e588210fd209f416287b88fd301fc03e86b90e9e163440b85b3104a1f3667688268f631fa43d885a90f991fa63fc807900fa07e413f86b90e9e2bdc4018519104e1ff42bb87e90b4e1fd2401c07d00f207e413f8ef30d751ff641585a710051ec63e385a70f611fee0fb85368ff31fe43fd85a90b4e1f1a3fdc7f90f621f362d7880115ee146c3ab87430a6e07dc3da47b18f9a2bdc28d87570e8614dc0fb87b08ff301ec03f807900fa07e413f86bb0d721b3c3a18df50e9e14dc29d8af70bba177c1c784dd05fa042c3fc85a7105620344098b5f10391fe63fd87f90ffa2d7c4014efb8c2a3bd6262862c9de71d0c29b4ee98bb61092773c4b9091d3b9615c822c9dc700a400e82109dbf03dc00e802b077639ac1dc4ed7863a08aa768c1dd04552e465c8859c9d9f38c40334ecb85c20d6217ac27305e93b1622682bf0b3217326e1c1db1b853b0602981289d7f13d42484a6f94de16d4538497587220e3c4ba437d80660df275ec1d705620872581c0e116053aee0238db09d730a0c2a48eb583be083a759c46109c93abe069844304413ab6301837b126714ac017440386ea106c20146a38abe381a34fc1e512650df6066837c8b97039c72145c98b92031c2e545e98be217a42fb85fd1c060ae411441fb83ae08740fd869f0d453aae03a8073017600841e74e9f82e63a7a754c4fb09293a9622b84789c73075c71c4ea3898a160a750cb59076d3a7e13c80909d3705cc06780929d3313f45a14e958bfa1252749c4fb08be1252748c5470b053a3e13c80949d17140c37686829d0f10b421786409d0b076c10f4e8183f20bfc73fccd30a7539de1558e768d4308d43504e39846238e273ec5bb0c851f9e3f386c8976f309c20f8bb69cf3056c73ac2e706b139ce2d58d9c9ce3160c2c0851f0a9939b6158864e8d9b1b3417f4e6b89f62d0a5ecc6791ccd2d3622f84fb16992eee2d7809b08752ea65d48bbb174e05bc5dc4ba997522eac0b88bd8975305cc0b68ba89ccb13c46744e618b5a190272ec6590e5212c23c8c1f70f213056118823518291e463c88b6c9caf0b640fb851916da18447144e558de60e4a729c4f302b6062a726cd7d1da9350611c82351a8139262d6820510520c22721c3f700e938f6036801f044d38e6152821e9c6b06b47244e2f89e60642712c127024213f424749af88a626bc3884db3808a36ca711c04b1c45387e23284929c3710fc20d840307261bfe37a86fe9c2f371c1e84e07889e0f42702c379081d37e60cc8e409bd7380c1134de989b205526efc05d034a3b626ebc0fb003e0b8c0904dc9816a0de402a802e9b870aac1114db381c201c26cdc3b300a615326adc1c70a2134d60c68b0701f238221c3c44d0b2a0e1c2084d19837a2b2a398c7590e61345e09f83329a1b21f4421810d11c133fe1148025019133de346817699e718d43204ced8c3a190a673c45f1923189c3014c5b808e01ca62cc4c71c0d31261c7847f0e3a1c843a486d50a72177c17d4bcd871e146c29a4acb89f2144254ec6210c8d287e0fb82fb0da21b4c3a4871f0a6e177423d44758bba11d429c482f8e121d2a416c2e5022e0c3a40bc5b50a3a1622402c399075600ba3d7c05101491e7e043808515391e6e6a88d610b0e35a23cbc51b0a6e1e465ad874c8f1b020404285ad040a0a723c5c5871ab51df63be878c8f130c5c69a478599e633b418a8ce68efb1e2c3cf87af0f0a1e243be83511b861e245658797029a1e443168615100a1e6c126882e8f3702140418d171a1a0c5468c4791810602046d9808f0046006c26284c902462f342858791010e0204013801b143e10ca3cbc79709da1e6a402c0c1017e021c04285f10c2e18546cd47d18c2a191a3cbc7970f351ebe3cf87890f160d4456587d10f5e201427b882d0f2e205a416c7d10f121ebc05f8085004a020c0a68c49105a093468b8cd50632089c6864c49810e02042d38dba900b2b2c0408083100a023c6b58817029a3164624831718b532160fa853a979b020c0408db319fe324418c8bcd190931462bf84c189823362626ccf718a2106c6264cf7883a107c67b4dc3817e00941134dc185a20dc26dfc4bf19b136f630f84a89b673164624831918a936a638f84789b4713fc21b4d9b8ba2168a6b5c4ed0f2d0d461a887a89a2b130c2474d138a6e334e3a486d099a30b6417c47898102020c3c44ccf89ea12dc5a14bdf992a05bc6184bdd9892315418d8c5a979b05cc66749a383ea33ba3d1c2d106d91e5e043808309cd1e2627c81c503190d461a883430ee207143cf47818b5a08421a8c0bf004a089c011834305e2) (q (ReplayFast.packedGroup 6 0x3c344d8458f971e3d9a287c4f90a1d11e67b384bf171d06f6309861482af055c0de8916870b0d0c1b541bd9ece0e142c7869f09f207140de8a8f139e29c422b838f08f21c743a48c8513291a7e1c2858f1ece13e40e281bd11d2115c6d488ca8c2b146c7c0458f922a0e147b38a4708ae163c2f1cda91471163e27c82cc870b1c5c47f41bd899214520abcf670b1a055c30a88b682af055c0de8385148a29742c78a3c88e3182c7ba43858e2e2a8454389c7152229e428d8455072211e438e87490a7207d44c441bd9ece13e431a85b113ed055e2388f671e9e29443c183850c1627744dc8a5d149607e428d815713fa184c16c85e30e922db452d8a8503790e1638b8f670d3e0e12528c71714a111c638b8f670d3e18141c2c359070a11c2524c4c91ee127ee4fd875314912a165138356837b190c56585c503791e0e22b8459150911c63c18642870b18d42f9847106f60e1427c843302fe2b2a398c7311b253e3e31189338c0614a629489329f1b12e45a14f8b9c522db27c4cef908a52bb65768ea49f0f0d243bb4f858fa2241a4adc1f912b51d4e16c851b08aa184c3a94b9595da2e527c1c5b70e7a140a7c0c1f905b21d4e3a9874519dd3dfe04380c892af07dc4ab472d85b2184c3964f7d89762d0a4adc95b13413dee27e8f289ef307d442645538a3a18442da821b0aa53dde01684709eeb16c4320471782b60d622c7c3ff07223a9438b871d028e1d642c7835c9ee70dec1dc4f718c2a3cd21a2c34509813dbe1c083d69edb3a947b5caed0a753da608584ab08f53d9e48387d112093d9632485cd1ec718743234d9985b2115c6cc442388a2108a3c1c6350f0523ae47588c09ec311a46cf4f5f88d2180a475c4ad11d53c1e16c81f31e0d3d761c58de49e6f077c79b4f5b9e9213727acc4230e0e1c727abc4571b253d5600f802d076d2dee303851f16f53d4e1ce854c9ea30b1413d4f4d8102021c21b4a899e9a2a227a7c08306b13d3653684ad15293d2e09f83289e93051c6f44f478a3a16d42c54f4584d20d5a7a1c35906b6021479e4f41810602141ad4f3f88be34520e8c0b5017a07443b8469f82b20d620abce7502b239d434f8157027d3cf617682ef005d3ce60418081031d37c61ad8359010a17d46f84de99bd2191a79bc2b704d13cd61a2862c9be337c41ad82bf0c851a7e17386210d3e0cca3c1c3570f06180a798c6070c6a0bb429286029e5f07041b64d1785ce345a796c1f305ed3cae292851f1c2d3ca622f84bb091d3c9e22783ce9e4b0de420a47fd8ffa1c22791c04d013925660fc89589e4300ac01081208a57189429586029e3f013478ec0e501391a7e34f835692af07e44ab4f178bfe0d5a78ac05507713c4e31186029a27344c17f4ead8c4a3ab2788c4ef08c2015c02984949e1b115c6d4c38f179a36a43a545e187221782785c45515213c1e19b82f69e0b038c04e458f8492163a6c8cd9108fd178608685e11729256e0fb895a9e07186c1a0832a9e031b443a48b6c9dff0b6417b4ef399a60bfa774c4e10c053b5e28d8d12905f02240bd4427884e20bc29c4eb9809e02924acc1f712b13a7e04784269cdf39bc3824e9b8be61392747c04f013d17863a5874d0daa1c7c17e85e108f939be3a185349c6b11bc0af84e49c3707dc5b64de98bea0d626a0c37f08961042384c7090c8d34d604c829a8d1b1a345904b35821a2cd268ac62f0c3e180a4d7c0b9017626ba2ebc087005e04842eb4ce7856e09ba5ddc029005609bc0638e109747030c06289ae96eb00ac010812696bf00841084b3d88d200ba59bc4f713ed2bb638f874a958b113415f89ae944f0afc32449af84de00b47084937865a24860d680ff02c5210628d87fa904f04344244825805e0bbc410c46b0c051c5e22b8b210e2e11e240fc10d10711a363468b2e903b1794320481b83520db2409c38f1bc920362bb83ce87630ec4405c2070a9920260d480c8900f01745ba4803821a2102400cdef05fd1ffe0f282bd04dd1ff632486470c3a3b123fcc1a903951fde06c89ae8feb13e469a41c9833e07223f9c0db1d3d1fc607380748fd70dd470d47e980be2e8a3f2c0d503691f8e22085068adb113c2b647e1807a3a3a3efc23b1a811f760d08de88fa7182467347cb81a6289a3e4c0d315891d9615687648ec300cc3b047c789ea34523e2c1e71dad1f0e02b8eb8880710fc20147bd80763a6a3dcc4ff17751ede0d5813e8f6b03fc71a44f389e62cda3d8c0ff15d91d1e06687468f5701ec318863300fe39ba3d2c6330c6a059c01586311c760314708806e8f430b841ab47878b4a2cf22f4c55b0bd11e0e2cb89368eaf0af4490470b9cb2104423085d786f2125213ec07b00fa2c920bbc78702ee1ec403f807904fa16943858427084a11443ab85d68e1709f42d285a90e161b0403c807d0f8611d43f1427d84fa1e923abc3910f4105de0bb879c8e1317d41ab41778f0e18fc0bb850c88eb07e413f417784fa1c240bb84750f4216943d24475895609f43d8807f00f20e4421387050e861c6c23f84790bba11d43fd81f90f0616a43de41778c7e01ec03c807d101a16a42d287c9101607e413f86bf0d2214440d881c502ee1eaa384c27d0f6201fc03c84c3098a20ac2d288230b521fdc228838d084a1c143a1853b03f21f3a2ebc63f0fc21f743ef84c30a19) (ReplayFast.packedGroup 6 0xecc405500f853a38a6072809e943314940ff87e090e721cc4f1c88d021a20da4e4c0570421267e07881a5026525864b089e303ea267a4c5c05714320eea4acc959139207cc4c545359c5214d234ec72b0d39403606c8f5ea017220c0fc890aa013043448e500785b609341a950058792160a801c5a90a4e1672800ceeb048937a60d48de89fff1d043654ad58c122b527fec1f7066e0b643cb4ffb8c3a39f2504c01f14113fe602680a48b7716ec1c14a37946e00ba7fbc05b01ae0a8c2db4ff58c7e0632362cfd1047e1b127f9c6090c6613bc3204ff189da13e40b14fef8c7e0a6a7d7c4fd1f5d1bfe1ba84050dfe0e52050c0450141293e527837900dd3fb666784f5096e3fae02a848e9dd318d4774835c9fd301540904fe781f203f42724fe589fa1252773c45f1dcd31560b9816d18a9273e2f989ce9fc703340344fe18c8e172264bc4fb092d27464e88c3293cf008403849d1991a05bc64b49a783e607d44f34999933227440f989a6933307dc0fa89989fa300dc7e84fdf806e019a3afc3070ebd1b1e34d86c69fbb009c1dc4fdb81ea04ca7eccdc516293f5e0f682669fab079420b46c58d8a0b1a7e9c2a71c7d3f4611f80649f9f1e943304fcd856219927e5c03300cd3e467c881b89f93023c4374fc7836213d42884fc582c235b600e802b0771336e66e831519b5354e6a985871ad91bde37b86669f8716a44e14fc181ba06d27dfc1e5057a089a7d2cfa5045a040c061813c954303fc5504fbd808e049a7ddc44b06fe0f5a7dcc2df067a014c1854eb38b4a3aca2dcc4490b713ede27684e49f6b03dc0a04fb3858208b27b6c7a11cbe0da26bbc10d19a119a602b866904251a9e3008d7686730c547b686a706713ec627d843a9f5f11942474fad867a37fa7d5c33d15a539963198e649f53015c5384f439e8603fc0174fa7835205820b2c05b02c93e96701822a9a7f159c5674151806a03cc0b680d502a234fc0334f6f8f8a0f5c7b7802d064608aa7d1c1a5093629727d0c085057a03223f2c19b0fc93e7e23b8392849716641254eb38a42167238cc4ef1d651be638c86f89f3b035c0344f9b8cb2019a7ccc52716513e5e15883609f2b16642084f9381aa06cc7c8ce9d00cd120e304860309060c3a7c0c5ad1d2a15325a0cb2904c23c5a594c5a916510b3627b82cc8fe700ec3f949b5813626d21d8c5af07612b162cc8ac48fc316ac5a040d181a21f827bac4ed16d12d962778b649ee303dc3db4b2b89ea2caa528c63514a119c66ee806e886b0ad43384433886a18fc2194f6d862a3af27b0c19714b93d7e1ee803900cd3cd616582c901913c3627685109e17011c0384f09821a3b52758c055076d3806172830a9bdf38046f78ed49d4b0a7c14e82c904dd382605c8eb096732ce416844398102021c21c4df7827212a26f9c139065d28de4fc8a369aef17d425440a181c2028269fce4f0ca92c1e0e28b069923115c23e4c85882a01ba63dc1a91c112e1e0c8818d01f22e1a63cc055024d306611a8c1898e3189c7af4a438412290a13dc24d04f530461cf8beb88c61252410c623104129c60438a7094cf11545334b958c662e525e6cbcd1aee31ec13b8d44979b2f34139827918f12f3663882751a7d2e564fc846719212e3e3208f0903192ce615b82bb0b392c7615b826695e7012c0394aa1835a04fa3e5c03f0f952a460ef826c951f0b841854a8780522c72542c18d0322020c52880f900aa01bc538c379005d297e20a852306f2153252ec0f10265296e2c3825494a300b401486331c120314527ce1300dd292e3038a490c0e28dc7b04a4985be3242428c34f10a11e0e3c18f0b150d290e6cf89fb1485291631289f90c05290e089830a948300d4033458b8e9e162a51fc3771c2d286e1bb89fa938f286c1268a5e8fbf271c5f587df1a6509160f98244947b07cc7644a398206180a51bc627104128d6089802e93fb0d2418449fb85c60b9401749f985d227e24eec0c507a1127e24f8602938f27744e349f985d600ba4fac82d061e0b8c01749dd847e08c45fd49db823a0c424ecc62708d60bac30149d789fa119401781150921275604d8da2939f180419549c79aaa1f7c60849b78c3626da4e1c4f913ed26f607d80fd0c0526e62d486310c8126de175832a936b13fc57949b38c56360a0e4c1db039126963588694931309845b8495589f219023a9c46d08211a7e34f88e48c2b1854473469f91e212b44634615919212b447941579ece055c2558b8e8bc739fc17b458f866e2172279cf67097f13e46f9437d84f20df20abc1570b1d06f61bb83d282af3d9c0ab84c31d45055e0ab81bd136222da23cc1f712a906f60de8ac7122a3d9c1738ac7097e13cc27c82e11be617d434f8a470bc622ba0dec1bd1ece0b9c17085f50c022ce423c869f1486276c52789b703f228dc1c78f6c837b3d9c0de8479838a0dac27c8df6837b3d9c17382e10bea06f430a8479115e1a7c2f1c4570bc51a7e2648f348c2b3d9c17382e105ae180459c8a490d3e18544d281f913120e3c51a875313e9269622b8da913a91a7e28d869f138626944de84550c2638a45e6469f93b207e44fd41bd85ce0b8423c81bc8aa316d42a841bd936629044eb8a3f13f211640de44798c022ce20abc15708f21a7c4d8c58d1ecd26265ca8ea48d3f2b1c5304615936a))) (q (q (ReplayFast.packedGroup 6 0xf5c7dd906907a610f461f8c470fee30cc0f28c350b0e0fbc1f38ba7187a2e4c1ba88570ec51fde21e83d907de0f9c5d38c3d17260dd401c87630fee1c3c11a86fd186210140ef858718691ace0d1865700ba19448278c350ca6004433282b11866158466b41358346017432880050ade194c32b8679026a399c24c80111bc61acc623456f8ca22b6c56c8f5f187a0dec03383d907c2310c2f4856709420f4a002c1a300ba19440018005006e399c6188e6317ae15bc6238de388860ad473d47e9a08a30ea18ac07d0ca208ec18a89671d4e1fa2587cc3500fa30ec32b87e98fd2311252dc2391f3925ce37683d90ca23114220819b08a6176420c8c471b4a157c26b89731f7528a63288c3f199610fc22946d7889e02b415d90510036378a362c0d500cd1ac60d38c3a85eb0abc52d40ad85ea2e9c05683d90d890bd605683d91882194417a8c33018a0f841ee8c43187a2b3c58d854f0abe12642518c45188e30ac35882b320c230ea056cc4120ae02b2327cf5f187902b661d8c410ca2193c5148ba7015a1b5c61782f51866017c0c982b11c7d2bae34d81b8815b310432882f51866031403f807b015a30fc616837f035a30ac61d8c4520c2126424d83cf07da310a514cc410ca20bd46198a2900f6000c0088c2d035a30ac61d8ecf15d528a6620865105ea30cc0628b0f188e157c5678c3d1c7a0aac61a8ec51ebe332c5144e3d818a2c3c623855f159e30f4620865105ea30cc02f8193170739ec32b8f5e961f3104328864f05ea30cc02f8193018a0acc73d8e330cae08d47af8067186230f4018800506ee0f9c2a483cf13520ee424c8e6b16fa128c61546d79882194417a8c33032606ac0d486d71855194606c80dd0ca1193e2a7864f174e0fbc06280b713ce0f42327c64f05ea294e619892d856230ea327c54f018a193c403cacf1879193e62082f51866017c0c980391ebe193c329821b0cf2199403d8011185a399c0d68c2a8daf30ec6168b8305620c6c83946c5816e01d2358c449088a311c61f837f0d45193e17a8c3300be064c70c807b185a06b4327465b83da09ba327c64f1875035e06d80d70ca330bc8328ba6886b035c15386c506c209c41398c35069a1d5a17ac80705ea2e9c71e833b953a217a17acedd086a06ac61780d5035a30b461d8807016e030c03286530cb2196c35886d70ca20cec1138fbf03aa077461a8c3105ea1d9457d8c36867710d4403831306420cec61c4435925a30ac529843490a33bc46184435985e30ec0d48c2d018621441138f6f0626311c4a58681035e10d2428cc2f187606a4616880703ce07944288c3494a72e9c40380d5161e311c7b781dd03ca30c461a803700ca196c3288a5318752c3e5d3905f161e3b7601b907118612c3e4038b0f01aa064c76e80650022304a76ec05b100e064c06a90751c3138f605b80c31c79201e403892d8ace02dc061892c900f064c0618ba70ace2f5466b822d18623b7461a8313209a311c03e82af1856201c6208c2f20ae03640d48b830d8541d615a8c3a9edf030c20b485186ba2142529c2f514a53b76618823f14a7294c61b48078186201c1898edc900f2e9c06a8c3b018a2b6c56c9071186208fc1208c371872294c62382b50ace335c7b78c35093201f46228449100d294e06280b70186158455e85cd19ae294a839c07b0d8541c60618ef0a0df3efc03e8c34a0db0a0c168506b81b20592834c44f07ad1db61578c47054630dc2b0876ca0cf03ac337506587de1fc2831c5d9188d41860d1805d0636285c73d8e971d4e00541114a178022004c50b505f8892311282ec071174d28e60808a38a0b7415c620476d9882415c0748ba7188203ac617876d186602e411480cb01d22e9c0758c2f005a065c02d80bb07a20f647ef865720b3413c61d476d80fa0aac11a876d20af11046225055827a30aa829c3ef0ace2ddc1e8505181d2032279dc16b02c125a60cc807d055a16dc6fc8f3b02d625a41b08c2d069a0582827c07d055a39ea826c241046a30e41908c32a0972b6c56c8fd100ca30c401881dd007200bc1bd8c3c87eb0fd45794fd585420a8c15282a9186a30cc7ea8c46a093110c623492d925a08a2823c31b187501a606c80689d0b01f47425045834e3112327c64f1855410e7df8c34a08303fc61681a118893b4e0cd8c44967f2cfc769503f87ce1a8a81ec3091bfe40ee02981228943128424e86028aab14642aa5039904e23a281bc4a70c0540d621d805909fe04925a5c9f9169540ce09d8627095120d64338835021a2182663cb93198d332e8198ccb083e3102819c421083630fa359c44f0d6615bc01683d6a06300841e8502f80ae0ef2672c0cd19c904a6026812890af1c3c37e8404909b01540944833909a215c0868832a05b335c5eb829c904f209c442502b866e2152814c0e900e9409e22f8f129e73047427e8f38a04b16ac27d83ad0871408e27c8dd4a0430e9c7734b4589ea130c5a2501f803600941084ebf89863afa80ec33d0659367613b8275193d1e7e2d4879e8d7316bc6ce458b84f609342c586b897bf2f7c645501b98c233ec0b88c94a03316ac7a64bd382e2318a5bfcb7f17a52fde5fb8587180d405e0b781b4a02b122c1dd4b57810a020c5ab5013877e10da178c02d00560bc274ac4fb075a3a543f05011810a021c51d480b8b5a) (ReplayFast.packedGroup 6 0x30c46228c3f188e075c03f82b30d62087a223cc410ca230dc00c8417174e016c0568c3500fa0aac73b8ea71c4e165422380c9087a1fa476c4447986a021c3dd8447187d165661a807d0ca2105c5d3805b0576311c61d87e91bc5111e2ac855f0b46311c2c387be86cb30dc0d7c2b720d9006662081af00320b2615b82d2803306bc00c8c470a9e0b241df8c3f082e2e9c61a8315187a2b3c06382d2862b161c223803907ba332c37f85330afd0b261ec8595186606bc00c8c4705660f9c6208c3d059202b472f8417174e00e462086510b2a30cc2218b0f00cd0b262258c45187e01fc1b241af8b2a30cc2a78417174e06bc55e82d1188e031c15b8acf187a00e416485810afe0efc3228a3b1882105c5d383dd14dd0b2661a8c3b082e2e9c1ec8c410ca2110c58783150d8a30e41b38c2e835f1654619854f188206bc1648c3500fa0aac1e0cc4506cb0f9c61e8417174e1ac45c142c987ce105c00380ad0506397c02c83c1078a1fdc6e341af8592153c2bf85810b2a30cc62080ad077e16dc0d7844f188d06be6228c3f087e01fc3288417174e016c2d982b30f0e191461d81a71db206bc1b2821b0b6a26522dbc0c9004e0f422cac54f0572105c5d38327188115c670182288ad301c45bb9030882f105c62383ef0d46008403944179882105c2ec8c36894f001c71e441781d22c2a024c04900e50c9e193844f0807215c777432784ae02b467f432381aa0c4c02d8007015a416c4b4431d848230c42b08bd684af3b945eb8c31006e03ac6178c4100b6032c76981c918720904032865719ae415c82c8c3483930c4c1908323063a30ac09a8c3a833f08e406b896a826f0ddc2ec903f188d04c632e83bf1f76126471f8c44820f14842a64103800e02b409e40ab86ee40fa003c1031856001c0559047186502ae2b38c41188a194401580ab07a2040c61581a50882041c1f78ba6820f00ac05583d107b20f5c24c810318563b14077813316fa373c0018f9a8157040c6158ec501de10f42258c45187e31040d2807f0ca22df46208651020630ac02e843d188a0694762844b187e01fc33286530056126424d83d318860f941f68c3d1ebe2e9a003c007188a040c615843d034a310432880ef1d8a112c61f807f0d85001e6208c450ca200ac00383d10a9e0f3c2358499020630ac76280ef15b62b640d284411d2e01ec50b8c2d186604142b840078262373c32c81c9174e001c61980ab186e310406b8f5f1a7e30f2055c029020e0ae409b400783922e9c0988dcf0cb21a0471383d91d8a001c0cf8c370156041a0e4c1310d061c541ec906507d230bc6208c3d145225cc61b81070dae41220cfc3e70c9e3102003c23914b6001c10e4131820630ac09881a5188904c60818c2b01de399a083c1031856017476280ef0056041c15c82b7186630ec61a81a300fa04c47678e7a820f040c6158ec501de00ac01180ad15b62b640649051019603ac5d38c2f032e399c3618dcf00f6000c32c8c2d00ce041408381c8826f417c20b8c468263398c753813713e2370a081cec501de00ac56d8ad901fe04040818c2d00f604c4820819f188e0aec15f82c1186e30ec61a8c3301ae0d3c02f8257188a100c61f87dd088a391a12bc19f188e040c0808ba4833f04c40cf8c37057230cc02f904101fe30b403d8ec504ae417c7678f1884af03fc6168131033e30dc61d82b7186a0d3c15c8c3303b641040638ec501de00ac7418e4f04ae05542c2858709ae384461f419f8262031c0818101005600a456d8ad9033e30cc2b883d7027208aa0cfc131017200740cf823916222e9a0cfc0d7208204c406380ff185a01ec0158c450892067c5d383270a9e0fbc1e8432781ae02e471c8e2b1861067e82080ff185a01ec7628131018e040c080802b15b62b640cf81c987b237320cfce3302ca153c01c8806826330ec098844f0262040c0808adb15b215a40988ecf01fe30b41938c33005604040818595033e396c077802915b62b6462281c9187e1f741a78c351dba165c30184a720d1072661681c91c22104427884e48393017c2c28599039230d22cacadb15b231142228c3f080741a42ca9036833f3b3c07f8c2d033e0c9c619805f00f63b1482d85b682633b3c62380ff185a067c1938c3300be01ec76286b520be16dc39e8131093203fc616819f188a1f8c620413181fe30b403d8ec5033e0c9c619805f20be19cc098802b188a3eec1e98c3f07ce310426c840318791ad605686b50c4618940a146b58a9e311c07f8c2d033e0c9c619805f02060404762801d00522b6c56c86030a4e147c76e8c3506ba076c1a786b50eca09c482f8e85041e30c40fa8643145d1ad603d8ec501de1ad47418e5b1e32055422384d71bba30fa76ec35904dd3b3e3288c40864f3b3c080810315b62b641938603005215ac11445718ad615c43014ec5a0ea3b146234ecf8052089a762ca53054200a420b4ba595b62b642b44595889a16545d24e3f87b2110432887150dda114c20c8da509ae1ac42814e3d815a04fa5c1c05b088219445c148578fee2b6c56c8c4503ce07a42508c43188e079461a82af00fa110c328802d003e38f41e88d3f07b20fbc61e8ba700b6215c5c284671c06129c61581a51705215e2218c3f199628a42c3837510ad38f662380bb08960f142d1905d07c21dcc53747f7805a)) (q (ReplayFast.packedGroup 6 0x144c2f38af505ce3ab41df47658a3e3c4a39ec2db05f91cc60fb8f0105fd1bfe2a2857e8dc70d0c36bc3090bea18b2361c3ff0e62162235bc45f1686123c02a837707711ad616f8a4a820f169408346a985ba1aa2359c03f07261bdc04946b19a66351c18d8cdc8d4340d42074681832e06d2328cf210a6237b400f81208c9f0b6c2f145c58c3a171432145e989c6059a2dbcc23083a30822b2cc4d19e9129e253856513011656019803d007e2fb22c5c381079d15be00f8029024515964bb84a7071625e2253c97512ed127e42288e3021a21fa227c0e30145111e21d84f11c2210ca21ac3df0fca3a7436244179f8238b44f941cf816a02f40e7440981fa2cf2201c5a913ed0f06599820503450d9607c816286c703e41b0c1a902c50c9e0718325809a027a191c4f5120d0c860fb8d1283af081431f81d710520c3a18ec029003a083a18ac9b31b190c4e73a8b7101fe335c19942f593f60c3a160c3af1d510a967dc8faa84af16bc14f422785be0cf41b4836b06c60caa112c6071cc1088e0618228843b14842bd41e78c0a186c6fe8f03065a0da42f4849f1541079616d81f9200e093423a817105f907760868e4d08fd075e1cf83b3091a27d2089c2e502262d420e4c3a1192d068e2d6854c833f16a413085a0830f080c08f830e826f16bc4ea41358b6a14742c5410397c2344411a8d0681db0c2418880fb009a061c04f84fb0245035e22081a70cc902c62148f24815b011c568401981ba2b3200ac4330b5e3774278843a802703941428b9a800f10242d38b08800b001418981031866035c61580070032004c7708c310eda410a009c417002a004a002c417002a00640768c3b003231040818c33015a035c6158417174e001c05880af01960ad40028c4700ca194c3598bd8820724b400340ad800e294c00380b1082e2e9c61d82a7056a30dc6208c47015a072418e8c38802b001c00c80eb1faa30da009c0ed0031001e82d80d71856006406580bb082e2e9c02d8c3b0346004c61b8c41000e30cc18d86a1002a30c2003c013186e001c61d80ad882e2e9c7708c31006e006412b80d7185631040d180cb00b63bb47df81e7186a159482786570add004e0038417174e004c11f8239026a30c40ee8c32802700640658417174e035c6158c3b0346004c7368c328027001c20b8ba7002600dc61881dd003202e4113401381ae30ac61d81a3082e2e9c02d8019019638640038c3b01ae30ac00c80b900fa000c0098c35015a30c40ef81350206194c72881371c1e30ca09bc31b043904d600c80b9082e2e9c11c82271865040e00c80cb082e01945d340ad800e035c6158c3b082e2e9c11f80ad18660c6c3d940ada0de001e61d8103186602b409a8c3d1882001c03e8c3503ca01fc61f80191f5230c4008831301ae30ac0d180cb082e2e9c09b8c371cce38c47e84137882e2e9c0e48c3904821dfa09ac0ad0022000c18980d71856068c00c80cb082e2e9c62083dd1826019a056c0d71856068c00c80cb0172105c5d3805b0cca194c62080ad026a30dc61e8069047e214209ac019017634fa056c0190196105c5d3805b01ae30ac0d18e7b1cc60c4c00380ad01d6095c6178625129604d461682e71e7637e2081c31301ae30ac61d81a30032032c05d8417174e016c73686a1047230c461b8c41002b040c3328e7b0d86194c75380151ebe088c61e854f159d040e00c8c4101ae30ac0658417174e01f40088c351cce1f0c6e78c3d0cb23d7a06bc19f1866416c09b801901ae03ac61780cb082e2e9c02d8103046a30c461d81990562199403e8c35044a2e62081c19f1866040c18981370dc6006406b80eb185e075c0cf8c33026e3944081831312ce30d406b8b9918623af461d4225833e30cc0818313026e1b8c00c80d701d630bc0ebc34d187606647cb419f82060c4c09b86e30032035c0758c2f082e2e9c12b8ed31876067c1a68361056a1584623419f882e2e9c00c80d701d630bc0818c3b064630d412b8225163a2e641658c31209a214a09bc01901ae03ac617869501963b4c0dc41318a9226a206bc4a70946310c20b8ba701ae0f8462040d7988a105c5d38c3701ae30cc11c80190196067c3888c410882114c09b8b930bb230f461f8c4700d2157c09840d7882e2e9c61b80ad000e04f41908c39048630ec19284a70c4e0c4c00c80cb017202d462286b12096194c371843510a1006661d904501ae30d40428c41003202b40eb80c9057e418a0ebc0191882113c83140d79882416c00c81d718660a9420b8ba70472035c02d807d1d0a39ec2a7865700d230f41bb82c11c0e418a160c417174e00640eb8c3307b2067a034c03907ba01a215ec55f1739075e17a8c4103ae0af461a82c1188e031c20b8ba71a7e159c61e83bf062a30fa17ac1d705420af461a8c4100fa0f0210fc2df067e0c2a0ebcc410ace100c2b380ad089e33fa00cc417174e30dc620801918660ae42b383268033310461b80ad043e0064221843f188e30fc15d8f7e803330dc00c81d7186a0aac6208651082e2e9c02d87e900fa39ec7538dc30626001c0568c3b0636415210fc1d7186a076c1558417174e31043288c3700b6031c21e844b089e311461f8c470d6201f476c86b715f60bd20ebc417174e075c11a83651861075e6208651186e006405684471cbe0d9421e844b089e) (ReplayFast.packedGroup 6 0x141a158c2b120c106de0cd81b6867308cc19c4e9d9e823d0a0ebc78d03ad0f063c683c08aa3183c2a84a4394863a72767c055157138067da8e01028134fe2f98d3e9d8b026402a843a9d7f0f2c4fd4ebd871e0e344664e2b818a38aa294c61d0c5e14a2713c60b030e3dca68ccd190f8d14a62948e269d5b2cac52b4ea990320d62753c2e31bf20b044fd4d1987520e5c6fc84651d7d33f626184be98ab05f428945c78b8a33b42e38d1897a712e45a349d1874210ea36ec51d0db9271e4e88c5517a633f24ddc9c713753a761848311023227ea51aca35061d3a5e0df85109d170d245474e8580a600ba741c30906160c7481d4d1385c6344a73dc125194138ce71982989cef04346c84a858b5e2b5a4b0c51f0c46117c25b8973150a0e7c4b04e6d873e0b8c6fc4e678c0e16ac3f24e658b563992730c0550245396e092800494970b6c5254e519d6628ec726c5c1081d08a666b82289c8f26f40914e3f9a822ba2620c5ad188138f629185251bf138ee2f88332845308a415c829893b3181c318852113b138e605c809e9bef189c6fb4e339d1e0a6a718c39713ad38be27686409c5b00b4010820e837706ec1b54e2b96aa3f1438c4a2f85be4072274ca2f01f213a2713c4650c05257e4ab895e9c431824301863909211186304863308c2180a70cce0f005d384e02384949bf3047c6fc4d818532360414d4e0f9fd612426fdc0f902cd24de17389371ce937e608b802e949711540868a4b08f537962348f8e9b8703e40914d9d896e2a120bacfc702e93636206859a9b0b026c27f818c8b7f13dc67f45bd8b7a16fc0644d838e022c226c0c04f042135f6490833283cb146c0f2853699ef33dc26e4d799fc2190a499c61d126531fe2b0832a828706ac0a14c7d85260a341b6817f06b52ede6bc8bb5976a107420d8c7c976b36042108c7e8b6f16dc5db841b08422ed26bccc811b0a107c6c14d5b8b9a1922622cc45031d351e169829695c7047454746878d0e190a180c30115c534fe300858a9a6b341c41d4d138ade0c3a688c16306ca0c745a747558eaa1d42683c10d10e933fe2d78ce88ea73edc3a984e699f314643078f8a95bf2b7c2734cf58882114a66fc5af13ed33763e8858299b709242ce4b8b971633ba657cb731ed2087a64cc5af01360a725c5cb8b0e9931ee0148f7698e3098478b819e98bb02943d7804f020d314e29f8602989f174c30142ef85de0b840904c4d89e21422623c6470be613b43fe84e2988b31ec0c84c438b56074a5d9c39b0f6528d608c8a34859303ac1644a3981ee04fa3c4ca39027d16de2db8bb28aa314742a846b18d621e2466d8cde85ab0b540c84c41840a0a7a61fc5ab09ee33a2618cc31061d30f62d4859c987732bc5e18235193d30e63048c3789ea375261ac4c91bf930ce047828096ab13bc5aa4c318c021252617c5ad15a9095e04d8256985b26a47188850985704747f28c238c020c2a609c23717d12fae30b862c97c313d42864bdf847e30120f2c7450e9a1b6436086d503c92bd657a80ff028a06b468b4bd98c060d547eb4ba7889a190a571c05715c5258630386351e6220923a3c41d0e8d25664ac896097272e4c5ef4ba5974a05c40b78c98974b00140b68c68973b161c6bc4809810620225c9d01b02e605b46294b8b8d8209ea5c1c08f00092dde03c807f18b92da621f841d08a63be404a4b4b8986125e27a84969693119424a4a3798e228da59ec4eb0a0111be237846d005d15966268565189e108467c4b318b5e074a594c42d162d2c560cf844d1651108e1c684229623122c0924b0f8b5214bc12f859c8eaf1d5c19549a1889a3e522b4c3ef20a6159c0168569017208a23bac07b0ee9258e24d88508f130c643c4495b92b6258c0fa81f713412c2e23384a892d736740024189831238bc4b54afb9dd6091a56dc02b1c251be622c814d0d850f8e2568de50df20f8a56ccf710a292b4612f852f03dd2b361d18580956f059c71d802b13b9187e30f837717160f4255ac01b1fb929be28f81a29447034c5374109827204224e9c5bf1611193e0fb864e926b02fc5a546c793a624d40868a228263015c09842c781b60b1c36381b890f72374086887a94df10745374a8588be2daa537c43f0441296e2ac8ace94a7239c423810d11051d9e233876709c50ab615882ad1aa11d9e2338b6915ea1d9a39ec6d50e79292e6be82fc949317d42f685fb0c02196a517c5e909d1033e0ca80ce86270bac1894151832a054221ac039086928a63049026942f01f47fb49ff89da14320e8cf3903a127c631a8a8482af14cc0ab44038c62100a4eac5af1cc926ce3188fc2935303347e5498180663f8a125c44d049525e625c8b4892ef13dc6ad497589de2cc2193c183064d0d8e0be836292e7117c7f6496b835a38824adc2f312b525a63058a4892cf148c795452b85d214aa496c37717d523ae7458a5c886f1c0421b487f81c62c5a42bc0531bf5033e067901690a306747ed482980a20de421483b8857f0afc2cc8afe8d6f12ec35b48078b5e0d5469a8f3c8fef0fac35147e989fa3b9a3f2c4f71ba9086638082188fc716bc67947dd8c66118478889fe83c7078c2a08b148f87043423f47bf956a16d455b47bb91d6237a3d9c4fb091d1dfe02a90148edb11843ca86330c12333c25b8f7515d23fb407c83790ece))))) (q (q (q (ReplayFast.packedGroup 6 0x41ac0b280cd1901142e2858c0307be35ba285c3e107b62ffa018c50b006221fe5b385828b7b21fc620450b93a6344c01883430dc60c243bb831118aa13342ff8ab9020e006c2bf83850a16071c0df84030b7a1c041b48b1d0b45274e0188b3913a60d0c5b3c581167b1c042af878693a72ce42a0820913a600c4318860b151e2cf42c085631c8d2cf64e98a8f167208242b98b669673274c01886310c16160c2bf83430a4e185c54780531c8d2af60758b388b3f16742cf80870ba5274e0188abd0b06160410082050a8e2cf4133870113a52af65ce8abd06860da255ec03106ce03ac5cc8c050b0615fc30b8abd0c5930161028c04957b03ac318860b099a142c32084030b4a2af42bf85270e02168a602cabd1d652e765ce836c97bf0d0c1b84b9d80622e641c28583167b1c0451d4af18436271a44fc89f182a2fcc11c8d44913f35645ef8d3a888f374c404844708222cf213bc27718091e160298dc50c06215c291820e8b0f035461086990cae26a4033803918e909de6b883dd1ae508de6998c7304ee35420b4c169046e08e4578416982d235d45ce8d7a82d308ec0b443179aa60c5c3c2858719c100c60188d371a5e227c37185830622379c55c8021079e031c05d82d106d1227e018889f1a62160269bc3350d3d34c67b18914913f227c697c4d100621f4448a4c1788763962607cee106d12fbe015802102452f9e5d8836895af02e456b4bb18b160daa56bc0c3039528ce2108ce4916b0a0c79b461585be1894195458b81d628cc0e5403180622b5a180c5630702371c2c540318c2a0cd46e08301006222d2589c243048208ec69848b58c2a0cd41888ab900420f4a42acbef17ea161c5f34031860215cc2af8615066a0c4455c804d00aa00c40108ad31c021b8c255830905c61ddc179838506d21f440758ae51dda2c4c4068701018e10f452482d104e22ec460488b510a92ec62198bf7181e16dc6068bb100be034c253822104660acc5fa4c09848208ec69e8d2f0b0e34da180c615066a0da430a8d4f1dee0cd430b862d099a15cc1c2850b181233a41488e830b620c14180870108653026380806e916b22d4474416982d2305c2c38c089a9f18542bf820518ee0e1407582d1018e0f5263bc33506d130a663b83dd18e9301e01a803300091e2e6a7878b1aad2fde5fb8c0097fb301c15a8bfc984b33744654c2181aa06e2606cc0d184a161c6104bb1975a2ebc19c8bb0984f015402b8310981f30a46138587181d30c65b585fd0bf217cc6184ecf89ea160c1d6854519d23fcc753cf2500dd0d4619e8b5706a13a5627a83070a8e12542fc8ce89d1b185437f8ad69c1316c478e8432986313d4674854718620c0c241850c9baf122c1cd8ea693eb0cf44fa8b4f06a12b5e56b89169b83316c024831095af3d8c2c04a2f8b562b5a37fc343145e12ac371862d0bde185c37f857f040a30461ea8b8d818e2e322e7ce090b9e072c1c24a2f945e3e125c6c0bb1ba63702517c343098a2e3437f49ff9dc23bb41848dd706211b5e6fc830a8c2b1b5c25586150dc6227e1a18c110c591b5e36b889f11921b5c44f89170dae227c26889ff0b06399c47388f311b223f4228838b1eba0ffc7ac489f913e1f44465489f8fa223a444f8573116b23d422a8da91219227e3e888e9068628bc2bf8eeb06d6071c03a86a5187e226c47a889f08aa184c16e89110a3a16d4746489f87c6227a36bc6d70686241236bc8b5155e133431686d7182317d430b8c11061522d62668daf12091a7e45a88d70d3d36c6184830b00a636c2481c2bb0b99235e489834311ae36bc48a48d78992240a409c38f1ed6204a34fc8b511ae1a7c4894e498a923be234fc4ab06863364316869f0bde1bfc48148d7916a235c4894e3f8b06392424581d691af235c4814de79c92081462acecf0621235e1a18dbf11ae1b8c5c6862d0bea185c1858c110dff0d0c31686170be613d45b586ff19d130460298b67824600ac1e948d7898a23945b38c11068636fc47888c711ae0f8e22883e2982313dc2bf85ab1db633a25b3c9150c2e191a517c3431f5a186c76980f7145d0f8e1c583e296932ccc4fc87d294333a5481283ad09f616ac608843b009e2d2450c809d017638446f3476d9c7e2d9c6678d9d1eea31543b649df99ba277a641c41b0842320a7a1c4cb1ac93cee2768dd49b7b119c6de447d8bba11f260fc08501020a7217ac2050b5e0c3c17a85ff1ea50bd6102878d061e0bd42ff83b0983713bc8104b2396461922605cc1118620ecc4fa4af19836307c2c38c0a875736cc578829e873308143c68e4906120e641d589fa96a30eb45aa41d783ae1e3410283c116a230441d989fa9e630bb412e83569e5716ac7384ea79d4e0c2a78cc205074e0f0278bc0531d693c4e77c8e489e2307dc77f4f018a3e28a277cce6d06111ee62a487b89de308044fe42c984ae0b2464c4eef98563ce41cf8a4299cf0a74673829e9dd70b843bb8a8f06b208246e14edd873e27ea40fc81f1155045608d8115166538f63f090251c7a3a521e0c82d0782068c2ff81869d4f18047534e9789da3a5a626c6331899187e30f81bc8a0f110428341b781ba06da76cc5f50c8d27c631c89f096ef01ec5bb434b8c6e0a7c1a5829c83cf0d040f348258c6a2092769c2df20791f7630487dc8033066c00c45078336) (q (ReplayFast.packedGroup 6 0x4094107416982d21e2c3cd824317ed0ac62c0806305620c5429e804307960e14188830b05ca0ce218ac08501022d5c3be8fef06290e160218063070a014c1828583062f182c1cd42b18562018c29e84a7062e0c441858ef705ca162c219837f0673367c2c1431780c60ac42538317077e0ce477b8053088e10ca253c01b0102021c5ab877d08661e343b7444786ee1dbc1e8820516a50ce629e8043061218042fa865a862f0ac4031853d0086182c31183851dee014c182833903fa081418b8a4d00290ce6182862306723a0a1c2c53d0612162c795858286730c143058da10f0a180c07b84d51b710c565ab83390ef90ac6031858100860ac418a8582867316bc7a64315969a0c1478042b19c7a160a0c9c4d51c8e36c46dc40638a7a010c30589050c32336449c849d00c6064c2bf83bf041215042a38e470c0627dc54782e50a0213ac7d383848327010c66c849d1272182c2b984a10796157c1da82e1070a2b5c1b48ef717322ec407590030522111c4fb4063808614f466c84a312720c4455c80210d4616c41e8854f0ae6159c021853d1272315466c84ab09320bcc4608193062a03b46c48d8719d630746bf8d630892018c158431581da08ee3268241047634e20c9c4a70326362c18a8d4b067235ba32dc4d5157200841e8828f851e12a2326cbf10466300a30acb531c5a0f422e7c2050b0516c66e983848b17309c50d450b9116086c46a42778a1609da15cc2b91bd514f61a18043158e245a136c26d175112862ac84a08907188c6ec44718c620eee3198670862f18c429383168737080428f83168633086c4224317904237940174303877e381c3c343019996331c66242d58c62149c5144231977a08c45df428f818a38da0fdc02b0775064e228897e823b03a41b640438062010c0c9811d068607ec26684ff02a507ee79c8dd718550476018858d0239054e0e28510823b00c40c983430086133427e811d1856276c7778ae3061635b450485fb02a633a40fd81c10ef225d462241fb89fa0d0c08e830b0bf633a46158c2705aa2f7a0c9c0310086134426981c509fa1442021c4f30063010c0c98343006208042c140318062010c0c9802d003e27d40fd848d068624141a185830a8a33a43188ece83f7010c1a1803103f6064c01685830b023c9c6188ced155d07ee02183430b0600c40c985811ce218dc29e82e30ac6120a0c9c043006207ec0c9426d972608d44e341fb86a20d0c2c183b30a920e7c6fc89f48327010c1a185810c1600c41a88583032639c431f8c0b060618dc08f882d0601064e021830706a20d0c018858304123a5423284d30925010e6e0804282a7309c04383790dad03b622888d0808703b402183110062054c2c190111c92041a0a9c03106220c2417185ff0eee1b8c262848b0912041c201857f0e02157c2d1826715ae0e12076c04310fe010c01880ed02a615fc31885a513ee13d4608415397d615cc2628e2d171a2032076c0430b5208142bf855f1b05010e0a98fab062200c4076848f0612010c736819309ea17ec674811f05c61b5c1cd85b0829710cc1b7889902960c6418b404386d2064c0a98031061218045b584c5119203b40c981531f561ddc1b581c705a2031c01883090c022dac1888ae50e3213142c18e3d1cb214cc15d82a10bf60a3c2c582e304da38041798b39122611c442a8c0d16fe2fdc0218233063207ea238cc0908e2213a2c5c1531f5627fc1b4447186de0c6442388d910de023c614436f8aca250451089c114f209340a68cd482a703b4018815300ae162c247836f01da00c40c9815300ae11c43058dac8b17054c2a4803101da064c0a9805708e22dcc2c1447189ea122c7d6830b091e17ec4fd8dd719d20e7c2d841538062064c0a98470891f2d5c3be447196d617cc31684f50bf23a4467442ab84d209b405c80c3018e3db2143cbd706d1054e0188193098a03b427a8c15050e045c08f860b08e2380475182010a8e303c6798ce91fe62a443be81670f56198435e86e50cd619f40a986850d161b5c326803f01a6392c07a82ab03b60dcc72244718b02159c30a42879dee3b0a0c9c03103260c241718311023e03b47d587770efa1b5c2fd82871cda12341cd8470850f064c184860100620a1c371848f0c7e39c2143c193061200c418880ed09a6182c2fd84890c822e3414385b10ae60f52143c193061200c4188811f01da134c30585fb0912190471e87010866382470a8bde8327064c0768c108327064c143854918090dbe100839f0dad0a1e0c9803117d62ffc08f858304020c1408b860b0e021f9c180419386d203b4269858b070903b60188b67061217ec07684f5044a308c14340ed80622d9c07685ad050e064c1b442878dc6160a0c9c70116ce00c4269865b0622122c0768287023e16bc714830905c63eac77682cb1c0209c41c287d10396173c42f819306dd196e37f803086df0dbc119824118062ebc5e88bfd180216dc21f859501a60174110436f8d62225c604885481db0c2417185f50bf618043bb860b1d4a03b414c865b15ae0dba076c3090622047c2ff85fb059638a407687e119be160a5b3cb67040a15fa611c4c51c7d1b5e4fd86d6982b308c24a4c0597d6160a5ffcc2309252e7627a864096cf081466e8031040a160c30b862d098a241a59cce8d0d3d274e03789f682cb) (ReplayFast.packedGroup 6 0x4ac170835906ae14a40ef808f00a60c1c75a8dc306d60aac2d28ff306c5023e482812b0086047c62382e106ae14a420589ed151e0d9c75c8f6306b205147df83d9035e2d4c05b8d1102c600ac207854910ba21bc46c88f31132243c42385650b6e023c10d812f0b0e318a205c11f0a5204ac1b689051bd2071c5ab859d08161922294c11f05c204ac5a7890506b2311c1b283630673030c05b87a28257047c170812b0e2e0ce452b44e98a5215f219cc11f16ae155c2c58203025607f423784e905c2182c19c857d0ad718bc499455789d2047c170856b0aad167659187a08ad713a408f812b1f0e1f7430e857c8aaf0d2474144e994ae162c095860b0a8e3cea095ca57023e04ac2748b570b8e15f2274ca57023e0b8409589fd0c16151c811412b823e15ac095858b00a613a4305862f0c3a3cc42948e470aae33b2294c2e116ae182c0c381170a5104ae274811f05c215ac1ab812b1e2e162e7c3811e8257047c0958f86894f041c253456b9d16047a247c2e10ad60d62095c11f0c3a0b84317860b0a3e0804301848f0aea04aa247c359091e20622b5c48f1a2113a608f83490eee13a4102857c89d3295c08f82e106922a3c1ab877700a63ad40ef84a70b4a182c61b8dc306b111c66e28adc8817170c2e080c887330b8c778411f920a22dc2c6811e86a316942be411f958e047a172c24907f228ea0ebc40b128611644a241678f2a2d942388b5882572cf42c1411f9ec62414095885d03ae047c31785bf02ce244c45182e512160e642768adf07f22264487830f902e1d542a942e59146182c2d683170f060d44487851d05ca28144978a030b46282a172c2dd043614742da8b1883af047c2be80318f1a075c78c820500620d24789412b8c16047c2d4812b1e762412095c30f023e0b94095890b14561e0c274875114220d444c68aa90a6b086c2aa44e986a22aa428c86a91421102e22b8455129104ae2d4860b025614046ea412b840a04aa172c30f0c16135417288a312160e6644c83510f060b7448785190a6a239c1c888d885cb182c08f84d5040a1484083859d04be0b94021839907e2144c1b385bc85cb0814083878d08160b944028580881708144fe430f823e15f478c820500620d24187830886a30d44502860f14290d463088613152d047e76c811e865f2d4450c430fa022102c083420f945e15f208fc11f120907be0838141874e160208fc57d023e050445b80430efa0c240298201065e370c09181ef01fa3eda0f7c141116e010c3be811f06120804197862f187e2fbc0f7820f122507be29085a50c9216c44d08e5082572b34083411f8afa24140a0860b1cce0d2408f81ef17de010c0b3812b061e083c46b430f89da13a43a984e70be62e9a0f7c56f17de399c2d283170ad5047e0218351060e182c416811f186e0cbc1d38b330b4a1f1c2f9868703de3ecc32141418afa0504187858b120917362e689030b3f2b5c1b6458b8c16151c18b4311809e167c04e4141861e07c40a0831106160d2418781f102821854311886f0086193446b41418afa0c2c19a81410d3e083e423890f1146226447e820f10dd059e06185ce828318bc61f830f0c92170c5cb8e51005605040b38eb91da2236442388a3113223f42c5886e8c9b26345548a2b026b0b1409a46239f7628ea30aca27172d174e2338d148ba33b2c1b285cf818a356a107c2dd029a083a2e4c38b11a513a62748411018a04ac27245b18b42166c2e18b968b4716d437c458b811e162a204c02f081203dc254459f81760f5a2cec5a9070a16842ce80211c99164607688c08b1705345ee456b9ca2099c2e186488acf25ac64e453d809a048a284c59f010a174c6c6802e89ab169c3f244a786b20d94247c0c31e8911c61cb8df8888f0efc4d6859a845f031c117432f823e0cba15cc52f0571102e1d98edc8573174c15c80850b3d0f067928e2b0e150e6e05c80bb0ba10ae62e485d30b2e164405f82b8870b403c14c436f94fa29b219cc4ed1c690cbe2328d18863718c428443178c6638ba18ac6a707a50c4654a8a2b14222a9454d8aa905ba116467c42b98a5a167c6e385d08563102c560411d8bea18043eb4043808601d4073811c844f0a1c19540439362010a107c5b50db9082645e88bb0722230a0a5c3cb0af5010e238804280c736c419640438a7a0da4021814b0c4e0b7c7d580630a7a08241138d9d0b7e081471342098c4e0b7c1528fad1f56182c7238db1065e15ac5eb414b80c614f40218dbf0296173c29e8369091e083c29e830b0296018c0218dbf0562082475f85808563401430a420f8296014c182848f00c614f4021820f062e090e6df85808297052c29e8311048608946f3848d0781090e031853d0086083e6df8582829714f41b4853d06223c7c3bb830905c62c7430585f50c020ae45a9848f0bfe018c0218dbf06d603ac168858b05763674723802107a2401461f853d061217fc03180430eee0c441b58ae51eea179c5c285a3091e162c5638dbf122a22640a5836f132e1ac43cd831b1831064e31c86330c6e18c40378a4f182d018e29e80630bf60c2c184805300861f9c0c989390b622b6c09141938a7a018c2fd83090b9e14f45f3406380c6010c30c8647120d018e1588fab0b9e010c15882a51f5a3eac031853d0c4e0b7c30581930c16117c08b8dc50f0a))) (q (q (ReplayFast.packedGroup 6 0x8f2216c42d053e40b411e45cb974a34045d28c5f1925167e2d6810719cd0cee19d836a821327e40178a370f4a04222b5c523076510b6214842d00de337a232c28704510ece31389f90b3e00ba103c5ad040e0ecc73841ff8b5a14940ff854c87c717f440584648483189c3b64115875a045209ac1350ad618841208335116e36fc3168efb115a132445588a70b960f8c45445cb8ad604d4733847e8ad722e4120ca9d0481042617581088483245c3bc8135066a36fc0df81c7048111fe03183fb953a24320ddc61b1de9028e43788d9024a294c0518b83108d04d648288b10fa204d42b983fa826b0cd41b581bb041a151c2a08a9d03ce0cd41b48abd026906ee19a81bb06d508ee27f85ab171d06ee19a8a9d0efa11fc2bc8dfd037618142e581c118ee2d4c5cf8f030bf639cc11d447f953a0fea11ec23d06d5100e4a7840313d104d64c789e5155a272c5168aab03e604d211dc23b10bd100e0868a8c87f7018c553432986523dc41b543838ad6189449b433b9c3a0da2186c1b1105d018e54e89170c3614cc19a856f1b7e18b426484c500c60b7c0fa82cf070607f602188b880c715bc19a861b0c5a1324299857f00c622e41c18ed9059d018e2b783350c3618b426481fd00c613b426284ab1b7e079c54e833b08061634474830d10f221d43a98880861b07dc186433b866a15bc30d862d09922a740f384c51b7e163447484ab0b220c3443c881310e90c3638588f483fb0cd430d856f0c5a13240fe804310a50b3e30d8c7e83fb07f42b783350c3618b4264806309da13146df8a9d080626144bd89870ea626520fec6dd0add07d616f830d1bfe088c0fe8ad280c70cd430d856f0c5a131426484ab1b7e14cc2bf833b03ea0b3c6ff810b00c62b4c4d981f1153a0fec23f871d0e921c2223fc47f195e1dac1c78a668e1333bc29d838f118d0fee0218a46859f15bc19d82cf153a0cd430d862d099212ac46583351b7e1c5c0fb8884859f15bc19a861b0c5a131454e88e883eb0cd430d862d098a07d419a83fa83eb0cd430d862d099214cc0fa8b3b19ba22e20fac533041a0cd430d862d098a13246df81250e12218c167883903ea0b1464f881f10ee21e44098d068e130cd430d862d099213142558dbf03ce2a7429988e911fe209c4ad876b0e2e1c8450e873d13bd018e30d862d098a018a1fdc2df0a660fec74146dd866a186c31684c9098a36fc54e895b0e11079e31a81e68adf2a74483431d92be255c0fa899c861b0b7c1fd856f061a0c7409fc32b17aa0cb4061813e87f70b7c5698dff02320fec19544918c020ba41758e0f09221b74090456f8ade088e196832b044628e238bc38f102614ec5768a928acb00144b58279197508f62b28754846708cc11e424186d21d545a98b9e847b2c4c6098be4846708f4119824117f1164638b87828477164411d4783909607dc430477d866a2ec463b4779866a0daa3b6c2eb1be5079e17381e71ce9046e25c86dd02360ea47f24755936e3d2a249ca250772124a0f2c1f903c91d4e22a84ad1b511d460f683848e2f07e47bc470b90262874525893a8e1325ec4c28813130d190e3188642821311ac084429b810a020414d40638c4a0b7c03146ff9dc63b0236ece311f5d1b5e04d84ff16de1b5c0c6425f8136169c27f82c91932095c5b7818d04b6097c07c82d31b46372421d41d3813616bc2df81c513e2074a35ec5af0d791b5e07c8c788d7b1a7c32346b18d0e215a354cc7908751a7e2f7881c8d0f00b45af43a18742365c3e3467d85c22c9a247c48f19cd196e0a68fce8c9b07d413f46438a4e2912104cebd0411162e318858a8c4712dc3b6461d866e3c4230ac62f15a9184e3048f3e856314b4158460f88c62eca2e8c7d10061173e7638bd88b9b020c40345c79d36190a2e0c2610e1116f60448b068b63067c58a840e8b47182431885a91739167e09c832c8b3b034c5b4448f809a123a2c5d011020e27641cf456b96e239d466b856a8b0f117c6fb839f87660e7c5a4456b92420ca22b2c1ab0651155e1e5802e8a53016401744e987e2143208ac4fd034604547c044d58b4a18c43038954899f03a414f44a78b5a0a7a163c2a7058d0ace1598eae891f0e1419280b904dd102e6be8358874b17fc291852514690c466598bc7046a328a155c1a511d5083e0188916840718c4627416780622982097c4f70a1904ae2a087d280632a7401840bf810a020405a80bf1a8d047e47e83ff11b1023e40c8921095100c65638f670256163408f812b0062023c4ea812f0c5e16fc170835704c22d3c141836d1ba619247b185cc811f3d8c17083590086023c0b38b4f1a26370c1d2857d1cca129a0b3cf6305c20d641ab804303be059c3fe820f04062bfc79b859e8407182c6268d110746080a107c0b71bd206bc1b6420382c600ac188843282cf18bc3058c3f09aa311c247408f9ec618bc1074031823e0b840958357011e00c4101828b05060db43058cf305c20d5c12c826106b22d5c0b382ab0a02374c596815f0ad6356a155cde90c1633cc17083591fe200ac7b190690c91059e3178b9d1ba63d92018c11f169e0b840958357011e09741ac8043025e00c40b38dc300aa0aac7b1857c8557068c2f886468063047c0478b4f025e311c170835704ba133c01884e8825f0b841ab825904c23d8c2e8408f823e) (ReplayFast.packedGroup 6 0x9d42c28d3315fe354212fc05b17f60fbc380423b81aa358c06586530e1a114c210841d1abe358438083e91f962fea0c9cd67033601e46b1844101aa032c0c986651f061c3426b8453026f106420e8136832706c406a805b17f60fbc3f687ef0946144a06acd6301aa35941f083db17f6357c07480ab1aaa17646b441379b4a358206ac3d91ac602ec06a80ab057a157c24c8137077e359c07480e101ce2ed46aa8c731a4e08ec32f87370a0d03561ec8d63019602ec05a8b6116c635a42218d6704be357c5678b1b14b612842b184990946338c02e81a503262fec1528d5501ca03ac6398d2700f20acc658848b00aa26f475f884d1aba05ac15a80d4856705cc55f8f60854b35a42ec8d628327358c22180cb01d203840738d5518e6349c15480791e36064a12fcd6307ba2fec07482578bb235520c9c04b0476106420e8d6106f2064c1db848b196108ee0688de11a65064e0c987f30a9234ca113ceb51aa108164d48bfa83a7066c6b3419387721dfc20c87bd196104de5fd8d6307ba2b3c6af411983a6071404d85af09ee274436b8b3081630b6c0fc8b8b0f2e0b0c63b406f9e7a292201ec6390b5a01bc01e8549051210ea01ec6350c6201bc3ff81130c6617ec2fb85ef0bf210642d68271054a0e8c1ce83ab1f9e19fc342805f016219ac3f3803d158a1ba437286eb03420aca058c2850dca1a5c2ec86a30dd501be2fb83b10c6618c408985ad02320a745bc80b100dd046631986310c7215242d68ddd0861044e303809b02261ae411d80c50325044e08987b90591044e3dc8112822b18d45d18e0a8227044c08c84ff0136095c08a81370409044e08c81130af2010a102cb6f1b0a03e404d84ff0b5a1aa209bc5ad0c0e19041b385f90bde17dc2fd834b14a20c24152802918f2063a08cc087026d044e04d85ad0c0e081417a8113188232641d2854d02320adc1d1839d00861604017825f0592089c169825d073227c46d189af148a2e5469f42e59e121b2c6fa86d916420b9459242b1964e09845a08c71056217d41ad844d0c8e369c2e643338b5209845a08c710ffa11341cd8da71c650c6e29c871f08f90c4e018889881ab035472042a58c0e153431b860284cb186425442639a6a22f2125c5e50c8d07be2b285668383007c564415980fa2aea0a9c15303ce0564303857c82b307bc318864102a6079c1a841539cea26242b581590496149c31282e70c62054c49088190666180c31d85611611054e0f781530b760c4a0acc24b0b7607bc5b88263131239d40f386310b2605641688ce90c820db41b182651d9a2aba0accb710b76164c12581ef04c626243188b7105ce3d3c73a81e719d219043048607041a0a9405d80b702b23cbc0e0801320a206445ba812718f21a82152c0bb016e058c015840f12ee2aba132c607041a18245298382849716ec293862516e2099417389891cea079c3188e7908c2057c18d8593049613842848b7b0c060a941068a53024a0e0e57e895b0ad10c6e3128e7502be05741c184671a2e0b9c7a78b7104ca11bc1528e790bd6149c23085bb03de26240f38631024a190418d85a5041a0f5c22785111f42072c2748059078e01d2274c4e9076914460e3890487af1444557438389c607be0f78a9d09da0c4e0f38aae83df18f431f81e70c6207bc4aa8a9d155d07be73a89890ad618f41738f4f02c6206400e802b0c860c4c31381ef16a60f5a0f7ce75131215ac0b1863d05ce3d3c40c801d0056190c0f3857d1cea26242b58163003a0db41c1863d05ce3d3c40c802b0c860cf454381e7020e07bc2c083a30a02071c051456b9546206a2b4c991134e27322a9c37f00dd11fe453804310ea40ac018888888cb13f435b442d8b8235e21fdca6b0fa229a21f1c2c504364004783432b83ee3d4435d86cf0e863cb4194c5df0ff50c663018dc5020a3ea2185c0e31d1d06360c8818d01f23ef2119c2330fbd0b3e02b805119cd07f630381fc849b21bc12688a2852f154c7ff8cd0850f10fc20d8762848700e4033900d01aa34b211ecc7b1b89089e063876884470c6441b42019f7e3b9414b41fb803a07ea0fec5ab1b2907d67d98644827f0f541e980bb13cd04d6805886e80c701c45778e12806300c423f87a90ae600c43d4847f004e008c00d80250af2385a018c135027e00c431780630aea07f2018c13f006204d419a80630a3e1ad4569406380c600c448583351b7e240209fc335026a00c409f81f50c4e0b7c10086350eae088c11385690655089e345862f0c6218d44dd422395a60b7c313822684030cd409a813f006208f46ff8053040215ac35a413f8062018c19a8c51121500c6121813f026a15cc01882228487088c031813512160cd409f82df059e33b2111c8b9027e04d40218575026a2a74031813f008615dc558413f844604fc09a4223866a08f411182870651059e0218166847b04d419a8ad2827f04fc0b341f5840a2b4a09fc13f026a0cd40fa4223826a0b7c19a830a83eb186c16f8dff04460804569413f826a018c19a890b05be186c0fa8dff022e04fc56941bb83fe0f8c3e34135826a06ec03188b30af222da0ddc56f026a2a7461a8916826b04d40dd8a9d122d06ee031857307f504d62b783350486160454e88b9066a15bc2bf81350b5a06ec0ff823c837716b419a81bb0a9210b47aa823d88ca)) (q (ReplayFast.packedGroup 6 0x20844de861715123d0a075c19d06ee0efc1e983d1135a0c0c6b08499018e10f46b3885109b219ec72786fd02aa101c1a6826f0f350386031805506ee0edc3b784ff2032038403180550ede14fc07e80fb00aa1dbc1bb83b70b562d845b189bd0ac602ac1e984471ad2345430c87be81c3018c02a876f06ee0382074c06300aa1dbc04180f906ee3984070ca43024d034624d8d6680c703440708d651ac6000407483db07c2357c5fd8485091a018a074c8c101a303846b180d107ce357c5b283ef17f6403432e8715050e35847dd8da50abe10646b484430ec503460708a9907b2358c239800107de0f9c5fd8d5f16ca1fa401c900d1b4a0c9432a8d61176e1bcc06840e187d60382073ce6917f503866b1848b1abe2304056c00107ba02b45fd40d5a01a106c1ba8e550ca903461ba8392816b3bf469340af808a018204bc00115dd02566d58bfa81230aec226866e80db407c3584069939e372a030c00100d9017621086b280070fdc03a8001800231cc0708bfb01ca35546b3805d1a4e066c6b180cb00c235440018271051208cc1638d5c80c3066c2208aeb142d000e0008c7301c22fec02d80e51aaa359c02e8d270336358c22080030bfe17d430080cb01722d842e78d0f1aba01ec7e940019ace01746938d6308820354065806108a61c4c34d81b700d232c402e8d27000202dc0b5816f01a101866b1842100c2357a034cd631ace0174693844101aa032c01d817304be357c0308f89012501860008d630176106420e8e051ac101766b38003017602dc05c8b1f01d631cc6aa805d19620184344806904e209d40c98d511a1e06840f5826702e203cc4f5406980c2198c05b80b901762c7c63980e717f600cc0008d6301962b843a380951abe358420c8e0480c302dc05c80bb163e31cc073806917f5017605b80b901762c7c63980e717f600cc0008d67000617d430080d51ac602d45b08b6301f60d8c68781a100ba01840f0830510ae0dcc108820b0a6615241388d5f08422b8437b839480c302dc05c80bb163e31cc03c80e717f600cc0758d551ac6359c22080d5019608cc699898102ca09e432a82a905463a246b48d510e8e025404b8d6080bb03ac6aa80b7017202ec58f8c7301ce2fec06a8d6300a601541198d331abe260413c8f0f15c1000600186011ac6135c000805d1a1e139431f84f100c231cc0b781711a4e32c407380eb1aaa02440298055046634cc14f8d5f04f210844a940918006135c000805d1a1e0184639817119621c640b585ff0bea2d845b18e4680c3000c30084d700ba1394278863f0e3213ac687800102d602d40718d2702da32c407d804d1ff204a418282e113f60b8c206848e80bb00040b58d631ace110400180b7020a05846ae8355034e354402e8c7301c203940718bfb1aaa349c50b869b18410176001800102d6357408280b702c20d546a88d67034e358c22080cb00ba35540748bfb00b601a4827405d800600040b58105016e05841aa8d5100fa35741568d67034e0b0c13a805d17f6039c6938173047632c202ecd631ace110400185ff0bea180406a80cb16c22d8c030805b006641ac51182210466358421083191abd003e08084a30f6d000602e8c73001e02bc000400f8196358c06a8d670882017463982431a4e039c5fd80eb1aaa024412f8d5f0006140c24c800f19c604043db409180661cec39c86571d1226041628090801f359c05d800e84bf10847c487ca8487359c0cd80cb036a359c0cd8d6308821a5439b850480bb358c6b384410196038407280e317f63554693805b0336090c6ae82a7036e1a5439b87750a06017468742439ac6038c69380e51aaa03845fd80d5019602ec67186810d32195c12185d91abe2b3c2af8d688477011c177420587e6316a0a8c1511a1d064e00185ff0bea180405c8b6104e209d42e78d5081af10fc6b040d186ca343a04bc419084226841bc8d5e80d3035432b89a880bb126455040039ac6359c220800301ae35841bf80d118e603840728bfb1aaa0aa4151805d1ad2354438889a10cae025c21482bf1abe08cc03440d19ace000c06b8d611ac6110406a80d10cc6199c32b871500ba3554074820481a3359c00180d71ac20dfc05a819317f603a40738d551a4e0aa41518d691aa226842cc84191bba03443de84f11a6632c47f381df1d09064e06b8d61015e358c22080d50196064c329865d0e6e1c5422984191b4a135c282419381aa26a206bcd630882035406b87110cae064c6aa80e501d208146394193854e357206bc0d51ac6032c229841d083631cc6af80e51aaa0aa40c940039ac6359c220800118e6038407280e317f6355400185d900ba35a46b080ab050e357a001cbfb1a4e358c06a80cb0005017606a8d630196114c20c805c8007016c388870d0cae0064001806680bb36946b18b610bb235a42af83871f76174c1cd40019ac6359c22080d5019602ec03c800119c601740d286650ce61c3437684530832108420e8d5f1ac2369426b8503001f126424d8b1b1ac9000603c8d631ace110406580bb017202d40008d2701ce419c5fd8d5500b6003c06b4193815635a206bc0d51ac6032c38684530bb210846b480ab1abd003e06b8d5c800301e46b18d670882035405c8193093208ec377801900b600040078bfb01d2355412f8d61083a1674202827104f2) (ReplayFast.packedGroup 6 0x358c6b28d61083a019404b8bfa80cb0f84056404b802e358c0698009196200ec0258bfb0126358420e8b89015a198c1ec86570cee398c1bb80650222043c6b380ab08e60384019813107a6132c69986450ae607dc5534093802e017606b80e68097388c00bcd63001232c401d80891abe1f243e58bfb0cc619dc00b83d907b63594025805d0e0204442198473006603b200bcd631abe1f245fd80091962024c6b2801708e60fb40258033099901760048cb101e203cc67187b51a1d005e3e586630cee034c01d805d002e0442049c7cb0cc619dc069847713e6005c02e404b81a60024658803b07da128c6b38ce301c203c433d8e890cea1f2c04981111abe1064239804b1419039e1f2870081c3002465884990946267c67140db97f634cc6aa823306f9035e24c8009196201dc2518d6719c6069452e8dcf0cb226a47118bfa8167002465881730165033e2148b171d322d7203bc3d90002359c06b8077019d035e1ec83790e02035c6d284d709be358c24c80091962110406d82ab19c5036e1ec8009094603d45a1804b076d035e1ec87010932112c00084190852358c63980d308820344671807701e9034603c80091962000407881a516fa2974150867b10123a243de8d26819f2fec1ec87010932002465880351a1e033c20c84291ac603d463980d319c605c40708092819f0efc3808da51eea1c641da8d630ae60dba05ac2bb1aaa036c0d940338066358c1bb83e70e02358404a8f271ad206f41e785c5018e00045b08b630bb2355405a80cf076a15cc54140cf89ee10dc2d782d0816b0ddc0288b811b2a0eda04ac419083a0edc0288c72808f0ddc1f383cf1ace03140de8d6317f62d845b18d6507c20fec24d804719c500ce0198d5f1ac6000c5fd80611ac201ae1f5870080c34034443828680670024658803319c6357c6b2847701a2236a019c033035625940d58d5f1ac62d845b18bfb201a197438a82871ac23eec023c5630ab21e22019c50f1a4e357c6b28009196211dc0048cb1154220f40b68d0e8013018401980e90012357c0238ce301ee358c08280951d762fec035853d18e5025627a8d9d15b1011e6b1804717f6025407c8d0f0012357c5b08b6301ae403422186531ad219e42b6849910a102560048d5f01d23594000809507b20f7c7858bfa812b359c05a8d0f01d23594000849b12c61a0c6e7872b0cb212bc23980e7006601840008b63135231cc7918095064902d600480e90066033c1b18ae516ca02d2067c0e90a26018205ac1250246014c3bb40958b7e04a2004c061001213dc246837707ce3ac2004c055000202546b1800918e6033c1bb805501d200cc030806b083210746b08087089629c46d283e7159e398450483cf12c21d9a035c0e91aca0f844d4865d0e2a0334093400981d2359401980011e460c9421484191ac6358421f80eb17f603641f080b50e221c3c32b86fd1fbe019c0358d3300123bdc1448405015605a2075c0e900c20fa46e88514819f03a46b2800101de03dc07c8ce31a1e06740678c7307ce034409986830e2a02d403b8bfa816b00cc6b18001064a03a46b280d907c202d2067c3e701ee338c07c8d0f033a03bc0748d6501a204cc7318dcf0d3219640678d271ba22fec4d483e11ac503a6019806116c22d8c07483eb01d6357c02a848b06ee39843b78eb101f613dc2d584372026147c41040eb9ac600047348bfb01ae11046b340e980c20004019832509ee3c8c07484c3096e122c10c40e980c20004019832509ee3c8c5b18cff0249035e0198105201a221c3b140b5883210a406b8452806700cc639818315960182019c06100662b2a059c0cd135203a432c4033816a2fec01980eb1abe01540b5806102fa343c0598ce31ee23dd46b180f5026e02b207acd6317f60f842518d64816703d40ce8bfb019a016c03c8d6301fa19e40598133087e12646b083e70e0103f66b18bfb0066033432f86531712024c4d48d6108320f641f083791aca12f438040b3833a19e405986651296053c1af8d5c816b02d403080eb1abe081427c81b10a2903ae0b5800101ce1f246b140e98d36074c0da40ad93520334561406385420322030c0611abe0f9c056406180c635946b180011ace11040308d271cd22fec80684350cba05ac38a81050ec5018600080eb1ace018c6b28d6300c2338c05689631b9e196480683ef17f5018600081ab1cd20182070cb0d10a101865fd80e10395011e023806080c7358c000806301ce03a46af8d2701ba02b41ec900d0cba1c5407e8105024f33d46b3410580021064210832518e503f60748d5f201a196434d8d2701ba05ac3e48c730302343c0ca81b481d30fc405640639ac602b403183f11abd018e0318efd17f5018e031800100b6036480686530cf2038409281cb1ace06ac0d4844119c6343c7658d5d12961dd41af88a081c305ac0c180fc815b018c00080e11abe03a47858bfb015a349c26684991ac6403432986790946338c42880eb9a1e05f43fc40ad81d602b402188a6815b02b40318124815b00040748f0b17f603846af816b1ac602b407ec7c918e502b6056816b000201340c08d0f032a01c45fd80391f2503ae07480e11abe02b46b140e9920a33646b280630f75038602a806316c22d8c3b78377076e10640748d0f01c2398401480ef01f603dc67180eb0a3e)))) (q (q (q (ReplayFast.packedGroup 6 0x10440158e9702c101de2768fb709ce171c2f5846d1b2e11344dc841080df131c261890480d70bfc17e803105b22262034c8850fa2220a033c54f0afd019645f88c707fe22ea031c11f12250186173840a80bb23647e4884680b70534172404b8c0e1d92023c99912ba25440fc896c8013164400440458c1e3862020c5ed06b900ee02184f509863834674403594a6396a019c0311106163c44c40259b66063200cc25906b5005e01280850036021c10985a90b41003e1f381bc80170f846a1400990d621f40f9885a800f2f6c68182391a09000e0d4808e8003001c00083e71abd00060058d65000e0f640048cb100062fec01a80011ac211dc06a8d6280170fac003cd63000235840038d5f000601845fd40078006001c24c804706ee001c24c83cf1e4e06f40058d2716c22d8c00b800f00d2050a00bcd671ac635a421e854f19c6006400b82568033000c5fd80d91ad200046b0807f1aa21e6c1578ddf0e7e16e200bcd6719c606940018bfb01b235a402d80011ac201fc00b86570031005e6b38ce3034a000c5fd80d9001232c401a805b1482357415a845116a6004c1388eaf18e5001e0018bfb00b600046b0807f015635a46b180d9002e001c2518d6719c603840d28e630033378c6ae4007800e358c0018bfb1aca0f844604017800e358c055800317f60fec1f08d6509a61914483400781560ddc001800116c22d8c00c8017037a00cc1e78047000e158c2ac83af09020304063860311e201bc3cd40178032002c6938001001232c45748ccf007631cc6dd80170a8a05ac0b881fb06c2343a01dc009199e006427b800b1a4e2d845b18051085e1dbc0c2800b1a4e2d8c1128f04803300646b180ab1ad2002401d83fb08a2233a01dc0ab06ee333c6df8773079a0ed418187be8033358c05583770002358400483cf199e36fc3b980951505000e04b83ef001232c46af80011ac2358c20d80031aca11dc1ed801914c636cc21940199abe00046b08d63000635941ed80090836325c24b8a648017019c639803b0032016c00540199ace358c06e80011ac2066c03f804100321002020c0411abe02ac6b482a91aaa019c63980411abe01445b08b63055e35447438ba0808300ec0338c731ac600046b08061001500ee6b38d6301ba00046b08445001232c41ec83e71abe01041ba841b00c2114c5fd871107da1bd47cf8d64801736cc5fd40018016349c6b180dd1ace066c0dc803b1abe1a6432b900d00022fea005c00b1ac601ac01d8d5f0096194c806804517f5012e005867901c2359a022c045015e31ca022c04500030004721800a808b011424c807900160024658800117f6033400b81711a1e112c1bf84a31012359c67182a101e206945be84490fee35a2022c06b001500ee005803b00ba31ca01dc00b07e201440008429013e260c1bc8b63076e30bc414400b8012012c639803b008a002c6af842907d2024a005c06502d600ec0058d0f1ace06840048cb101e6012c6398d651ac6105c0314065809631cc01d80450016343c6b280091962000404f84291ac6357c1ed8477096a002465880f30e4a19d44f9816d00c500ee6b383f90076358a031c6e71a4d00460fc84788017359c6b1804b18e635941fc8009196200ec03b80a702fe349c0cd837f01ba06d434c8e631f46338c0d680ff0016357c2148065010e000406480a10821002e06e819b036a1a6433b8695010e0fe40048cb1000227cc005801100ca018c00c40a780ee012c63983f91ac600ec6b2800919622c0c214842b1abe325c23b850d128d01de0258c7307f2358c01d8d6508820024658816b160610642148d5f08ee0f6c03b84530e221c9c25a40779ac635940258c7302d60fe401d8b030852357c1ed80091962010420c8eb70882051c05480a701ba037c6938d5500ee0a1477b8ce31aa234cc24d81d90556192c67b403b97f6036401d40a18b0a0a8402280a1005e09c412d81d5161e354412a89a50169012e02580671a4d012e1fc80ad0096359a056c0971abe112c6b280091962358c00b842102d605c4687807719c6359c069844109360342048cb0b02c501de0d48db701fe3fc42864067801232c40b9801680972fec066803b9aca3584043800919622fec01a80011ac60f8422080670ca6196432e86790df61ca438a8fa308a6338c20c80650096357c23b84af093235046d28fbb0b0a135c2a7855f007635a406482a10b7101966b0844d0baa35a2025cd651ac62fec1f08009196200d403386590e520f9c06b403b801232c40d581ad02a2349a00bc03b1aaa01945fd801701b6015c0048cb1009603cc68780f119c6152403b876104e209d4113407781ea2a8201dc065001232c402580f119c6005c03b827100760f6407a837716a60f3a01dc06517f6005c06d8057001232c402580f31a1e020c0788ce3001603bc6b180d30076000405689a9083a195c6b08a7103be359c6a884410166349c0488d691aba069c0ac40db80ca036c03bcbfb001232c402580f119c603cc68781ad01de005c044876107b203d41bb83d3028a1edc3128d1703122bd2025c017001232c401d804b00ee01945fd80ad13521d8420c865504e219d4088810f08e60bcc06d85490cd1036e13880890002036c5cd823681af1c0424c84b281270de47508da480cb025c00b404b8096005c0048cb10076) (ReplayFast.packedGroup 6 0x2e27980b5068637f409f80c1021605b40058049013a15242bf409d968e127c1318873043609da005c10b0c3202d41a1800b0186027407282930afe037c067810702c9033e59480cf13a5037e7be8b29168d0276005810b0c3237f406f809d1efa2d1c59480b7027a04040a8409d81be05b405a800b01860d0c6fe849f10e604b46fe821b0d0a0db407183fd1b6a007404e809f051a2cda06fc0b50686186408f849f1bfa01a44f1821b06da002c096816d0d0a030c071857f0b5a36e40aa8224818702d4005810b068637f4061849f106a01a406f89e281872d1c73587ae8017186405a8343066a37f400582c3018605a408f849f106a01a407b824902e603c451e86d10d5a091406f8111044505a600580c31bfa2a8c5a9816a818705b46fe857f0b5a0a74061816902fa15fc6fe802903fe04f40628ace82fb15fc2d68ea50b3e148422341698f6209741ac85ff0202068c0b48a3e818702d430c8343023e030c2169038818702d430c811f068615fc2d6829d018607ac56881659af240e2061c57f1b72068c2d684471d49002e00584a70afd002e30c80b5068637f400582490186047c07bc83500d207cc07b86d11e0e278a07bc4131ea1030e6fe80f70c0a37f430c800b01861ec4080835882c714842bf40c3818600a4015816304cd030e09e80c304d612947eb400b816a0d0c19a8dfd02fa1ec41ad816501e203dc085861902a220d4131800b00d10546235802b003a05445a3416582020bc40b2417d8c3202d41a18335023e20d41318069001603c40b9c6a706ad002e0f98bcd05b60b14005809282db37f40b640c19bfa03040b6c22b045a00b40b1c0c707a1027604e8347013d0556594854c81ef0ff41b640c1827e186427980b5068637f407b8075018103de790812507a2117c14740c189e604fc06083bf01ee186405a8343066a37f45a3866d02aa1ec425284eb02d205b40b9817d013e02240b18cdf06da01a411184f7050a0d6c0788ed50da61a440bc814d11ed05f66fe80b502e605a43d883bf09d619b4302817d005200ac08086030afe150474e859e82fb37f41fe857f044a10cc289850082e705cc09e83fd067105ce1a1802b150e0f445a9810482db02dc05d816b842e04f20b4c01d004205964ee813c82c719b41b381ab07fa038c08281cb003a3b8c543809f09ee08920aac4f301ee04fc30c815508d212a20aacdfd016a0cd41a186190182088c0aa83d1062a03142548b0b1d5105561df81550112056618084330a15055603480f11daa1b4c3488b0b02f2053447d821b1121030630c80b5068637f4302861f159e0ddc06080bb018a05543368159027a12a4585845f103204c40828367109209b45948b8113ed056623584a90202314c76f41558382015420440f7827e186427980b5068618140aa8af30d0a056407b8fe882b32bcc5df8cb9196e0f84032415582aa01d603a8073017640c20aac27700c904fe6fe83fb11de223c10d8155027e06f413b415583ea23d20a8ce210a7e124a0a7c1f707220bec36886d30e920c6a0a2cbf517e217645f44143811e0e4446a410f83ee043a0a0c2d9011d04de10d86110a321fec3a287410aa904ce014801d1bda209207bc0f71b7226f208fc45f0951046e05a834300d102d608f862d0c1a36bc6fe811b00861b8c2bc8133016a226c0f8890d16da1d143a08534826736bc483411b823601a2093cca519560f6c654411b823636bc6fe889a823737f45f5811b023d048e1e983d5005a08ba08fcbeb1b5e244208dc0e104360cdc00081159dca0da2088c10d1119043e0f989c4820b30ec118823f0472326a07fcc8d177208e464740d9843618ac00040d39212210c5788892819b033406c80d3175503365f180cd18d103f66328c690836319a07dc3f518b62d1a07cc92718b2249207ac9a301c103ce1c5806481e3228c3e888a481db0cdc070406780ce03ae30284f70b5e26e459b83170ce1019e033886d1ec621c2033c53300cd019661288c91196229c2b98043118a01a4070806510ca037c54e888880cb229c03288c71182135441d804300d2232c03b88bf08fe17042d1889d00b622f2032c0eb1112038403288651192232c4538cdd008601a406f85731189019603280eb953a232a032c889184a16b446480e10c0a161446588c100ee1f940328573061e2312074cd0d07b20822073c23301c321743e8885e816b010c1a180b510bd037e19b83e281bb18cc08a40db9da2080206bc3a7037503463048b9c8193149c15c40b5899236ba059c553190902be1a08938815b117c66784b712e612fc6ed84a881530ac4199408d88be046a045c3ff029a37bc59f8ed503321b4436586d30eb237d436c86911b26136c59281790bba116c22e824f04a20234045858908923912053c1410b5a181c31a8b9d0a9a17c4050c647155d025e08e8580812b36cc579843a81270b140f98afb1e59023e0fb853b19a60bea043ccc30c563332042c38d03ee39fc30e40778fa222dc6b584ed188e01dc0428f0d038a06fc7b181c7158e2b7c06487d10c8e19242e185f31f6e2b947d3801d00560274208850d010e15f41d18c42810f0714268832f0af5021678680c5188e13b40e2808515bd01de2768b2d09c601dc042c44d0c9101de276858d010a01dc12589b8810b13b435e407789da311c03b8b2d09c6)) (q (ReplayFast.packedGroup 6 0x21cc16c81f70bc5003605a834309e6000c2bb8573000e0024005812503ee00345798049024e0192006c4f30006001c05a83430aee15cc004800b024a07dc19a86cd0d56091c2af80ca801707dc19a80fb0016042c3af86cd0abe1aac12382c30289002e22f83cb168e124c1c480570a762fc43a6855f0d5e2fd42ec8246801315dc032800d03ee15cc2bb80b5066a1814004845f0026120c085875f05ae002a009c45f001a07dc1e58335168e0e2429d83cd1b9a1d3416b8b5a801302d419a8dfd03ee002429d874d0daa0bfc77f89e280130e3c75e888d1ffa23942d3800901d6237a004c52710ce0cac2af8cda800f000c2bb80b5066a37f41fd811b000e00240fb888f05b20bdc04286d1119e1d2429d8389071e325c46d4009800615cc47640079bfa02d419a80030ae6046c08580070712223c0a088ec800f02d427980030ae61d7c2bb8c5b0216046c1fd83351bfa0024003888f11da0b64005c08f07be0f746a640098006046c2b981f711d9001e5f98bed07b62fc2001c00b0af202d400183431bfa01a444788ef026e23b2001c00b09e6000c04e80151bfa02d400586190006117c279809d07ce3ca407b863f0686070411583ef0af21d7c23983d900260d9c2f3889f053e12c400487230e52001c33c865910a22f3c4d48c4a802b02d41a181c11e421864040804d0811004e0058003153202d46fe84f3013a0f9c5b283431e420f1420781c104560fbc2bc875f08e60f6400a801300323494690842101f9006601b801900d2211441b81371085004e05a834309e6002c1ec8579000637f454c809d07de0f9c0e0822b16ca3c841e2840f002a1d7c22f8473002600dc00c80f9125224f409b893e806f31ac5d68c6d18de00e406a40198b2a05bc5ed8d0b02060354684401396ee34740668d2519f634846918c61087e00fc1ba87eb1a3e0e4c359814900261bc200ac473002a01a40fb88d2802b16dc11a8037002a006472e86c4803334a4631841f1a5500566b88c831ae5004e02f8fcc8007002c1f780b51bfa00643d8801500060d0c27981250182002c2bc86190c0a19b47d28013041a04145518311027a00a400e802b01de11ac0808b1d0c06031429880910b0a076c02c82151e3a09b202ccbb9046a322a009c605016a37f430c801901820d0c27981250cda3e943d880150006002c2bc833506da1f4402c80131dee0c4406280a900d103166468cad069e03c2054c0a912220b6c10d8791142502a60548a3080b3016407840a984361cc44f74059816a0d0c03480b5068604946fe857906da09c430286190cda3e943d883d9066a3b5436886ad00b207dc05480db1dc6191c09e80c51b4e034a06dc00517261d82069c1f71daa1b4416d87970e920b2c0d78e1b0642145c61e8ab281530cd406f40598f6204940694019802a37f405a8003068613cc09280c1001615e41ec8335003201a40788ed505b61b443a486ad00b209c4054800501b60f9c07189091126086c5df8cb5146632da071c00503ee037c672814f16da238a06fc247019f0b0c1b640a9816a0d0c09280a91dee0db2054c089016a0d0c03483351daa1b4c3488dfd01523b940098311158e21240bc834f195a02465e08235193901661ec820d00122ef46558c95190e065c259869d184100661f7800a802b002c1f784f3001603040018dfd016a0d0c2bc812506ce186419a86050cda005410681051f66363c3e2822b045a380c1c0801f03d2031c56b84671e0a2e440f78e11059a3c140d88125077a0c04491899b135637bc4df401589e6000c6fe80b50686002c2bc80c1024a0d9c00a8fa7012200641ec8335015207c476880ff00b200140678c89185a2efa067c21b00d20bfc368874916da27bc5b6892b029a281c6de8a128187032c5e140599bfa02d41a1812506ce02a43368335052a0c2c59b87d10186016442440cb979617645e440c38fa22792054c1051b1e08ac11680db068e007c71c409187fa094c00a40198c3200643eb405983e220041864019816a0d0c0d8833508ce1f44422806901e237bc54f401580523b8c1158104800702d41a184f3024a030400585790c320cd46fe8605000601641f383c3078a030c7a080a902660ff4065809100320d6458f82d7002a35041808a7313c2050c53f40cb835204741ac40c3816a0d0c092805907860f9c1f785790c3237f43028f4101520db4099810701bd016605a8579068608346fe80c3024a0f647a0805906b2032c1ab40599e8202d42bc8343041a04946fe80c30c32181402c80cf06b5000e6fe80b501860d0c27981250182002c2bc86190c0a038c08d8f410152000c1f783e70786041409980df81be09740098528800702a431a85790c3202d41a183351bfa18141f3810706da0444300846700060d62088c68703e23714238821105ae013c17d80150da235043a4830116da2a0414b8a00820f22d41ab835b0c0203de3d887d681c702d42bc8343041a37f4061861907b218147a080e300b20d64065c7b10ad6032c1f78104819702d41a1820d06ce004c5a982b71cbe41440658009190e2ef464a8197180e3e4202cc5ff05da0fbc1f383c3020a2094009805881c737f406fc35b06ae033e3d8811c8187363c3e283568183002c2bc84f3016a0d0c6fe810b01822d1c24f88731a1a04dc08d40c187ce002a04ec3e7168d) (ReplayFast.packedGroup 6 0x39c200ac00d002604aa005c01508be189c4bc83a709721fa400583310951002e1d387e9183625e454c800d00261f4c292845f009616b4005862704520184247401588be001c3138015074e1f1c0504015801a004c3e985230a4a001c313832d0272005410383b2802b006c4b34013807a18cc00580b2800f002c0098007075a00543198ea6802b001c2d68013097600343e98543183e161a003c00b07762cac006845f0c12189c00984bb002a383c7be8017000e0dec49c80051fb202fc4eb81ed06ae1f4c28b810b071200c403488a11daa1b446788a54800f001c090401789762dca00ac01309760034005862708be182431f863909f613f4277848d0fa60dec00b852b0aee00541678492802f14c4238801f0ea100563138014802712ec006800b0c4e117c7948f7b0f662d1c5b2863f0c722dcc49c87d30382078c24780130ca200562ad80608027189c025822900c100362ff82df05d60034009880b002a3dec25d8121168d0056009800d0b5a367400a8615155d0056009800d0bfe202c17582df08be048424a8a9d0645004e00a800d05d60ba417382df0016005c2c184b917a61fa40098120802f005400682eb05d20b9c16f800b08be12ec0098e25168d005600682eb05d20b9c16f800b09f616bc21c80171d2600bc090837f1369003601182e905d60034040801c801b008c00682eb05ce0b7c005845f002a12dc8198ccf0c461fd4090401580460ba41758015003b0ddc01740158052002c16f82e705d20bac00a80270046003455a8771024200747c6402985d20b9c00585ad0a92339a013c45f09f616bc0229025203e339a00ac6090bf6121c01184b909760034245819105d20bac53882e70016117c2f480150c820ba416f8780802b339c2d780148047003417582e905ce17fc005845f101625cc00b80550752014416780130c7e12ec0c883c10bd200561b785cb1299003654e800b05ce0ba40068015002f117c2d780990582014c6734015801a25cc00582e705d2004c25d8aae8027117c707863f09fa0b3c5a38931091d003617582e905be17ec542800d005e004c25b8ccf1b3a13d42488f21073e1adc0e28eac80270ba400685fb150a004c00a85ad039a02342328eac802b004c2fd8ad50399004e2fd8a8505d20b9c16f800b0026005456a8ad7149208441c24015801a0ba4175802f05be18fc00a81211259005600980af001a0ba404685828027003417585fb185e0ba405780150aae025a006c5fb017a004c00685ad185e387414d400d8026003405782e905be007400b8582803b18fc1088c1e802f0f9c7734013804e17ec54282eb05be333c6ce84f5044a3c540098cfd0241004e17582df0bf6189c22f860900da02fa006c1d1039d002e00b800d05d616a400580130c622b540904017802616a402a804d1f6225cc00b84bb000a22c200bc013001a16a42ff8d9b002e0f242be4017801a17fc00b80211b4a16a4351859a802716a47f9800d002617fc22f82c10b5236942cd80ab0b5200342ff845f00260b046d2859b00421fdc5a340178b523fca009c00d05d20bac2d48013183e00bc1bb8016803336cc2678070802f003417482eb0b52004c60f802f003a162c70f84bb0295005609d831f0675004e00682eb05d217fc00586090026005400b8109003200761cb8bd2802f404400b4019801a0ba466780191c3e12ec55786271cfa160200cc00d05d20bac0058631073e084200ac5a908be13f47f2818f14e20a242d04013801a0bac17482e708be020c01780132066155c25c837716aa3f9455b4013801a0bac17385a90c622b540b0400d801a12ec25c8012801b003431887d30a5a148429782d5001616a45a380150272272460f802f0752058a00ac6311b721f4a009c2d50c6208743e9400d8026189c00586310fa6003429085a908be18240368c1f040601344b9829d0b2e24143228a58802702bc31887d30a420b542be400d827218c43e98db90c1212244dc400b801618c422f896905be061c2e885a9022e0322005c5d1043e3eb4530400787ce00ac00e80230052189c003877f0811001e00e807308d604e4175802b0c4e00c43038007126a0904352804b0ae1001e00e802b004600a4313800716221022003c33f02cd00163e8890717c212fc002800b01c2000c05a83431bfa001c2b983b5024a01a4032800d002a004c4464015895a332475e85c88027233404288e0801b01a4686887303ee204c04288cc800f02d41a18125000a002c070800309320cd46fe8eab0e020f5409181bd07a602ec010809f000e01a403282770436278c0ac4007893e01a403288d5112a238c16c838b095a3642002c3ef0fa2144c002850d09da13d427c86390aee000c24c80b51bfa1814003822b0f8a07a463d86290c05001e05a8dfd00060d9c1a1812501c204142bc800700d1001605a83430a1a13d427c84ed0aee002c00184990a260d9c092863907b218143148579047a1a1c1068ee3203e40bc01782711b4a013c8349039000a0c0467280c2801704bc7b34009816203c2003cd0d10e6001c72b849e800f126422c887b03ad000e070811b000e000c0048573158e2432004cdfd016a000c00385730aee13cc1a183350012002c006826310e60b64049801301d20e3c03388de802713cc0018007001a15cc2bb8dfd016a0d0c004800b066a))) (q (q (ReplayFast.packedGroup 6 0x211c01289130f52003400b890b0a36006c00188f3122e11647b1890f0b6a1be43618f4901e1006e032838d1cde108a00cc415005a00ac01084630bad005e27a85ad01ae089452f85f70d92202c00c400d801a004c47e800911b2002c42380250046244c10780690f4e239c5298017121600cc2d6808b01e2009c367871b1aee0be4648889905ae0e2473a8b710a9a29bc66b89211c75005e473800b041e002446c88470046244c034801b0bc1002e2c688b6801322dc0118913041e01a4005801710de00bc4858157001100be7338916802f044c08c8582801713dc012820f00d2005c00580f10c6a07f4485802f0fc62a140928036805f008c489800b01e218d40fe890b002e083c034886f026a01ac368874901e9002e005801380ee245a005c20f002e004c437800b00d2211c011891311fa053480386df0d2205d2005c8470046244c45b820f00d2239c48b807711fa053480386db0d9e1c6c76a800b0ed5004e00b84f7004a083c03485af002604940178633062e089401c402f908e0094107806911fa053401782250c8200e6485803780362bf2017c7a515f1004e2d78017108e00941d08a851fe61e9447e814d15f219840098018802f211c01280231226083c034810b14a60cbc00b890b005e03c40f2886f0b5e365c5428ff3058223f400c865a805f008c489810b041e294c197890b0a36333c479860909ee1f8c09a85370e8a1d042a8890f1ec6245a012c8b7005e00dc08580250072026c5834039841e00bc01285af006e294c61c8916804b07c41078069004a1d3436a8039004a1d3436a8037116e00bc0f8820f00d218d401d8a5301a20a2c1488b71113231dc77f403b8c6a00943a28df511b200dc085802f116e008c48984f9038a2c1c0c58e53052a051c47e8ad51eae239a012c025121607c40118cef122500de0118913004a242c0f8820f00d23b5c035402f804a083c106402987120e345a588c8804b07c445b8607004a042c01b86d10d961b3c20987070db200ec0788635004e00bc0fe886f0a9600f42de8028807b2364437810b0046083c423805d14a630cc5aa85db00c6109201dc607041e00ec2d689171872408c529403b841e01a41a68023122622dc437824d04f6401c13f82c302e23b34423403783e2083c0348037007303c40198ec8806f00943038547005f18d41078cf312aa13d4529402583e2083c03480250d9e01aa012c20f004a16b4019802701e200bc01e81fc805f003410780690c0e0c5c47e802312261e9c46c808b108e408c48b40278c0e16b418b88fd0e5e008c31a81fd01a2018c47384571eb6245a012c72f0c0e07c40118913116e083c437802501e218d40fe88d9004e255427c81c50a9600a40448ff5170e051c0ad8d9d11fa346c4794029916e071435d80cf0501009e46c886f0d761a3c45b884700ba30cc0bd82c303620db2012c86f0d76008c48981f104f60b1442e4023920a00940138023121616943038631041e07f4320805d18ba13d401a4025804e211c01280f10046242c2d28607041e01a401985a3062e239c02d88fc804f008c013890a804b008c4858025004f13544824025922e008c485820f0b82181c2d28cf3004a017462e803509ea2412012c6310046242c0fe89048047245c7fd820f00d2008c44c82d9121e038401987908047245c45b820f00d200c42dd8153121e03c416d879110b900767b1890e803707dc42e401780de0722006c00d0f1d00562e888b8801b1e74006800509921314021801b038a13e4012801500fe01f44d980170c6a18cc3d5868b0d922eec06e401b8f3a003400284c90086006c03480050992010c255860502ee0c5c3bd8b350f31006e3ce800d000a13143c94015802a005e0bb89c2802b01f43d58ec70d15003600b88230c0e00543ce807b00fe0c5c40a800d0e66006c26e880f08b213d401d88110d3e02b2006c00d105601f43ad81c31e8e20c42d987cc802f0054006882b0f3a2bdc3ae875b0dc2005c3e7801d00361f6c407863501a1005e57b875d0d82005c3e04015802a05da00bc07900fa1932006c01705e605dc01187cf004e18c400687ad0f3a01ec03f80790c820c5c27a88150d1a203a013c07900fa182c31d86090c0e1f54407882300361afc23a4023801a1eb43ce807900fa168c2d4880f00361b7c00e87db04c2008c18b860b00822b9c3ea815f0252043458040238f5a01ec03f8079102a2c8439a8693165e19f43ea401d801a1e7403d807900fa0d3413e83530faa0b7430587d9062e0cf45698fad1bf60da477b828318ad006e00687ad0f3a01ec03f80790d221ccc5978b210faa20543058316802f1f5400ac5d1106100362c6879c801712ac0028032800f01a476a80f080070f9c5e9800b0fd224c41e48d9d0972126400380030afa15043098aae800f2f4c00580071b3a24141a283070981002e25c800708be003400a8017068a13044168f33027a002a00bc8b7002b00343f48a9907922f4c25c849900060b2c192857d03fe029c2cf400d9dce18fc3f48a9917a6001c1e4845f09720a6414f8d8f16060c9419380b71c6e039c1b6800b84ca0d22003c00d0016001c2be400d87920032009c4fb1d89003600580070b05002e009800b002a16b460f800d02720e7c00b400d801a004c3e98db90036121c112401b801600542d68017800e) (ReplayFast.packedGroup 5 0x15cc00988e1000600b40fb81e7002a15cc2bb8035002e004c0058047141e00ac1da8a01024a03cc660400b8006005401681f70ae618d42bb80050956005c16c8cd11b32364436980f30e3e11ec22a800b12b2009c53d400b800600b40fb8dbf0016043c66f8a76801b0034001857300362432006c021002a00b47798003004200542b98577006a00b400284ab002e004c420800d0a76237c019812519420834015802914e9008601a8017002600e4010403d807200d401680132012237a01dc125010d00be011802e806b000c3e8836b038a241a015c4f7005500b600b80688057000c00b8013024a337c016802a802f005c001402b802600d433640138026000a006c3290019004e0098f66804f009c0154039807200c400140398072010c2c68a530fa240e201ac04314a620cc002862b006900e60098002806f0f74032400b89da002a01ac0150d4900360068a1e80670e3403240298f3e149c34385b104c23e6458a85a9006636040f0855d005100ce79a815d06b500a60cf8261005100c62648004805f0054327402d8b5e025200fc01f0ae100ae00f87e28053007c774402789e2002a012c45100c9002e00588ae80470e3c032400b8016000a010c8df100601a200fc6050005007611a800080371f44001401981c2005600680690006005400bc043000a13242e88906802b0054034800d801a1f4419b80311135003619b8312801723fc2e88069000a23fc00588f90ae62a7447d8859112207d407680d88017003400b88dd11fe1744070831d00160e3c29d874d0daa01a447f88691e0e2a74448401781c2003447f85d100d22374457801700620cdc448401780160e3c0fb853b0e961c7c00284ab0f8623fc317864f189223dc41f80f1021613e44fb8c7d160d004e2628004801b22bc00284c511ed002e00188bf115e001426488f680131fc4814837080072414011820f004a0024005801300c6000c437805d001a294c09280a3006a02e405d80a501ca396400f8cbf194e09a41398cbc801b002c004800300ba008c009806311fa23644238913001a005c2ee851d121e15d40328451084a1c0c6fa8d93028e053448b8df101e1005e001886f0046002400980630016211c46c8913002e0e2474f87030e9e245c40b801c802f0034005800900060174011801300c623f446c820f00d23674479891708b2005c5a2806508a21094382872d153a226200bc4f5041e004c004802300160064001805d10de018c01280691ff231b40f9885c801b083c01180090016004c27a80190006017403188d9004a244c48581350a36109c6368ff90051000e01180090026018c47e88d90016)) (q (ReplayFast.packedGroup 4 0x2c24c8017003200d40098125001200340188075178a003c660803719850036009801b1515002e001800b07d60012005c01b11ea038400b8013003600d481c8003000a005c00c8035002604942558087000600d400b8013024a0064002800900ea2f145828619006e330424e8acf0262031c650801f003900260018035005a00240068577007a002c00d80170026049400c8cc3004a004401180151d02246448e802b123500460018577001200f401a80170026049400c8cc3004a002c4be80110056237a008c003002e006401a8013024a15cc016820d0022328200ac003005a0014255802303ba25c2006c003001600242bb801b006a00b400284ab0026079c48f898512de008c16c80191ced002e00180090ae6006c4c94009800615cc00d8035002e004c00484030006004c0048039001615dc00d8035005a005c363802f11bd0026001800d0aee00542b98035002e004c01380291dc6262c7608cc1006e00245e24029806a005c0098e7a804f000c2b98035000a12ac00b80131a921bfc043400d800615dc2b9801b006a00b40f981f7001a009c553802510d600ac46940278006005401a80050956005c009803a801b000c01681f70ae6006c01a80170026100a005c0030ae6006c01a802d002e004c00681f70806000c016800d03ee) (ReplayFast.packedGroup 1 0xd88b900060014315802101c2000c005800d08aa005c00c8009003600d40168005095611ec39086d5000e079c08a8001044635dc44d400d8006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27184 : (runProg 6 (evenMask 217) (s27184,get4 s27184 0) p27184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h12 h56 h64 h76 h84 h94 h95 h99 h104 h111 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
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
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s27184 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4539,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z899,Z5458,Z899,Z899⟩,⟨Z1885,Z6812,Z1885,Z1885⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4795 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5739,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2164,(R Z6996 u104 104),Z2164,Z2164⟩,Z3428⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4883 u12 12) u48 48) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,Z6122,Z1316,Z1316⟩,⟨Z2396,(R Z7302 u104 104),Z2396,Z2396⟩,Z3670⟩,⟨⟨Z683,(R Z5142 u84 84),Z683,Z683⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6512,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z7742,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4679,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R Z5540 u60 60),Z942,Z942⟩,⟨Z1937,Z6857,Z1937,Z1937⟩,(R u121 Z3057 121)⟩,⟨⟨Z296,(R (R (R Z4819 u12 12) u48 48) u76 76),Z296,Z296⟩,⟨Z1129,(R Z5833 u60 60),Z1129,Z1129⟩,⟨(R u99 Z2223 99),Z7085,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3498⟩,⟨⟨(R Z487 u76 76),Z4923,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1375,Z6232,Z1375,Z1375⟩,⟨(R u121 Z2538 121),Z7403,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3715⟩,⟨⟨(R u7 Z720 7),(R Z5207 u63 63),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1749,(R (R Z6680 u104 104) u111 111),Z1749,Z1749⟩,Z2770,(R (R Z4027 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4744 u12 12) u48 48) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z984,(R Z5609 u32 32),Z984,Z984⟩,⟨(R u7 Z1986 7),(R Z6896 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4842 u12 12) u48 48) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z5972,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2276,Z7129,Z2276,Z2276⟩,Z3534⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5010 u60 60),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1427,Z6308,Z1427,Z1427⟩,⟨(R u116 Z2590 116),Z7512,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3757⟩,⟨⟨Z798,(R Z5266 u60 60),Z798,Z798⟩,⟨(R u99 Z1792 99),Z6736,(R u99 Z1792 99),(R u99 Z1792 99)⟩,Z2865,(R (R Z4183 u60 60) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4768 u12 12) u76 76),Z141,Z141⟩,⟨Z1058,(R (R (R Z5652 u32 32) u60 60) u63 63),Z1058,Z1058⟩,⟨(R u121 Z2115 121),Z6932,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3373⟩,⟨⟨(R u71 Z361 71),(R (R Z4862 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1268 121),Z6044,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2339,Z7215,Z2339,Z2339⟩,Z3596⟩,⟨⟨Z646,(R (R Z5081 u48 48) u84 84),Z646,Z646⟩,⟨(R Z1574 u32 32),Z6410,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u116 Z2646 116),Z7591,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3823⟩,⟨⟨(R u65 Z845 65),Z5368,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,Z6771,Z1836,Z1836⟩,(R u57 Z2947 57),(R (R Z4443 u32 32) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4563 u48 48),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z910,Z5484,Z910,Z910⟩,⟨Z1900,Z6818,Z1900,Z1900⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z247,(R (R Z4801 u12 12) u76 76),Z247,Z247⟩,⟨Z1108,(R (R Z5772 u48 48) u60 60),Z1108,Z1108⟩,⟨Z2175,Z7040,Z2175,Z2175⟩,Z3445⟩,⟨⟨Z436,(R (R Z4889 u12 12) u76 76),Z436,Z436⟩,⟨(R Z1336 u94 94),Z6148,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2427 u63 63),Z7314,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3677⟩,⟨⟨(R Z699 u94 94),(R (R Z5170 u60 60) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1712,(R Z6536 u95 95),Z1712,Z1712⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7762 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4707 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5565 u63 63),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1957,(R Z6877 u104 104),Z1957,Z1957⟩,(R u116 Z3106 116)⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4827 u12 12) u32 32) u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1139 7),(R (R Z5845 u48 48) u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2238 u111 111),(R Z7090 u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3505⟩,⟨⟨Z491,Z4955,Z491,Z491⟩,⟨(R Z1388 u95 95),Z6248,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u121 Z2547 121),Z7415,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3729⟩,⟨⟨(R u71 Z733 71),(R Z5222 u32 32),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1753,Z6715,Z1753,Z1753⟩,(R u126 Z2807 126),(R (R (R Z4044 u12 12) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4750 u12 12) u63 63) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R Z5617 u32 32),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6901,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3261 u95 95) u111 111) u128 128)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4847 u12 12) u60 60) u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1210,Z5988,Z1210,Z1210⟩,⟨Z2285,Z7148,Z2285,Z2285⟩,Z3550⟩,⟨⟨Z603,Z5021,Z603,Z603⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6340 u111 111),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u116 Z2602 116),(R Z7526 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3780⟩,⟨⟨(R Z805 u76 76),(R Z5292 u48 48),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u99 Z1799 99),(R Z6743 u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R Z2872 u120 120),Z4215⟩⟩,⟨⟨⟨Z164,(R (R Z4776 u12 12) u76 76),Z164,Z164⟩,⟨Z1072,(R Z5678 u60 60),Z1072,Z1072⟩,⟨(R u121 Z2123 121),(R Z6941 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3382⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4867 u12 12) u63 63) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),Z6056,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2346,Z7251,Z2346,Z2346⟩,Z3610⟩,⟨⟨Z651,(R Z5091 u84 84),Z651,Z651⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z6432 u104 104),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u99 Z2651 99),Z7596,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3835⟩,⟨⟨(R u65 Z853 65),(R Z5407 u63 63),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1848 99),Z6795,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z2951 121),Z4471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4615 u60 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z914 u84 84),(R (R Z5492 u48 48) u60 60),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1920,Z6829,Z1920,Z1920⟩,(R u57 Z3033 57)⟩,⟨⟨Z268,(R (R Z4805 u12 12) u76 76),Z268,Z268⟩,⟨Z1115,(R Z5794 u60 60),Z1115,Z1115⟩,⟨Z2185,Z7058,Z2185,Z2185⟩,Z3456⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4897 u12 12) u63 63) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1340 u94 94),Z6180,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z7324,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3691⟩,⟨⟨(R Z704 u94 94),(R (R Z5181 u60 60) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1729,(R Z6572 u95 95),Z1729,Z1729⟩,Z2746,(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4731 u60 60) u63 63),Z35,Z35⟩,⟨Z971,(R Z5580 u63 63),Z971,Z971⟩,⟨(R Z1971 u104 104),Z6887,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z4831 u12 12) u32 32) u48 48) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R (R Z5862 u60 60) u63 63),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2266 u12 12) u60 60),Z7097,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3517⟩,⟨⟨(R Z514 u12 12),Z4968,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1392 u95 95),Z6264,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2556,Z7490,Z2556,Z2556⟩,Z3738⟩,⟨⟨Z758,(R Z5235 u32 32),Z758,Z758⟩,⟨Z1757,(R Z6722 u95 95),Z1757,Z1757⟩,(R Z2821 u120 120),(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,(R (R Z5630 u32 32) u60 60),Z1041,Z1041⟩,⟨(R u56 Z2042 56),(R Z6912 u104 104),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3326⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4852 u12 12) u48 48) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6008,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2292 u76 76),Z7174,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3568⟩,⟨⟨Z621,(R Z5058 u84 84),Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),Z6360,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2634 u35 35) u52 52),Z7568,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3786⟩,⟨⟨(R Z809 u76 76),Z5321,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6751,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R Z2876 u120 120),(R Z4248 u60 60)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R Z4783 u12 12) u63 63) u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1076,(R Z5704 u63 63),Z1076,Z1076⟩,⟨Z2131,Z6955,Z2131,Z2131⟩,Z3388⟩,⟨⟨(R u1 Z389 1),(R (R Z4872 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1282,(R Z6084 u104 104),Z1282,Z1282⟩,⟨(R u126 Z2382 126),(R (R Z7262 u95 95) u111 111),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3632⟩,⟨⟨Z657,(R (R Z5114 u63 63) u84 84),Z657,Z657⟩,⟨(R (R Z1658 u94 94) u128 128),Z6456,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u99 Z2659 99),Z7608,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3861⟩,⟨⟨Z864,Z5427,Z864,Z864⟩,⟨(R u116 Z1858 116),(R Z6801 u104 104),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z2955 121),(R Z4487 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4645 u63 63),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z919,(R Z5517 u32 32),Z919,Z919⟩,⟨Z1924,(R Z6839 u95 95),Z1924,Z1924⟩,(R u121 Z3047 121)⟩,⟨⟨Z292,(R (R (R Z4811 u12 12) u60 60) u76 76),Z292,Z292⟩,⟨(R Z1124 u94 94),(R Z5819 u48 48),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2189,(R Z7077 u104 104),Z2189,Z2189⟩,Z3471⟩,⟨⟨Z483,(R Z4904 u84 84),Z483,Z483⟩,⟨Z1349,Z6196,Z1349,Z1349⟩,⟨(R u57 Z2509 57),(R Z7334 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨(R u7 Z713 7),Z5193,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1741,(R Z6600 u95 95),Z1741,Z1741⟩,Z2761,(R (R Z4019 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4738 u12 12) u32 32) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R (R Z5597 u32 32) u63 63),Z976,Z976⟩,⟨Z1975,Z6891,Z1975,Z1975⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z4837 u12 12) u32 32) u63 63) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5956,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2270,Z7103,Z2270,Z2270⟩,Z3527⟩,⟨⟨Z535,(R (R Z4990 u32 32) u63 63),Z535,Z535⟩,⟨(R (R Z1416 u32 32) u60 60),Z6292,(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7496 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3752⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),(R (R Z5245 u32 32) u60 60),(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨Z1761,Z6732,Z1761,Z1761⟩,(R Z2851 u63 63),(R Z4167 u84 84)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4760 u12 12) u76 76) u84 84),Z87,Z87⟩,⟨Z1051,(R (R (R Z5637 u32 32) u48 48) u63 63),Z1051,Z1051⟩,⟨(R u57 Z2095 57),Z6922,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3355⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4857 u12 12) u60 60) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),Z6030,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R Z7185 u111 111),Z2310,Z2310⟩,Z3589⟩,⟨⟨Z631,(R (R Z5066 u48 48) u84 84),Z631,Z631⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z6392 u111 111),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z7584,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3806⟩,⟨⟨(R u1 Z817 1),(R Z5344 u32 32),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z6764,Z1818,Z1818⟩,(R u56 Z2888 56),(R Z4363 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4790 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5730 u60 60),Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),Z6978,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R u65 Z418 65),(R (R Z4877 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6108,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u126 Z2390 126),(R Z7278 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3653⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5132 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z6476 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2706 116),Z7691,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3881⟩,⟨⟨Z882,(R Z5433 u32 32),Z882,Z882⟩,⟨Z1871,Z6807,Z1871,Z1871⟩,(R u121 Z2959 121),Z4515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4547 u60 60),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z907,(R Z5462 u60 60),Z907,Z907⟩,⟨Z1893,(R Z6813 u104 104),Z1893,Z1893⟩,(R u121 Z2964 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4797 u12 12) u60 60) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R Z5752 u60 60) u63 63),Z1103,Z1103⟩,⟨Z2166,Z7023,Z2166,Z2166⟩,Z3430⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4885 u12 12) u48 48) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,Z6124,Z1317,Z1317⟩,⟨(R Z2423 u48 48),Z7307,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3671⟩,⟨⟨Z689,(R Z5151 u84 84),Z689,Z689⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6516 u104 104),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z7743 u104 104),(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4687 u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R Z5550 u63 63),Z943,Z943⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6858 u104 104),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z3058 121)⟩,⟨⟨Z297,(R (R (R Z4824 u12 12) u60 60) u76 76),Z297,Z297⟩,⟨(R u7 Z1132 7),(R Z5834 u63 63),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 Z2224 99),(R Z7086 u95 95),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3500⟩,⟨⟨(R Z488 u76 76),Z4926,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1376,Z6236,Z1376,Z1376⟩,⟨(R u121 Z2541 121),Z7405,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3725⟩,⟨⟨(R u7 Z722 7),(R Z5209 u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1750,(R Z6688 u104 104),Z1750,Z1750⟩,Z2771,(R (R Z4032 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4745 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z987,(R Z5613 u32 32),Z987,Z987⟩,⟨(R u7 Z1987 7),Z6897,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u71 Z330 71),(R (R Z4843 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z5976,Z1182,Z1182⟩,⟨Z2279,(R Z7132 u104 104),Z2279,Z2279⟩,Z3545⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5012,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1433,(R Z6316 u95 95),Z1433,Z1433⟩,⟨Z2596,(R Z7517 u104 104),Z2596,Z2596⟩,Z3763⟩,⟨⟨Z799,Z5277,Z799,Z799⟩,⟨(R u99 Z1793 99),Z6737,(R u99 Z1793 99),(R u99 Z1793 99)⟩,Z2866,(R Z4203 u32 32)⟩⟩,⟨⟨⟨Z160,(R (R (R Z4771 u12 12) u32 32) u76 76),Z160,Z160⟩,⟨Z1064,Z5653,Z1064,Z1064⟩,⟨(R u121 Z2117 121),Z6933,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3375⟩,⟨⟨(R u71 Z362 71),(R (R Z4863 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1270 121),Z6048,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2342 u111 111),Z7217,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3606⟩,⟨⟨Z647,(R (R Z5087 u63 63) u84 84),Z647,Z647⟩,⟨(R (R Z1577 u32 32) u63 63),Z6412,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u116 (R u99 Z2647 99) 116),(R Z7592 u104 104),(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3824⟩,⟨⟨(R u65 Z847 65),(R Z5397 u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z6788 u104 104),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4447 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4567,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z911 u84 84),(R Z5486 u60 60),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1903,Z6819,Z1903,Z1903⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z262,(R (R Z4802 u12 12) u76 76),Z262,Z262⟩,⟨Z1109,(R (R Z5773 u48 48) u63 63),Z1109,Z1109⟩,⟨Z2177,Z7054,Z2177,Z2177⟩,Z3446⟩,⟨⟨Z440,(R (R (R Z4892 u12 12) u60 60) u76 76),Z440,Z440⟩,⟨(R Z1337 u94 94),Z6168,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2493,(R Z7315 u104 104),Z2493,Z2493⟩,Z3679⟩,⟨⟨(R Z701 u94 94),(R (R Z5172 u48 48) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1723,Z6548,Z1723,Z1723⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7771 u95 95) u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4715 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5570 u48 48) u60 60),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1959,Z6884,Z1959,Z1959⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4828 u12 12) u32 32) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R (R Z5846 u48 48) u63 63),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2242,Z7091,Z2242,Z2242⟩,Z3509⟩,⟨⟨(R Z492 u76 76),Z4960,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1389 u95 95),Z6252,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u121 Z2548 121),Z7417,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3732⟩,⟨⟨(R u71 Z736 71),Z5224,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1754,Z6716,Z1754,Z1754⟩,(R u126 Z2815 126),Z4083⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,(R (R Z5623 u32 32) u60 60),Z1027,Z1027⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6903,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3317⟩,⟨⟨Z334,(R (R (R Z4848 u12 12) u63 63) u76 76),Z334,Z334⟩,⟨Z1222,Z5992,Z1222,Z1222⟩,⟨Z2289,(R Z7158 u104 104),Z2289,Z2289⟩,Z3563⟩,⟨⟨Z606,(R Z5035 u63 63),Z606,Z606⟩,⟨(R (R Z1446 u76 76) u84 84),Z6348,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2605,(R Z7541 u104 104),Z2605,Z2605⟩,Z3782⟩,⟨⟨(R Z806 u76 76),(R (R Z5297 u48 48) u63 63),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u99 Z1805 99),Z6747,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R Z2873 u120 120),Z4231⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4778 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1073,(R Z5679 u63 63),Z1073,Z1073⟩,⟨(R u121 Z2125 121),Z6951,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3384⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4869 u12 12) u48 48) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),Z6060,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2347 u111 111),(R Z7252 u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3611⟩,⟨⟨Z652,(R Z5094 u84 84),Z652,Z652⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z6440 u111 111),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u99 Z2655 99),(R Z7599 u95 95),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3837⟩,⟨⟨(R u65 Z854 65),(R Z5418 u32 32),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6796,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,(R u121 Z2952 121),Z4475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4635,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,(R Z5498 u63 63),Z915,Z915⟩,⟨Z1921,Z6833,Z1921,Z1921⟩,(R u57 Z3034 57)⟩,⟨⟨Z269,(R (R Z4807 u12 12) u76 76),Z269,Z269⟩,⟨Z1118,(R Z5795 u63 63),Z1118,Z1118⟩,⟨Z2186,(R Z7063 u104 104),Z2186,Z2186⟩,Z3458⟩,⟨⟨Z472,(R (R (R Z4899 u12 12) u60 60) u76 76),Z472,Z472⟩,⟨Z1341,Z6184,Z1341,Z1341⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z7328,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3692⟩,⟨⟨Z705,(R (R Z5182 u63 63) u84 84),Z705,Z705⟩,⟨Z1734,(R Z6580 u95 95),Z1734,Z1734⟩,Z2755,(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z972,(R Z5583 u63 63),Z972,Z972⟩,⟨(R Z1972 u104 104),Z6888,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4832 u12 12) u32 32) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5865 u63 63),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),(R Z7098 u95 95),(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,Z3519⟩,⟨⟨(R Z515 u12 12),Z4971,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1393 u95 95),Z6272,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2560,Z7491,Z2560,Z2560⟩,Z3739⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5237 u32 32),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1758,Z6723,Z1758,Z1758⟩,Z2825,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4755 u12 12) u32 32) u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R (R Z5631 u32 32) u63 63),Z1044,Z1044⟩,⟨(R Z2052 u48 48),Z6918,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3351⟩,⟨⟨(R u7 Z338 7),(R (R Z4853 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6012 u104 104),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2293 u76 76),Z7175,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3569⟩,⟨⟨Z623,(R Z5062 u84 84),Z623,Z623⟩,⟨(R (R Z1472 u30 30) u61 61),Z6364,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2635 u52 52),(R Z7569 u95 95),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3801⟩,⟨⟨(R Z810 u76 76),(R Z5339 u63 63),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6752,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,Z2877,(R Z4251 u63 63)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4784 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1077,Z5712,Z1077,Z1077⟩,⟨Z2136,Z6961,Z2136,Z2136⟩,Z3390⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4874 u12 12) u60 60) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R Z6092 u111 111),Z1288,Z1288⟩,⟨(R u126 Z2384 126),(R Z7264 u95 95),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3633⟩,⟨⟨Z663,(R (R Z5119 u32 32) u84 84),Z663,Z663⟩,⟨Z1659,(R Z6460 u95 95),Z1659,Z1659⟩,⟨(R u116 Z2694 116),(R Z7623 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3866⟩,⟨⟨Z875,(R Z5430 u63 63),Z875,Z875⟩,⟨Z1859,Z6802,Z1859,Z1859⟩,(R u121 Z2956 121),Z4491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4651 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5520 u32 32) u63 63),Z926,Z926⟩,⟨Z1925,Z6842,Z1925,Z1925⟩,(R u121 Z3048 121)⟩,⟨⟨Z293,(R (R (R Z4812 u12 12) u63 63) u76 76),Z293,Z293⟩,⟨(R Z1126 u94 94),(R (R Z5821 u48 48) u60 60),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,Z7082,Z2196,Z2196⟩,Z3472⟩,⟨⟨Z484,(R Z4910 u84 84),Z484,Z484⟩,⟨Z1358,(R Z6200 u95 95),Z1358,Z1358⟩,⟨(R u57 Z2512 57),(R (R Z7367 u95 95) u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩,⟨⟨(R u7 Z714 7),Z5197,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,(R Z6656 u104 104),Z1743,Z1743⟩,Z2766,(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4739 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z978,(R (R Z5601 u32 32) u48 48),Z978,Z978⟩,⟨(R Z1976 u104 104),(R Z6892 u95 95),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z4838 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z5960,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2271,Z7107,Z2271,Z2271⟩,Z3530⟩,⟨⟨Z538,(R Z5001 u63 63),Z538,Z538⟩,⟨(R (R (R Z1419 u12 12) u32 32) u60 60),Z6296,(R (R (R Z1419 u12 12) u32 32) u60 60),(R (R (R Z1419 u12 12) u32 32) u60 60)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7497,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3753⟩,⟨⟨Z787,(R (R Z5246 u32 32) u63 63),Z787,Z787⟩,⟨Z1762,Z6733,Z1762,Z1762⟩,Z2862,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,(R (R Z5645 u32 32) u60 60),Z1053,Z1053⟩,⟨(R u57 Z2100 57),(R Z6923 u95 95),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3357⟩,⟨⟨(R u7 Z342 7),(R (R Z4859 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z6032,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7202,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3593⟩,⟨⟨Z635,(R (R Z5072 u63 63) u84 84),Z635,Z635⟩,⟨(R (R Z1497 u94 94) u95 95),Z6400,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u116 Z2643 116),Z7587,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3808⟩,⟨⟨(R u1 Z823 1),(R Z5348 u32 32),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,Z6765,Z1829,Z1829⟩,(R u64 (R u56 Z2898 56) 64),(R Z4415 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4791 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5732 u48 48),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6988,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R u65 Z421 65),(R (R Z4878 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u58 58),Z6112,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u126 Z2391 126),Z7293,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3661⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5137 u63 63) u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z6484 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u116 Z2713 116) u120 120),Z7696,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨Z888,(R Z5435 u32 32),Z888,Z888⟩,⟨Z1876,Z6808,Z1876,Z1876⟩,(R u121 Z2960 121),Z4523⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4548 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,(R Z5479 u60 60),Z908,Z908⟩,⟨Z1894,Z6814,Z1894,Z1894⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4798 u12 12) u63 63) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5759 u60 60),Z1105,Z1105⟩,⟨Z2171,Z7037,Z2171,Z2171⟩,Z3441⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4887 u12 12) u48 48) u60 60) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z6132,Z1322,Z1322⟩,⟨(R (R Z2425 u48 48) u63 63),Z7309,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3674⟩,⟨⟨Z693,(R (R Z5156 u63 63) u84 84),Z693,Z693⟩,⟨(R u65 Z1703 65),(R Z6524 u111 111),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2719,(R Z7754 u104 104),Z2719,Z2719⟩,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4691 u63 63),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R Z5559 u48 48),Z958,Z958⟩,⟨(R (R Z1948 u46 46) u54 54),Z6862,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z3059 121)⟩,⟨⟨Z298,(R (R (R Z4825 u12 12) u63 63) u76 76),Z298,Z298⟩,⟨(R u7 Z1135 7),(R (R Z5841 u48 48) u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 Z2230 99),Z7087,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3501⟩,⟨⟨(R Z489 u76 76),Z4940,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1381,Z6240,Z1381,Z1381⟩,⟨(R u121 Z2542 121),(R Z7406 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3726⟩,⟨⟨(R u7 Z723 7),Z5214,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1751,(R Z6708 u111 111),Z1751,Z1751⟩,(R u126 Z2803 126),(R (R Z4035 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4746 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z992 u52 52),(R (R Z5615 u32 32) u60 60),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u7 Z1992 7),(R Z6898 u111 111),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u71 Z331 71),(R (R Z4844 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1195 56),Z5980,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2280,Z7146,Z2280,Z2280⟩,Z3547⟩,⟨⟨(R Z545 u67 67),Z5013,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6328,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u116 Z2598 116),Z7518,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3775⟩,⟨⟨Z800,Z5279,Z800,Z800⟩,⟨(R u99 Z1796 99),Z6738,(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2868,Z4207⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4772 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1067,(R Z5656 u48 48),Z1067,Z1067⟩,⟨(R u121 Z2119 121),Z6938,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3376⟩,⟨⟨(R u71 Z363 71),(R (R Z4864 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),Z6052,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2344 u111 111),Z7221,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3608⟩,⟨⟨Z649,(R Z5088 u84 84),Z649,Z649⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z6416 u95 95),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u116 Z2648 116),Z7593,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3830⟩,⟨⟨(R u65 Z849 65),(R (R Z5402 u48 48) u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1846 99),Z6793,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u121 Z2949 121),(R (R Z4463 u32 32) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4575,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z912 u84 84),(R Z5487 u63 63),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1914,Z6821,Z1914,Z1914⟩,Z3018⟩,⟨⟨Z265,(R (R Z4803 u12 12) u76 76),Z265,Z265⟩,⟨Z1112,(R Z5778 u63 63),Z1112,Z1112⟩,⟨Z2180,Z7055,Z2180,Z2180⟩,Z3451⟩,⟨⟨Z459,(R (R (R Z4893 u12 12) u63 63) u76 76),Z459,Z459⟩,⟨Z1338,Z6172,Z1338,Z1338⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z7320,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3689⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5176 u48 48) u60 60) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1724,Z6556,Z1724,Z1724⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7808 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4716 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5571 u48 48) u63 63),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1968,Z6885,Z1968,Z1968⟩,(R Z3120 u128 128)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4829 u12 12) u32 32) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R (R Z5849 u48 48) u63 63),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2244,Z7095,Z2244,Z2244⟩,Z3512⟩,⟨⟨Z493,Z4962,Z493,Z493⟩,⟨(R Z1390 u95 95),Z6256,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u121 Z2550 121),(R Z7418 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3733⟩,⟨⟨(R u71 Z742 71),Z5227,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,Z6717,Z1755,Z1755⟩,(R u126 Z2816 126),(R Z4115 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R (R Z5625 u32 32) u48 48),Z1032,Z1032⟩,⟨(R u71 Z2019 71),Z6909,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3318⟩,⟨⟨(R u7 Z335 7),(R (R Z4849 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),(R Z5996 u95 95),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2290 u76 76),(R Z7163 u104 104),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3564⟩,⟨⟨Z609,(R (R Z5040 u48 48) u60 60),Z609,Z609⟩,⟨Z1447,Z6352,Z1447,Z1447⟩,⟨Z2611,(R Z7557 u104 104),Z2611,Z2611⟩,Z3783⟩,⟨⟨(R Z807 u76 76),(R Z5301 u60 60),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u99 Z1808 99),Z6748,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R Z2874 u120 120),Z4239⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4779 u12 12) u76 76),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1074,(R (R Z5691 u48 48) u60 60),Z1074,Z1074⟩,⟨(R u121 Z2126 121),Z6953,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385⟩,⟨⟨(R Z386 u104 104),(R (R Z4870 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1279 121),(R Z6068 u95 95),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2377 126),Z7256,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3613⟩,⟨⟨Z653,(R Z5096 u84 84),Z653,Z653⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z6448,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u99 Z2656 99),(R Z7604 u95 95),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3839⟩,⟨⟨(R u65 Z856 65),Z5423,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1853 99),Z6798,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u121 Z2953 121),Z4477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4643 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z916 u84 84),(R Z5501 u60 60),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1922,Z6835,Z1922,Z1922⟩,(R u121 Z3045 121)⟩,⟨⟨Z270,(R (R Z4808 u12 12) u76 76),Z270,Z270⟩,⟨Z1121,(R (R Z5800 u48 48) u60 60),Z1121,Z1121⟩,⟨Z2187,Z7068,Z2187,Z2187⟩,Z3469⟩,⟨⟨Z473,(R (R (R Z4900 u12 12) u63 63) u76 76),Z473,Z473⟩,⟨Z1346,Z6188,Z1346,Z1346⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7329 u111 111),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3696⟩,⟨⟨(R u7 Z707 7),(R (R Z5189 u63 63) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1735,(R (R Z6584 u95 95) u104 104),Z1735,Z1735⟩,Z2757,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4734 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R Z5589 u32 32),Z973,Z973⟩,⟨(R Z1973 u104 104),Z6889,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4834 u12 12) u32 32) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R Z5868 u60 60) u63 63),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),Z7099,(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,Z3522⟩,⟨⟨(R Z518 u12 12),(R Z4978 u63 63),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1394,(R Z6276 u104 104),Z1394,Z1394⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7492 u95 95),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3741⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5239 u32 32),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1759,Z6725,Z1759,Z1759⟩,(R u56 Z2826 56),(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R (R Z5632 u32 32) u48 48),Z1046,Z1046⟩,⟨(R u57 Z2086 57),Z6919,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3352⟩,⟨⟨(R u7 Z339 7),(R (R Z4854 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6020 u111 111),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2294 u76 76),Z7176,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3570⟩,⟨⟨Z625,(R Z5063 u84 84),Z625,Z625⟩,⟨Z1490,(R Z6368 u95 95),Z1490,Z1490⟩,⟨(R (R Z2637 u35 35) u52 52),Z7578,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3803⟩,⟨⟨Z811,(R Z5340 u32 32),Z811,Z811⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6758,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u64 (R u56 Z2886 56) 64),(R Z4307 u60 60)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4787 u12 12) u76 76),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1079,Z5713,Z1079,Z1079⟩,⟨Z2145,Z6963,Z2145,Z2145⟩,Z3413⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4875 u12 12) u63 63) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,Z6100,Z1302,Z1302⟩,⟨(R u126 Z2386 126),Z7266,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3635⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5127 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z6464,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2695 116),Z7633,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3868⟩,⟨⟨Z877,(R Z5431 u32 32),Z877,Z877⟩,⟨(R u116 Z1860 116),Z6805,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2957 121),Z4499⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4659 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R Z5531 u63 63),Z938,Z938⟩,⟨Z1928,(R Z6843 u104 104),Z1928,Z1928⟩,(R u121 Z3055 121)⟩,⟨⟨Z294,(R (R Z4814 u12 12) u76 76),Z294,Z294⟩,⟨(R Z1127 u94 94),(R (R Z5822 u48 48) u63 63),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u99 Z2217 99),Z7083,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3475⟩,⟨⟨Z485,(R (R Z4914 u48 48) u84 84),Z485,Z485⟩,⟨Z1369,Z6212,Z1369,Z1369⟩,⟨(R u57 Z2518 57),Z7398,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3712⟩,⟨⟨(R u7 Z716 7),Z5200,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,(R Z6664 u111 111),Z1744,Z1744⟩,Z2767,(R (R (R Z4023 u12 12) u48 48) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4741 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z981,(R (R Z5606 u32 32) u60 60),Z981,Z981⟩,⟨Z1977,Z6893,Z1977,Z1977⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z4839 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5964,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2273,Z7112,Z2273,Z2273⟩,Z3531⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5006,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1421,Z6300,Z1421,Z1421⟩,⟨(R u116 Z2587 116),Z7500,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3754⟩,⟨⟨Z788,Z5250,Z788,Z788⟩,⟨Z1763,Z6734,Z1763,Z1763⟩,Z2863,(R Z4175 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z4766 u12 12) u60 60) u76 76) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R (R Z5648 u32 32) u60 60),Z1054,Z1054⟩,⟨(R u57 Z2102 57),Z6926,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3359⟩,⟨⟨(R u7 Z343 7),(R (R Z4860 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),Z6036,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7205,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3594⟩,⟨⟨Z641,(R Z5073 u84 84),Z641,Z641⟩,⟨(R Z1498 u94 94),Z6404,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u116 Z2644 116),(R Z7588 u95 95),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3809⟩,⟨⟨(R u65 Z840 65),(R (R Z5350 u32 32) u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,Z6766,Z1831,Z1831⟩,(R u57 Z2945 57),(R Z4423 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4793 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5736 u48 48) u60 60),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6993,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3425⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4881 u12 12) u60 60) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6114,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2393 126),Z7294,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3663⟩,⟨⟨Z679,(R Z5138 u84 84),Z679,Z679⟩,⟨(R u65 Z1695 65),Z6492,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z7735 u95 95),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z895,(R (R Z5441 u32 32) u60 60),Z895,Z895⟩,⟨Z1877,(R Z6809 u95 95),Z1877,Z1877⟩,(R u121 Z2961 121),(R Z4527 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4551 u63 63),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,Z5482,Z909,Z909⟩,⟨Z1895,Z6817,Z1895,Z1895⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4799 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,(R Z5766 u60 60),Z1106,Z1106⟩,⟨Z2173,Z7039,Z2173,Z2173⟩,Z3443⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4888 u12 12) u48 48) u63 63) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,(R Z6136 u95 95),Z1328,Z1328⟩,⟨(R (R Z2426 u48 48) u63 63),Z7312,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3675⟩,⟨⟨Z696,(R (R Z5164 u63 63) u84 84),Z696,Z696⟩,⟨(R u65 Z1704 65),Z6532,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R (R Z7760 u104 104) u111 111),Z2735,Z2735⟩,(R (R Z3987 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4703 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z5562,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6869 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4826 u12 12) u32 32) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R (R Z5842 u48 48) u63 63),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u99 Z2235 99),Z7089,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3503⟩,⟨⟨(R Z490 u76 76),Z4941,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1387,Z6244,Z1387,Z1387⟩,⟨(R u121 Z2544 121),Z7413,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3727⟩,⟨⟨(R u7 Z725 7),Z5216,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1752,Z6713,Z1752,Z1752⟩,(R u126 Z2806 126),(R (R (R Z4041 u12 12) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4749 u12 12) u60 60) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z996 u52 52),(R (R Z5616 u32 32) u63 63),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u7 Z1993 7),Z6900,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3260 u95 95) u111 111) u128 128)⟩,⟨⟨(R u71 Z332 71),(R (R Z4845 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u32 32),Z5984,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2282,(R Z7147 u104 104),Z2282,Z2282⟩,Z3548⟩,⟨⟨Z599,(R Z5014 u48 48),Z599,Z599⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z6332 u104 104),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u116 Z2599 116),(R Z7522 u95 95),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3778⟩,⟨⟨Z804,(R Z5290 u60 60),Z804,Z804⟩,⟨(R u99 Z1797 99),(R Z6739 u95 95),(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2869,Z4211⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4774 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1070,Z5672,Z1070,Z1070⟩,⟨(R u121 Z2121 121),Z6940,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3380⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4866 u12 12) u60 60) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1274 121),Z6054,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2345 u111 111),Z7226,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3609⟩,⟨⟨Z650,(R (R Z5089 u32 32) u84 84),Z650,Z650⟩,⟨Z1649,Z6428,Z1649,Z1649⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z7594 u111 111),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3833⟩,⟨⟨(R u65 Z851 65),(R Z5406 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6794,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,(R u121 Z2950 121),(R (R Z4467 u32 32) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4583 u60 60),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z913 u84 84),(R Z5488 u48 48),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1919,(R Z6824 u104 104),Z1919,Z1919⟩,(R u57 Z3032 57)⟩,⟨⟨Z267,(R (R Z4804 u12 12) u76 76),Z267,Z267⟩,⟨Z1114,(R Z5785 u63 63),Z1114,Z1114⟩,⟨Z2183,Z7057,Z2183,Z2183⟩,Z3454⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4896 u12 12) u60 60) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1339 u94 94),Z6176,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2503 u111 111) u128 128),Z7322,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3690⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5177 u48 48) u63 63) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,Z6568,Z1726,Z1726⟩,(R (R Z2744 u54 54) u61 61),(R (R (R Z3999 u12 12) u32 32) u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4720 u63 63),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z969 u67 67),(R Z5576 u63 63),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1969,Z6886,Z1969,Z1969⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4830 u12 12) u32 32) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5852 u48 48) u60 60) u63 63),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2264 u12 12) u48 48),Z7096,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3515⟩,⟨⟨Z512,(R Z4964 u60 60),Z512,Z512⟩,⟨Z1391,(R Z6260 u95 95),Z1391,Z1391⟩,⟨(R u121 Z2551 121),Z7489,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3737⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R Z5234 u63 63),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨Z1756,Z6718,Z1756,Z1756⟩,(R u126 Z2818 126),(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,(R Z5628 u32 32),Z1038,Z1038⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6911,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3319⟩,⟨⟨(R u7 Z336 7),(R (R Z4850 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6000,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2291 u76 76),Z7173,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3566⟩,⟨⟨Z620,(R Z5046 u63 63),Z620,Z620⟩,⟨Z1461,Z6356,Z1461,Z1461⟩,⟨Z2613,Z7567,Z2613,Z2613⟩,Z3784⟩,⟨⟨Z808,(R Z5309 u63 63),Z808,Z808⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6750,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R Z2875 u120 120),(R Z4247 u60 60)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R (R Z4782 u12 12) u60 60) u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1075,(R Z5701 u63 63),Z1075,Z1075⟩,⟨(R u121 Z2128 121),(R Z6954 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩,⟨⟨Z387,(R (R Z4871 u12 12) u76 76),Z387,Z387⟩,⟨(R u121 Z1280 121),Z6080,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2380 126),(R Z7259 u95 95),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3620⟩,⟨⟨Z654,(R (R Z5101 u63 63) u84 84),Z654,Z654⟩,⟨(R (R Z1657 u95 95) u128 128),Z6452,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R u99 Z2658 99),(R Z7607 u104 104),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3854⟩,⟨⟨Z859,Z5425,Z859,Z859⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6800,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,(R u121 Z2954 121),(R Z4485 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4644 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R Z5513 u32 32),Z917,Z917⟩,⟨Z1923,Z6838,Z1923,Z1923⟩,(R u121 Z3046 121)⟩,⟨⟨Z289,(R (R Z4809 u12 12) u76 76),Z289,Z289⟩,⟨(R Z1123 u94 94),(R Z5809 u60 60),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2188,Z7069,Z2188,Z2188⟩,Z3470⟩,⟨⟨Z476,(R (R (R (R Z4903 u12 12) u60 60) u63 63) u76 76),Z476,Z476⟩,⟨Z1347,Z6192,Z1347,Z1347⟩,⟨Z2507,Z7333,Z2507,Z2507⟩,Z3707⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5192 u60 60) u63 63) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1740,(R (R Z6592 u95 95) u111 111),Z1740,Z1740⟩,Z2758,(R (R Z4016 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4736 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z975,(R Z5594 u32 32),Z975,Z975⟩,⟨(R Z1974 u104 104),Z6890,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z4836 u12 12) u32 32) u60 60) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R (R Z5871 u60 60) u63 63),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2269,(R Z7102 u104 104),Z2269,Z2269⟩,Z3524⟩,⟨⟨Z519,(R Z4983 u32 32),Z519,Z519⟩,⟨Z1396,(R Z6284 u111 111),Z1396,Z1396⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7495,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3750⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R Z5243 u32 32),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1760,(R Z6726 u104 104),Z1760,Z1760⟩,Z2837,(R (R Z4163 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,(R (R (R Z5636 u32 32) u48 48) u60 60),Z1049,Z1049⟩,⟨(R u57 Z2089 57),Z6920,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3353⟩,⟨⟨(R u7 Z340 7),(R (R Z4855 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,Z6028,Z1235,Z1235⟩,⟨Z2295,(R Z7179 u95 95),Z2295,Z2295⟩,Z3585⟩,⟨⟨Z628,(R Z5065 u84 84),Z628,Z628⟩,⟨(R (R Z1495 u94 94) u95 95),Z6380,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u116 Z2640 116),Z7582,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3805⟩,⟨⟨(R u1 Z814 1),(R Z5342 u32 32),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6763,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u64 (R u56 Z2887 56) 64),(R Z4319 u32 32)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4789 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1082,Z5719,Z1082,Z1082⟩,⟨Z2151,(R Z6966 u104 104),Z2151,Z2151⟩,Z3415⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4876 u12 12) u48 48) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6104,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 Z2388 126),(R Z7267 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3641⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5128 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6472,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u116 Z2700 116),Z7639,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3875⟩,⟨⟨Z879,(R Z5432 u32 32),Z879,Z879⟩,⟨(R u116 Z1864 116),Z6806,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u121 Z2958 121),(R Z4507 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4667 u48 48) u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z5534,Z940,Z940⟩,⟨Z1931,Z6847,Z1931,Z1931⟩,(R u121 Z3056 121)⟩,⟨⟨Z295,(R (R Z4815 u12 12) u76 76),Z295,Z295⟩,⟨(R Z1128 u94 94),(R Z5831 u63 63),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2219,Z7084,Z2219,Z2219⟩,Z3489⟩,⟨⟨Z486,(R (R Z4920 u63 63) u84 84),Z486,Z486⟩,⟨Z1370,(R Z6224 u111 111),Z1370,Z1370⟩,⟨(R u121 Z2535 121),(R Z7402 u95 95),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3713⟩,⟨⟨(R u7 Z719 7),(R Z5201 u48 48),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z6672,Z1746,Z1746⟩,Z2769,(R (R (R Z4024 u12 12) u48 48) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4743 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R Z5608 u32 32),Z982,Z982⟩,⟨(R u7 Z1981 7),Z6895,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z4841 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z5968,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2274,Z7122,Z2274,Z2274⟩,Z3533⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z5007,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1424,Z6304,Z1424,Z1424⟩,⟨(R u116 Z2589 116),Z7508,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3756⟩,⟨⟨Z794,Z5260,Z794,Z794⟩,⟨Z1764,Z6735,Z1764,Z1764⟩,Z2864,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z4767 u12 12) u63 63) u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,(R (R Z5649 u32 32) u63 63),Z1056,Z1056⟩,⟨(R u121 Z2112 121),(R Z6927 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3372⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4861 u12 12) u48 48) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1265 121),Z6040,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2330,(R Z7206 u95 95),Z2330,Z2330⟩,Z3595⟩,⟨⟨Z644,(R Z5080 u84 84),Z644,Z644⟩,⟨Z1564,Z6408,Z1564,Z1564⟩,⟨(R u116 (R u99 Z2645 99) 116),Z7589,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3818⟩,⟨⟨(R u65 Z843 65),(R Z5362 u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z6770 u95 95),Z1833,Z1833⟩,(R u57 Z2946 57),(R Z4431 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4794 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5738,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6995,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3427⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4882 u12 12) u63 63) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6120,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u126 Z2394 126),Z7297,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3665⟩,⟨⟨Z680,(R (R Z5141 u48 48) u84 84),Z680,Z680⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6500 u95 95),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R Z7736 u95 95) u104 104),(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨Z897,(R (R Z5442 u32 32) u63 63),Z897,Z897⟩,⟨Z1879,Z6810,Z1879,Z1879⟩,(R u121 Z2962 121),Z4531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27184 ok27184)
