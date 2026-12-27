import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s22459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822230229749414133804) (lf 57349) (lf 57349)) (node (lf 97318390292621) (lf 131948912394298) (lf 97318390292621) (lf 97318390292621)) (node (lf 15369789603) (lf 1103509463463952426) (lf 15369789603) (lf 15369789603)) (lf 3539321)) (node (node (lf 1812111379) (lf 7084369478396991160372) (lf 1812111379) (lf 1812111379)) (node (lf 1499289) (lf 1117009263874179144) (lf 1499289) (lf 1499289)) (node (lf 69826572574823) (lf 7969876233336327274528) (lf 69826572574823) (lf 69826572574823)) (lf 1144030862041055243)) (node (node (lf 1269787) (lf 981883681927544884) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 9372063008604333998182) (lf 125908377247941) (lf 125908377247941)) (lf 137455329968348) (lf 9150449835259330035736)) (node (node (lf 12013887651) (lf 9371954895824997842998) (lf 12013887651) (lf 12013887651)) (node (lf 121510330671253) (lf 1130493676490096662) (lf 121510330671253) (lf 121510330671253)) (lf 3277119) (lf 85766739279900))) (node (node (node (lf 1409359877) (lf 94562832302124) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 7822338327135587500096) (lf 4228243495) (lf 4228243495)) (node (lf 9003074083391570215076) (lf 1103509464806129726) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 810742494416699403)) (node (node (lf 117108257235091) (lf 981883680853540916) (lf 117108257235091) (lf 117108257235091)) (node (lf 11584834533905444192282) (lf 1080990361923141704) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 679987) (lf 972870983906574378) (lf 679987) (lf 679987)) (lf 702645109585575960)) (node (node (lf 88521223397525) (lf 8855473082258443518004) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729259986953) (lf 1130496974085505032) (lf 57729259986953) (lf 57729259986953)) (lf 3482023) (lf 8486457120597125791768)) (node (node (lf 12148056197) (lf 1008911876090232890) (lf 12148056197) (lf 12148056197)) (node (lf 48933972287513) (lf 1130511268944838682) (lf 48933972287513) (lf 48933972287513)) (lf 3490125) (lf 864776897476165660))) (node (node (node (lf 188423) (lf 864785693569187884) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 981890278997311552) (lf 1466419) (lf 1466419)) (node (lf 57731273498697) (lf 134705744511050) (lf 57731273498697) (lf 57731273498697)) (lf 98963160465419)) (node (node (lf 7822230218758660702340) (lf 8855301945472603127860) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 69823216705591) (lf 9150593983432754987092) (lf 69823216705591) (lf 69823216705591)) (node (lf 2040053) (lf 1044942873072304196) (lf 2040053) (lf 2040053)) (lf 9150359763266782461976)) (node (node (lf 4228112411) (lf 1035927976698921014) (lf 4228112411) (lf 4228112411)) (node (lf 182524098150412) (lf 137997836992520) (lf 182524098150412) (lf 182524098150412)) (lf 3162391) (lf 6641602571436743295004)) (node (node (lf 1368229) (lf 139646433034298) (lf 1368229) (lf 1368229)) (node (lf 1558295504352788506) (lf 137999447605280) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408225) (lf 8486421093999130017820))) (node (node (node (lf 95118293049477) (lf 9150539918246993887276) (lf 95118293049477) (lf 95118293049477)) (node (lf 1098977826827436180) (lf 1080969471202246720) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117024664621465828) (lf 1044909887320571912) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 136347495383051)) (node (node (lf 84122774184073) (lf 8412634130898297126964) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953460897) (lf 9372026973210245202010) (lf 12953460897) (lf 12953460897)) (lf 16577781943) (lf 7822239225953552613400)) (node (node (lf 123708011454621) (lf 918834384642572342) (lf 123708011454621) (lf 123708011454621)) (node (lf 14698586323) (lf 1103472078591655956) (lf 14698586323) (lf 14698586323)) (lf 3260711) (lf 8412526031313100505116)) (node (node (lf 90068884532267570048622602) (lf 1117012562409111610) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12913288357932669026334) (lf 1130500274633703462) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3375473) (lf 8486529180390187106332)))) (node (node (node (node (lf 286739) (lf 8486313016404165951532) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 1144046255204073530) (lf 130303739076749) (lf 130303739076749)) (node (lf 1876069) (lf 134701986136112) (lf 1876069) (lf 1876069)) (lf 3359103)) (node (node (lf 12013707411) (lf 8043600170231632674868) (lf 12013707411) (lf 12013707411)) (node (lf 16711688373) (lf 1035947767908483144) (lf 16711688373) (lf 16711688373)) (node (lf 1974385) (lf 7231979450987862016036) (lf 1974385) (lf 1974385)) (lf 125351439925259)) (node (node (lf 85232590957989897477251082) (lf 8412724202890844700724) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1026937276964839618) (lf 9372063014101892137072) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1720444884563640382) (lf 981868287690866712)) (node (node (lf 55528894341157) (lf 9371972910223507357750) (lf 55528894341157) (lf 55528894341157)) (node (lf 9003002017000365523092) (lf 1130507970141470742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162439) (lf 1008892084880883740))) (node (node (node (lf 2483134469) (lf 1008900880973905964) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622125) (lf 8855355995265201438784) (lf 35737416622125) (lf 35737416622125)) (node (lf 61029942616103) (lf 1103500669115629636) (lf 61029942616103) (lf 61029942616103)) (lf 1035922479140667403)) (node (node (lf 99516339658901) (lf 98963160514612) (lf 99516339658901) (lf 99516339658901)) (node (lf 483357) (lf 954875278302806092) (lf 483357) (lf 483357)) (node (lf 2007267) (lf 7969876242132420296752) (lf 2007267) (lf 2007267)) (lf 8486204919017992585240)) (node (node (lf 88521223348365) (lf 1116991671688314932) (lf 88521223348365) (lf 88521223348365)) (node (lf 12101532535098123534344) (lf 1130507969201946632) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 3178761) (lf 9371900836136794882072)) (node (node (lf 125906229502117) (lf 1080969471201902650) (lf 125906229502117) (lf 125906229502117)) (node (lf 66526963769369) (lf 1130531060154433562) (lf 66526963769369) (lf 66526963769369)) (lf 3473749) (lf 918820090991411228))) (node (node (node (lf 40133852209157) (lf 954857684640268332) (lf 40133852209157) (lf 40133852209157)) (node (lf 12148170915) (lf 8486511185782886891584) (lf 12148170915) (lf 12148170915)) (node (lf 66528037642341) (lf 134705744511070) (lf 66528037642341) (lf 66528037642341)) (lf 1144013269854748683)) (node (node (lf 84022336846697872777953286) (lf 954862082686779444) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12886466742) (lf 9371972926716181774420) (lf 12886466742) (lf 12886466742)) (lf 8523817079) (lf 810731500642664472)) (node (node (lf 6375858207) (lf 1144014369366425654) (lf 6375858207) (lf 6375858207)) (node (lf 15906480269) (lf 1130494775330652172) (lf 15906480269) (lf 15906480269)) (lf 3195163) (lf 774704902646890524)) (node (node (lf 1908903) (lf 1080976068271767610) (lf 1908903) (lf 1908903)) (node (lf 14832853205) (lf 1130500274499485732) (lf 14832853205) (lf 14832853205)) (lf 3539297) (lf 8412670146501176623132))) (node (node (node (lf 94568470126724) (lf 8486529189186280128556) (lf 94568470126724) (lf 94568470126724)) (node (lf 11437512784544503578646) (lf 9372026958916594040896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1630363545428901930) (lf 972854491232157708) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 105557948629003)) (node (node (lf 119307817394327) (lf 9150503893848021368884) (lf 119307817394327) (lf 119307817394327)) (node (lf 14161584323) (lf 8855473108646722584676) (lf 14161584323) (lf 14161584323)) (lf 206716307161192) (lf 83567716024344)) (node (node (lf 123158188531864) (lf 1026920777310076982) (lf 123158188531864) (lf 123158188531864)) (node (lf 1728707) (lf 1130500273425743892) (lf 1728707) (lf 1728707)) (lf 3244331) (lf 9150395794262824747036)) (node (node (lf 11544125602) (lf 1080987063388209210) (lf 11544125602) (lf 11544125602)) (node (lf 1585320401457315872) (lf 137999849963558) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3482023) (lf 1035913683316555804)))) (node (node (node (node (lf 1204357) (lf 9371756731943835041836) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 981890277923422272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1603338648727339044) (lf 1130522265537675312) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3506559)) (node (node (lf 1220629) (lf 819754095341912116) (lf 1220629) (lf 1220629)) (node (lf 2040001) (lf 123152416637000) (lf 2040001) (lf 2040001)) (node (lf 202317723664432) (lf 972867685371691044) (lf 202317723664432) (lf 202317723664432)) (lf 1117019159478976523)) (node (node (lf 14631002258) (lf 9150593965840568942644) (lf 14631002258) (lf 14631002258)) (node (lf 1026937276964839556) (lf 1130485978969063432) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 17114808510) (lf 83569997840408)) (node (node (lf 11611185315) (lf 1080963973644107830) (lf 11611185315) (lf 11611185315)) (node (lf 135254427451542) (lf 1103509462121775126) (lf 135254427451542) (lf 135254427451542)) (lf 3342663) (lf 1080949679992553500))) (node (node (node (lf 13221568645) (lf 1080958476085575724) (lf 13221568645) (lf 13221568645)) (node (lf 11216124826914795126800) (lf 8486457142587358347328) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108013067185963174) (lf 16844931142) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 98959939239947)) (node (node (lf 117110136316053) (lf 864790089333997620) (lf 117110136316053) (lf 117110136316053)) (node (lf 434221) (lf 9150611993433217990732) (lf 434221) (lf 434221)) (node (lf 2023603) (lf 972881979022819390) (lf 2023603) (lf 2023603)) (lf 9371648634557661675544)) (node (node (lf 990879889489084556) (lf 9372062981116543303732) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 58829979607107) (lf 137997836664840) (lf 58829979607107) (lf 58829979607107)) (lf 3244301) (lf 9371954879332323426328)) (node (node (lf 1368103) (lf 116553870278714) (lf 1368103) (lf 1368103)) (node (lf 14564368537) (lf 1130494776672829472) (lf 14564368537) (lf 14564368537)) (lf 3440987) (lf 1035913683047874588))) (node (node (node (lf 10201669764) (lf 1035922479140896812) (lf 10201669764) (lf 10201669764)) (node (lf 819754100241744018) (lf 1026926275271098432) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 132506789404901) (lf 138004279443560) (lf 132506789404901) (lf 132506789404901)) (lf 112155286781963)) (node (node (lf 100065759912082) (lf 1035926877187407924) (lf 100065759912082) (lf 100065759912082)) (node (lf 1581121) (lf 1080980466318524500) (lf 1581121) (lf 1581121)) (lf 8523800631) (lf 8486313005409049673752)) (node (node (lf 53328528777241) (lf 8043645207327418089526) (lf 53328528777241) (lf 53328528777241)) (node (lf 1843405) (lf 134699570216972) (lf 1843405) (lf 1843405)) (lf 3211553) (lf 6715425576528734748700)) (node (node (lf 1450121) (lf 116555346772026) (lf 1450121) (lf 1450121)) (node (lf 15101305037) (lf 134701180829732) (lf 15101305037) (lf 15101305037)) (lf 3506533) (lf 9371900838335818137628))) (node (node (node (lf 1140957193) (lf 8855473077860397006892) (lf 1140957193) (lf 1140957193)) (node (lf 12819292327) (lf 1080976068271767624) (lf 12819292327) (lf 12819292327)) (node (lf 16175177901) (lf 7969876226739257507860) (lf 16175177901) (lf 16175177901)) (lf 1035933474257109003)) (node (node (lf 88520954912905) (lf 8486457135990288580660) (lf 88520954912905) (lf 88520954912905)) (node (lf 55530236715075) (lf 1144039658134257764) (lf 55530236715075) (lf 55530236715075)) (lf 1121531563521933528) (lf 1080947480969297944)) (node (node (lf 2885984291) (lf 1144014369366540342) (lf 2885984291) (lf 2885984291)) (node (lf 48933972369477) (lf 1130522263658627092) (lf 48933972369477) (lf 48933972369477)) (lf 3244337) (lf 819740898920677404)) (node (node (lf 3288703019) (lf 125351439925306) (lf 3288703019) (lf 3288703019)) (node (lf 123709823844512) (lf 1103509463195516966) (lf 123709823844512) (lf 123709823844512)) (lf 3506547) (lf 1080949679992946716)))) (node (node (node (node (lf 1597587) (lf 8043600165833586163756) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 105560230395968) (lf 4228259887) (lf 4228259887)) (node (lf 128108474425509) (lf 138000521347120) (lf 128108474425509) (lf 128108474425509)) (lf 85765799510027)) (node (node (lf 29138736029701) (lf 864790088797077556) (lf 29138736029701) (lf 29138736029701)) (node (lf 4228341803) (lf 125351439925320) (lf 4228341803) (lf 4228341803)) (node (lf 974947) (lf 7969876236634862157862) (lf 974947) (lf 974947)) (lf 6641530511643681980440)) (node (node (lf 18143888187405) (lf 8855464075059188760628) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964805) (lf 1103472077786349576) (lf 48933166964805) (lf 48933166964805)) (lf 3293443) (lf 7822338305145354944536)) (node (node (lf 125906229436579) (lf 105557948629050) (lf 125906229436579) (lf 125906229436579)) (node (lf 53332287332425) (lf 1130494776270176282) (lf 53332287332425) (lf 53332287332425)) (lf 3375437) (lf 7527136358968959959068))) (node (node (node (lf 11074183301) (lf 7822284272944942678060) (lf 11074183301) (lf 11074183301)) (node (lf 16174686381) (lf 9371900858127027437632) (lf 16174686381) (lf 16174686381)) (node (lf 135255434215590) (lf 16442572870) (lf 135255434215590) (lf 135255434215590)) (lf 954862082686615563)) (node (node (lf 117110136283269) (lf 8265006135112823734324) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738356244535) (lf 9371981929517390020684) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859795) (lf 1044939574537420862) (lf 1859795) (lf 1859795)) (lf 774702703623634968)) (node (node (lf 2214846487) (lf 954863182198292534) (lf 2214846487) (lf 2214846487)) (node (lf 182524098199620) (lf 134699301978120) (lf 182524098199620) (lf 182524098199620)) (lf 3244303) (lf 8855473066865280729112)) (node (node (lf 12282290339) (lf 126450682888250) (lf 12282290339) (lf 12282290339)) (node (lf 52232909840411) (lf 137999447310368) (lf 52232909840411) (lf 52232909840411)) (lf 3293535) (lf 1144000075715379228))) (node (node (node (lf 614411) (lf 1144008871808401452) (lf 614411) (lf 614411)) (node (lf 1387137825643986964) (lf 1035933474525855808) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136905372803301) (lf 855758700689211400) (lf 136905372803301) (lf 136905372803301)) (lf 126450682773515)) (node (node (lf 18143619768329) (lf 1144013269854912564) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187619047604256) (lf 8855473103149164445786) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 17114783975) (lf 9371756720948718764056)) (node (node (lf 53330676293657) (lf 864791191127326774) (lf 53330676293657) (lf 53330676293657)) (node (lf 16107962572) (lf 1103509461450686476) (lf 16107962572) (lf 16107962572)) (lf 3227941) (lf 7527082315773431414812)) (node (node (lf 1400875) (lf 1026940568519524410) (lf 1400875) (lf 1400875)) (node (lf 14832738461) (lf 1103509463061299236) (lf 14832738461) (lf 14832738461)) (lf 3457387) (lf 8412724189696705167388))) (node (node (node (lf 3288473609) (lf 1144008871808679980) (lf 3288473609) (lf 3288473609)) (node (lf 12953510069) (lf 1008922871206674504) (lf 12953510069) (lf 12953510069)) (node (lf 1080994217999302828) (lf 8560081971703559094304) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 126450682888203)) (node (node (lf 10805780617) (lf 9371900851529957670964) (lf 10805780617) (lf 10805780617)) (node (lf 55531042086981) (lf 1117019159479009382) (lf 55531042086981) (lf 55531042086981)) (lf 2056413) (lf 7822284261949826400280)) (node (node (lf 15235063971) (lf 9371900852629469298742) (lf 15235063971) (lf 15235063971)) (node (lf 1531270608053633044) (lf 137998642298900) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3359031) (lf 819740901202378780)) (node (node (lf 3288703013) (lf 126450951569466) (lf 3288703013) (lf 3288703013)) (node (lf 6778806339) (lf 1130507971483648042) (lf 6778806339) (lf 6778806339)) (lf 3424633) (lf 810742494819418156))))) (node (node (node (node (node (lf 286725) (lf 8043591158634331406380) (lf 286725) (lf 286725)) (node (lf 95119232770189) (lf 136347495776314) (lf 95119232770189) (lf 95119232770189)) (node (lf 15504007363) (lf 1130531061228175402) (lf 15504007363) (lf 15504007363)) (lf 3187075)) (node (node (lf 1812127763) (lf 819754093060210740) (lf 1812127763) (lf 1812127763)) (node (lf 2039991) (lf 1144030862041055304) (lf 2039991) (lf 2039991)) (node (lf 69826572574767) (lf 8560172043696106668064) (lf 69826572574767) (lf 69826572574767)) (lf 1035947767908483083)) (node (node (lf 50031738724379) (lf 8855419039062914973748) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289221) (lf 1117024657037197418) (lf 117111747289221) (lf 117111747289221)) (lf 2089087) (lf 9371810764144247308312)) (node (node (lf 15235113123) (lf 8486529194683838267446) (lf 15235113123) (lf 15235113123)) (node (lf 9003002018649834406084) (lf 1130494776001740822) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3350935) (lf 918820090991296540))) (node (node (node (lf 2483101701) (lf 918828887084318764) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 8043699256020504772672) (lf 7449468967) (lf 7449468967)) (node (lf 9003074085041038983332) (lf 1130531062570352702) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 94561892663303)) (node (node (lf 99516339626131) (lf 1008905279020417076) (lf 99516339626131) (lf 99516339626131)) (node (lf 532539) (lf 1117019159478976584) (lf 532539) (lf 532539)) (node (lf 1666396739890462770) (lf 7231979457584931782704) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 7822122132363240767512)) (node (node (lf 88521223397517) (lf 9150620987438333214772) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933166948361) (lf 1103478674856214536) (lf 48933166948361) (lf 48933166948361)) (lf 3514795) (lf 954846691000483864)) (node (node (lf 15369412773) (lf 1026926274868150330) (lf 15369412773) (lf 15369412773)) (node (lf 66526426865689) (lf 137999044624410) (lf 66526426865689) (lf 66526426865689)) (lf 3375445) (lf 8855301932278463594524))) (node (node (node (lf 319495) (lf 8855301941074556616748) (lf 319495) (lf 319495)) (node (lf 3691421747) (lf 8855419045659984740416) (lf 3691421747) (lf 3691421747)) (node (lf 66528037642343) (lf 138004279394378) (lf 66528037642343) (lf 66528037642343)) (lf 1080962874132037643)) (node (node (lf 7822230220957885309060) (lf 9150449850652492824628) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 96111964126363120197550110) (lf 9371954912317672259668) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2007269) (lf 127550328750150) (lf 2007269) (lf 2007269)) (lf 6715425574329711493144)) (node (node (lf 6375596059) (lf 100062672142390) (lf 6375596059) (lf 6375596059)) (node (lf 14832738501) (lf 1130488178260787212) (lf 14832738501) (lf 14832738501)) (lf 3227927) (lf 6715389547731715719196)) (node (node (lf 1450151) (lf 954875276826345530) (lf 1450151) (lf 1450151)) (node (lf 137453719216338) (lf 1130494776941264932) (lf 137453719216338) (lf 137453719216338)) (lf 3440993) (lf 8855355975473992138780))) (node (node (node (lf 112710479093893) (lf 9371900847131911159852) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 1116998268758081600) (lf 1499191) (lf 1499191)) (node (lf 61030076604459) (lf 1044909887723470856) (lf 61030076604459) (lf 61030076604459)) (lf 139646432919559)) (node (node (lf 119307280507029) (lf 8486421107193269551156) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115624206496) (lf 9150612004428334268512) (lf 106115624206496) (lf 106115624206496)) (lf 2023607) (lf 8412535036313332006936)) (node (node (lf 123708011454617) (lf 954863182198407222) (lf 123708011454617) (lf 123708011454617)) (node (lf 14295916739) (lf 1130493676355878932) (lf 14295916739) (lf 14295916739)) (lf 3309863) (lf 8486313007608072929308)) (node (node (lf 90068884532267569981440010) (lf 1144034160575987770) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1576329145188302878) (lf 1130507971215212582) (lf 1576329145188302878) (lf 1576329145188302878)) (lf 3408241) (lf 1026906484061798428)))) (node (node (node (node (lf 548883) (lf 810742498040643628) (lf 548883) (lf 548883)) (node (lf 792728653582860428) (lf 1144050653250650170) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 55531981545509) (lf 138000521019440) (lf 55531981545509) (lf 55531981545509)) (lf 3383707)) (node (node (lf 14161191059) (lf 8264961099116549947444) (lf 14161191059) (lf 14161191059)) (node (lf 1482905) (lf 119853881704520) (lf 1482905) (lf 1482905)) (node (lf 62129856913457) (lf 7969849213937586257956) (lf 62129856913457) (lf 62129856913457)) (lf 1144039658134208523)) (node (node (lf 85232590957989897410068490) (lf 8486511179185817124916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 954875284410613892) (lf 1103458883646619656) (lf 954875284410613892) (lf 954875284410613892)) (lf 1720444884563509310) (lf 1008889885857742872)) (node (node (lf 10773132750418740527108) (lf 1035927976967716918) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 9003002018649834291348) (lf 137998776188950) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211591) (lf 1026906483658801180))) (node (node (node (lf 2483200005) (lf 1026915279751823404) (lf 2483200005) (lf 2483200005)) (node (lf 35737416605713) (lf 9371864829330008408128) (lf 35737416605713) (lf 35737416605713)) (node (lf 57731273252903) (lf 1130522266879852612) (lf 57731273252903) (lf 57731273252903)) (lf 94565113888779)) (node (node (lf 117108525703317) (lf 1080962874132086836) (lf 117108525703317) (lf 117108525703317)) (node (lf 532533) (lf 9150539935839179931724) (lf 532533) (lf 532533)) (node (lf 2007251) (lf 882809985267433534) (lf 2007251) (lf 2007251)) (lf 702645111867277336)) (node (node (lf 121506840682637) (lf 1144013269855191092) (lf 121506840682637) (lf 121506840682637)) (node (lf 12101532535098123517960) (lf 1103489669972656136) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 3227913) (lf 9371927857734559154200)) (node (node (lf 125905692565637) (lf 1116998268757737530) (lf 125905692565637) (lf 125905692565637)) (node (lf 66526426767385) (lf 137999044952090) (lf 66526426767385) (lf 66526426767385)) (lf 3490133) (lf 954848888547246108))) (node (node (node (lf 9739988966106397196292) (lf 981879282807144492) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148170899) (lf 1008911876761583680) (lf 12148170899) (lf 12148170899)) (node (lf 62129454227529) (lf 138004279394398) (lf 62129454227529) (lf 62129454227529)) (lf 100059450884107)) (node (node (lf 10256524826167014998022) (lf 981883680853655604) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 139650863194294) (lf 1035944469642133588) (lf 139650863194294) (lf 139650863194294)) (lf 8121147495) (lf 7822230218754297856024)) (node (node (lf 1318945) (lf 864791188845625398) (lf 1318945) (lf 1318945)) (node (lf 121509793800333) (lf 1130496974353940492) (lf 121509793800333) (lf 121509793800333)) (lf 3326235) (lf 7527046286976412385308)) (node (node (lf 1450149) (lf 1144026463994478650) (lf 1450149) (lf 1450149)) (node (lf 14832853197) (lf 1103486373316771876) (lf 14832853197) (lf 14832853197)) (lf 3391845) (lf 8486457122796149047324))) (node (node (node (lf 112160656171140) (lf 1026915280154820652) (lf 112160656171140) (lf 112160656171140)) (node (lf 11437512780695877238806) (lf 9372062987713613070400) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1630361895557480490) (lf 7010483405318030360596) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 981890277923356679)) (node (node (lf 10268893321) (lf 9371864822732938641460) (lf 10268893321) (lf 10268893321)) (node (lf 15235326147) (lf 9150621013826612281444) (lf 15235326147) (lf 15235326147)) (lf 206716307161176) (lf 954846689523875864)) (node (node (lf 1008911880453062808) (lf 1035927976699035702) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1728659) (lf 1130507970007253012) (lf 1728659) (lf 1728659)) (lf 3309867) (lf 9371756723147742019612)) (node (node (lf 1400994) (lf 1117015860944044090) (lf 1400994) (lf 1400994)) (node (lf 193520556769312) (lf 1103500667102363686) (lf 193520556769312) (lf 193520556769312)) (lf 3506545) (lf 8855473069064303984668)))) (node (node (node (node (lf 1335429) (lf 819749694074175532) (lf 1335429) (lf 1335429)) (node (lf 1062946280693858444) (lf 1008911876090298432) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1603336999258325028) (lf 138000521216048) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1035911484024225803)) (node (node (lf 29138736029715) (lf 8855256909476329340980) (lf 29138736029715) (lf 29138736029715)) (node (lf 16711688345) (lf 1117015860944044104) (lf 16711688345) (lf 16711688345)) (node (lf 16175177961) (lf 7231979452087373643814) (lf 16175177961) (lf 16175177961)) (lf 1144040757645852683)) (node (node (lf 1286173) (lf 9371954894725486215220) (lf 1286173) (lf 1286173)) (node (lf 1468213065706651654) (lf 1130488177992351752) (lf 1468213065706651654) (lf 1468213065706651654)) (lf 3187075) (lf 1080947480969412632)) (node (node (lf 12148056227) (lf 1144014369366818870) (lf 12148056227) (lf 12148056227)) (node (lf 135254427451542) (lf 137998776516630) (lf 135254427451542) (lf 135254427451542)) (lf 3457353) (lf 1116978477548388380))) (node (node (node (lf 10000375941) (lf 1116987273641410604) (lf 10000375941) (lf 10000375941)) (node (lf 91882494649641645491191824) (lf 954868681233039424) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 127558852821158) (lf 134704670638150) (lf 127558852821158) (lf 127558852821158)) (lf 864790088797028363)) (node (node (lf 99516339626117) (lf 7527136372163099492404) (lf 99516339626117) (lf 99516339626117)) (node (lf 434205) (lf 9371972922318135263308) (lf 434205) (lf 434205)) (node (lf 2056419) (lf 1044939574134489150) (lf 2056419) (lf 2056419)) (lf 6641602569237720039448)) (node (node (lf 990878240020267148) (lf 864791188308705334) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12175256454401242972170) (lf 137997836697608) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 3293453) (lf 8855464059666025971736)) (node (node (lf 10846928735012479320070) (lf 119852807815226) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16711950553) (lf 1130500274231050272) (lf 16711950553) (lf 16711950553)) (lf 3473755) (lf 85769021095964))) (node (node (node (lf 106507) (lf 94565114118188) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 8855464081656258527296) (lf 1482805) (lf 1482805)) (node (lf 15638257893) (lf 8560009900915381501960) (lf 15638257893) (lf 15638257893)) (lf 116553870163979)) (node (node (lf 1253401) (lf 98963160629300) (lf 1253401) (lf 1253401)) (node (lf 4362592305) (lf 1144030862041235540) (lf 4362592305) (lf 4362592305)) (lf 7986798647) (lf 810731502924365848)) (node (node (lf 53330676293661) (lf 8265006136212335362102) (lf 53330676293661) (lf 53330676293661)) (node (lf 1974477) (lf 137998105133068) (lf 1974477) (lf 1974477)) (lf 3244321) (lf 810733698726395932)) (node (node (lf 1908913) (lf 1080980466318344250) (lf 1908913) (lf 1908913)) (node (lf 15101304989) (lf 137999715745828) (lf 15101304989) (lf 15101304989)) (lf 3359083) (lf 8412697168098940895260))) (node (node (node (lf 2214731789) (lf 9371981911925203976236) (lf 2214731789) (lf 2214731789)) (node (lf 12819292311) (lf 1117004865827602504) (lf 12819292311) (lf 12819292311)) (node (lf 15906676941) (lf 7231979443291280621590) (lf 15906676941) (lf 15906676941)) (lf 105560230330375)) (node (node (lf 10268876937) (lf 954862084163272756) (lf 10268876937) (lf 10268876937)) (node (lf 46734412161093) (lf 9150666049822886068324) (lf 46734412161093) (lf 46734412161093)) (lf 2089211) (lf 1116976278525132824)) (node (node (lf 2886000675) (lf 918834386655871030) (lf 2886000675) (lf 2886000675)) (node (lf 46734814781461) (lf 137998642167828) (lf 46734814781461) (lf 46734814781461)) (lf 3309873) (lf 7822239228152575868956)) (node (node (lf 26941055131661) (lf 1080989262411497530) (lf 26941055131661) (lf 26941055131661)) (node (lf 1859683) (lf 134701315375142) (lf 1859683) (lf 1859683)) (lf 3252619) (lf 1144000075715657756)))) (node (node (node (node (lf 1597603) (lf 819749697295401004) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 1080969471201968192) (lf 7449485359) (lf 7449485359)) (node (lf 9003074085041039229124) (lf 138001460543550) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 864776894657298439)) (node (node (lf 46732801155093) (lf 98960878813236) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341787) (lf 1080989262411497544) (lf 4228341787) (lf 4228341787)) (node (lf 974931) (lf 7969876238833885413418) (lf 974931) (lf 974931)) (lf 6715317487938654404632)) (node (node (lf 2214830101) (lf 9150611980239078457396) (lf 2214830101) (lf 2214830101)) (node (lf 57729259987013) (lf 1130493675550572552) (lf 57729259987013) (lf 57729259987013)) (lf 3318163) (lf 8412634115505134338072)) (node (node (lf 12148121765) (lf 918839882200645690) (lf 12148121765) (lf 12148121765)) (node (lf 66526963769429) (lf 1130496975293464602) (lf 66526963769429) (lf 66526963769429)) (lf 3391821) (lf 7822284264148849655836))) (node (node (node (lf 13221666949) (lf 8043645201829859950636) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607917) (lf 8265123235300205346880) (lf 132504104607917) (lf 132504104607917)) (node (lf 1908841) (lf 16845226054) (lf 1908841) (lf 1908841)) (lf 981883680853491723)) (node (node (lf 6641530511650192507012) (lf 8412580087702768582708) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738356244511) (lf 1080976068272013388) (lf 35738356244511) (lf 35738356244511)) (node (lf 1859763) (lf 972885277557735492) (lf 1859763) (lf 1859763)) (lf 7822194189957278826520)) (node (node (lf 4228128799) (lf 981884780365168694) (lf 4228128799) (lf 4228128799)) (node (lf 1495237412451287052) (lf 137997836861448) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3260687) (lf 1116976278525526040)) (node (node (lf 15503515811) (lf 7114129466) (lf 15503515811) (lf 15503515811)) (node (lf 1558297154224275530) (lf 137999447474208) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3318163) (lf 7822338307344378200092))) (node (node (node (lf 1155085) (lf 9371864818334892130348) (lf 1155085) (lf 1155085)) (node (lf 12148170901) (lf 8855473088855513284672) (lf 12148170901) (lf 12148170901)) (node (lf 16175145189) (lf 7969849198544423469064) (lf 16175145189) (lf 16175145189)) (lf 7114014727)) (node (node (lf 18143619751945) (lf 7822338320538517733428) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953575601) (lf 9371981937213971415130) (lf 12953575601) (lf 12953575601)) (lf 2089207) (lf 819738698957897752)) (node (node (lf 87045020344130017658339344) (lf 8855301946572114755638) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1728595) (lf 137998105427980) (lf 1728595) (lf 1728595)) (lf 3162407) (lf 7822230220953321111580)) (node (node (lf 58827831877675) (lf 1035947767908483130) (lf 58827831877675) (lf 58827831877675)) (node (lf 69825498701915) (lf 1130531060825522212) (lf 69825498701915) (lf 69825498701915)) (lf 3506539) (lf 8486511165991677591580))) (node (node (node (lf 3288604689) (lf 9150666019036560490540) (lf 3288604689) (lf 3288604689)) (node (lf 1499317) (lf 1035944469373550664) (lf 1499317) (lf 1499317)) (node (lf 62129856929895) (lf 7231979448788838760480) (lf 62129856929895) (lf 62129856929895)) (lf 1035940071326973963)) (node (node (lf 14563942553) (lf 8265123228703135580212) (lf 14563942553) (lf 14563942553)) (node (lf 117111747289283) (lf 1144040757645885542) (lf 117111747289283) (lf 117111747289283)) (lf 2007277) (lf 8265006119719660945432)) (node (node (lf 11476983971) (lf 9371927874227233570870) (lf 11476983971) (lf 11476983971)) (node (lf 1531272257522401300) (lf 1130488178931875862) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3522871) (lf 8855256896282189807644)) (node (node (lf 26941055082509) (lf 1080990361923141690) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181492323) (lf 138000118366250) (lf 7181492323) (lf 7181492323)) (lf 3449251) (lf 7084360466799689891884))))) (node (node (node (node (node (lf 548869) (lf 8264952087519248678956) (lf 548869) (lf 548869)) (node (lf 130303739125901) (lf 139646433312826) (lf 130303739125901) (lf 130303739125901)) (node (lf 15504007331) (lf 138000118693930) (lf 15504007331) (lf 15504007331)) (lf 3219847)) (node (node (lf 10134659219) (lf 7527091336166825705524) (lf 10134659219) (lf 10134659219)) (node (lf 1581237) (lf 1008926169741606984) (lf 1581237) (lf 1581237)) (node (lf 69826438324327) (lf 1044923081460072480) (lf 69826438324327) (lf 69826438324327)) (lf 1035951066443415563)) (node (node (lf 85231410240267290920763402) (lf 9150566944242804670516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311429) (lf 1144046255204073578) (lf 125907840311429) (lf 125907840311429)) (lf 69826438225983) (lf 918817891968155672)) (node (node (lf 8338730055520019054755) (lf 1026920777712959542) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9003002018649834406036) (lf 1130496975025029142) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3506497) (lf 954848888547131420))) (node (node (node (lf 4630585349) (lf 954857684640153644) (lf 4630585349) (lf 4630585349)) (node (lf 7449600047) (lf 8412634137495366893632) (lf 7449600047) (lf 7449600047)) (node (lf 1892455) (lf 138001460871230) (lf 1892455) (lf 1892455)) (lf 94561892663307)) (node (node (lf 117108525670547) (lf 1026919677798334516) (lf 117108525670547) (lf 117108525670547)) (node (lf 483381) (lf 1117024657037197384) (lf 483381) (lf 483381)) (node (lf 2023669) (lf 7969849220534656024624) (lf 2023669) (lf 2023669)) (lf 8264843990133075312664)) (node (node (lf 86322065875085) (lf 9371981916323250487348) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 1130500272620437512) (lf 57729259970569) (lf 57729259970569)) (lf 3547567) (lf 8855392002071987912728)) (node (node (lf 15369281669) (lf 1035933474257109050) (lf 15369281669) (lf 15369281669)) (node (lf 66526963769417) (lf 137999044657178) (lf 66526963769417) (lf 66526963769417)) (lf 3391829) (lf 9150449837458353291292))) (node (node (node (lf 581639) (lf 9150449846254446313516) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 9371927879724791709760) (lf 3959873587) (lf 3959873587)) (node (lf 62129454243913) (lf 16845226058) (lf 62129454243913) (lf 62129454243913)) (lf 1116991671687872523)) (node (node (lf 1237015) (lf 9371810779537410097204) (lf 1237015) (lf 1237015)) (node (lf 96114251527134608856825886) (lf 8855464092651374805076) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 2007253) (lf 127550731649094) (lf 2007253) (lf 2007253)) (lf 810731499703140376)) (node (node (lf 4228112407) (lf 1080963973643714614) (lf 4228112407) (lf 4228112407)) (node (lf 15906480325) (lf 1103472078054785036) (lf 15906480325) (lf 15906480325)) (lf 3277079) (lf 774704901707366428)) (node (node (lf 15637815463) (lf 1035940071326974010) (lf 15637815463) (lf 15637815463)) (node (lf 1126020867820241050) (lf 1130496975964553252) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3490145) (lf 9371864809538799108124))) (node (node (node (lf 112711552835717) (lf 9150593961442522431532) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307581975) (lf 1144019866924957760) (lf 34638307581975) (lf 34638307581975)) (node (lf 1630363545429098570) (lf 7969849200743446724620) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 139646432919563)) (node (node (lf 88520954929289) (lf 918833287144243252) (lf 88520954929289) (lf 88520954929289)) (node (lf 5033746499) (lf 9371972933313251541088) (lf 5033746499) (lf 5033746499)) (lf 2039929) (lf 9371765728147973521432)) (node (node (lf 105563922071704) (lf 981884780365283382) (lf 105563922071704) (lf 105563922071704)) (node (lf 14295916691) (lf 1130494775867523092) (lf 14295916691) (lf 14295916691)) (lf 3162411) (lf 810733701947621404)) (node (node (lf 11544125602) (lf 1026943867054456890) (lf 11544125602) (lf 11544125602)) (node (lf 1843297) (lf 1130511269750145062) (lf 1843297) (lf 1843297)) (lf 3441009) (lf 8855464061865049227292)))) (node (node (node (node (lf 548899) (lf 8855247897879028072492) (lf 548899) (lf 548899)) (node (lf 1062946280693907620) (lf 918839882200711232) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 57731139018789) (lf 138000521052208) (lf 57731139018789) (lf 57731139018789)) (lf 3408255)) (node (node (lf 10403111059) (lf 8412535051706494795828) (lf 10403111059) (lf 10403111059)) (node (lf 2039989) (lf 1026943867054456904) (lf 2039989) (lf 2039989)) (node (lf 202317723713640) (lf 8560145024297365651492) (lf 202317723713640) (lf 202317723713640)) (lf 126450951569419)) (node (node (lf 14631010459) (lf 1008905279691817012) (lf 14631010459) (lf 14631010459)) (node (lf 1026932878448541828) (lf 1130480481410842632) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17114808566) (lf 1026904284635660312)) (node (node (lf 10773348927599370608674) (lf 8855473083357955145782) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16510550226) (lf 137998776221718) (lf 16510550226) (lf 16510550226)) (lf 3227975) (lf 1035913683047759900))) (node (node (node (lf 9463472261) (lf 1035922479140782124) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446957) (lf 8265096213702441074752) (lf 62126769446957) (lf 62126769446957)) (node (lf 61029808136231) (lf 1103509465208782916) (lf 61029808136231) (lf 61029808136231)) (lf 1080958476085461003)) (node (node (lf 99516071190661) (lf 1116991671687921716) (lf 99516071190661) (lf 99516071190661)) (node (lf 532525) (lf 8486529206778466173004) (lf 532525) (lf 532525)) (node (lf 2056439) (lf 7969876249829001691198) (lf 2056439) (lf 2056439)) (lf 8855139800492854706200)) (node (node (lf 121506572181645) (lf 9150666023434607001652) (lf 121506572181645) (lf 121506572181645)) (node (lf 50032947060803) (lf 1130511267736879112) (lf 50032947060803) (lf 50032947060803)) (lf 3178765) (lf 8412724187497681911832)) (node (node (lf 125906229436549) (lf 1144019866924613690) (lf 125906229436549) (lf 125906229436549)) (node (lf 15101272277) (lf 1103472079396962336) (lf 15101272277) (lf 15101272277)) (lf 3359067) (lf 1008892084880998428))) (node (node (node (lf 9740205138888510980100) (lf 1008900880974020652) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388643) (lf 9150593972437638709312) (lf 12282388643) (lf 12282388643)) (node (lf 66527500738633) (lf 16845226078) (lf 66527500738633) (lf 66527500738633)) (lf 1026920777309929483)) (node (node (lf 12282175639) (lf 1008905279020531764) (lf 12282175639) (lf 12282175639)) (node (lf 17047224511) (lf 8855473099850629562452) (lf 17047224511) (lf 17047224511)) (lf 8121147447) (lf 8264952076524132401176)) (node (node (lf 53328528793625) (lf 7527136373262611120182) (lf 53328528793625) (lf 53328528793625)) (node (lf 130305886822541) (lf 1130500272888872972) (lf 130305886822541) (lf 130305886822541)) (lf 3522845) (lf 8855211860285916020764)) (node (node (lf 1351817) (lf 1008922871206674490) (lf 1351817) (lf 1351817)) (node (lf 14832853149) (lf 1130507971080994852) (lf 14832853149) (lf 14832853149)) (lf 3424613) (lf 8855392004271011168284))) (node (node (node (lf 112161729912964) (lf 9150611975841031946284) (lf 112161729912964) (lf 112161729912964)) (node (lf 12282388647) (lf 981896874993221704) (lf 12282388647) (lf 12282388647)) (node (lf 16175177957) (lf 7231979442191768993812) (lf 16175177957) (lf 16175177957)) (lf 1026926274868150279)) (node (node (lf 119307280507017) (lf 8265096207105371308084) (lf 119307280507017) (lf 119307280507017)) (node (lf 124258908405955) (lf 9371981942711529554020) (lf 124258908405955) (lf 124258908405955)) (lf 206716307046488) (lf 1026904284635545624)) (node (node (lf 1335331) (lf 1080963973643829302) (lf 1335331) (lf 1335331)) (node (lf 14698569875) (lf 137998642003988) (lf 14698569875) (lf 14698569875)) (lf 3178801) (lf 819740897981153308)) (node (node (lf 1417261) (lf 1144037459110920250) (lf 1417261) (lf 1417261)) (node (lf 15101305049) (lf 1130522264866586662) (lf 15101305049) (lf 15101305049)) (lf 3359091) (lf 9150620974244193681436)))) (node (node (node (node (lf 1597573) (lf 7084369473998944649260) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 1026926274868215872) (lf 3288719403) (lf 3288719403)) (node (lf 1603338648727093284) (lf 1103509463866605616) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 810733698323546123)) (node (node (lf 29139004497941) (lf 9150404814656219037748) (lf 29139004497941) (lf 29139004497941)) (node (lf 2039961) (lf 1144037459110920264) (lf 2039961) (lf 2039961)) (node (lf 16175145137) (lf 7969849215037097885734) (lf 16175145137) (lf 16175145137)) (lf 139646433312779)) (node (node (lf 18143888236565) (lf 8486529193584326639668) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027736542807803314182) (lf 1103469878763061256) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 3195139) (lf 1116976278525247512)) (node (node (lf 15369281699) (lf 9372026953419035902006) (lf 15369281699) (lf 15369281699)) (node (lf 16510501014) (lf 1130491477735243802) (lf 16510501014) (lf 16510501014)) (lf 3162443) (lf 1144000075715264540))) (node (node (node (lf 11074117765) (lf 1144008871808286764) (lf 11074117765) (lf 11074117765)) (node (lf 11216124835161333678096) (lf 8855392024062220468288) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1108013067185963174) (lf 16845094982) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 98960878764043)) (node (node (lf 117108525670533) (lf 7822284277342989189172) (lf 117108525670533) (lf 117108525670533)) (node (lf 368669) (lf 1035940071595622476) (lf 368669) (lf 368669)) (node (lf 2056403) (lf 8560262132181328658494) (lf 2056403) (lf 2056403)) (lf 774702702684110872)) (node (node (lf 990879889489035404) (lf 100060390441014) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12175328519691862294538) (lf 1103500665089097736) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 3162383) (lf 9150611964845915668504)) (node (node (lf 10847144907794593103878) (lf 123151745351738) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101272217) (lf 1130507970812559392) (lf 15101272217) (lf 15101272217)) (lf 3490139) (lf 1080949679992668188))) (node (node (node (lf 221195) (lf 1080958476085690412) (lf 221195) (lf 221195)) (node (lf 3557187621) (lf 9150611986836148224064) (lf 3557187621) (lf 3557187621)) (node (lf 16175145191) (lf 8560054936911655288840) (lf 16175145191) (lf 16175145191)) (lf 119852807700491)) (node (node (lf 18143619768341) (lf 1080962874132201524) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356162593) (lf 9372026969911710318676) (lf 35738356162593) (lf 35738356162593)) (lf 16712130791) (lf 8855247886883911794712)) (node (node (lf 35736342700049) (lf 8412580088802280210486) (lf 35736342700049) (lf 35736342700049)) (node (lf 1974497) (lf 1103500665357533196) (lf 1974497) (lf 1974497)) (lf 3178789) (lf 7084360458003596869660)) (node (node (lf 1908873) (lf 1117009263874179130) (lf 1908873) (lf 1908873)) (node (lf 14832804045) (lf 1103500666968145956) (lf 14832804045) (lf 14832804045)) (lf 3391851) (lf 8486484144393913319452))) (node (node (node (lf 3288473613) (lf 1080958476085968940) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 1144026463994478664) (lf 105015642742935) (lf 105015642742935)) (node (lf 15906676909) (lf 7969849206241004863510) (lf 15906676909) (lf 15906676909)) (lf 105560230330379)) (node (node (lf 119307280490633) (lf 8855392017465150701620) (lf 119307280490633) (lf 119307280490633)) (node (lf 55530505183301) (lf 9372026978707803340900) (lf 55530505183301) (lf 55530505183301)) (lf 2056411) (lf 1143997876692008984)) (node (node (lf 11476967587) (lf 8486457137089800208438) (lf 11476967587) (lf 11476967587)) (node (lf 1531272257522516036) (lf 1103509461987557396) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3375413) (lf 8412535038512355262492)) (node (node (lf 3020251173) (lf 1117018059967332410) (lf 3020251173) (lf 3020251173)) (node (lf 6913040483) (lf 137999850258470) (lf 6913040483) (lf 6913040483)) (lf 3375481) (lf 9372026939125384740892)))) (node (node (node (node (lf 106663500726404) (lf 9371765739143089799212) (lf 106663500726404) (lf 106663500726404)) (node (lf 4228243499) (lf 1116998268757803072) (lf 4228243499) (lf 4228243499)) (node (lf 9003074085041039229092) (lf 138001460576318) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 1035913683047514123)) (node (node (lf 46732801187861) (lf 918833285130829876) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959775259) (lf 1117018059967332424) (lf 3959775259) (lf 3959775259)) (node (lf 811091) (lf 8560172049193664806954) (lf 811091) (lf 811091)) (lf 702645108646051864)) (node (node (lf 1946329101) (lf 9371972909123995729972) (lf 1946329101) (lf 1946329101)) (node (lf 40136939708425) (lf 1103473177297993736) (lf 40136939708425) (lf 40136939708425)) (lf 3350935) (lf 8265096191712208519192)) (node (node (lf 11611185285) (lf 954868679756480570) (lf 11611185285) (lf 11611185285)) (node (lf 53332287332377) (lf 1130500273828397082) (lf 53332287332377) (lf 53332287332377)) (lf 3440973) (lf 8265006121918684200988))) (node (node (node (lf 13221798021) (lf 8412580083304722071596) (lf 13221798021) (lf 13221798021)) (node (lf 16174817457) (lf 8412697187890150195264) (lf 16174817457) (lf 16174817457)) (node (lf 62129454243941) (lf 138003205521482) (lf 62129454243941) (lf 62129454243941)) (lf 1026919677798285323)) (node (node (lf 7822122132367603810436) (lf 8486367063997741006900) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 69823350956091) (lf 1144026463994724428) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728691) (lf 1044942872669405252) (lf 1728691) (lf 1728691)) (lf 8264916047727113371672)) (node (node (lf 6375612447) (lf 1008906378532044854) (lf 6375612447) (lf 6375612447)) (node (lf 182524098199564) (lf 1103509461182251016) (lf 182524098199564) (lf 182524098199564)) (lf 3293455) (lf 9150666008041444212760)) (node (node (lf 15503646887) (lf 131948912115770) (lf 15503646887) (lf 15503646887)) (node (lf 1558297154224275482) (lf 1103509462792863776) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3342687) (lf 8043699236229295472668))) (node (node (node (lf 80999653353768227677749252) (lf 8265096202707324796972) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517816152213) (lf 9150620994035402981440) (lf 99517816152213) (lf 99517816152213)) (node (lf 16712016101) (lf 8560145008904202862600) (lf 16712016101) (lf 16712016101)) (lf 7114014731)) (node (node (lf 10330573015638421438472) (lf 8043699249423435006004) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953575585) (lf 1080983764853407834) (lf 12953575585) (lf 12953575585)) (lf 17114783927) (lf 7084369463003828371480)) (node (node (lf 106113677893785) (lf 9150449851752004452406) (lf 106113677893785) (lf 106113677893785)) (node (lf 6107603027) (lf 1130488178797658132) (lf 6107603027) (lf 6107603027)) (lf 3211559) (lf 8043591149838238384156)) (node (node (lf 90067113590792198824411146) (lf 119853881704506) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 69825498701855) (lf 137999716040740) (lf 69825498701855) (lf 69825498701855)) (lf 3285391) (lf 1008892085552283676))) (node (node (node (lf 1204243) (lf 9372026947921477763116) (lf 1204243) (lf 1204243)) (node (lf 1581239) (lf 116555346772040) (lf 1581239) (lf 1581239)) (node (lf 69826572574827) (lf 7969849211738563002400) (lf 69826572574827) (lf 69826572574827)) (lf 1035944469373550603)) (node (node (lf 14563877001) (lf 8412697181293080428596) (lf 14563877001) (lf 14563877001)) (node (lf 125907840311491) (lf 9150666050922397696102) (lf 125907840311491) (lf 125907840311491)) (lf 2007261) (lf 8412580072309605793816)) (node (node (lf 12013854883) (lf 8412724203990356328502) (lf 12013854883) (lf 12013854883)) (node (lf 121510599237781) (lf 1130491477466808342) (lf 121510599237781) (lf 121510599237781)) (lf 3391803) (lf 9371765730346996776988)) (node (node (lf 3288702989) (lf 1117019159478976570) (lf 3288702989) (lf 3288702989)) (node (lf 15504023779) (lf 138000118399018) (lf 15504023779) (lf 15504023779)) (lf 3473785) (lf 810742495758942252))))) (node (node (node (node (node (lf 548871) (lf 8412526040109193527340) (lf 548871) (lf 548871)) (node (lf 130304007577741) (lf 1117024657037197370) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035953273856082082) (lf 1130507971886301232) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3416479)) (node (node (lf 10403094675) (lf 7822239241346715402292) (lf 10403094675) (lf 10403094675)) (node (lf 12953493657) (lf 1026940568519524424) (lf 12953493657) (lf 12953493657)) (node (lf 13503584177088541540398) (lf 1044923081460105248) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 1035953265466703883)) (node (node (lf 85232590831888008332066826) (lf 9371927873127721943092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182341) (lf 1144050653250650218) (lf 125908377182341) (lf 125908377182341)) (lf 1720444884563640414) (lf 954846689523990552)) (node (node (lf 1351717) (lf 8855464076158700388406) (lf 1351717) (lf 1351717)) (node (lf 9002984002601856041108) (lf 1130500273559961622) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3547567) (lf 981870486714007580))) (node (node (node (lf 1409392645) (lf 981879282807029804) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 918839884214009920) (lf 1450033) (lf 1450033)) (node (lf 61029942616135) (lf 134703328313412) (lf 61029942616135) (lf 61029942616135)) (lf 94562832187403)) (node (node (lf 117110136283283) (lf 1035926877187293236) (lf 117110136283283) (lf 117110136283283)) (node (lf 483373) (lf 1144046255204073544) (lf 483373) (lf 483373)) (node (lf 2056437) (lf 855780693606121520) (lf 2056437) (lf 2056437)) (lf 8412417942723020161048)) (node (node (lf 121506572230797) (lf 1080962874132480052) (lf 121506572230797) (lf 121506572230797)) (node (lf 12101532535098123534404) (lf 1103486371437723656) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 3383707) (lf 9150539907251877609496)) (node (node (lf 99517413499013) (lf 105560230330426) (lf 99517413499013) (lf 99517413499013)) (node (lf 53332287234073) (lf 137999044821018) (lf 53332287234073) (lf 53332287234073)) (lf 3424597) (lf 9371810766343270563868))) (node (node (node (lf 1122313) (lf 9371810775139363586092) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 8412724209487914467392) (lf 12282405043) (lf 12282405043)) (node (lf 66527500755017) (lf 1103509466550960216) (lf 66527500755017) (lf 66527500755017)) (lf 1144013269854748679)) (node (node (lf 30238650343447) (lf 918833285130944564) (lf 30238650343447) (lf 30238650343447)) (node (lf 140200686117047) (lf 9150611997831264501844) (lf 140200686117047) (lf 140200686117047)) (lf 2007221) (lf 7084360455804573614104)) (node (node (lf 6375596055) (lf 1116992771199549494) (lf 6375596055) (lf 6375596055)) (node (lf 13758931085) (lf 1130493675819008012) (lf 13758931085) (lf 13758931085)) (lf 3522841) (lf 7084324429206577840156)) (node (node (lf 1368201) (lf 112157300195386) (lf 1368201) (lf 1368201)) (node (lf 15101305051) (lf 1103478676735262756) (lf 15101305051) (lf 15101305051)) (lf 3514795) (lf 8265096193911231774748))) (node (node (node (lf 112711552966797) (lf 9371954890327439704108) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512784544503578662) (lf 9150666030031676768320) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1630363545429098538) (lf 7969876222341210996748) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 105557948628999)) (node (node (lf 10805780631) (lf 8855355988668131672116) (lf 10805780631) (lf 10805780631)) (node (lf 5570617411) (lf 1035953265735155812) (lf 5570617411) (lf 5570617411)) (lf 1693419988264484952) (lf 864774695634288664)) (node (node (lf 123156108116120) (lf 1008906378532159542) (lf 123156108116120) (lf 123156108116120)) (node (lf 1794259) (lf 1130496974890811412) (lf 1794259) (lf 1794259)) (lf 3195179) (lf 8855247889082935050268)) (node (node (lf 1409195) (lf 123152416636986) (lf 1409195) (lf 1409195)) (node (lf 193520556818520) (lf 134701315047462) (lf 193520556818520) (lf 193520556818520)) (lf 3457393) (lf 9371972895929856196636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150395803058917769260) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907596) (lf 954868679756546112) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1603338648727339076) (lf 1103500667773452336) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3473791)) (node (node (lf 12013756563) (lf 8486322028001467220020) (lf 12013756563) (lf 12013756563)) (node (lf 1581209) (lf 1035951066443415624) (lf 1581209) (lf 1581209)) (node (lf 1657386792662138928) (lf 855774096536354852) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1080990361923141643)) (node (node (lf 119857237680274) (lf 8855446060660679245876) (lf 119857237680274) (lf 119857237680274)) (node (lf 1026937276495052932) (lf 1130484879457419272) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 140204511772862) (lf 1035911484024619032)) (node (node (lf 10773348927599370608644) (lf 9371981917422762115126) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 14497235094) (lf 137998776385558) (lf 14497235094) (lf 14497235094)) (lf 3293511) (lf 85769020981276))) (node (node (node (lf 10000343173) (lf 94565114003500) (lf 10000343173) (lf 10000343173)) (node (lf 11215908654132681342992) (lf 8412670166292385923136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135255501365474) (lf 138001863524420) (lf 135255501365474) (lf 135255501365474)) (lf 819754091852234763)) (node (node (lf 117108257235077) (lf 1144013269854797876) (lf 117108257235077) (lf 117108257235077)) (node (lf 532509) (lf 8855464088253328293964) (lf 532509) (lf 532509)) (node (lf 2023651) (lf 8560172060188781084734) (lf 2023651) (lf 2023651)) (lf 9150287705672744402968)) (node (node (lf 990879889489084564) (lf 9372026952319524274228) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 58829979623499) (lf 134699301781512) (lf 58829979623499) (lf 58829979623499)) (lf 3195149) (lf 9150593950447406153752)) (node (node (lf 8412526040113556504708) (lf 112155286896698) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16711885013) (lf 1130493677161185312) (lf 16711885013) (lf 16711885013)) (lf 3391835) (lf 1026906483658915868))) (node (node (node (lf 10268778629) (lf 1026915279751938092) (lf 10268778629) (lf 10268778629)) (node (lf 12282388627) (lf 8486529200181396406336) (lf 12282388627) (lf 12282388627)) (node (lf 66528037642313) (lf 134705744560232) (lf 66528037642313) (lf 66528037642313)) (lf 105557411708939)) (node (node (lf 12282159251) (lf 1026919677798449204) (lf 12282159251) (lf 12282159251)) (node (lf 17047216310) (lf 9371981933915436531796) (lf 17047216310) (lf 17047216310)) (lf 8523800679) (lf 8412526029114077249560)) (node (node (lf 35736342732825) (lf 7822284278442500816950) (lf 35736342732825) (lf 35736342732825)) (node (lf 1062970472097415308) (lf 1130507969470382092) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3178785) (lf 9150359765465805717532)) (node (node (lf 1908901) (lf 1026937269984591930) (lf 1908901) (lf 1908901)) (node (lf 15101305045) (lf 1103489671851704356) (lf 15101305045) (lf 15101305045)) (lf 3457381) (lf 9150539909450900865052))) (node (node (node (lf 9961448981879765155846) (lf 1035922479409578028) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 12282388631) (lf 112157300195400) (lf 12282388631) (lf 12282388631)) (node (lf 16175177933) (lf 7969849205141493235732) (lf 16175177933) (lf 16175177933)) (lf 1026926274868150283)) (node (node (lf 14563877015) (lf 8412670159695316156468) (lf 14563877015) (lf 14563877015)) (node (lf 1613893) (lf 1080989262411546724) (lf 1613893) (lf 1613893)) (lf 16712016089) (lf 83569997725720)) (node (node (lf 2617548835) (lf 1116992771199664182) (lf 2617548835) (lf 2617548835)) (node (lf 1744981) (lf 1103500665894404116) (lf 1744981) (lf 1744981)) (lf 3211569) (lf 7084369465202851627036)) (node (node (lf 26941055131685) (lf 1035953265466703930) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101272225) (lf 137999850127398) (lf 15101272225) (lf 15101272225)) (lf 3391859) (lf 9371981903129110954012)))) (node (node (node (node (lf 1335443) (lf 819749695013699628) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 1035933474257174592) (lf 3288719399) (lf 3288719399)) (node (lf 128108474425541) (lf 134701986463792) (lf 128108474425541) (lf 128108474425541)) (lf 85765799510023)) (node (node (lf 46731190542357) (lf 9371765743541136310324) (lf 46731190542357) (lf 46731190542357)) (node (lf 1116998272919437464) (lf 1035953265466703944) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 132506990739632) (lf 855775196047982630) (lf 132506990739632) (lf 132506990739632)) (lf 6346382606463792283672)) (node (node (lf 1946378261) (lf 1026919678201331764) (lf 1946378261) (lf 1946378261)) (node (lf 1468229558381068294) (lf 1130491476527284232) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 3252619) (lf 1143997876692123672)) (node (node (lf 125905692565667) (lf 9372062982216054931510) (lf 125905692565667) (lf 125905692565667)) (node (lf 1777753) (lf 1130493676758532122) (lf 1777753) (lf 1777753)) (lf 3195211) (lf 864776895194464284))) (node (node (node (lf 13221601413) (lf 864785691287486508) (lf 13221601413) (lf 13221601413)) (node (lf 12953460909) (lf 9150539929242110165056) (lf 12953460909) (lf 12953460909)) (node (lf 135255501365414) (lf 134705744511046) (lf 135255501365414) (lf 135255501365414)) (lf 918833285130780683)) (node (node (lf 117110136348821) (lf 8043645206227906461748) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 8855473095452583051340) (lf 1564735) (lf 1564735)) (node (lf 2056371) (lf 972881980499361854) (lf 2056371) (lf 2056371)) (lf 7084324427007554584600)) (node (node (lf 2214846491) (lf 918834384642457654) (lf 2214846491) (lf 2214846491)) (node (lf 1679437) (lf 1130522262853320712) (lf 1679437) (lf 1679437)) (lf 3211535) (lf 9371972893730832941080)) (node (node (lf 88859811120685952352403462) (lf 125351037042746) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1117015867454554264) (lf 137999447277600) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3277151) (lf 1116978477548503068))) (node (node (node (lf 352267) (lf 1116987273641525292) (lf 352267) (lf 352267)) (node (lf 3557072917) (lf 9371972915721065496640) (lf 3557072917) (lf 3557072917)) (node (lf 16712016103) (lf 7231979435594699227144) (lf 16712016103) (lf 16712016103)) (lf 125351036928011)) (node (node (lf 13745439023113) (lf 1116991671688036404) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362477601) (lf 1035947768177016922) (lf 4362477601) (lf 4362477601)) (lf 2040055) (lf 9150395792063801491480)) (node (node (lf 53328528744465) (lf 8486367065097252634678) (lf 53328528744465) (lf 53328528744465)) (node (lf 16175079629) (lf 137998105296908) (lf 16175079629) (lf 16175079629)) (lf 3195173) (lf 810733699665920028)) (node (node (lf 1044931881714614408) (lf 1144030862041055290) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14832803997) (lf 134701181026340) (lf 14832803997) (lf 14832803997)) (lf 3441003) (lf 8855419025868775440412))) (node (node (node (lf 2214731785) (lf 1116987273641803820) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 981901273039798344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906480301) (lf 7969876230037792391194) (lf 15906480301) (lf 15906480301)) (lf 119852807815179)) (node (node (lf 14563877013) (lf 9150539922645040398388) (lf 14563877013) (lf 14563877013)) (node (lf 55531042054213) (lf 1080990361923174502) (lf 55531042054213) (lf 55531042054213)) (lf 2056429) (lf 864774696171208728)) (node (node (lf 12013838499) (lf 954863183674900534) (lf 12013838499) (lf 12013838499)) (node (lf 1531272257522515988) (lf 1130531059751780372) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3391797) (lf 8486322014807327686684)) (node (node (lf 24741897609229) (lf 1144039658134208570) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181475939) (lf 1130500274902138922) (lf 7181475939) (lf 7181475939)) (lf 3408249) (lf 6715425585324827770924)))) (node (node (node (node (lf 872488965) (lf 864785690750566444) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 1144019866924679232) (lf 7449468971) (lf 7449468971)) (node (lf 9003056068993060733092) (lf 138001460740158) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 85769020735495)) (node (node (lf 99516071190675) (lf 954862082686664756) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638576050203) (lf 1144039658134208584) (lf 34638576050203) (lf 34638576050203)) (node (lf 811059) (lf 1044928579018211370) (lf 811059) (lf 811059)) (lf 7084252369413516525592)) (node (node (lf 10477894764999764770828) (lf 1035926877456089140) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 48933166964745) (lf 1130494775062216712) (lf 48933166964745) (lf 48933166964745)) (lf 3449251) (lf 8412670144302153367576)) (node (node (lf 15369347237) (lf 981890277923356730) (lf 15369347237) (lf 15369347237)) (node (lf 66526426865737) (lf 1130507970409906202) (lf 66526426865737) (lf 66526426865737)) (lf 3457357) (lf 8412580074508629049372))) (node (node (node (lf 73735) (lf 8486367059599694495788) (lf 73735) (lf 73735)) (node (lf 131954281685164) (lf 8486484164185122619456) (lf 131954281685164) (lf 131954281685164)) (node (lf 66527500755045) (lf 16845094986) (lf 66527500755045) (lf 66527500755045)) (lf 1035926877187244043)) (node (node (lf 7822230220957885309074) (lf 864790091615698996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 69823350956087) (lf 9372026965513663807564) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224480056518695862450) (lf 972885279034245188) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 8855211858086892765208)) (node (node (lf 2080595991) (lf 1026920777309962294) (lf 2080595991) (lf 2080595991)) (node (lf 1495237412451287052) (lf 1130531058946473992) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3326223) (lf 9372062965723380514840)) (node (node (lf 126456052375714) (lf 136347495497786) (lf 126456052375714) (lf 126456052375714)) (node (lf 1558297154224209946) (lf 1130531060557086752) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375457) (lf 8412634117704157593628))) (node (node (node (lf 81000834017446539126980612) (lf 8855392013067104190508) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148056213) (lf 9371981922920320254016) (lf 12148056213) (lf 12148056213)) (node (lf 16712081641) (lf 7969876220142187741192) (lf 16712081641) (lf 16712081641)) (lf 131948912001035)) (node (node (lf 88520954929301) (lf 8265060178308352278580) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691323553) (lf 1144034160576118874) (lf 106115691323553) (lf 106115691323553)) (lf 2023655) (lf 819738699897421848)) (node (node (lf 123705863938201) (lf 9371810780636921724982) (lf 123705863938201) (lf 123705863938201)) (node (lf 1745107) (lf 1130491477332590612) (lf 1745107) (lf 1745107)) (lf 3227943) (lf 8264952078723155656732)) (node (node (lf 90068884478223274941366282) (lf 1080983764853276730) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1576312652513886238) (lf 1130496976098770982) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3309935) (lf 9150593952646429409308))) (node (node (node (lf 1543675923) (lf 819754092120686644) (lf 1543675923) (lf 1543675923)) (node (lf 12953510041) (lf 1080980466318344264) (lf 12953510041) (lf 12953510041)) (node (lf 62129856929839) (lf 8560145022098342395936) (lf 62129856929839) (lf 62129856929839)) (lf 1144030862041055239)) (node (node (lf 7969714099905612644488) (lf 8486484157588052852788) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125908377182403) (lf 9372026979807314968678) (lf 125908377182403) (lf 125908377182403)) (lf 1941725) (lf 864774698452910104)) (node (node (lf 15235080355) (lf 1008906379203444790) (lf 15235080355) (lf 15235080355)) (node (lf 119311307415701) (lf 1103472078725873686) (lf 119311307415701) (lf 119311307415701)) (lf 3211583) (lf 864776894657544220)) (node (node (lf 97318390292645) (lf 1144040757645852730) (lf 97318390292645) (lf 97318390292645)) (node (lf 15369789635) (lf 138000118562858) (lf 15369789635) (lf 15369789635)) (lf 3506553) (lf 7527082324569524437036))))))
set_option maxRecDepth 524288 in
private def p22459 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8a45ce8d25173e086409284f7105e250c501826516f6034400b81eb173608346ae81cf033e2ea421f89f081272e640218229173a34945cf8219024a13d427b8b05172a038467289dd105e19744d382bf12862f6c2b1855f04f60a042dd85f311521bbc28c856903c22e6c0f5816d02ea084c0b2812900ce2d744e3809901262e94196800e81c32c145ca8d2510ee2e641148b9d173e04944358281057601e40b280e116250aee4358263008608642798d79057a0aec5ed85630b7614f434a806e97b7010c5ed4d79808608bc2b885f30abe2f6e68d81b31a9e2e6a582cd251732010c1148b9d173e0864092813b05aa01ec33a8d1690ef2e645cf84b7095a2dec13b826510d6250a32dcd3f0a5707041064229824a08a416d81251a4608a611484f30cb62e7c43b8239046e21ac29582bd160a129c25984f309ee072c0e9828317521074583844915e114ae32d81d30a562ea243bc65b173e08a42798879057a0b04420827d1035196e11484b7095a13cc68e81c304ee196c435823710eb21e4160881a90d713cc43582b905822992435c4f313260af44ac465b83a608a461182a30a5712cc25381cb09ee074c20e852b038612b44208a510472298421e843114b114ae11b8291047a21d4435844910ed08a64178239046e28044d38d23045234745008ce5094e12dc25984ad09ee070c0e581d304ee10744a189f1057e308c21e843113f108a667284a7096613dc5cf82bf1286072c0e9828317521074501844913e1049609282a7045108b615f89428453129c25984f70396074c20e89f1055a269c1488285047a280c4548bdb140104961538ce5094e12dc25984ad09ee34946be8d1d024a301c11489a7057e250c13b827b038207244548bc9083a06244f8422983da079c5fb8d1d170e301c13e82e3128635e413281c117c1049609289a7050a0ac445441259a3a339425b84ad09ee08b45008125057e250c13b81c9092d0496115822903da079c68e865d0cb62e245fc8d7b03de07cc5f18bcd169e05cc0e6810f03c62ca45b58569024a035c2f9852b009535f65ce8d251afa2e7a6bfc16105c535f610c82a70cba196c0f681e7173607bc5cb81c1039e2e645d4817303c615a42f9855f1a9a10a45d54d7b8382070c5e681ef180d2f6e0c4844917b535e60ec82e102462d1c5a681f7179135de21f8cda821f13d4087412589ea007c0108b4f16d6043e0438125021d182630586091a0d35666ac8b9a99ab338c5894bc5810e33525b1cb6301aa2e02139c27301a104fe09f8b7b026e2df25a3cbc5168e2d2a6bac5f30abd35ce5c28b67164235c606b80c89adf01e403a8b0c978b07ec0f98bc49adb154c6b5c5f30a5535860218d609ad303640ad4d6783ce2ff26b2c3ef02d1358e03d8079162d04fe09c813f17292d1e0f78b469ac300840254d1597d210b4618452f8c0a14ba118cd150461357e0ea8b1299d30384674429d853a27726aec057008605cc6a681df0aba18142b34d5b805a01426acc4631749355e1f7838c9aab14d4301852c9aa70d1c439c03700d91fbe01680688b1f11f43f740e589e627fc23e89f881c313e428e805101ca0384097451d89f200b401781328a3721cc23e88708a271644037851d0a7d00162ad85630a26146c294858f0009354629c806e8a2f01bc29a85390a26145c294858d000b00140264d4f82da07aa6a6c1730369352e66a8d49802e07aa6a3c123176503c601780f0846708cc0374d4580ba08bc29786050add29a62798a6914c2121452d45738a8617cc29c42338a7a08cc28d8572800b001418a4d43890a2022688c1291a21344e025806f1a2614a26a0c20d1a7f05ec0f54cef99de08ba091c1231a6534f6301855a9a7713cc69cc2db059934de27b820f1a6b084c0ba81ea8b13180c2c442df89e60b7c1664d2b80f634aa699c4f5021934c603785391a5f145c2a180ca9a5b02140684d2b82b6153c2b0c5130a6a01ba2a2c1b30a8a17742b04d2980f6345a693c0e500a134962798d2304fa0b3a691c4f30599348630685d58c0e175268fc56300de146c29e4d1d89ea346268dc1730365346604681109a2f08bc68ac06f0ada344e30185349a2300cc03445e786fe0302290c5210bcd343e26785e18bc2142228fc5f90a3e17942464d0d8992142466884e699e30f6c1f34cd589ea04422bdc4c919a914961d2844f19e105fe292857a82fb05f40bf84be9a170ddc291c5ab09d6148c2ff452799f6149c30445c38b8613aa684c4cb088e139a683c4c90a1515de30385768a4f149c2fa84ea9a0b20f4151882a9a07182429385bf07cd340626484ea99ff05dc00e4cfd8b4e0dda67dc4d10a1515e6305857899f30f9c2d286070b8133de262835f07620f5c05583848b4f17ec2d345ad8c1616b267ac0170032101a679c5070bc31234304860b0bc133c627385c387ce09762fc85fb0b85022612e8089017533be2ad86030ad905e6279850081e303c4028417782ee05e425f4ced81f60eda675c4af09720e42674c0e502cd339e23b850099cb13cc5024ce396660ee459d4ce1898e068c2114cdf899a0ea42754cdd87b2140266dc4e9082233662fb85cb8c0e172a66bc3d10a0133562748cd38a1233462fa8ccf8c161822666c4cd09d5332e66582a3055e1e42665c7a3055226a2664c36306ca0072663c17b037d) (q (ReplayFast.packedGroup 6 0x17cc2af81e11a2e06cc131897a84eb12b4259843909ea13cc6038be11832304c10fc505085a2b6a0dbc4f509e62b8456e848515b104fe6038b651831020e0db8083028204fc16f8142810706dc69f84f30bbe30bc16f82cf04c609d402a803f17f630ec10f806f0a7217cc2a18082985f177c0db8d3f03c22f965fd8bb79876306c61a8b6589ea13cc14f850513c5177e69281b71a7e015401f85df1afa01bc29b86050b2e06dc69f8b8a8bbf06dc69f81e100aa00fc6be806f0a6e18142cb85df17f22c162be8b051839177e02a803f00de14dc30285670a9207842ef829f16c9177e0f084f509e62f942ef4b8b83c201546268bff160a30fa041cb8b01062eda582c2e516090a7614e8c1c96cb0424085800916c9050e0a08143183d06de2798d39036e307c0a181b717c6078402a803f09ea12cc25684f3183a306c21c8d4d0afa0b94216806f15ae2b6c29c847d0be62b642c68495062a0c8461141b79a9a2f0c0a08055007e01bc29d85dd0b6e078425984ad087206dc612cbef07c62fd20dbc14100aa00fc03785390be6157c0f084f509e6309421689db15b60a7c160850517fe353c0db4c258282015401f806f0a6e18142b3854903c2177c14f817316ca04222c5c58b17db18142cb4be58a0a347a5e1c1e109ea12cc25684f3186a30ec21c850513c62b7c56d829f08f62fec6aa8ae096932f7c43a8b48969f2d3c43a8bf8827f04042798137027e2ed413a82ce81cb03944fd4b7b980a21d45ad4b65856a07722f3c18b055608ba28ac5370c0a145429a86030aaa14a402a803f03ce07ac0f68013002e05b40ba8bc30046003c025818b009a02040698253063e0c745b28bed0bce2f92162c03f0589177e29c85f30abe14d43018529180a34fc5fa82b71a9a00fc5bd816f171207ac0d980d3002e098c13280d11725088610c822117c10b162168bda83c30b1462684b3095a30fc0f0807700f201c45dd8c1316ae0b7c60f887517fe118c14f8c3503a610bc625842713f1078e24a8c4a83c30b1461f81e11a4a307a0f0c2c5189a015401f8141044a01bc29b86050a92159c2ef8d3f17fe118c14f81e103c6002408245df858a313402a8141007e089403785370c0a159c5f785df17fe118c14f817303c5177e1628bef189a01540a08225007e07ac0b68bdb085a30d22c0c42b03a631422becd25184914f601f8c3b1aba30ba243c01f00bd0b161dc8c451b0a2ff410f814300aa00fc162806f00ee01e45dc8c0d05be307414f85051a2a361c61884f3092a15f4621842713fd0b161dc8d8517fa0b146928c1c858b14f42dd85df0a7617742c08c45043e050c25684b5053e14141628d6b05a2121c60682d51772039c6ab8168890f34546188c451b0e122424a8487084e310a6c3c4f3140a12cc2568a09038a11ec21789fe9a2b311425984ad09e634526c2c3b91b0a01e40388c0d10ea2d4a68ac4391a2a27fa6c2c3b9188a050c02a803f09e634fc0f58be9002e05b40ba822317a601bc01185350a72180c2f985290abe012c0d980d304c603441678d8104ca30726c1c07900e22d3229fc53f00dd078614f846303c136065c783b9171935f610e8bf9043e30921f1c50507c535ee03785350c0614a40264d7981ae032a0f0c2b503c135b60498d5917552c162318334843b08745824d6b895a12d41ca4d5d804a0c740264517864200fc28b408381b2020a10ac21504322fe26aac23903cd35366a68223044a2f8a6a6cbf504423092697c23d05c5347e14d89e29a1713d42798bf917fa14141dc8ada99cb10b46a64bdb9a3e06d214ec463053917be30385ef094525ee27a84f312f60ae415f89e292a313d42798951148a0b044cf4b89807e2e22161c29f0585154e089815b1a5e154a5c4c02300952dee60281ff17b92d7601f8d12842b087410a8c06960b0894602423585aa08d24bdc4f509e625ec15e893a90f3301c1328b868ad714f40ee85bb0ad521de43b8baa83ff05d40ff4877853e30122c8c5830b2121d610081e690d7355403741ff83fe07a234acd6d02b5196e4c682c115fd17e66b585308107020c06445af8556169615188a88afb12cc256842e8ad313dc2b2c1eb042114ae15285198556269a196c6070af90aee26483db0a4908b62dd85188453177429d41df86ba0e8c6854171899213a2092c6070b5d04362fd85f881c32e7c68e8b888133181c2d24093824a08a469280931a3a02645c480e1176a04e40208c0709ea044400b81eb17f2309410a805700f601bc11885370916181461185670392077c0b98be281c3026460384f5022204340918017010e044c5a78b6b00a601d4013805d0a5a180c2b281eb169e014c6038bf9042a077c0b9817117c607045e640999a3a13d427b822d0576026407082e30222048c00b81eb041d0aee25b84ad09ee09dc69f81c104fa083415d422d896e12b427b82d1057608b432d8276845b0b44435822d19c90aee279882f10f20af442040939a4a08a409282bb01262e6215dcb9f09e634fc15d832d105e21e415e827d10810cb627b852a85772e7c27b852b0131038643589a6813313cc43a882e812706c4049827d05220a3c6928b9f09e602644c98bab0a0a2e9a04cc09904522e746928b9f0432049427984f70582099443c8b0716f6034400b81eb173608346ae81cf033e2ea421f8af08133) (ReplayFast.packedGroup 6 0x1e9c2a7851d01d6056a034c16d00d20712075c0d300a101a60b682e309ea085410e82d500d22fd45f783b90cd603aa10ec4f509e613dc5e08bbb077214140ea84970a2a2efa034c2e300d2010c17180eb05aa12cc2568439186a10b414d89a480d301ec02182210282015462683b900de01a429c82630be6157c0e681b302de2f7210ac00b09ea13cc5a08b1719aa2cec16a85051489078e042827b01750716171800b164a2f845d98c19008603ac60941b5808606d20aac4f71a6a079a075c2210282015427a84b7095a13cc1dc85050106291413b80eb0e5605640aa83e100de08a42db4173854e1dfa082c16d020a04240fb410589ee083c25b84ad04ee002c27a8b2117ee2f7c5ff8b85077209940f18818801300b40fb829f09e608840a0805509ee0ee45f780430012181429b855d0afe01bc082822b043a346a082c1410586349c0e2400980aa15242b381050011042614f816d0442050402a84f509ee083c084821503e601d4413862307722fbc03781730ad5042600584f519aa042458641f7853e13d400584f7164a304c1dc80f9039a08345e4882703ee356c5a6421d857e20d40e6820c820b07b43f78d1102262dcc0408104842b13dc10784f5169a2d5c1dc882703c707345a340cb81962ffa0b6c1e3001605b20f1c1d103bb12b42598439001613d42798b1f16822cc466a821f1675017e435805e838b0ee46c0826517dd05b60e88b2882871db415f877e827f002c27a8b2916662d0414f846319aa2772085c53b0bba16dc5ff800b16422ff46028b9b17f214141dc83e107ca33a2065cc05096612b45fd8439044a342a004c1dd001205cc0858be907722fba005cd25027e3074005813f0126032c5f18d3f17f2118c2be40cb801604fc07080cb028e307a065c143027e002c0708b9f09ea04440438b6b01ae05b46b085290c06150403e803f019504fe0058093027e34fc10a8d1d05be08c4618813f1a7e085427a8111010e050c0b68d1d043a00fc02c806f0016024c69f829d007e14d43018529038a118c0f18b66838b14d43018529007e078c5bc413f801604fc6a68143046207140058ba28463050c0058093046234fc10a8d1d02da0b7c10e821509ea0444043807d1a3a002c049803f04ea016403785390be6150c14e82c508c635e45bc42c5807e35e45b3429d853a2e4a13ac03f17fa2e345b6805701ae34c2118c00b027e050c6a68231038b13d4088808700fa005c68e816d03d60712118c00b17562e945cc813f085a01640058b9d00f200fc5ed851702de2ea40e78b9682db01dc03c8d471b05050e005809302da15f40a184631839050e0b68142842b002c6b6416d8386002c04984f502da30ec5d18111002e07ac5fd8463186105b6005813f1a9a024c27a84b7095a05b468e811104ee005c03e808703d6071403b8071042a08c42318bb902462d4a10ac4ad096610e45ff8225042905b6005809317562e645d28d5900b221d40f58b4302da01c416241c58016024c01f81c500ae01bc29c85f30a860f8c2318be9171a09d45b643e3807e2e4c5bc827517e9071601f8047038a2f7c5c2805904ca01bc2b98d7285bf05145c98b8d053b118c5c2427584ca35c2118cbc102462d6a112cc05085a2f7a10ac4f3180a2f7c5c2850504ca263a0f1c02101ae012a0f0c5890a51050e00584f5173e050c5fc41c5801613d45d28bfd02873524088413f828a05245c78d1d174d002e692800b00f207840a181c5027e304a0e2c1c30286078427a81c5053a15f20e2c1e102860a7c0ec84f309ea278c4ee84b3095a2f9421c89db090a16045fa414383c2002c03c814317ee34fc13a8c0a828707840058071096612b45bd8b4f028634fc5ff8be5038a300c21784271a15050e005807116922dec0f084f5096612b42798439178610b456b8adb028611f4282832103c606da0a1c4f5151104260f98826810725ec4a8406985aa2542005cd2503c208c469f8be505be050c02a803f044a020c1188d3f042a01bc29b86050b2e078458282df0286015401f8225010608c469f821500de14e42f9858d0a6e18142b3854903c213d4279829f13ba278c085810900160024040811303ba07b40f981ef00d2121418b406996f22d6c5ee803900d10b7e0a18055007e089404182311a7e0854037853b0bba16dc5fc82df07c514562458ae087c730140f083e318690b7e1188d3f17f230140a18055007e0894041821500de14ec2ee85b70a6e18142cb81e107c62e2a118c23105be07845db42df8462306c0a18055007e3534037853b0bba16dc0f08c250286353416f823117f50b7e16f82248463050c02a803f1a9a01bc29c85f30abe14dc30285670a9214d43018529044a08c428a829f17c633942be4515895a12cc21c81e100aa13d427989dd13c6042c08489db00120204089848503ba2de429e81ed03e600ec0348b5a846312b425984391a9a050c11281e100aa00fc27a84f30a2a2f8c5fc857d085a2b5c5ed8adb02da11f40f481ed046114560a18055007e353403785df17be14541728be88bbf12b425984390286015401f8d4d00de14dc3028597044a177c16fc1eb05be079a2efcc05171610b468542df82da07b416f42259a4a020c6058083180e050402a803f1832089403785370c0a165c0f082751a7e2fdc09f8b8a85bf015401f806f0a72))) (q (ReplayFast.packedGroup 6 0x129e253851c8a670164029833c8a3b144428bc6870a2b11d428645118d1a124e02c80570925129e02c80530bb60894253850f88ee143631484f1854e1962086c10d0bad129e19e867a8947016402b846d0d0e1a34249c3f708d5121e05b813e8543091416082a087730d741e0415b82b60ee402e42df806e01aa0f0c2df009b0784026442387a604d2210c02d00d5107e1b3810e883b11dc1a7441b86ce0f1c08743ed87da14021f2c407097d0f8e1ea84c50a010f861eb850087bf0bac185412b825614021e2c35f01cd0f0e038801f00950ee6297855087170bac1874389892614021c3c01b06190e16260850087070f542804335898e130414b42eb85d60ba425f433389b605b2198c075005207ec18bc0531a89017e029805e862b010c5ed402f805e0142002c04500090c4e0298486809b00fc026404b807e012a0d9c04303650b7e022831480bb014c02e42c5808a0c4a161c045062d0a7e02c8332853b016419a429b8bf6173213ac6070b3509962f9855884c3180c2ca42358b0e1532118c5870a8d08b62e385c48457171c2da42298b8e16aa112c5c70b4108862f485d8843f17a42cf421d8bd2164a10ac5e90b9d04de305813683ef182c2e941f38c0a155a0f4c5f1094504de2f684a280d301dc01f8068822b00fc09b807901b6008408a8068811300e404441dd898610720e2c4c704c106de279851082db13cc286416589e6143a0a0c4c109e104fe2628384824713d41e2410f89ea0f0a085c4c3083504262618422820f130c20f41058986108207cc4c5071503ae262838681cf13141c140e5898a0e22070c00b1675037e0058b368197002c59640c980162c92041c00b163d02060058b1a80ff002c58b407d80162ca2037c00b167d01a634a804a8057037c696400f9a76002603480091a3a002c0078b33183a30345c681c7039a08840208be917a609940b781b30ac616ec299802b024634cc5a9811300a601d40fd802900b900ae0048069001e002c59981c717d207345e9816f183a088468e8b8d008209940d9855b0c0615b425b84ad04ee3034080809305c62ee403d82d5126608bc0ed81ed1acd003e27a807f038e07540e6800f01f204440088050801f34740408101001e03845f18bb5180e308c5e6813900f605bc10b805917b610ac60d400f85c6347425b84ad04ee0164080809301060cc468e80810442032c27a811100fa021c0378bb1175e2d7c132816f005606cc007822d0ac501be27a8111010e34cc08981450442347404080c900f60b540378d170a6a07b430181e70a9e056c06a8b6303de2d9a064c08117c22da45e4887902de151406440cb9a3a2df45c38b81027601ec16a8d1703da07bc0f38b8480ff016468e800b16522c9458880cb043201040a282e31ac62c5c03f82d503ce07b468b40cb80b234cc0908113024634740058b25162235bc5868b0f043201040a28027019621ac02e40cb801607b40f981e7164101fe68e800b164a358c5888b17028a0b540658b0f00fe03540058d1d162201042a98d328197002c5908b2509ee043c586820f03e60a6440f40c980fe035406440698012074403440818082010c5c140698202024c0058b331682118c6a58b208013002c0048069038e2c4a034c0090016020400481c701960a7c03480091a7e03940e0800b164a13d427b8b1b041a07da072c00b19c5032e0048d3f0016071c5904081838e2ca2034c1c3001301a4004816d173e2e9c5d5850517562e740058b13094e12cc27984f701f207340408031172e125c5d4841d1742122c2068af48103002c6af406982da00245cf8b9904422e745ca807b174a016409d804300de14d4301856d00162c4c11a8bab03aa122c5d4400982da00240348c1c806300c4028406980162ca460f83b903aa15f460384b3095a13dc24b84311846122c0db400982da002c0048b33188a30fc28281d5188a30345f484b3095a13cc27b8108801303ac034816d0016042c065800901022cec0ea8bef096612b427984f7092e10c4625848b085229a407282bd15fd02060a084b7096612b427b83b90a0a020c13b80e7020a0154005815502ca05a4089812907ca2c3c1f080810b7a041c2c1854a8197032c0e2410b844205040058b4117ea313402183b9010603e40e6826317ba05bc0b481b307ca158c2dd85b907bd03ae0b6800b096612b427984f701d62ccc5f48c0d188a30fc28281d50213125c2188c43091610a457f40eb82da01a400584b3095a13dc00480eb02122c7c5f7810583aa125c2188104821303ac06584b3095a13cc27b81dd03aa09f424b8431020a312c24584290cb60392082c4f509e60ee428281b715be11ec56d40eb81960b44110814100aa002c5a080f9039a03ac5ad802d001601445a040eb97ba01d40fd80ea8197002c59280f9039a032c009802d0ad207a2065c00b00a22c92004c16d00d2002c0e2821501962c7c5ef8bef021200245b240cb82da01a40e2821500d204140b684f5019604fc14f846300122772082c04302da01a40e28221028201540828109169601d4085806e842b002c27a84f71682301443b8c4d039a0ee41068bdd03ef07bc41341c583ee2fda075cbf50086345a034c16d05c608840348be9181a2ee402182d500f630fc0058b33177231140a0805509ea13cc282806f148a26b429a81030c06) (q (ReplayFast.packedGroup 6 0xdda29ec8910556256229ac2ab0d85149e01c80c08a3b17e402e45118806138425f422b845618442d9822108fa119424c85068a1f0b04293450d87b2019c09a44f1855622ba253c8af056220d2251c785055e267222cc3f508210c461f4822d0c210a261e7850081870f3c07340bf8186004405f420388fa142208fc53504060a24341811f0d0a129c34983db072e016402a83bf024a08d208fc11f07661a42144c3cd09ea047c34884c1051214343474289879a13d408f86910982140414485330a1e19ea144c4a70d26016402b859903ee156a101c679094e1a4c02a805900a60a2434282030a7a19f41ea83c90cf6147434142038406047c34883110cfa128c148867086230a2427886290cf2047c34884c106221a0c27a850108ee0c2623883588513047c34883090c520ab41588671051218fa184c6790a820c2408f86910982144434384750a02116425a80e70cf9144633c8541023e1a44260805900a6144428084770cf61a3419dc2f5067514461848679096a144407382f70cf915061e7853d0cf9144608f85410d210c2618485110cfa0c043438203070213c4314847705de047c34884c10a021506256868d02820fdc249843b081e145614d85d68a230c24278862908ee19e422cc53d023e1a4426083110d0613d4280431180aa016422c83b8861319ec18882ef00b2014c19f859903ee0c2417f85110d0d0c26177805300b219ec1018311067e16640fb838100760c34184811f0d221304253869300b2015c28084ad0d1a0504234854a89470abc155861d016e18fa188c67b04060bbc048867900b2014c33e833f00aa01642ce85990b4e16b41bd83b907321a0c20d868486130164029856d0a860cfa101c5570a82080c2b9851508ee081618480150621080e33c85570cfa128c3428541073214f408f869100b2015c10282f705e61a1c33d851519421074101845d0211081633c85570cfa128c3428541073214f408f86910982014c02b8c2b18ce326c10285008a8319e42ab867d09461a141cc80590afa1a1c17b854119750cee19d8543092515062be86790aae19f425186850732016402985410ae600f4188834d18d115062be86870cf2155c33e84a30d0a18a41cc811f0d2215040c4828d0c7d15f628a85738cf2155c33e84a30d0a0e6429e811f0d22130402c8c3d0a01150602c8c90894719e42ab867d00b2015425183b908361a0a251c5570cfa14f422c868309ea16cc11084a30ae61a3a251c11f0d221304251850088b316cc110811f0d22150417782f70d0e15b422c85738b660884253869300b2015c2ad454186ba16c42d3811f0d220dd41d082950c2514f629e86850a820f441e383d30b6219ec341861d0b4e0bcc1ae857d06f114f602a805900a60e642b983b90a7a1a0c30e83cb0cf60bcc19d859d0b4e0dec2bec2af013a025c338863f050e184a2b9c05900a616cc10f85730d060f2c33d82f3067515ce09285c10732129c678869288b31a3c22c810b095e05022abc4a70d26015402c805306c21a0c29b83d5079e19ec342851d8a3a0efa2a5c4590d1d11ae1ed83e886c30f241b0813e823f047c2fb8556823f047c34385d50a210f0604c85cb081e12741ba411f823e155c2fb812507821a142a0854b0cf611ac2ea856d0a73130c280446b80aa016427a846b0d060c0429c454b8aae17dc2ea854b0adb129c349805900ae11b42ad868e8a97155c2fb812507821a142a082750986047c02c8053067e0bbc23585008a7706a40e2446b80aa016425a84f501ca14ea1e0c5570bee049413a811f078219f4235854b0cf60bcc33c454b80b2155c2fb812500aa047c13a83c10cfa0ee4341839b0bfe08b41e584f10c5214d4033854a88d701642ab85f7024a047c13a83c10cfa0e6c2ea809900ae11ac1ba43c1894e1a4c02a805900a60f041df8683079203941778301067619ea2b5c30101c9155e33c84a70d2613242ab8685074a13aa2b4c23d092d159e1af80ea8aaf129c34984c90cf2155c275455f89720774085803d05d20c2a2abc11f072e0e7c33e83cf0a6f0d7c09f45178602041208fc5350a6e047c3418091016e02a433e86130746155a08fc05900a6047c28b868f08da128c23784710d0e176c33d8629044a157a08fc11f0d0a19641e384f5054a18fc2b1c4c70a01145e253869300b2015c346847d08d217542f1848d0892145a2afc33f056a0ac417c861d0c7e02dc33e455b8d1a11a623e8468823f024408f867d0736016402b855b0bee02642ea837708d71274235455b894e1a4c08f867d073634022a1c1f70b3108d62e083e6823f047c2ad861d02a2150a08fc091094e1a4c264805500a608d408f861d0156184c1d483eb04ba13aa11ac2350b920fac1d286788ab702dc29b4559880200722a1c2b30a850efe1ed83be8783015402c835b06c20f022abc05500b20ee41ae8cfd0b6111ae235868c8aa705641f5455188020ffc00e454d87360ddc048854b826a052c1f5454986c2043a1e0c3c10d05143628685008a8f02dc0e24545815604fa2a1c613016218fa2a0c05500b20f1c1e7853a8a7b015402c83d7079a14ee3418539877219f229ac61d05521962253c535094e13cc28084c70a6f18fc15286588a6b196402a805900a60aa430e83d7079a0f6433e86830cf60ee428ec5b3043e0cf2286c4710a19) (ReplayFast.packedGroup 6 0x35da2acc24309a604da182c10903ba0c142ac4ba785561d8241ec2b110792e961568806974711342e24ba19a8620425cfc2b10e8d2e763a082ad0ea92e661578b9897370ad44054b99856a1fea5cbc30b020900d601a806a972b08e45c34b9385561d7a5c7c2b311712e36114837a88a30ff422881dc97171d6415788b2970f067c1064b85970a0acc1528618970b18541548630970714ac5864b8182a6053c3964b7d89be10e25bdc2a90ead2cfe224844d11a90aee48082bb11a52cee59f8b3a93b7276c3cf4b7996f22a341d5872c96f30e941d4870c8bd717ac15582a513312dce15289ba8bb305842ec4b6d854a279a588c2a516212dae00c801501812da615188a096cf0d740338b65873615342764b638546229a57fc8a3054622e2575caeb054a2bfa5afc2ab16b70a944cf4b57855629525a9c24304b12d3e0c38ada969b0da400e4b4b855628ba5a4c09b03bd2d1e11c82128ebb134415f85088a9b0f642fb85ff013208b42a6418385521d720bac18302ea0772348c4cb0d2216c22e6c4430b992d0e22784e6968312042218d0c894312841bb4b3f85660aac3d24b3b8ed20abc4614b2985661f32534c5f709d921e65948a688d131a2443c4b378baa2cce2f1848c965b2cb45684b3185ee234a596c48115952ca615982ab0f4d2c9623e848515991ac604e809b0d612c8623e848512412c7e1b584be96370f042fb4b17807a0c3a589c2b30edd148e291837a96230aac4d54b0f87360dea586c5a5117d2c1604d86ee95ff0aac4ce4aeb913e0a8c45a425d87d609742764acf88f62b3a570c57f09d518ae34a862a95b708dc1094ad988a60772551c47d1a192a863b382af1181183e110860f0a1129a63b582af118906ae18281ab0209291624085868a2b145420849e387320e6c54e49dd8bee139a313c6930c4d276e0a886fc92f70aa43aa495191760abc3b0479b92a20acc155879a92a31d6c15788b490f31d9415788be90ef22ac154876690eb0a9434e47ef8fde0acc435c2a50f11206623e85968fdf228c154875e8eff0a9415987848e571d6c154889e8d2b0acc152878e8d270aac15982a50efd1a2615582b30f41190626484cd112d189e3138637855e0a8c3a9462d87320e6c46b462b91520aa43b246278eaa0aa444c45eb91620a8c44d45db8eae0aa444d45d987a61762287c4d10a1d0c5e03a83168b9f10fc2e740cd87620332115c47d0455171e26285c68317008c0c54583887e160a2ebc43d08b10c4e03883128b330aac152864e86770cec315433f8562189a19dc4750d110a6e11b8d7e844b0ac431641f7867e08943218635067618840fb863708e618f4320844b053507de02c8053067a16640fb85db0c810cee31a805900a611d423b863d0c820cec31b429b89260fdc2eb81f9053610422edc2250c86016402b85b108d2047c26c8648844b01640298224867f016402985eb0c860896237846d0c8218dc31e84930bb60894349833e8bd71a542f5863708ee1caa34ac6950c7a11d4395c6210e1f0a9c3184695889618d2349c2f50c6917ae29982250bd61242300c60106191a4608684ea801b12ec21a4005801a0012347c2a505461b1a251c4a305460aa43cd468d8d461a841cf86ae8d0f0f3c09f4685889611142278aea8d071c54221870e8cfb10f422584491545160654e8581152d147600f851c83cb101400e417b82f6079228ec0710a3a012a33dc3d30c2119e626f842e8ce307cc2ae45cf89960fd42e784e88cd70f6409a458587aa0392298c47309860cc61e8817884cb0d741ba415b895612941ca407380e6056a0d9c22d0b0901760fd816f042e0cc402e82d10a6209946ba818b0366094c131829680bb07ec02e465b864a309a32cc4b901c918fe16e82c88c5317f4276462382de06ca30ec481057e161a309c54302e1033627180cc8c2311c4280460b88e63372304c3d50789181e04c837a8c0b0f541af80e48c070ff40ee4437898e3372219c437095e10ca300c3d50a6d17ee00f8d128ad70d7c1ea856a8be7132428345138a260b0a18ac16f062917c607b837f076d07861e48500801b003400181e08bdb0fd420745e98796158a2f2c09b06f5177e681850a870711bc1c145b9879a140211ac5b904690c5610b8314800b00140da441f8796107a2eec4c719cd17660988423010e04422e9c5d30bb21a9c04d87c88bb3025404e871e8ba71b3c3b0809711dd173e2fb85cb081d136626c816c8b9b132c27345c786be138c25f449f893e09622e2c2f70b7b0fdc20742c789ba0b1c0b243bb85ea1134207422b87b608ac24e849b08ca3484283422b87b608ac1dd45bb8992139a2dcc399089616de17b83c08b6b04c4097803300d916ce12580a703890eee1ed83ba8b6311ec1fd84648b5b11dc033820e8b57089c24745a7853617920f4c1e90b4308a41ba459f88da14022cec4ff041d166e1e783ad0a6d165e160857a8b2b0fdc208459386ba0dda2c5c4cd0b1516360b183f082ff05fc134458b84d213ac0bfc17f0c010ef61ed83bc819b03341af8390830306040c184be8b130b94161858b0539062e0b7818a8b0f133c2844583889a112455045818886111c21f8a9a8aff18242fa457d889210542b9ccd909d115b61568a368ab70f4c1d6848786be121a2abc10d08cd152e24785438a4217f22a0c5f70132)))) (q (q (ReplayFast.packedGroup 6 0x104021826a9a0f089c2484c9b85661ffa5e0c2a5104521ae04b837a8d7b100c21a45078996121428346bb90d61af41cd86ba90cb2184432839d0d8121ae1d483a310b9169e24685a7081d1d7e3ce828510d61d7a110c3f7042a088464d841081a311f406882e3044e2f0259bc23b05c517a627a85e888cb2cdc2324379855618b212bc5cb0132105412b837899f700fc6bd42c585ca0b122a2c3d70a8916ae29085aa8a87150c27445418a82139a22cc5cb0baa116464dcba5030e07641064c9188e208ec24b4c1b80d6084a5f2c4750cb204125dac18103d52c7e26b8b1e883b019c20e4bb389e6167a0d5c4770355145e23985168c6f0aac31b419788ea065a02ec07100b92c7e1d981409123250c1528890861700ec1854779855e1de22bfc57f0b7512be1ed8cfa830b130c236845b030a33840d181dd097212cc25d84af189a07142f8838c9167033c6754873819e0e4a2b4c857163d06161a981848abf116c2368568830b11b422d818504ef08e424b41e787fe0bfc08541b9821207741ff830a830b11b422d849708da116c0c281cb0211061643981e70abe0c1c17f823d10ae0b340c282ff060e215c00e84e3019e070c13b4185880206540dc818490e7072c11e855f08b611b408481dd10e612e414b80ab1935157e22d846d092e157c23684c3001e313236dc2bd0db5157e236855f08b6125a2afc46d08b6157c11e8be519222ecc5da88b3055a341a5f2c62d055628da5cbc30717c9065e200819703b905d60ba81ea8a4f04d409880870a4d030601d80c0932f265c535499f88022e5a176c36905d922ce45982a51342267c1ed8c1a984b138c6124d0d85461fe2683cd010bea333c68682bd054a341c40283db1005343615587f8972f11b45cb4d0b9a4a0022681c2b9112d034615b857a811b02340684bc582622f1409a4cf399e626d41cf89cc99e70e6c679482985620a944144c81854e0a944084b978026006c5cb4c778476084a08acc8118be32a4638811518ed328611d81eb0419265e50582b9132d25be4b18967073625ba0bfc4c902fe3402560cca1158133f615e893499e70e944d84b1f89c62c7a678c1dd09760ffc20081c501460072424c84d07362122673c249049600725f2c2ff17c9215e1268ce68733215c432839910c133a61b38c9099cf093c00e4c2f985e1c1c1d48a78985f0e8c1cd870a985713246174be5816e338a560c9ab05822572549ca9317ca30ac5604ce59a4600224d6c9ad054a2312671c5b3038a092400e4cd5940612144fe4bf589c60dac12784be952b2a545fa4cd3873624e251bcbe9143a28dc1cc8a4c97d32fa41cf839b14252a561cf839b15291bd615c86f499772674160894e99430afc15e894699370f5c09f80fb026910761ec841c99230f340874c1b9332267c4cd8c1b133922e615e8a44916722e445888b7116622d4634c3db1835314644082c1113131361e98500989711f467947238d960eac46446b98e460e7c1d186b88e4721241d586ba8e231c8c1cf83a30e211c8e53e83ab0e450eee1fb83ba932b1324266899495c32b844964c4588822bf2621cbe309cd30fe266857294e70be45394c3d812230f2599c5cb166529ce17b8a7294db0be417b8a6c987b016c09a4c3b88fe34a261ac3a90d912f0e23e844b19e52b8622588d68c53137c25f81e5880607920ddc4050375178e1778bc285f70bec07241f588fa07d2296c4c915c106862f184108327064c0d0801c83eb11240fa426184c214b22f1c2150c5107e60d081c483eb07e42f185cb0baa16540fa8ba4903713b466c85948a2b0ab440d406380c619aa11ac3990469142e1d7853686230c44285438587b20e120fcc3f7091e07c40fc85151749104e177841298630aac48e460f8c1e2e961fb84668b932c8423d8924846308c42e4483d907a0aac5d2483d907a22ea617ccd309d530ae1d38a80820f068c0834c2586d212fa611c47d1781307e156884c983b02cc0d681c498370bcc1cc8cf904c92ffe5ff8c19806e04ca609c47d0eb916c619785b0981b11f4268850698172efc2a185cc837706ec21a4c0787fa041a228c46d08a130162368108843f0d74197839905e60dd419c821f0b51300e179826497ff01b40994bfd88fa12325fdc01300360c2a1dec35d07792fe617e810495272a4c5f24bb787360e7c1d1870a8aaf155c2744bb5976e2ed2284c4d10a112fde1fd848508cd2a4e1ce83a115252fd656183a515052fbe23e857a805700ac1c74be997d228b2316c62d11ae24441cc88f68c5b2fbc31683a511912fbe466839f11d92fa61d28a0e97cb1cbc38a83990e4d2f8e26484cd0996263a5f0c401032a04125efc3a50d912f761fd847b08cd2f6e227844512452f4e22788d0979b249c22788d28b3f130c2cf422b865e08aa5e4c51f0b75138627081bd07fa114c2184bc386b6039a5e0c54b02e12efe240844309192d96227851f02e111be1ae8b64870b11bc1c24bb5976a230a1e2c39707892eee66c84e6973f137c25f431580f60c525cec03d007203922b9c5730b7916862d085d097332e6415582b3173d2e665cc8b9c94df0be417b8a6e976f0aac5db4bb985f20f025dbc2b110892ed6156880e97672ecc423c2ab0562211a5d9c811055a23125d8c0970db12ebe25284a9085d2eae04d8b8d971a17425d4c3f50996) (q (ReplayFast.packedGroup 6 0xf242a4457186be15c22d2c471194111be2388564877b11d45ca43b3807233fa017c0f3005d079605a80a503c90ebe17c839b1a650b5e16b825c857713d42dc4163963613b2070c0e1161905561d78832823b11c41f040e181c2249c0b1890d052224a45e6811d09e613d415d892a823b0a444948155023a1d941d9890115fa058c486847700ce0f8423788f28767107c0aa429385822d020aac16301c20d6208ec1130c55040e27983e081c3058c57e847104762434469810311e613140f089010c560f5c67b83e102f224ac69b83db1ab6038208bc3db0bbd040e58182930206245c22685b714d1040e1498afd020617dc68483b2820713941498099024a0474472811702061694495411d813209d4179834106f6099408e890119d21d9208bcafd08e2049404c829302aa23cc2db89170986040c49584f319ba18aa081c4c302c6243428181850eca040c1e58901077a045c2c9415595fa13141ea815502050a4e0b1890d074a0e9c14989288b4b111c26c891e85270a4c369454b8a9613a22a0c0d316d50ece135891e82c7058c1d688f30cf2245c199892b0b4a058c1cb83b3125216ec2a085f68cf30ccc4958355124e0ecc4948163072e302c48f83fd08a619e22d2c35507662c222a0cb3107810ece1d981638b4a22fc581833302c61b4c1aa89271256150448f88a9181515060b185a5117e202c3b283330d1224ac5c386d30eca13245cd89170a821314081835f01ce1a1c01d8d230619150626487650da623cc05f83a3012e16ec5b78541020617dc24e88e50b9610ba5cdc3cf078e23cc48083a306ba025c2a0468986aa249c148868912512e1e1358b9a90170f4c6a543f18902343a0b1c80b076a058c1f84b09979a24a2405c80b051e22fa583c39f1805202e1e982af0ec9040e0818765056a140423b880a8d13112461782b50d11058e0af81628d13202c135891682c7058c3444b03852224a2454c3ab11a5040e3b284f5012622a408189009603117c58f4afd90160a9c4544af988ea08dc5c345fb8bf62bf42428b028bf711f42408af880e32c04584847b160d014e029803f00e217ea0f9c16f03f601d401481f28aff04f409d857e880b10140f54b3388fa2ccc2de45a78902169a5b5c37f16d5361e140827b017d00ae01583f0973f0ff45cf47fd854a1ff26c2c46d03b9360e1fa842e90670d7c1c64747854a20ca128c2450bdd05f60be825082e705cc3a382a30e8905ce15681729b030ad4154883296d700ec5b5830e802f005c00d8bfb060a0c3a6bec8cf118f231c17c88c8988b02cc05181e48e4300ec1c546a98d521c8404b809d0da11c86390809511e12e9623e8ba4969b0b240b242c585720b0450f404d863a0134162408b81162d320f0c47103c12bce2a881a913d91a160d48ce28b0300cc035449f8b021a1424f844d088e2ba224fc68515e610243428c4481eb03d401744118b9615dc24f8410968f11c40ce8b468b0b339c0e2442f85f2103a181c3030b09100e201842e9af711dc1094d6993660a8c5084d238032005405d4d1d9a3a025c04d87669a3b1f3404a88f48b4f10f41fa85a6985f247c2218926976f0d7c6914aa58496028c29d4a9388f6111424649ed88ea041237ac2ef08391b6e15388a28cfb0a944f641a7834e02e40e2426b88ea067c13545838db61bd415f82c10dcd16062c085830cfa2a924d6ca930e3b30bc5db83ab074a1c72351c6a30d4a0e6c35744f1935a0a8c2784c39854a2672422c845054620ca5f9c471047235724ffc68f054e0ab444c498f9a3a27fc15c898e97cf262452b82b913ed2ec65d889550582268a5d8c2bf057a24fa560cd1d057e0af44a046f58db61bd438146e58d8e0acc34f46db8db61b924cbcac1132d219603b8d688f970a8c41246bb8d7621923b1c6b10e511a3e15582b1054a207a215c68f0dce0aac3624429989e30dc2168bf0884f109c214842b1871109e5f9842717cd1aa635487cb01361d8a36dc6db0db91ac63588bb10ed533f615f8cfc9af325e44eb82b9147135de15782a30f011d2615682af0e9135ce50b82a313710dde1ae809706ed35c60d184509adf0f4c0bc4d6d88ee3372006c4b100190c16239830488270d6c24e84131a3d042e239810a9ad7356c109465987aa0c0432c851697772eec2de4d67889a179a0aac06708ee08ec2d6815519b935860ae80ab0a1914e623a85389abf01ac1084d5d833608326acc2f90b7917e62fc83128d871b0c370809d0d35355e21c84609aab172c20a4d4f873e0e8c3644d4d85561be26a5c16107e1305e1118217182d2b8e10b81b485bf0d1c16f49e3898e1304262862d09860e640c48ac713c62b8a6a2c39f1a8935261cb8d47894a12ac1c64d458756113438f4d438f9e026c3b44d3b82be0fc22abc3fb08f6110c2ab4d3988f6123269ac22704410f8626283e09a670f044ee438780260e1a5c4c079171134c623a82129a4f067c23a81dc9a470f5418080e68ad315a400e41db9012229c0ed891e83c3131427a81e08be70f6c2f9402d805a01b22f3cba3073e2eea2b8c59b079e0eb401d80e683e715746ba81f30ae2179a690c4730211347e1eb80e4837706ec35e801c9a3b297c4d282c112ad346e17a840e8a87150c2484d15898a0a2256cc01115b1344e4068d11854a20c256cc019061909ae1fe8ad88083) (ReplayFast.packedGroup 6 0x4fc46680ab18690d96160837285370a1c3fe85eb048207d419989bd138230941b282b707820e5c09f80ab0dd20ea414d89b4827f03e4033813e87830adc0b885ff045a17f429089bd046e35fc4da83e70a0a12321b2c1710bea333c266820313750a1e0fa83d70482133405b828707820d9415182a708160e5c58d892701f204fc0c382ef00ce15f442a440b88160a1450d440b858211242dd85f5199e102c1e482851421102e257855b050a284a1b2c1f504820a1c1e084cd066626f46128365072e1af414282b886cb02dc1eb8b1b124e061c1b243c1816e0f5c54d89b7058214dc1cb8c2b08fa2a62143c33313820a8c1428a1e848324d415182a512960a1444141f583ea35ec0fa83330bd609045bd82a511b2233c46a888311ca0b04143837395460382143c397101618b2120c1f50ffa17ac19989b7136224d444d89c1184a134415981710f0217dc1208397101633ca120c9dd07821bd44d741f583ea33040fa842f066607d4205837306c2090414382a90f561ed4382839707360e8c3d6868d078e1632382c2c115461eca143c361136e26c44de8781050e2e6c15a89af0bd22082162c47d180507d60fa89bf05460a1450e41f583ea0a1416241f5848207d41518705072e1c54405828b13591c5620d8a368e0b0a9c38287b90e2a258c53f82c1154629f238ac4c9054e13d426389dd0e2a214c42a8d6d14e1214e16085bb0bee0f0415384f5098e2a8c5378d6d10a51c5608984f518321c523dcca9b12d20b045518a988e0b0ccc54f8aa7150621645cd85e914e907d619989b7136207d420d8cf283eb24d426689c1137a16ec4ee85f7135e172c4dd81f51a96208235ecaa3137510be61286bd19390a1e4d883a3050d0f461e885dc8817270415487b886e7363449a426992c60e8c36f4241850a0d84162824105162dbc13483a31a4509a669a86f684832e1c19982b9059609a465a828b076e0f4c0cd8c8d153a2dbc69184ed0e0a17dc04885cb0782071420583730482092c2f78d8100ce10ba382c4ed0bee02642c98d6884d3118414581d3039e0ccc15c8b87153a0b643828b6f1a4613b42fb85f50af21c5426682690122077c53683c084d3133426f81c5097a090413480c507291c564b1896d17362582162cc2517ce2a7215cc2b912960ae416289988e0b1c1c38987050e190ae648282b919fa25c2382c71517361c12660ccc1137d363615487708ffb1ff463b4d8b970e04741b04d3585461ba2617cb7b185d0d96177857c86c335dc69a8998827f0f5c1b0813f06ca36026c4c2a50d913606088813281f30f5c1b0813f01f20d941b181111b01340e1528d02829b086c0a681571a2d3606495830c98ef31dc4104d239a4626fa612cc25137d35ee65e89be840f356c10381d69a971bd42de433188ee0cc26a1c2f90e091e5e15787b28e931d243cb82b5106d22c63ab8797056622c23abc2ab055e1d5a69bca1d0f6f0abc3db48d7943a0aac46b47a985f21ea25cac9ff172934d615182a90f2d34ce23b81789a470a8c50e45ad83b2089c2d6442f8932133421789609a1f0a1446b4b9b88922e6a684c0a90a19127624e842e9a070ac441045a185f20ebc24c849b0b42103a2d5c5fd0b560b8a4eecbb913b933fe1d18b9a985f30bc3c04cdd99e626fa668c28f0dd1330615487b6997b0a9446b4ca18556233a64ec2a90f691ff615387fc98ef0ac444d4b7b854a2dea617c2b3113530964db84491379306640b8d6d0ee10a1e14386e8842311dc03382109807148469a848e97cf0a8c50d8449143909de2388276979b0a944644bb1851e26b2232c32f08f60fec2324b9b977229a25cac2a5119d2e2e4de82a710a92e1e5c382a7054620da5c3c821055a26625b7cb6f13612a7654e89b696df0a8c5074a9d85462852540c2a5119529ce5408a7315392d065a1844f0a3d2cfe0d48212966302dc2a384bd1a3d2c6e05b8547097a04fa586c02700e5031e06381490b152c260e284bd0d0d2c0e05b8d1e8a97110c2a54afd88ea0f82570c19b0a8d152e265847b0a950b660338d7a836706cc16c49ff88e2158a21ec3f5087a103a495c03b18311d363a682b3101924a60388cb8924f0f5c07c4825854a209248fc4730c0515a60b682ce88cf0a944fd439389c60e4c67584b5097a30942b441ef89d217dc2ea854b03de119a2abc4cb0aad22a65c582ab1151213615482a50ed11df6159891881af035c029414382861df43ca474f999a33443ae410d8b9a04345ee46ad998232742318cbc8bf70e7c1cd884c813b3474356809d0da9012e6c08793054e1d3a010c02100ee036c02540718bf601c20c9c4bd06c60d940c98546922f0be45c6842e921b11041fa8d1a920b33f44e047a7833e08e460282df04251d8e35887630fa2025447c414382861df63be87a705821dba061c35f018524064808d43012e025447b49018e4e1abc04e86d6857b0afc15e887e91e7340c45748e5967e2b823bec2bd05721df2469c159029e1e2245fca53054627ca454c2b30f3121de52982ab123121965d88be68ecb268c157878a8da721dc15282b30f211af6224844f136e0aa43d74689874a220a1c1c2a5120902be262838281430284057801c84ef117c13b4139827221922f4c4770bd1100e26f84028cf307b44ff42fb87aa0bea2efc4df0d7915262388c768793))) (q (ReplayFast.packedGroup 6 0x5fc4a8840d126a137c1e3844f0efa261c0cd8ccd0bea15e41e38987099210ec4f982450582099c0d8800d086207141428c4519951df62a2840d126a10ec238819b0ee308e45f987158426356c69f81d68a8b0a2c206c8770fca1dc43be87150a8a0f1c2268971099a026c1d184eb04b217dc20680990bc91f9643b8963099221dc49a83c709ca254468085f7013221540bf844f0e662464562809b05660aac12c87e514a6061c11b82d90bca0bcc5574967911a0a9449f49658876324243bc3c709ca2544147896502fe113c43b4965926a215621d885492c7351449347b38f66341249ac935050a0f1c27280c512c3113468283c709ca031422687b3855a1eca4a8c3c712971394226817e926b0f1c272878102fd249e1e3890589ca0312403c3ab073e1c7a3c0c44d1056201c153878090570a94158882a91cb0a8c45d48d193f6111c4de46838d061c4a453c06103710bf617e810a91070a041db427184e2075a1b5c36b10e50f1e19983c689c30c04085446784fa1a3a1e3c46711060f1c13d84e110a7229c2218bd288cf119c2278443078e138442948ab84a60ac43a6446788ce111c44182a51379119e441846709c20f1a42fc2b110bd229e490844711a9202640482a7114d203615882a5105906960d28577901a0a9c45544a1856a1d9a0d2c2b11a2106560d281950039096627585f7013215dc2508258919f11d459f48cd87fe100405c468581721a12441c4e5078e0614236843b0f4e220a465c1851731220e1e384e5030a09ec13e8b9890e7138c439420f806a083a16dc2db092d21661d88bb690ab08e4238849690a70a944dc484f8556285a205c4870815212e45e82a5134920fe41f82a71349208667a8bf4902f0abc35347b985521e7a3c5c2b30f151ece15389a28f5b0a8c4fb43c7878e1eb415582a304f622923d6c27d13460a9413d88ba887f0a8c156882c878f1eb4226843f04fa35ca036c3c70a010046008806c8c030d7c1ca457d8546227a0b9c173055e0ad4154881e817302e42be40eb86be180407547ad887606f421941478992051a3c8c4ff092d030e2b883ad061a030a3c0c89b089a22923bec8d9089a24723b8ca83089a2b2238ac737089a1c5a385c2b30f451c2615287908e0b0aac50d46e985661faa2e1c5c30d7b0aac343c2a3115519de15289e88b8726a415288c08b1b233c15289b68afb029c00e43c187821d84152878a8a8b247429bc2a513ed14b6217879e8a1f0aac4a84507969623ba243c2ab05462292235c8a5054e201a205c40b134511265d3879e885f0abc15988ba882729441018a5688170a9445d43c185520acc4524391854a27ca1b9c77d0fc90da64a582ab1105077e0ef894a86b70da4314429b844e150a143c7b105662342119c2f90ae5077e157877082ff03144df80d5050a32f206acd23018b05fc06282a901a905fe05580c50f020a145bd413f85de03e61d680c280570f3c1af859b075a00aa06ac2b3050a226a062c36101570a1c09f83c1018a03541cb817f0752077c11980ab0a8a03e425a80ae84670f5c1d483970a6e02dc6c441df99ee1ba20bfc9b50466055e1eb848681ab0a6c68085f5199e055c0bf82c101aa0d6c25781df150207843fe41df858234042fa8ccf095e09142bc84c904ce06c461585f70792172c2648a8b07ee121412881df15110d6e1228d010bea15e426482c104ce06c461585f70b962a441fb848504a22a3c0ef8233854a23320efc35b07ae02dc20980e5030e0bbc2a38bbb087600320bfc29b1a0217d466789b513760a1463b81e113660f6c2838c9108aa26e20abc93502ae0784153881682af259c2648965028f0f6c2e140c587820a1c5d8813f050e0f04205829b06e60a3c06240d5858234042fa8ccf151a12bc54384f5079a0a9c5ca884e818b0b04615824502fe031468085ff045a17d466785f701320edc2178147079a0f641c884af07d629dc3848a6d01aa0dea0a3c3b70a1e0b046158d010bea15e4266824504ce088c0bf81470082333c1688489089233a40ef84af0e1219dc15382a502ae212c465823308e208ec608856283bf29e43858a8501aa077a224c3b7058230ac122817f018a34042ff822d0bee0fac1c8c4cd15220fdc2428251151e0d6c26f8390885f0b0454684af19d22a1a1b9c13f050e0f04205829b085e34bc15b89b51a0217d466784af06e510be4da8d010bfe08b40a5846b06e5102e1e08287027e0ccc4b88935085e0adc1538817166e052c4b78d010bfe08b44b3846b081510be199897112de259c29683db081733a44b243c1850e0f041d6880a87830a1c09f829b0782102c1cb880a88170d5c1428bcd1a0217dc04c82a51afa099420d88ca878326dc4d883c1074633421e0c16107a634042fb827501320d5c4d782f9068230f41bd429b8666270414282a511b10a1e09f829b050d0d9605b81930d0d0a6e5c385eb1b1612dc5704287850e0a6c1e08365054628dc509850f07b633a45084365827e0ccc1658364878304fc19982cb05720a6c1b28cdd136a14b41ed837399d226ca1b2c5eb07a62e1c23880090ac50a6e19989c10546287a143c94b054624d209fc13f03eb26fc15182a51a1e287209fc13f03ea30ba120c15107d507d609f828506c104fe12081f506660a1c2f587fd05360a9446c88cf11aa23941b283971016) (q (ReplayFast.packedGroup 6 0x16f413584e5018a352c31446eb882602ac0cd8ae101720c2c1ac46e785461bbc2de861b93ca154c37644138d3a23441358765015609ec0cd804f06c20eac0b689271256337c26685f70bfa17fc5dd85d5045a0bd4249879908ee09741858cca84bb14841d581ed0a4a300c24883eb027a11fc03d81510c36345a0b6c69d07560abc15188d304ba1e22055c27b033609ac26f84e50616258437384130dd602ac151804f114e232c4a7816d103228e2375c4e50dd602ae1cf80aa8dd7139437583ab0155104e373896103360c2c13d826b0f5a21c44aa8a53099a33342fa8ccf09b2104a438c04f04f6254413584df10e125462fb84e70b76133426c895e8f5b1b9c4b0819b061609ec135804f054613b42fb85f5199e25444f8893f13e6133426c87ac92a309ec13584df009e21c6438893589ca2542438c04f114e232c5a688708dcf2584251893507461a7637382af05461a7249ac4a304d61d9413d804f09ca13b449a85f692c3137c40ac35f075a0e3234fc69f056a1ada3b7c76f056a20524a8c5b701551bbe15189e70aa61bba49ac5b7018924ae49982a90edd1b9e34f82a90dcd249e3ce82a91341210648f8841054e269a48fc2ad054620ba3bec4530ef9239623981dc914f27441518a328f33229c4cd82a90f3123463c787a1934e0aa43d048ab9156232c4ee89c9054628a2465c9d3054628d2455c87113ba22ac15189370e9e272a438c8cb147221c44a748cb8546275c3a78938917f139c2fb85cb177616dc1dd8629054628823d6c8650826080c3d6430b88aa0c2a3c7c2af05461e3a455ca2b10e22532453c2af05461e0a3fcc4711a291c666598c5d063a32ba21cc4df097610e225ec0650ac902e625e825b017119c633881b48c070bdc17a8718861711c411c82e99ad61dc2046c60308e613fc27b84c709be1fe4046830b05d20e52185c30b038a12f41ca4807809e1c44403839f07560fdc68d87188e430e7c1d587288c530bdc17a89c28717131c1af859b0ae2029c31442bf9af232ec15f82a3127107e6263872103f20e2a43bc39f07561c9205cc2fb049202e41818ce690e31334434c4e710ab17f42908bfc88272194209482591ea0a944e94801904a2004153889e904b0ac441247b987ae04ba3b2c76505461ee23a7c47d0e9d06b602d8340816302c42cd4199816e2cc468f81ad033121465778ae915ea213e242874e907f11f4576483992120e6c477481d96c622f2409c8e511491f1e15282ab13491ec626684cb130511260308b46885f10bc22447719a82075a0c8c0130322306a3a2cac1131d10fe21f883e8e730acc492468f92ae0abc3bb44a79902129a341c771054e0a943fb408b8d060714059808b07191a0e25e838c8cf320ac23546078c0e0ab415188128c0f24cc15388148bbf1a3c33c8d0d0ff5151641c82a71339111e1d187c682ff0be4515404f89ca10ec027817f0a8a127c2238745099a181c23a81971a4e338414584bb07fe0bbc341853b012202e42ef83a30a45181e0278545088e181c2218b8a8c0f2144153881c888f013c2a284e5093e05fc1e3843b089e111c4c687b108ea065c6938ce1051612ec1ff82ef0e7214ec1d58ccd012202e42fb860715991ec62a2804f089e111c43882a711a115163d8854502fe0f1c272843b10aa02aa3d8c17f0a8a013c3d882850e911516027817f0f6210ec2a2884f10ab11b4429c1a319e2361425d8c1c909f1134027844702fe1ec443482a713dd1ec61e3843b0e0b11c45f9819b0472331c10981d70516356a2a2c17f050a05ca0bfc3c709ca10ec382887702fe151469384b315fa21dc02788550f620acc42947b587ae1c52382c04f078e139421d854510ee21540bf8853033e0acc3d887b5046e213c2218704909f013c42747b588ea1ed2107c20f041921de027844f088e215449082a511a1215642a85448f6b0b6445382128f4f11c43d345458a8a1ff23d8c7b108861ed240ec8d1088626e23a2c3c712d6110c4b64715976606122efca7b088629fa2a2c04f088e10364068808809f013c1358544809f013c20683c709ca05fc2ef8715034620722efc7450bbd06660cc8cc8903b10ec5cb8c068e8b0a1438ac04f0ff9177e02787488a8b013c49344e188ee0f8a07ec333132903ae1fe84e0809f03ac13580fd009e21da07ec285089e013c0d240f391260a944a240eb809e113c22688bf009e113c22689f3009e113c2268544809f1d141358745009e066c3a2804f08e210ec11c8bf305161c52050cd5b03ad013e3a2881d047211c421d84e5078e1034027819d03220a5c21d83b10382177c05080ea809f083469f85df03ae0a5c07e804f01e603aa40ec9650e891e06158881c8e8b1d1422881a30e8a136427288cb0abe1d163a289608e9b2554151893e8e8b0a143c0440d881a09ac3a2874d170d1d163a6874510ef113c3f247f992562ffc12d83de8fcb1f9415182ad10611f9642182a713511d36142874c8efb068c48f4753857e080a3a6c7fd0e8a113c0d244a18e9a22ac2504745881a09ac206845109ca13640c281a30e831d1415382a9054a1d023a2c7530ff20acc3a24753856a0ac43a9477190fe0ac44094545850a0a9448c440d89b210342a283c709ca25440bf828b100d15162068935087615143be819b12a22a7c2278af508e21dc23bec3c709ca) (ReplayFast.packedGroup 6 0xa4e06587a1019621040d380cb14c2133427282c9011a296414d8a5107f2299414989a68537023452c819b009e139c2fb85cb087a0bbc0c98a3313ba289c14d82d88593032c07080cb0a55069e06581a7108107c65658aa9121a29f20d3c1a7019623420d3c1a70472013c26680cb09ca0b240f8808d03360b64151821f04a327444f889dd138d087e0c982ef13e2173c4fc41f1834e032c2d741a78196234406581a7011a2e0a0d3c0cb09ca0b245288239009e133427385f70b9629641fa874303360b645138bb9081e19b451940cb819607c40b940cb843e1d0c06582a303e20abc04681b707121d3c3ca40cb834e032c23a8743009e133410f84e70bee17540f882fd08ea023402781b71996074c377825085fb349c67084bb05de14ec04885230945069e06584750e86068c0d381e7060e0bfc671837f0702075406f856284a32f741b7421f83e21d0c065808d0d4e05ca04ec09d1a3a1c920f8c0cb009e0bf40f88743011a09440db808d043d094626684e70bee175404c827509ca0a8c1fc808b154a068c0ee847504a21d3c0e988cf05b2357402d806103b22bcc5ee82ef06822ae2128caa5034607740cc825103a6233c0308af305de099420d89de84a32b544278acc83e3013c26682fd09ce17f429085f701961d0c046819906ee013c26687e5061610fc1fd847b021a123c0f88ce9103e20ec1ae825086ef06640d184cd09ce17f429085f70baa026427281dd01160ddc0e98aa508ea233c6ae806103b22bcc17782650836290c5ee8a3e811706641db81a303ba074c0ea88cf0116037c2588539025a14ea1fcc475034607740cc84c309b635bc1db81d301172a940cc81a3119e0b640308af317f6022a1bbca351a7228c21b7ca5f0e8a2a8a17ec0cb08da116c42984e50196177c164c45b033e077414b40cb819617ec3d9425d848a226210fc2a3055a10fc42788348197013c10f8ccd0bfa14842fd8377011a032c0db88510e9e34e457641b7859206da065c377033602342fd821f04ba08e419980cb055e1f8442787e681970bf423882131ab6131c66685ff045a17dc2e5836f009e0b6410283f905e6032c62686e685fb0bf44278a9687f32acc4278aac86ef17ec10f82ab1025087e12e804f099a17ec27385f70132102c10f879f0dfa025c1bd8377147a285417985e91449087e0468a4f009e133427385f5199e087c52b848510ca161a10fc08d149e066c26384f307f2294c11c85470cf60b641e68a47142a289410f8a3c87f31a442d68a2519d20fe2382c4cd1ace241234ec9dd1ace28322fdc25d099a013c27385f70b96141e5d1890484bb0974185825d0a0e128a2a3c4f313fd141e3a1825d011a013c2a385070bf60a8c4e745fb899a2eec37582a30c51141e53d884f0a0d151e2668a2f09ce17dc2e585bd05de1f2a12ec74304ba05cc02784cd04ba139c2fb85cb03260bbc2de87b284bb151c3b2825d009e133427385ff045a17dc2e581930ab60bbc3734547809e097426684e702db17dc2e585bd05de03e40c9816d12090e263fa884f0fd5097602784cd09ce17f4290808d04ba293c1c485fb1a72294a1c4c4cd09ce0e242ff822d148e041c1f543898336131c1eb8547142a12dc05c8a250efa0e24382425d809e139c2fb85cb0b7a0bbc07c81930baa124c2ff822d0bfa0234263892706c21a741dd879907aa11dc12e8ccb0e0a342c1c447cb883a1eb651083bb141d1e9e1dd88a88efb17f429085f70b960eec529848d08fa0ccc52b474389ca0a5a385c70b11811be630e8ad28a9725ac4b6854b17ba089c377c1d91ab91a9e22d870488b325ac199896908b212144b841dd88ea077425d86a68a0f0ccc54144518a0e0aac22888c88dd71bd45dd46a7983a33c234bc45b18091a1615782ad0e8519be15582af0ea119b6177819383262c0a32cc2af055a1a5a0ccc1a3033116b62ab85ad0a95186e28b88cd0cb117ee23885e7898a0f3c68a81790b670b2c00441a78b662bcc4f684bb034d079e23a81e7032e04241838684820f041c5c089db148d168622d87a687330e6c2d0430585f60c120cccb9703310d8e27c8bc485fb0ccc54f42fb87fe0bf20f9c36305f5055610b81f280bb007c02e404d89ae0552012c0250099005e0098016815702ac1cc44518b7a0eec6b382ef083a236a1fcc32f14790bc617883f9081d041e3cf86a702b21f62055c8490bf60e9442e408d85161394055808d020e0e5c0b981570d760c2c15682a707362682083c27b0156181c26680ab011a041c02788410c360c2c5c385e70f66068c3be845106b1186e13d80b70326181c68f84cd05de2eec3d981a3172d0236055808d020e156c2a2c6b9055a104e20983a3073e1bda209c6f90756283a083c0ab02e50236055804f108202340c381a310361eca046c0ab02e6156c185804f04f6181c26684e70bee104c3d9845307fa0234083441384f6102449a430b8a8a0ab43e540c588a6301a055c4e501561bac4d680ab04f6066c135861b0826291c13589550dfa337c2ff822d0bfa14842668a510cda19bc0f6804f09ca03141858a530a4a123424883eb027a30ea209c61b0dd6104c13d826b009e13940628a69009e172c2db88a70776352c510461b815609ac02782a309da17fc116861b009e09ec15184ed0bfe08b42fb85cb0dd6104c05586ef009e))))) (q (q (q (ReplayFast.packedGroup 6 0x33dc5f4407381160a2c2ef81df035a01cc26681fd009e0aac12e82d70b422a820fec2b9035b022c14581ac83730fec1ae8558835b06b403982ab099a013c1b441ad835a022c67b81b8835b01cc155808b19ee33342fb85cb099a013c0d681fd099a277424341fd86ca23820d6ccf708a101ce045828b00e505b60fe854280e7177c03982690b420d62039c269099a022c069804f022633dc14d81a90152071425d824909ce27b42fb85fd0bfe0bbc10e8521045a0cac04c827503da013c0398265144628ec0b681ad08dd0cae0d480a9038a12dc23a84c30b7101ce5168a21141e0f9c1f5832b068204f400f80728537133402784e70bea09a4045829b043e0fe4209835d026e0fec135884a88272d6c45b43f988ea130c15d416d882605b214dccf7053509a60ef85df099a022c02783f904d214b43cd89dd115109a606984cd09ce17fc11685f7013209d42e5811303da09a434e8a47142a2894209c3eb07ce0bcc1a0813d161a2c3a1fcc08b19ee0ae6266804f05710ebe0af8d0887130f4c272871487030b5c476437784d60b5c48541b9833e11b422d844903710da615186bd05ae228a1b2c4cd120a359c2be42d785ae150a1b0c3f7081e178c09b433185de2bca15cc4e70bee172c45887a7085d09a63d68a2e8217114c08541e785822a8a0efc28b011505b6333866914360fac24683e7092204f423f8d2a811705b4045871102da079c37f808b072e077c15786aa83cf09a404583ab02da1e5c0f3426982da022c1d18269075629f2134c08b075605b41cb815701c20aac0f3c16d1431077e0ab85ae82db077c0b6808b03ce1b841cf86de83cf05b40ef86dd03ce0abc34d41e783be05b404586dd072e055c29a41df83ce022c1d5816d03bd079e04583ab02da09a4045839702da0eac0ab836882db05b40f385450115079e0f3816d01160ae432c839702ae0bf615682ab0d650ae60b681e70d6e022c1cb82b10d8e055c34f41e782da022c1cb83ab0752079c1518c1f05561d241b2889a83cf022c1d5816d106e0a9c4cc416d811613940b6833103ce0ae4157868c859321dc38942b98116104c0f3c2fd02da022c1cb82b9059206a430d81e71612074c2c088ce85930ae4198816d099a013c16484e90bee172c07c82ef0b7a205a164c2b90662133402782c885730cc40b6808b05720abc35283a50d410cc604583ab02da0d8217ec2fd02da1b9415782ab0d310bf604583ab02da22c2149c0f905de16f4287425d855e2e4a0cccb8f0f3905b6266808b072e013c272816d098e055c14984e90bea333c12e82fd07a6066423a87151ade0ddc1cf87130ea61c5a0ccc2fd04ba0a4c266804f09d217d466785f70b96022c1cb816d02ae131c0cc8905073e201c19883778e521d4c39242fd81160e5c17e816c84bb0a4c266804f09d217d466784e501160e5c0b68157098e0eac1d1837707a6097423a8d6f0e2a29fc3a98a8286ef022c1cb82fd82ae1c72149c08b072e05b40ab841282db022c14982fd02da0ddc6a786ca86ef0aac149436f8d960e6c366416d899a013c27485f5199e1394262836f055605b436784750f6a35bc36a87530db105b6027816c86df0aac5ef86cc85fb022c1d585ea85270a4c21542c982da1bf215cc6fb074a1bda149c08b07460a4c14dcc3911690a4e04583a907561394266804f098a097423a8a131ade1ed427484cd0bea333c50d82b90406287a12ec08b0756241210fc24304b905b609f857281970f6438a408d816a02942a8408b8196022c4ac87790196022c10f804f12b213b42fa8ccf09ca05b4046898b052614544c8895907f2264c45c89428527132c4c8804f09da17f429085f70b9626142eb843d030e0bbc0c9897713ba25cc28a8d0705b1087e065808b12b2139410f851504d61a9c14b421f8196022c4ac89850a2a032c04589590ef208e4065808b009e05b4046819b0332262c16c897f099625cc1d785cf0cda25da0b6c0cb0a7a022e065816d01160a6a0b6c0cb02da087c046808b009e0a4c4ab895b0b9a17f42908d3885371a143b7429389da17f429082af0d1e34e43bd416d843e0234065808b009e1a9c49584ed02da17dc2e582af0ee6141c3ba416d8196022c10f892b011a1a9c02782af02da1dd210fc0cb011619bc58988808117032c303821f0e86022c04680cb009e06dc5f18c430bee17f42ea852105260a6c23a854b054625044a2847b16810a6e02781b7188617f4290829317c6156c151893f0dd622aa149c95b17fa257a10fc0cb0e86022c3038199898e19ec19985b28117032c30382930332032c3a1808d009e13940cd808b043e0a8c49f8939127a25044a283990b5a24da10fc95b12ae132c086821f03b20842149c0cb0c0e06640658743011a013c0cd86a7047211c419982d917c6310c2fb874d117e116210fc953129e25541d7894c8333032c3a1804f03260bbc0cc84ed0bee17fc2e5822d0b7a2554371855312f9069e44082a51265032e06582930f1e0a4c065891f0526032c0d3804f099a139c2fa8ccf09ca0b24046821f07f20a8c14d421f8592066c046821f0526032c0d3804f099a139c2fa8ccf036e0bf41bb89dd06de0b6415182270a8628021bbcaef15ce1874578436f95762ad430e8abc85fb2b4437c8aca85372814500861d13f1087e14980cb059202340cc82a3043d) (q (ReplayFast.packedGroup 6 0x109414682850516074c0e781c906b202e44d683b701be0b2c06a8021022610dc0168997192a32946458c5b00ba0d246324021859605ac0a18c95194a31f46458c5b042e05bc0da8d3d0a5200845c48c6f01b234b463a40b985722cc405c815685730f5416581730bba0ae403e43318662211215fc2bf0e310c963d587a90f5d0afe15f8c57064232aa15fc32506363162149c7071a861c3205ec0bd0075085615f821505250b9e01682cb05cd0afe6558c57063e32b210ac323063231620a1c143057e0d0c10a4365876e26b465a42e7932e0b9a1a1c0970b050cc615382ad13550c3e1658583037232d20c7ccd5141506361878b251659000e0c68003031d0cae53382a3140d0c3e56a8acf15a50c2e1a5856485cf118424f8928842b21944cb82bf0616113417b837b0b5208a410a85ff09ce1264207429b85360b9c563430b932e0e7c15f42e785e60bdc558429b85ea0bdc555414f82a2053c52641538e5e054c38041b9853606e2025c02d00950b5e6568c5b064a32d215cc02d132d01b627a806c8537113c22687328527316c18e8cb084d311ec41f425d8b261f5a0ccc19910f5095e5f184e8804b01e4012424990da0a9c4fa42339a4a35fa05cc5f1076e02e40e242318d1a0e841d587ce835313440d441fd8d72077e43083a10d8106e639e844b0e6900ee01d830e835b0d0c10240bd8032005405e41ab835a1ab418e81aa835b318462a846318c506ae6628cc308c6327a0d4c47d0bc105560b7815515c5069e23983e283330a9c503415f88f6163a06ec23101b903fe5c6843c81cf154442b85c6814311c405040cb86662362058c04505ce144a050c239037a1154050821281530a94070407385f22212016c1df005a069c15182ab10fd00b60168841005a01cc468408b87360faa039c08b051601cc01685ae80e700b404580a900e60ebc5c14073805a0ccc532807314c2133402780b109d217f4290826b177e2962058c02d011633dc5198a2714a20a2c17c802d099a013c07084e90bee172c056c49d04ad02a6016804f00e629840458cf71466292c1cd84cd09ce17f429080d3022619cc33a85ff045a027e24683eb07ce124410d813d1a5501ce01684cd0116013c272847119ee28cc03983570466289c5288a19073e2772039c02d011633dc51984cd009e292c1cd84e700e6289c033854d06ba107c5204073899a00b4272804f011633dc5198a4b0736139c2fb809913ba294450c871505e60f341328a40805b022c14585df01160a2c054808b005a02c404f84cd00e6013c27485f5199e02b429880ca815b066426682ab154203fc12e40a9816200b404580e7015202b2073c073005a022c0588859013e107c07340ff87360b5a073c4cd009e13a42fb82ab0bea333c04c80e702be14c4286809101fe23e460988f481ff03fc60988d903fa241a07fc90303fa2352073c4cd09d217dc155809909ca039c07f88fb0c5a1bd413240ff899a0aac07f85ad07360dda07fc90f16ce240a073c4e511ea18b41c040cb85562a846098878813f027c0b9802d01fe039a04fc08b005a01cc266804f09d217dc04c80e7035213940658637015a35dc1cf809e8353216427280cb0945066642c879a81cf02c40b980b101ce1c143d940e7811633dc18580b1805a01cc027808b01620a2c31b40b1899a087c145840a815b06a423b81c5016212ec5fc409f812202b404f833106f502c60d481c50b0a12ec0d5407381160a2c2ef80b1005a039c039804f033214c426681b909d1066601683d901ce066427a85388333013c045802d00e6039c0cc885904d606b20ccc859146a16b41358a3081cf00b4045804f03321334296857305de039c1d886088373170c42a84f08333022c016804f099a06e40cc421f8dea15ca0d6c4cd09d217d40d685ad147e2d9c52441b9899a13a42fb821f08160fdc2b986eb06e217ba0ccc4e90bee172c67b8d4b145d03fe27280ca80e7177c039802d09ca032c2d040b184921a4c44c40738162013c045802d00e6133429680e78f36359c45840b1809e022c016807307620d7c1ea80e705de0d5c26681990a5a22c41d28bba80e7133467b8357083e01cc5238a3d16ce28ba039c4e5146e1baa016c08b00e602c40dc8173076a057c1e980a9084604bc01680ff083634620dcc0b104d22e62058c08b05161334058804f09d217d4667829303720aac5508c13053506e603980b1052606e423a84c31ade133402784e90bea333c2788c130b850a4e0dc847500e6139411985a08373022c14581b883fb0e7c2c941b9809e022c03980b1099a13a42fb829303720ccc0fe82ab099a13a42fa8ccf057223ac60988e68573133427485f5199e17dc2e58d590656304c48c42938b9633dc14941b98162013c039808b057206e43cd88a9099a13a42fb85cb1ab2143a195c4cd09d217dc2e58d5918610ae623885e700e508ce2618d6f030902c60ef826901621334027879b115208cc29688b1073e139c2fe85210b421c2c5fe829b866621e2119c79b099a013c119426980e6022c0dcc3b507a634ea0d6ca351182290c0dc8a5a816301cc07c82ef011633dc058804f187e14b423a85e680e7077c0d6807304d209741d2875684d306b40398199074a22c2124c2a512f506b6045828b00e6022c67b81ad09ca0de20fec2a30556227a0d6c0730116) (ReplayFast.packedGroup 6 0x3cc0b982a51292077e3098bfc82e7077c344888a8147016c0368003009e097413d825107f203cc1358173054a028c4a0427b805a267c2d2825084bb01b426183d3055e094602d824b80061a0a02dc06d0006013c26184e5099a09ec1258475005a0afc12883d70f6a05e427485f704ea09ac57c8adb03b2016c12e82ef051a0b242ab834111c60a944e242c981c20d0415289c6851b133427485f5199e0a3416482a5125e2c842cb42c993f6277c4f48a09090a17ca146c0e1054a2802128c02d049611d457c81eb17f62f82125c27b057e00b42668003009e13a42fe85210abe0b240d282a5056220a4146824b104e208c212822b04a2129a164c02d0abe000c0278577051a068c26c84a6857f09ec03684f5079a167c1ac428d851a0a94158880d1a7220ba15cc0030bbd09ee13d839700da202c016427b80da0f4c261827b055f11d4685850085370ac41254287854e228213dc28704f6013c26684e70bfa148400181a509b20a6c15282b11a0620bc549882c853717f4290828d81c234e4404428b80060692143c06d005a058402784cd09ce17f4290827b0006069414382a505620a262538bfd105d0a1e07080d1094d09ee1c4806c84bb0f5c4f6808d17c9096e152882684a31364406424b854a20ba118c2c1095d085636d880483bf1904434889683bb0acc152876c82e7224c442888f01c21194444406d831e06e423a8adb15f209ac11b8421198e075c22d835903ba063c0dc847515b6108411b826b15f2331c0eb845b051e000c02784c300da077c04e817301fa139c2fb8099042a0acc12e87cc842b23d42c9890283bf000c0c781b915f209ac0ee828f03b213940ef87110aae08541598231050d08566a788f083bf000c0dc826b031e2be40ec8475051e0774261806d009e13b42fb809903be03842ab86a911e2164c47f41f980061b4a0efc2a505661a542ab878c83bb063c0dc847504d608dc56d842115f2331c0eb845b06b206ee23a84c31a160a220cdc19b0eb106e60018740836f0ad4159880483472ff4070419b856a326a0ccc2b30f89064e2fc83c2831f000c31340ef81de0e520b9c2c910ee0e8c53f41578e422a0c1d1871682a70e7c132414f85d602f60bb83e4814724ec49b80a3017a250a0a1c6a30752111a06ac04f04a102f61978690817300dc2b240b7853629ca059c38705d6101a001c27b00060a140db40a399a624f203ec90d1209012e26689dc805f113c4824003850a0a340168331005e000c6b886a6805f000c1468285005a265c05b833117e6076469f802f0546251c4fa8a0b09a2183c0c7803b88aa10ca017c003050a0a34016833117e634fc0ec819b016e265c52a895d14d626ac26882a90c1e1e94242844914ba10e422a84df038a028c0dd400d829e00340ac87de801b1c040a787a480070a34142802d06560a14146807d050a0b2c00681a3051a00b44cb803b00e2323c017840904a602e40f681dd000610ec0e981c90aaa329c64b8d3d042e188c26885e080770034142828d005a09ac198402f850a0a34016803b001a0a14165828d005a265c0258071017211d401780bd148a18342ea87b7088a32e40e98d5d03b22f74059402f805a00ba025c00d051a0a14135804a817b00b415787ec817300b4198402f805e26aa05bca6301670a8c501407d805a00ee50582a314d5008601082a3005f0aa43d240218f260abc4d5400d851a0a14173802103aa07340e3800d005e008601080bd0ab602e41468285005a265c165807d0076137c0fc403b804202f405c803b0166092c05b840319cd02de1e980370836360201dc0b3017202f405b8403007502ce05c80bd039e07240cc84c704b602dc05980a30076342c1ad40b9851a0a140168153017a0a1405c802d033607b40c98425051a094c0e981c905b20b2c06a89970536315c6448c931946062c0b782170ce102e605e819300420a2c1468285098e00b40a18173059603544cb807d017206e40ab82d682e702f40108143050a00b414684c7039e071416580d5132e12dc10a815787de0fb4211834908f1050e142802d051a050c0a9c2cb01aa265c15f4143817a07246228b7c817b008405e81530b360a34142825b0596055a05ec0bd050a050c10282df068a05cc0cd80170ac9050e14282cb051a0a2c0a98d37028602f415f41b983be0e842b640b9837202e20a9c285005902f60a980bd0b3600820a9c285051a02f406a82cb02a610ec010828b028601f401683ef01720ae414d820518da315c06d8c7a817b054c0108285051a0a2c1d6843b017a0b2c06a814300fa0fbc01680b905720a6c6968c5718f6036463942b987a205ca0a9c1c9039e054c0ccc4390389054e010828b051a0a144b0815282af265c03e838a82a702f416580d50286085205cc73b0e7a1cd439f8b330e6a0bdc3934021851a008414282e680bb054c3574021804207540e681c7005e003600681c480430a34142828b098e008402e82cb017202dc0c983d7005a265c03e850102ae2b641c38479033209260b4813483330184201801c82af0f5c263828500fa14041458193016e0d340b4866a81730d6402e828d050a0ae202ec021051a0a1414584c7135a0edc1ac80df0596035402e8d6d005a09244cb819908960d9202ec9ad076e035418782cb02d6050c16b8c5b18fa02f406d8c6e8043))) (q (ReplayFast.packedGroup 6 0x4411b82308023032c674801080570ccc06a80cb0056047401dc2cf001100ae25381710bea15e426484090056241412e86830582091413381b10076165c15280e1054e2e8212ec1710bfe08b42fe821d0bee09d42e581f1056220bc1dd882283e3228c13d889c81e71154037402b8056035607980cb051e13941db89ad01aa1124147805101be08ec2388497059e073c59b8adb1a8e04aa079c0d5019608ec11840d5851e09740798409120a13944d684c902e21a0c2fb85f50af203542cb8245058207c41338455036210ca06ac4c908120354314857283e3172c2db840d090a07c212ec0cb047a08c61678d7e81e703cc0a1422193020e944b840cb8006189c06581dd889a102448240cb8006032a0b1c30702c5032e0ee80cb06660c1a0eec33302c6032e0018231037205c42fe80cb08ee0b1436981dd02e217dc2e582310196102448285c50442090668580ae84430acc39541dd846206e40b885fd019611dc16285f5199e090412e81dd0e121d9a0eec477047607841108485192211540ee425d82e208c42fb85cb081224142e2877f0eb5090611881b902e217f40658477058a0d5c3694231800618aa09cc483074a05c426485ff045a17f410e852507d60f74282807b0ac214fc2c5854f0b2204e4161832883f305c42fe852117fa20c20f7c1710bee172c15880e107ee16542bb84c908fa07ba065c409019507763ed87770faa08c43c640cb8006032a0a9c2f702a5032e0ee80cb03f1077615780cb809e0774159825d03ba0aa40178187048213a42fb85cb082a0bd40654241899a21fa0eec04f005e061c13f81dd099a090213fc04f0ea21334017818704830904274425d805e061c0b882418bee172c20a82f5120900be001802f0c4d08560b885fd0a422efa017c333005d07e6152825c81fb000c1e0402f805e000c12883c0805f03f401783a504a207e413f890483f303f401783a905ce07e2017c1f9005e0b44159875e83f303f400181f9074a176a0fcc003005e1fba07ec04f01fa0c1c07e800302c71dac15488ae81fb00bc1688163054a0acc3af80fd0f060acc15882a50b7617fc11685fd0a4217dc13a82d103f214cc1f58491091a185c2bf819b843634a207ec02f05a2058c159875f056203f410a874b03c2051c3de416380060abc0b185bb0bfa14842fb80030599058e07e8003005e08540cd816311bd08562dd85ff045a17f410e85f704ea172c001802f04a209f43f7819984f624120b1c1e105ad03f614780fc8287244c47c839911d503f613e804f01fa00bc16882b30ebe13940a1800304a213b42fb809902c6174c3e487bf161e0bcc192416389ca00bc159814309da17dc168875f02c6066405687d082c7094415984ed0bfe08b42fe821d0bee09d42e581630f7609ec3d5416389da17dc0b185b7064903f602780030c82000c017825109d217fc11680fd121220e436782410ec103f600180fc827f353c391407d8e361c7c179870c8097180c149402f84fa000c03e835504a2012c16f802f123101f602582511295012e025896100f9012e147804a81fb03f439589dd055d012e0018251078204fc15282b303ba0a6c3bf804b0f0504fe00182af057e33fc395407d851a094403e832f07920cc427485f70baa0854159813f0fc61f843df85b10fa504fe159833109d217dc2e585f5079e0e5c09f82c90b2904fe3f4813f0b9d085600180e100fa0d5419884e90bfa1484199821486630ccc5f1432f851a0a3c00180fd05371dfc1d182e681fb0afc1d1872a80fb000c1aa825101fa13a42fb807d06e50a36001835504a20a343d884e70bfa14841b9829b05661f8469c87e28537139c2fe8521122a34e4070428d86aa094400184ed0bee01f419984ed0bfa14842fb85cb00060a34159829b12090b2612a836085370a6c54983bb0f810a6e3f9829b0fd10a3627685fd0a4217dc2e580e117fa0cba10ac2c9051901f62e5821505661fac03e87c2842b248403e88e6841320a410a42078412081a197c8eb124a2434065432b8b7a17b457d41b7836e1d7a187cba910dd0c1e15982a50f290bfe15289cc815b172c05642e7856621d216fc2a50f150b5e0a388dc859b172c07083bb17fa2352164cbfd0da50afe34c82a90d890abe3ac82a9113903ce15880f284f7243413d429b8902123213dc3a507ce0bd41dd83db06721624193426f87322774266898081e7219c42d839910c502b617c80ac8157139431682b10155004600880f284a3016c135827a80b7094415f84f304f62bf4128827b055e016c272826f13da12e414d888310e509be128827b08ea0afc157805b098613945fd856500c2220c27984dd07be2fec1378392857f01b412882bf0006177c57e82cd00110afe03684e5055e09440c2805b0006013c15f89ad076e13b42fb85fd013214842ef847507f2170c27882c905de0414459829a859312340c6848108fa099456b42bf8502016a14dc47505350abe128806d0006177c1e98ce50a710a6e4f684010aa201842b2428d9a72249213dc06d0571028e06680a284bb0acc3c1425180da063a046c4b9011a347a0ddc3a507561cc20bcc30705fe039a008c111002217620b9c29b01c103ce0b083d30b69028e2cd857106be0eb443980ba80db09f402dc06d0006013c26184e500b6028c1eb87b504a211d40bc81bb1122) (q (ReplayFast.packedGroup 6 0xa7e0018ca0853b116c648406d95fe082414f8911055e001c484829d033e01b214ec29f15fe24441578007053a2422157c27d15fd0a7e1488afe853b0084104429b853e27ac14d800311460acc3c4829d134205ec104429b8006228c14d829f13d6000c4f2827d055d0afe04d8916855f228c003829a853f0a444d0829d80060aac451429b85562682146c5c9091d0a1e59e826f986e0c7461642618a2e09420f7c2a5000606be14386cf04c206bc0f7829a835f0a3413786d704a2067c0d7429384660382130c2670dae1b2414982610da90a6e34c82b500421aca149c26f057e1b5c0c2827b0d9d0a36367828784f609bc36b41df81c2013c0ef427f84fa001a13dc27b000e10aa13dc27d085509be36282a305221b1a133c2910855098622782670bfa1484130848c84cf113c19981710db1098622780e108f62ff436884d90db109766a686ca848b000c0c2874081c700e405d409789862e7a042c0e30109025604b8095110d06561088194800309140008251033e15da122c6d3000208442bb424181c2013c2b940019232000413e85c2800300042e1423388fa2f220d7c6b3054e1b1200dc01b002a06ba118c00305fe23b2117c2b103f906c6130829e81831c541ac4085810a03020cccb7716ea14020cbc00311dd06560cf8250831f0bec0ca83048043130c23a8d0b033e0084690819706161402010c18f045e08440cc845d004106660c7840108ba342c0d881a7033208bc016888306d508be20081eb15f1063e0cf8d0b08ea130c4f6818f0a020d2c10942219a1606c20c7c237031e084623a819f04220b640e98174843713441ed8c4a842b27f4152800312450416261810509ee12fa060c37f018107e645e86d102b2242a0f8c04f0af507be26184f30c1505ee11b819f02f5079e1fe845311ca09420f2c04f1845077646c82a5138102e610b8622807b00f405c41b1898606c20ddc04f09d106c62398cd680b7016c0d5c3011a41066e01780ae813b02743b184810d51066623a8551083212f20bec3db19f2164a0bdc2d904a104060808b11115905ce2678310811b105c046415d91760564367414d89022bc209ccbab0bd904a61a7835882030a8c15288c281e3085c18b40d585ee236a05ac3a10bc902be42688ad05661e4a049c093101e0a9c456409385621d1a043c1811abd004603383d90a1a004409840638f8e2072020c02d000f000c000c1dd0196000400384c50082358423b808702c2018c05a4087819600041ec8007098a010469981390bee021c17785cb0b7a032c00083d9000e1314020847700ce02bc099810101261402057c09108ee019c0708b4f0821021e0658001083a01060038001010e010405780c785ba0022020c0cb010e058419981390bee172c02082ef0b7a05ca020c001000e181404380cb025200041ec834f000e032c1af80a5098a13dc06384df03ca01045be40c78196021c0b084e5066604e42fb8409120a172c23080d502e6061c07882e103ae05ec0d54087800e13140658001010e031c079c345068e0d8c62640c7800e03e404340b5989a02d40e98232816b3134028806e810f001c00080cb010e02d467b8063015e014407940b5866604e406382b7094e07bc2bd817308fa344a043c00700020ccc05a82ef0482021c66c8138816b001c00080b5015e08f40a1cd2505c502d619982cf06662f8c065800107b2001c1e280c709cd018e05a8062818f05cc25381ef1a2611f42d540878bda16f419581ef10dd01060be84be8023021c06040078666032c00080110082001c0ae847700ce2b6c0c38139018e17da09cc17109da13a42668220818f172c2ca80e108220a9458289d0800f032c000804100ce0f6423b800681570b3c59b404181560044065815d02e6010406384a7034a07bc0fc81e70d05031e1a980008157031c0b981a501560adc5f784a68157004405580c7034a05cc27685ab08fa129a06ac59501c20ac418740c7847a027e16782e28083139435d82b106de0e8c1d488ec80570a1c401401186a20002003c28f0a4e2b6a000c333002200040038a95019610244828cf70375001e0008007008223aa003c02b0022035400080070196027c06384ed0bfe08b42fe85210bee09d40f682d102720f9c1f584910a661234152813d043601ec3318d16827300ac00880d50002001c065867d013d031e1528a08813f13b42ff822d0bfa14840f682d10c92191c489892f19ee0fac248848d029a1b62003c02b0022000406a81ed05a2050c0038041854a272a003c4ed0bfe08b42fe85210196044c1378ad50cfe1a04561897907ce0fac248848d013e090c063819a800310240f881b101aa001c065811305a207b40b885f704ea17f429085ff045a07c40cc85f5099200042bc85cb081224141788215091a150c1178243054a01043288138845f0a9449b400782e217f429081a3033100061f383eb092214cc5fe848d07b60f7403d821b045e345c2b78001000e2fb418b829d06790666015819911ce0a944e4419982e217dc0f885ff045a17f410e82750b9610240cc41f1805600440f8867703be2db20f8c011005605c42fe85210346243a0d8c3a5120903562538011081224140b885ff045a17f410e85f704ea172c104827b01aa0ac45e040d582e217fc11685fd043a17dc13a85cb03e20a9c3ff40118196) (ReplayFast.packedGroup 6 0x27840018382806f11b40ba83bc805700dc015403d91fa0a944ec403b8006104a01cc09b04b100de158825a806b0b8c19a402781b60464013813d0a3a0ab4034403383de09ea012c1ef04cd00760cf8740803300740018037003100761558019804a00640198051000e1934266801d037500960018025006a190c00c8021044900d62af8032804b006400e8025059a13a422789050032007401284e9089e110c08f80030c6a09ac19f4025803200cc26684c9004a00d400182c70c9100d6001862e804b006426682a50c960a94019801909920b1c332401d806600e400e85f7000600d42ea84930075007626185f7024a015402c801d004a197c23683550536000c31882c70cca0efc32a82bb00c9009600185f7054a0074261801909ca0b0c1aa82c70bee0a9403681f7024a015402c8649077e009431d401d865a00f400e800300ba0a9431780570c91017614e865e803b00f4261812500aa016400e865f0c4a1994236835505360efc32a82bb056a186200ec003003900f6001803d003a000c31282b10c6100f60018b8508ea000c092805500b2040c1fc803d054a194c1dc8654807b015402c805c807317dc09282750066006402a805900a2001c03081ed00d60cec037800300722e1401e810307f20a9402e406f8bee0064003832d00de1934345865700af015402b82a080df01842fb832d00de000c02a80570c5e1924150863080df17dc13a82a5007a0192035c5d500b2015c2348bdd023e13640018649054a1992032c2b30c31018603080030c420a9431240618562000c387405d8c720ee431d405184fa00ca01ec2110a66194201cc0030069006600c8038807702a432e4039800616643198037854618c201ac657054a18f2019c64f054a000c31940198522198414882a50031009615d82a90c29007615282a70c41006600186448027000c575400980260f5c00c813300ce04bc2cd800f0c7e002401a4019801e33dc696835f071e0eb400c811d003a11dc1ac401d875a006408e83d706fe0d64033812880330ccc007803a8027013467b800f052e004c11b81210666027a009c013003200740f08110803b004c0f9808680270d7c68f83d70a16166c012801301820c32009c01d046e0d7c1eb801300c22e740f5820a804b0ccc00782cf0012138200ec00f07ae142c67b8296802b001c1e0400f84fa0054007805d05060074271835f098a073c0e58025029e13dc0198030804b003c141805d002a000c0e78037004a00c201bc00d083a03e401ac11d06b100ce24b849e804b0f1c10a82c90882235a006c27d050213141af84e3003a01740078015050600cc0a780f90b8e0fcc41080e301ca159c1cb81cd02d6061c0e581cf006a009400681a1020d00966438c53190632140128c78806b1e4424f40338006028c0b581cd039e01fc01883c7001900c60e6806e802b003c0ce801509c20d7c00e84c5002a1444271800f0502017414180c3061a00c407282af0766017400e80150b8e0fcc00781870506029c052827d16760f1c0d0842e80630f5c0078035001e0d7c262801509c605dc0e581eb0b39005600784b309c607040e78434801f033413e801500ba0a0c00e8033038a166c1af84c5001e13dc27f84770a22039418680370071003e00a80330b36003c1ea80a106b1003e01882e9098a003c28040318062098c67284f703da0b4411b820d042634fc6ad80830102032400480b9042e0b746b18cee806300c427f847704fa00cc1af80e5003a0054262851100ba0c3401b81c50b360a0c01cc24900c900c601881d3041900c600e85c7080a005600e803300ba0a0c018846108e208e410682131a16138c1af84c50b8e0604203801505d607cc68f806a806300e4270803306be00e4181805d050601440184039803a00cc02e84e306be13140448471007a347c07284f90b8e00e400a8bb51abd00f6044847100660174141801d070e02cc018803d00a102ce27184c50166171a044c033010f166c1ac403186be13e4037803101c900ce01984e308ee11c441983ad06b100ce01984e30c010146028849e8067033c019827300120f82019c1e3002600cc2b24065805e2cea02ec01d08ea342c2e383ff033e017406780e702f20424032803303a634c2032c01d1a16171c0cf805d019e05e41ff80e70ae215ac34b835880bb007468585c7080233ac1d6805d0ad607ac1de835880bb007468585c719d60df429c4039880e02f40098086803b0a0c140803919d20072028c471047201443b8401d807212dc1eb82df003a01741f0826d040d017616b813080730174123824f049a02ec044803903350176032824706be347c02e401d80ca03e400e81d3039e0c24271835f096e13145da820c803b0194127824d097600e4176801c80cb09f412780cd096e05e412384e306be01945b5838c80cb0f2416f82d70f72091c313403986be11dc03283030072159216fc4e3102a09f4066816885af093c088405d84fa189a006c00d00b902d617980b4812b1b0c04a877301361d42164cb571235099e001826704f50a5e001829684f71bcc00182c904f61bb2166c3c709d10b263798003035e0ac421582e702f61ad2162c2a50dd90b060d782a50de1097e160850881c7097c07142c3800224b2077c0ef076d0abe1e289ac8043067c0108250853f0a7c50a82850b19)))) (q (q (ReplayFast.packedGroup 6 0xae222805680530e9c02b401b8052006c0018b69116d00a65af801b8006006c01e827f00a1009e26481710bfe08b41d28b650a4a150c1f5848307ba01ec030401b80a2006c0bd80030055008e2258056803f0bdc02b401b8006006c152818280371e1c15988a0802f000c48e40059a92001402184fb002e00140ea815b000a13f426184c1098a13ec263801b01da356c1998baf093e313c07a8027033204d404e401b800a130c25484a50982311c24f81c70861005e0ea8496800b1294255838d000a0d5425284c1098a12ac07740058986001421d84c1175e127a002c00500ae006c00b8b35003e2cac18c8b2e803f2c6459a80430986131427d8205068e084c1a8801e8037008c00bc0570036001402184c309821314014846104e2075c0df8017008d00a601f8bae8047009c59e8b151672072409e84c309822cf42308425000a2c6402180451645006e26084c50052006c1f7815b01d20eda00dc023000a2c6459380431646006c2128b15027600d4022c07f163900d60e48b3c804f13042628034804700fc01380290036001402184c1098a075c0de8023006b0fbc676402380863054610802309fa13ec5de803502760b5406980f700d2046c0cc403f898212940e48080804f00a40028043098613142638bc71796086402b8bd1063a2f3c1028347168a00fc5bf808516c2009c06980e900a604ec5d64027898213141db83ef17ae009c5d6403f80862f1c10c84c3098e051406b80530a822d82014c01b084a001402184c3098a015c01f8029188e2cd46078c33063a30a4102834716aa05540e48bea8053015c00280430986131402e8b23164e2cbc10c804506322cac1028347066e2c2c014807503f6017c0a48b3880bb015c02184c30982131427d8323063e309c6048205068e0cdc1098b5103f6064c06981fc807f2c645e8831f17a9007e02b84c5010e278a00dc0050086007c02e8b3d182a2f646108c4900f2086401181490036311c01f8c3680370fbc5de8b3d000a2f640118c37003601ba01fc31f00d5007e1ac80050086130c26084fb003e084c1a3805708c20a1a00fc337000a010c26184c100ae11840328b3d182a2f646108c49003e01d40fd803f0432052402f406f8276010c60a821900f2011c035405d89861304230401b967a008c0218c1504322ef409d8b3d0086305403c806b00de0c7c02e4005838212940e784a9086a13040028215084e10a2002c071038212940e784a9086a0bbc02184c3098a131c199804f186e310459e8c1517e2313c60b82e500f210b40c68005073e027c1028b170bee0cdc1a3801b01322d640f6826503620c4a038c057039e01da023c04700e209ba032c0651aa601de143807180e2196c597407186360c84595406596b22d441908b0a80bb13f427d84c7167a2ef462380db01b206640428b908087010c25484a503a6070c21a404389861304021846100ba010c1998065098201c462740658086130c260849e80bb131419980430986131c0278c4f031a01740ff8bd900ca01dc0208263010617dc2e58d83017a03840c481c304fa07445f88b3d0446188c2ae852f06262d64100823e817b13f427d84c7090a11ec2de892f157e0bbc0c4834f040221f203bc077090a11ec57a4065809e0ccc62784c300ca03045734065809e07fc5ec84c50666313c0c6822709fa13ec02080830bee172c03285bd1ab20bbc05e834f040209f411f4065898e03840c4886f046e0aac52c405d80861314199804f189e06341138c0100ba019457d8af70992150a032c33309860194060c26915d101962628333031a013c26084c70082020c2fb85fd0b9614846ac80bd0182019414682c28183013c02080830bee172c2de82ef083a146c15881da817b2ae40f28ab680cb1ba4159815e80bb013c262833309fa130c27d84c700ba121423d8af5125e010404185f70b960ac42de8d5910fa0bbc55f841d0502361c358819880bb013c19984c3098e038403b8041010617dc0568065083e0172032cabb09022af202ec4c3066601dc02e835d00c901de0a68aee80cb131c07084cb009e01041fa80830bea04dc12a8cda80bb2b7c2408adc808707440e184c103a6010c10a84290386130402184270429010e260805d047a074c0218065078e0a5a032c1cb17b1010e6a3823d00ba070c2608335078e074c5f88043167a098c2628c4f0446188c6ba83b707de31245de813d00ee019202ec23d050212540e1805700ba2cf413784c3098a0d4c102405d8982109c016821480af0174148805680bb000c2f540578006017402b8c2e80bb0ccc00181dc80af017405e81f50082020c2fb85cb009e03042de84c900061ff410f800900ad017605e81f50082020c2fb804f0182132400182a50ffa087c004805c8183000c5b980e0817b000c61781f500061ff40ca829e8177000c2054087873e021a05cc02d016709f426d856902c902c600380fc814f069c12840a5879a149a051c29104ee0ae201bc45b006d02861ed829a813f020c12b408988da040c0dc408381060ccc1e381710006003c25340838666020a043c3a50461020e1e384ed02e20a040ab40818952130c6ab4019803202c203fc019062901be00c8b5c80d7006467d406580323542030c0191a2d01764d780ad1361016652b817f1471015e46382f501a901560018b6880a3) (q (ReplayFast.packedGroup 6 0x49c6ad8114807308ec654805705a207b42a48c67039a070462f8c99009203c2010c285051e00344d683b7053a11c403080bf16e2006401081ad18e10086142805700020bdc02782b30041003601c800d008a342c3fc4045808e00e459b828f02cd0006000804480df0004080406b8002024a034c001015d019600080b680c30004480405f800223a202dc001115901660008894809f000447b40418002282a01dc00113a900be0008930805b00043b4402180021f3a003c001000d00762208056800f280c00180a880030004003401588ee019c16c823902510006000819500820ae2000c041005a00040018014800f06e4000801d001e0006017802100b6001c017802100020aac152802d051e268a017c02f04c600ec000402f8002119c1254001800200bc001802d078100be01081b90003000c1998001009e06542534001805e000c0ef8000809f0ccc001802f000200b40cb801700b201b41cd8d010bfa1484001804f0345016e01680ba80b30ccc017802d002e000c000802d01c211f40f281f1044e0adc6bf82d3117500be0178041851e001e13e8006805f000c199802d008200bc4524041800600b415188bb032a0a9c3fd402f89ca0612016c02d00b60024017403980a60472017c0cb005a003c02d402d80820f1c0168039005e33fc1408266805f00e4017805f010617f429083c70666271c4e48bfd139500e6016802f010617d466785f70baa017c01c80590992018403282a31452080c14c8ba480cb0a8c5134061810617dc1e382f9015a000c120405980720ccc02c82a314c9016601c805f06660f1c04185f70b9610242de82a300b100e601c8279015100e601680830bee172c5d18056805b000c01780830bfa14841e38333104a00b404185fd0a420f1c0178003104a0ccc15289d717fa2742017c003078e020c2fb85cb005e061c2ca827d170500be13e80830bee026402b802f0036054c009402f80b6017c01c802e80bf015c02f8041010617dc1e3805b00ca01a4152800900c2274417b8d5480d3019434a805e80cb017c1598041010617dc02d83c70b9616f4177841d00ae2e8c032800f0f090196152805e80c3061c16c82370a31017e13f80030082020c2fb85cb01c2016c1e385bd05de1074313405d821e006a02dc27f05710156179805680a708dc063814280a308dc6bf827d008f0ccc167404593ea0a94022403988e200e2022c0031235010e6348056807f08d402b403d873a026c0be4005800a184201cc005057500d60028d6c806300140954027800a313200cc0050a01001e00e80270006001c2728057003204fc0cf822e803300741998027030e00d4001800709ca015c00c844f00620b0a00cc01d004e061c00180070032067c400833300721324266878080730a94272803904f500c64ca819f10be00e415886be80330ccc01380350006001c2728057058613b42fb8275033e0064018803d102223ac44b82f3068213340b6403d800600d42728293058500c6272803500060b0c27685fd0a420074199802d834623e200cc0070006009c00e819f1002001c013819f000a001c23984e5006a000c16184ed0bee026400e8333035e009c02b80e1005a11f423d892507fa114c085803105de21ac3b58c4d003100b627282c30a3e13b200ec007005a009c001801c805b001c0ca8cf700ae000c02780b9005a00ec07081af075608cc253403b805a000c02780b90496133415284e9056217f42908288805b00d41454027800e0944013802d04c202340d5402d8172001c12880270422013c01a800300ae00b404384ed0bfa148400c82ef018a129c0d28bbf0819006604380b909da17dc40085ff045a17f4290821d01320dd424d84a704120694292808b091a12441938c0b07ba120c03d8018805b0014016825108e631340b084b5095a12cc25b80f30209009e003802704c212cc0534027800e013c0f380b9006a009c04f85fd0a420634001848d09ca2ca41614027800e015c01a80030172079c5f1804f073e139c2fb85d5005a139401382c309420acc57c87f10fd61fd40ec8bf6804f02e40f38be3009e0e7c27385fd0a4200b416882510e8207b41108af903b200ec07082b30fe6187c01387dc80770e7c086848d08fa1ce40af40378796006a01ac00706aa00d41998057010e013c27685ff045a00b4168800309ca00dc0c2846d08b608f40db83eb02960b6c1714035800e116c01a826b033e016a01ac00709ca022412240078082001a00ac0091079001e05d8285000e19e41428015007600fc0038237006a0a3c16c8b79007a0a9414d8067050a34042ff822d028e0fac00d814b0012029201ac057007600fc0598007006a262457284cd074a13ac2fb8099051e2acc02b8737016a00245644035800a00ec01f80070992010c238828f05762de400d80350e5a2d24004823080870d6401fc0b1009e00fc0b0803b000e02cc15289f101a202ac4f9403f807600f605980070a6d00ee00380b3050a015c446891d099a00ec48c844f007a2d0c2fe8521034500ee142800708d6015c1428007007601b401e80b3123a00d41e0403b80ae0a14003888d002a00ec1ab88e0807b0eac14781ae80770014238828f057606bc00d83ab199a17dc04c8009160e23ba01ac00508e2051c15d801b803600d401d401b8522006a01ac2ab00a9) (ReplayFast.packedGroup 5 0x52005c00b006d00e624580ae806f00d41ac4027801201b406980bf00de31ac0ac815100f1006e5b18068801f009c01b800d001e023c00d4033855600cc02082a5009d00ce01980d301160ccc129808502c60d641ec8015801200541ac40338012004c01985750b4600b400482ab00262d4c0c382b30b261794177801f007213fc00c810900ed00ce0458253014a027c0518ccf0066010a059c875035d02be0ac81b30aa5017e001805f090a038202fc2ab090a120402f8253012f025c04e407b804201ec07d80ae80a706bc17e82b100a502c604d801280ff09ac253400580320012035c9750136223a02dc2ab00b5019e155806a802b0224008c0670022149c00a404b809623cc030407b80fe020a02ac003013900fe009801f00aa01ea017c03f005d028e01f8b828003028c0004063807e018a057c03f1ac902b65808000815700fc12e40a9807e07e2053c03f02b9029601f8626814300fc205409f807e170a04ec03f0bbd025e13b8000812700fc432408d807e13c2045cb1f0001022601f8168810f0e140004085807e211a041c1410001020626b800080ff1354000407d807e28a203dc03f144901e601f875480ef00fc3cf4075807e1e8a038c03f059501be01f816a80d700fc3814069807e22f2032c03f1181018601f88c480bf00fc530405d807e296a02dc03f0db9016601f888080af13bc0004053807e1ada028c03f1085013e01f8932809b03741f5404b807e0af46284049803e169a023c2950001011601680290461010614180008027004c01fc291000100f600f80fe80771174000402188ae0006004800300d600841998000806711f412f80a11819008612980690666008401d828f006500ee01f82a5007600840288041053600f4021c019007100fe129806a801f003c04b400180060002004c003009a01ac004804d00d1001e003807c8073003c02e402f800622f2016c3a100ad006e091801a804f0db400d4019879a006a007c3670035003627a801a800f10240254001800200341614001805e000400d806900de0144036800f000d0006000805f09ea0f2c23b80188003009c000803900ad009e0138ce900d1009e00d8475005e00b4036806900de014c013402d805a084402f80430012013a007c22b00be003c108802d805a0aa402d400f801e013c1ed803f0001003e115805f07b6015c007805909a2086c5e1843b17b603ac0004039889600bc17a8b33000d00c622f8003001b01bc006806a8043000c037400d801a0d5c0068051047611c4107819103d50036006823b053a0b44238828f00660edc4d680210226014c01a801900ca081401c8031025a))) (q (q (ReplayFast.packedGroup 4 0x404d803d01410096000882b006a0f0200dc0170002006c00780a080470aac000401b8012004c00f843d0ba208a42f28333008e019a00bc031008e000400c802d002a005c1998066802f0064016800f008e01241624015808e0b02000c0010042006c0048017002a140c000843b008e010401881af009600b41f888f4802f027400a85030082012c00081c900ae01c464a81cf191605bc0e98ca5042e075462d81ed0316155469e81b500be32da00ac33301190006000800a801f000401d800a800b0034002400b808e00940018009001e02c4005400f8666009c04580d3011201b400a82630666003c00b815900e231fa00bc06500c206a4070400f8012011403680d3002a0ccc00b815900ca0184015802309a202a4053811706b2003c0c74017802e1a1c032401780120054022806d0666008c1f585bf199e005c015802f124a00e43ae4017866601b41f585bf199e00a403f80168053134410180e0802b002c199808b00820024036809101a6225c02c8095110e05641ce82ad0fee005418883e902e6126c2e0806b013201ec13583750a1a01cc446401580da0f6c00a400b81160ccc019800b0006009e020804a80330024009400b80820ccc167803300060154199802700160024001806d0052034c0268159002601840be80158032) (ReplayFast.packedGroup 3 0x22c022400f8002003c02382c4801b002400980010666003c29b80090002026c003800b001e0aac00c80990bca164c1e0803f001a021a00cc00f00be0ccc020860d0126161a00ac041001e259c0048013002a001c00bc3970102020a00ac001002a0104023805a802b007c00e8138800f001c02b81d5002e037c0188001002a0aac15882b300a200d403a40158002001c018800f0722002400a8007002e00c421d800107ea008c00982bf00f9005600380310029001e00b80570036017c00c80250012003c0238205000e32fa012c0270036015c0ea801701be003c0248024804f002400c80470155006600c800f002e)) (q (ReplayFast.packedGroup 2 0xaac052800500f600840058007013a002402383d906ae0042003c0070912002c0108005800a018a003c005000e02b4005802100b9001e04b8358800b0024009800d003a000400f8005005a04e2002c00d002a007c1fa84d3000e002c023801700a6000412182b303d20d7400280b2801b0024003800f001a) (ReplayFast.packedGroup 0 0x30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22459 : (runProg 6 (evenMask 217) (s22459,get4 s22459 0) p22459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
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
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h84 h92 h93 h100 h103 h104 h107 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s22459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5198,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1105,(R (R Z5581 u93 93) u117 117),Z1105,Z1105⟩,⟨(R u121 Z2542 121),Z6486,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3864⟩,⟨⟨(R u1 Z392 1),Z5314,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5670 u100 100),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2830,Z7464,Z2830,Z2830⟩,Z4587⟩,⟨⟨Z599,(R Z5393 u117 117),Z599,Z599⟩,⟨Z1755,Z5868,Z1755,Z1755⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),Z4836⟩,⟨⟨(R u65 Z854 65),Z5493,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2180,Z6180,Z2180,Z2180⟩,Z3610,(R (R Z4967 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5223 u93 93) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),Z5598,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2611,Z6594,Z2611,Z2611⟩,Z4191⟩,⟨⟨Z470,(R Z5332 u93 93),Z470,Z470⟩,⟨(R Z1473 u61 61),(R Z5699 u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2947 57),(R Z7674 u101 101),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4739 u100 100)⟩,⟨⟨Z679,Z5409,Z679,Z679⟩,⟨Z1828,Z5984,Z1828,Z1828⟩,Z3335,Z4863⟩,⟨⟨(R u84 Z904 84),(R Z5514 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2257,Z6264,Z2257,Z2257⟩,Z3677,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5243 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1235,(R Z5628 u117 117),Z1235,Z1235⟩,⟨Z2669,(R Z6666 u101 101),Z2669,Z2669⟩,(R Z4299 u117 117)⟩,⟨⟨Z490,Z5349,Z490,Z490⟩,⟨Z1566,Z5772,Z1566,Z1566⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7817 u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4782⟩,⟨⟨(R u7 Z719 7),(R Z5426 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6028 u119 119),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3422,Z4921⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R (R Z5531 u93 93) u100 100),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6348 u119 119),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3759,Z5007⟩⟩,⟨⟨⟨Z290,Z5275,Z290,Z290⟩,⟨(R Z1339 u94 94),(R Z5647 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2713 u100 100),(R Z6872 u101 101),(R Z2713 u100 100),(R Z2713 u100 100)⟩,(R Z4415 u93 93)⟩,⟨⟨Z574,Z5367,Z574,Z574⟩,⟨(R u92 Z1649 92),Z5836,(R u92 Z1649 92),(R u92 Z1649 92)⟩,(R u121 Z3059 121),Z4803⟩,⟨⟨Z800,(R Z5443 u100 100),Z800,Z800⟩,⟨(R u121 Z2115 121),Z6114,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3503,Z4946⟩,⟨⟨Z1047,(R Z5564 u93 93),Z1047,Z1047⟩,⟨(R Z2425 u39 39),Z6408,(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3826,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5203,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1121,(R Z5585 u93 93),Z1121,Z1121⟩,⟨Z2560,(R Z6506 u99 99),Z2560,Z2560⟩,Z3880⟩,⟨⟨(R u65 Z421 65),Z5319,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 Z1433 92),(R Z5682 u100 100),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2878,Z7531,Z2878,Z2878⟩,(R Z4679 u117 117)⟩,⟨⟨Z623,Z5397,Z623,Z623⟩,⟨(R Z1759 u100 100),Z5872,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z3233 u61 61) u64 64),(R Z4841 u100 100)⟩,⟨⟨Z882,Z5498,Z882,Z882⟩,⟨Z2187,Z6200,Z2187,Z2187⟩,Z3642,(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5228 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1184,Z5605,Z1184,Z1184⟩,⟨Z2620,Z6614,Z2620,Z2620⟩,Z4235⟩,⟨⟨Z478,(R (R Z5336 u93 93) u117 117),Z478,Z478⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5713 u117 117),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u121 Z2951 121),Z7708,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4746⟩,⟨⟨Z689,(R Z5413 u117 117),Z689,Z689⟩,⟨(R Z1843 u40 40),Z5996,(R Z1843 u40 40),(R Z1843 u40 40)⟩,Z3351,Z4867⟩,⟨⟨Z908,(R Z5518 u93 93),Z908,Z908⟩,⟨Z2261,Z6288,Z2261,Z2261⟩,Z3712,(R Z4991 u100 100)⟩⟩,⟨⟨⟨Z156,(R Z5248 u100 100),Z156,Z156⟩,⟨(R u121 Z1270 121),Z5633,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2677,(R Z6702 u111 111),Z2677,Z2677⟩,Z4311⟩,⟨⟨Z514,(R Z5353 u100 100),Z514,Z514⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),Z5778,(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,(R u57 Z3019 57),(R Z4787 u100 100)⟩,⟨⟨(R u7 Z725 7),(R Z5430 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1966 104),Z6052,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3443,(R Z4925 u100 100)⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R Z5539 u93 93),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u126 Z2380 126),Z6360,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3764,Z5015⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5298,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1364 u28 28),Z5651,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7023 u101 101),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4423 u100 100)⟩,⟨⟨Z579,Z5371,Z579,Z579⟩,⟨(R u65 Z1694 65),Z5854,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4814 u93 93) u100 100)⟩,⟨⟨(R (R Z809 u72 72) u79 79),(R Z5448 u100 100),(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6128,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3521,Z4950⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5569 u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6428 u101 101),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3830,(R Z5047 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5207,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1127 u94 94),(R Z5590 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6520,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3885⟩,⟨⟨Z440,(R Z5323 u117 117),Z440,Z440⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5689 u100 100) u117 117),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z7553 u101 101),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,Z4703⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z5401,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R Z1764 u100 100),Z5964,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R Z4845 u100 100) u117 117)⟩,⟨⟨(R u84 Z891 84),(R Z5503 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u107 Z2238 107) u111 111),Z6226,(R (R u107 Z2238 107) u111 111),(R (R u107 Z2238 107) u111 111)⟩,Z3651,(R Z4976 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5232 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1205 u20 20),Z5612,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2661 u119 119),(R (R Z6632 u99 99) u101 101),(R Z2661 u119 119),(R Z2661 u119 119)⟩,(R Z4259 u93 93)⟩,⟨⟨Z482,(R Z5340 u100 100),Z482,Z482⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5741,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2957 121),(R Z7778 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4750⟩,⟨⟨(R Z702 u94 94),Z5417,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1888,(R Z6004 u99 99),Z1888,Z1888⟩,Z3375,Z4888⟩,⟨⟨Z917,(R (R Z5522 u93 93) u100 100),Z917,Z917⟩,⟨(R u107 Z2272 107),Z6300,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3737,(R Z4997 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z5253 u100 100),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R Z1282 u93 93),(R Z5639 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2693,(R Z6712 u119 119),Z2693,Z2693⟩,(R Z4379 u93 93)⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5358 u100 100),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1606,(R Z5783 u117 117),Z1606,Z1606⟩,(R u57 Z3031 57),Z4794⟩,⟨⟨Z771,Z5435,Z771,Z771⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z6074 u99 99),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z3470,Z4937⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5547 u93 93) u117 117),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u126 Z2388 126),(R Z6374 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3782,Z5020⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5304,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u92 Z1372 92),(R Z5660 u100 100),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u126 Z2813 126),Z7148,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4451⟩,⟨⟨Z583,Z5377,Z583,Z583⟩,⟨Z1715,(R Z5859 u117 117),Z1715,Z1715⟩,(R Z3118 u128 128),(R Z4823 u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z5453 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2138,Z6156,Z2138,Z2138⟩,Z3547,(R Z4954 u100 100)⟩,⟨⟨(R u30 Z1078 30),(R (R Z5573 u93 93) u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6442,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3840,(R Z5051 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5214,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),(R (R Z5594 u100 100) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2590,(R Z6532 u119 119),Z2590,Z2590⟩,(R Z4067 u93 93)⟩,⟨⟨Z454,(R Z5327 u93 93),Z454,Z454⟩,⟨(R u30 Z1449 30),(R (R Z5694 u100 100) u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u57 Z2939 57),Z7608,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4735⟩,⟨⟨Z663,Z5405,Z663,Z663⟩,⟨Z1820,Z5974,Z1820,Z1820⟩,Z3325,Z4849⟩,⟨⟨Z899,(R (R Z5509 u93 93) u100 100),Z899,Z899⟩,⟨Z2253,Z6244,Z2253,Z2253⟩,Z3671,Z4980⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5237,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1221 84),Z5616,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2665 u99 99) u119 119),(R (R Z6650 u99 99) u119 119),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,Z4275⟩,⟨⟨Z486,Z5345,Z486,Z486⟩,⟨Z1554,Z5746,Z1554,Z1554⟩,⟨(R u121 Z2961 121),(R Z7796 u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4772 u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z5421 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6018 u111 111),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3385,Z4895⟩,⟨⟨(R u84 Z945 84),(R (R Z5527 u93 93) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2310,(R Z6328 u101 101),Z2310,Z2310⟩,Z3755,(R Z5001 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5257 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5643 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2703,(R Z6849 u99 99),Z2703,Z2703⟩,(R Z4403 u93 93)⟩,⟨⟨Z551,(R Z5362 u100 100),Z551,Z551⟩,⟨(R (R Z1631 u28 28) u64 64),Z5829,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u121 Z3055 121),Z4798⟩,⟨⟨Z777,(R Z5439 u117 117),Z777,Z777⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),Z6094,(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,Z3491,Z4941⟩,⟨⟨Z1023,(R Z5560 u93 93),Z1023,Z1023⟩,⟨(R u126 Z2394 126),Z6394,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3806,Z5036⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5309 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u92 Z1421 92),(R Z5665 u100 100),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R Z2821 u117 117),Z7442,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4495 u100 100)⟩,⟨⟨(R u92 Z589 92),Z5381,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1729,(R Z5864 u117 117),Z1729,Z1729⟩,(R u126 Z3198 126),Z4828⟩,⟨⟨(R u65 Z847 65),Z5472,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6168 u119 119),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3572,(R Z4962 u117 117)⟩,⟨⟨(R u30 Z1087 30),(R (R Z5577 u93 93) u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2515 57),Z6460,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3860,(R Z5194 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5200,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1108,(R (R Z5582 u93 93) u117 117),Z1108,Z1108⟩,⟨(R u121 Z2547 121),Z6488,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3866⟩,⟨⟨(R u1 Z398 1),(R Z5315 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5671 u100 100),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2834,Z7466,Z2834,Z2834⟩,Z4631⟩,⟨⟨Z609,Z5394,Z609,Z609⟩,⟨Z1756,(R Z5869 u117 117),Z1756,Z1756⟩,Z3211,Z4837⟩,⟨⟨(R u65 Z856 65),Z5494,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2183,Z6184,Z2183,Z2183⟩,Z3613,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5224 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),Z5600,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2612,Z6596,Z2612,Z2612⟩,(R Z4197 u93 93)⟩,⟨⟨Z472,(R Z5333 u93 93),Z472,Z472⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5700 u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7697,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4741⟩,⟨⟨Z680,Z5410,Z680,Z680⟩,⟨Z1833,Z5986,Z1833,Z1833⟩,Z3337,(R Z4864 u117 117)⟩,⟨⟨(R u84 Z905 84),(R Z5515 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2258,(R Z6268 u99 99),Z2258,Z2258⟩,Z3707,Z4988⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5244,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1239 57),Z5629,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2671,(R Z6668 u101 101),Z2671,Z2671⟩,Z4303⟩,⟨⟨Z492,Z5350,Z492,Z492⟩,⟨Z1574,Z5773,Z1574,Z1574⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7821 u99 99) u101 101),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4784⟩,⟨⟨(R u7 Z720 7),(R (R Z5427 u93 93) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1961 104),Z6040,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3425,Z4922⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R Z5532 u93 93),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R Z2342 u101 101) u111 111),Z6352,(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,Z3760,Z5009⟩⟩,⟨⟨⟨Z291,Z5276,Z291,Z291⟩,⟨Z1341,(R Z5648 u117 117),Z1341,Z1341⟩,⟨Z2735,(R Z6883 u119 119),Z2735,Z2735⟩,(R Z4417 u93 93)⟩,⟨⟨Z576,Z5368,Z576,Z576⟩,⟨(R (R Z1656 u94 94) u128 128),Z5841,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u121 (R u107 Z3060 107) 121),Z4807⟩,⟨⟨Z803,(R Z5444 u100 100),Z803,Z803⟩,⟨(R u121 Z2117 121),Z6116,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3505,Z4947⟩,⟨⟨Z1049,(R Z5565 u93 93),Z1049,Z1049⟩,⟨(R (R Z2427 u39 39) u43 43),Z6416,(R (R Z2427 u39 39) u43 43),(R (R Z2427 u39 39) u43 43)⟩,Z3827,(R Z5043 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5204 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1123 u94 94),(R Z5586 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2570,(R Z6508 u99 99),Z2570,Z2570⟩,Z3881⟩,⟨⟨(R u65 Z422 65),Z5320,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5683 u100 100) u117 117),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2885,Z7535,Z2885,Z2885⟩,Z4691⟩,⟨⟨Z625,Z5398,Z625,Z625⟩,⟨(R Z1760 u100 100),Z5954,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z3234 u61 61) u64 64),(R Z4842 u100 100)⟩,⟨⟨(R Z885 u20 20),(R Z5499 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2188,(R Z6208 u99 99),Z2188,Z2188⟩,Z3644,(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5229 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1196,Z5607,Z1196,Z1196⟩,⟨Z2623,Z6616,Z2623,Z2623⟩,(R Z4239 u117 117)⟩,⟨⟨Z479,(R Z5337 u93 93),Z479,Z479⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5715,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2952 121),(R Z7769 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4747 u117 117)⟩,⟨⟨Z693,(R Z5414 u117 117),Z693,Z693⟩,⟨(R Z1844 u40 40),Z5998,(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z3353,Z4882⟩,⟨⟨Z909,(R Z5519 u93 93),Z909,Z909⟩,⟨Z2262,(R Z6292 u119 119),Z2262,Z2262⟩,Z3713,(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5250 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u121 Z1271 121),(R Z5634 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2678,(R Z6704 u111 111),Z2678,Z2678⟩,(R Z4315 u93 93)⟩,⟨⟨(R Z515 u43 43),(R Z5355 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z5779 u117 117),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,(R u57 Z3020 57),Z4789⟩,⟨⟨Z758,(R Z5431 u100 100),Z758,Z758⟩,⟨Z1968,Z6056,Z1968,Z1968⟩,Z3449,Z4926⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R Z5541 u93 93),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u126 Z2382 126),Z6366,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3776,Z5016⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5299 u117 117),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1365 u28 28),Z5652,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7073,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4437⟩,⟨⟨(R u92 Z580 92),Z5372,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u65 Z1695 65),Z5855,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4816 u93 93)⟩,⟨⟨(R Z810 u72 72),(R Z5449 u100 100),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6136,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3524,Z4951⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5570 u93 93),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6434,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3831,Z5048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5208 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1128 u94 94),(R Z5591 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6524 u111 111),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4031⟩,⟨⟨Z443,Z5324,Z443,Z443⟩,⟨(R u92 Z1439 92),(R Z5691 u100 100),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u104 Z2916 104),Z7597,(R u104 Z2916 104),(R u104 Z2916 104)⟩,Z4707⟩,⟨⟨Z652,Z5402,Z652,Z652⟩,⟨(R (R Z1787 u39 39) u43 43),Z5968,(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,Z3318,(R Z4846 u100 100)⟩,⟨⟨(R u84 Z892 84),(R Z5505 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z6232 u119 119),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,Z3656,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5233 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1206,(R Z5613 u117 117),Z1206,Z1206⟩,⟨(R (R Z2662 u99 99) u119 119),(R Z6638 u99 99),(R (R Z2662 u99 99) u119 119),(R (R Z2662 u99 99) u119 119)⟩,Z4263⟩,⟨⟨Z483,Z5341,Z483,Z483⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5742,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2958 121),(R Z7780 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4768⟩,⟨⟨(R Z703 u94 94),(R Z5418 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1893 u39 39),(R Z6008 u101 101),(R Z1893 u39 39),(R Z1893 u39 39)⟩,Z3378,Z4891⟩,⟨⟨(R Z938 u20 20),(R (R Z5524 u93 93) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 Z2274 107),Z6308,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3738,(R (R Z4998 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5254 u100 100) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1288,Z5640,Z1288,Z1288⟩,⟨(R u84 Z2696 84),Z6791,(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4383 u93 93)⟩,⟨⟨Z546,(R (R Z5359 u100 100) u117 117),Z546,Z546⟩,⟨(R u30 Z1608 30),(R Z5785 u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u57 Z3033 57),(R Z4795 u117 117)⟩,⟨⟨Z774,Z5436,Z774,Z774⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z6080 u101 101),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z3471,(R Z4938 u93 93)⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),(R Z5548 u93 93),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u126 Z2390 126),(R Z6380 u101 101),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3801,Z5030⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5306,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 Z1373 92),(R Z5661 u100 100),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u126 Z2815 126),Z7257,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4453 u117 117)⟩,⟨⟨(R u92 Z586 92),(R Z5378 u117 117),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1723,Z5860,Z1723,Z1723⟩,(R u126 (R u121 Z3151 121) 126),(R Z4824 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5460 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2145,(R Z6160 u111 111),Z2145,Z2145⟩,Z3550,Z4956⟩,⟨⟨Z1079,(R Z5574 u93 93),Z1079,Z1079⟩,⟨Z2507,(R Z6446 u119 119),Z2507,Z2507⟩,Z3854,(R Z5053 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5218 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R Z5595 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2607,(R Z6576 u99 99),Z2607,Z2607⟩,Z4069⟩,⟨⟨Z456,(R (R Z5328 u93 93) u100 100),Z456,Z456⟩,⟨(R u30 Z1450 30),(R Z5695 u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u57 Z2940 57),Z7663,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4736⟩,⟨⟨(R u30 Z664 30),Z5406,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1821,Z5976,Z1821,Z1821⟩,Z3326,Z4853⟩,⟨⟨(R u84 Z901 84),(R Z5510 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2254,Z6248,Z2254,Z2254⟩,Z3672,Z4981⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5239,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1223,Z5625,Z1223,Z1223⟩,⟨Z2666,(R (R Z6652 u99 99) u119 119),Z2666,Z2666⟩,Z4283⟩,⟨⟨Z487,Z5346,Z487,Z487⟩,⟨Z1556,(R Z5747 u117 117),Z1556,Z1556⟩,⟨(R u121 Z2962 121),(R Z7804 u101 101),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4774⟩,⟨⟨(R u7 Z713 7),(R Z5423 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z6020 u111 111),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,Z3386,(R Z4899 u117 117)⟩,⟨⟨(R u84 Z947 84),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6340 u111 111),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3756,Z5002⟩⟩,⟨⟨⟨Z247,Z5267,Z247,Z247⟩,⟨(R u92 Z1317 92),Z5644,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u84 Z2705 84),Z6852,(R u84 Z2705 84),(R u84 Z2705 84)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z557,Z5363,Z557,Z557⟩,⟨(R u92 Z1637 92),Z5831,(R u92 Z1637 92),(R u92 Z1637 92)⟩,(R u121 (R u107 Z3056 107) 121),(R Z4799 u93 93)⟩,⟨⟨Z779,Z5440,Z779,Z779⟩,⟨Z2083,(R Z6100 u119 119),Z2083,Z2083⟩,Z3498,Z4942⟩,⟨⟨Z1032,(R Z5561 u93 93),Z1032,Z1032⟩,⟨Z2404,Z6396,Z2404,Z2404⟩,Z3808,Z5037⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5310,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5667 u100 100),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2826,Z7453,Z2826,Z2826⟩,Z4535⟩,⟨⟨(R u92 Z591 92),Z5390,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨Z1743,(R Z5865 u117 117),Z1743,Z1743⟩,(R u126 Z3204 126),Z4831⟩,⟨⟨(R u65 Z849 65),Z5487,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6172,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3579,Z4963⟩,⟨⟨Z1088,(R Z5578 u93 93),Z1088,Z1088⟩,⟨(R u57 Z2518 57),(R Z6468 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3861,Z5195⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5201,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1112,(R (R Z5583 u93 93) u117 117),Z1112,Z1112⟩,⟨(R u121 Z2548 121),(R Z6492 u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3868⟩,⟨⟨(R u65 Z415 65),Z5316,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5680 u100 100),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2836,(R Z7472 u99 99),Z2836,Z2836⟩,Z4655⟩,⟨⟨Z620,Z5395,Z620,Z620⟩,⟨Z1757,(R Z5870 u117 117),Z1757,Z1757⟩,Z3231,(R Z4838 u100 100)⟩,⟨⟨Z859,(R Z5495 u117 117),Z859,Z859⟩,⟨Z2185,Z6188,Z2185,Z2185⟩,Z3618,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5225 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1149 7),Z5602,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2613,(R Z6600 u119 119),Z2613,Z2613⟩,(R Z4199 u93 93)⟩,⟨⟨Z473,(R Z5334 u93 93),Z473,Z473⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5705 u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u121 Z2949 121),Z7701,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4744⟩,⟨⟨Z683,Z5411,Z683,Z683⟩,⟨Z1834,Z5988,Z1834,Z1834⟩,Z3339,Z4865⟩,⟨⟨(R u84 Z906 84),(R Z5516 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2259,(R Z6272 u101 101),Z2259,Z2259⟩,Z3708,Z4989⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5245,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),Z5631,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2672,(R (R Z6672 u101 101) u119 119),Z2672,Z2672⟩,Z4307⟩,⟨⟨Z493,Z5351,Z493,Z493⟩,⟨Z1577,Z5776,Z1577,Z1577⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7832 u99 99) u119 119),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4785 u93 93)⟩,⟨⟨(R u7 Z722 7),(R Z5428 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z1962 104),Z6046,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3427,(R Z4923 u93 93)⟩,⟨⟨(R u84 Z1003 84),(R Z5537 u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z2346 u101 101),Z6356,(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3762,Z5011⟩⟩,⟨⟨⟨Z292,Z5296,Z292,Z292⟩,⟨Z1358,(R Z5649 u117 117),Z1358,Z1358⟩,⟨(R (R Z2740 u54 54) u61 61),Z7005,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4419 u93 93)⟩,⟨⟨Z577,(R Z5369 u117 117),Z577,Z577⟩,⟨(R u1 Z1672 1),Z5842,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3071,Z4812⟩,⟨⟨(R (R Z805 u72 72) u79 79),(R Z5446 u100 100),(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨(R u121 Z2119 121),Z6120,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3517,(R Z4948 u117 117)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5566 u93 93),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2454,Z6420,Z2454,Z2454⟩,Z3828,Z5044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5205,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1124 u94 94),(R Z5587 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2576,(R Z6512 u101 101),Z2576,Z2576⟩,Z3882⟩,⟨⟨(R u65 Z424 65),Z5321,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5687 u100 100),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7537,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,(R Z4695 u117 117)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z5399 u117 117),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R Z1761 u100 100),Z5956,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R (R Z3258 u111 111) u119 119) u128 128),(R Z4843 u100 100)⟩,⟨⟨(R Z886 u20 20),Z5500,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u111 111),(R Z6212 u101 101),(R (R u107 (R Z2236 u99 99) 107) u111 111),(R (R u107 (R Z2236 u99 99) 107) u111 111)⟩,Z3645,(R Z4974 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5230 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1197,Z5610,Z1197,Z1197⟩,⟨Z2632,Z6622,Z2632,Z2632⟩,Z4243⟩,⟨⟨Z480,(R Z5338 u93 93),Z480,Z480⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5738,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2954 121),Z7772,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4748⟩,⟨⟨Z696,Z5415,Z696,Z696⟩,⟨Z1876,Z6000,Z1876,Z1876⟩,Z3372,Z4883⟩,⟨⟨Z910,(R Z5520 u93 93),Z910,Z910⟩,⟨(R u107 Z2269 107),Z6294,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3733,(R Z4995 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5251 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u121 Z1276 121),Z5636,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2680,(R (R Z6708 u111 111) u119 119),Z2680,Z2680⟩,Z4347⟩,⟨⟨(R u107 Z529 107),(R Z5356 u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),Z5780,(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,(R u57 Z3022 57),Z4792⟩,⟨⟨Z765,Z5432,Z765,Z765⟩,⟨Z1969,Z6060,Z1969,Z1969⟩,Z3458,Z4934⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),(R Z5544 u93 93),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u126 Z2384 126),Z6368,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3778,Z5018⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5301,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u92 Z1369 92),(R Z5655 u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u126 Z2809 126),Z7137,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4445⟩,⟨⟨Z581,Z5375,Z581,Z581⟩,⟨(R (R Z1706 u99 99) u101 101),Z5856,(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4820 u93 93)⟩,⟨⟨Z811,(R Z5451 u100 100),Z811,Z811⟩,⟨(R u121 Z2128 121),(R Z6148 u101 101),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3545,(R Z4952 u93 93)⟩,⟨⟨Z1076,(R Z5571 u93 93),Z1076,Z1076⟩,⟨(R u104 Z2491 104),Z6436,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3833,Z5049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5209,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),(R Z5592 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6526,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z4059⟩,⟨⟨Z452,Z5325,Z452,Z452⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5692 u100 100),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u104 Z2923 104),Z7601,(R u104 Z2923 104),(R u104 Z2923 104)⟩,(R Z4719 u117 117)⟩,⟨⟨Z653,Z5403,Z653,Z653⟩,⟨(R Z1788 u39 39),Z5970,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3319,(R Z4847 u100 100)⟩,⟨⟨(R u84 Z894 84),Z5507,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u107 (R Z2241 u99 99) 107) u111 111),Z6236,(R (R u107 (R Z2241 u99 99) 107) u111 111),(R (R u107 (R Z2241 u99 99) 107) u111 111)⟩,Z3661,(R Z4978 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5234 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1207 u20 20),Z5614,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2663 u99 99),(R (R Z6644 u99 99) u111 111),(R Z2663 u99 99),(R Z2663 u99 99)⟩,(R Z4267 u100 100)⟩,⟨⟨Z484,Z5342,Z484,Z484⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5743 u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2959 121),Z7792,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4770 u93 93)⟩,⟨⟨(R Z704 u94 94),(R (R Z5419 u93 93) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1897 u39 39),Z6014,(R Z1897 u39 39),(R Z1897 u39 39)⟩,Z3382,Z4892⟩,⟨⟨(R Z940 u20 20),(R (R Z5525 u93 93) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u107 Z2275 107),Z6316,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3739,(R Z4999 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5255 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1293 30),Z5641,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u84 Z2699 84),Z6827,(R u84 Z2699 84),(R u84 Z2699 84)⟩,(R Z4391 u93 93)⟩,⟨⟨Z547,(R Z5360 u100 100),Z547,Z547⟩,⟨Z1614,Z5787,Z1614,Z1614⟩,(R u121 Z3046 121),Z4796⟩,⟨⟨Z775,Z5437,Z775,Z775⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6086,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z3488,Z4939⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),(R Z5549 u93 93),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u126 Z2391 126),Z6386,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3803,Z5031⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5307 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R Z5662 u100 100),Z1384,Z1384⟩,⟨(R u126 Z2816 126),Z7261,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4455 u117 117)⟩,⟨⟨Z587,Z5379,Z587,Z587⟩,⟨Z1724,Z5861,Z1724,Z1724⟩,(R u126 (R u121 Z3156 121) 126),(R Z4825 u93 93)⟩,⟨⟨(R u65 Z843 65),Z5468,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6162,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3563,Z4960⟩,⟨⟨(R u30 Z1081 30),(R Z5575 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u57 Z2509 57),(R Z6448 u119 119),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3858,Z5055⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5221,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1143 7),(R Z5596 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2608,(R Z6580 u101 101),Z2608,Z2608⟩,Z4103⟩,⟨⟨Z459,(R Z5329 u93 93),Z459,Z459⟩,⟨(R u30 Z1455 30),(R Z5696 u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u57 Z2945 57),Z7665,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4737 u93 93)⟩,⟨⟨(R u30 Z669 30),Z5407,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1822,Z5978,Z1822,Z1822⟩,Z3328,Z4861⟩,⟨⟨(R u84 Z902 84),(R Z5511 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2255,Z6252,Z2255,Z2255⟩,Z3674,Z4984⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5241,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1226 84),Z5626,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2667,(R Z6660 u101 101),Z2667,Z2667⟩,Z4291⟩,⟨⟨Z488,Z5347,Z488,Z488⟩,⟨Z1557,(R Z5749 u117 117),Z1557,Z1557⟩,⟨(R u121 Z2963 121),(R Z7806 u101 101),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4777⟩,⟨⟨(R u7 Z714 7),(R Z5424 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6022,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3388,Z4901⟩,⟨⟨(R u84 Z952 84),(R (R Z5529 u93 93) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6342,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3757,Z5004⟩⟩,⟨⟨⟨Z268,Z5270,Z268,Z268⟩,⟨Z1322,Z5645,Z1322,Z1322⟩,⟨(R u84 Z2707 84),Z6854,(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R Z572 u28 28),Z5365,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u92 Z1638 92),(R Z5832 u117 117),(R u92 Z1638 92),(R u92 Z1638 92)⟩,(R u121 Z3057 121),Z4800⟩,⟨⟨Z796,Z5441,Z796,Z796⟩,⟨(R u57 Z2089 57),Z6108,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3500,Z4944⟩,⟨⟨Z1044,(R (R Z5562 u93 93) u117 117),Z1044,Z1044⟩,⟨Z2411,(R Z6400 u119 119),Z2411,Z2411⟩,Z3823,(R Z5038 u117 117)⟩⟩,⟨⟨⟨Z387,Z5311,Z387,Z387⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5668 u100 100) u117 117),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2827,Z7457,Z2827,Z2827⟩,Z4571⟩,⟨⟨(R u92 Z592 92),Z5391,(R u92 Z592 92),(R u92 Z592 92)⟩,⟨Z1744,Z5866,Z1744,Z1744⟩,(R u126 Z3205 126),Z4832⟩,⟨⟨(R u65 Z851 65),Z5488,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2175,Z6176,Z2175,Z2175⟩,Z3591,Z4965⟩,⟨⟨(R u30 Z1090 30),(R Z5579 u93 93),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2535 121),(R Z6472 u101 101),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3862,(R Z5196 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5202,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1118,(R Z5584 u93 93),Z1118,Z1118⟩,⟨(R Z2556 u117 117),Z6500,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3875⟩,⟨⟨(R u65 Z418 65),Z5317,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 Z1432 92),(R Z5681 u100 100),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R Z2850 u39 39),(R Z7477 u101 101),(R Z2850 u39 39),(R Z2850 u39 39)⟩,Z4675⟩,⟨⟨Z621,Z5396,Z621,Z621⟩,⟨Z1758,(R Z5871 u117 117),Z1758,Z1758⟩,(R (R Z3232 u61 61) u64 64),(R Z4839 u100 100)⟩,⟨⟨Z864,Z5496,Z864,Z864⟩,⟨Z2186,Z6192,Z2186,Z2186⟩,Z3620,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5227 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1182,(R Z5604 u117 117),Z1182,Z1182⟩,⟨Z2619,(R Z6602 u99 99),Z2619,Z2619⟩,(R Z4207 u100 100)⟩,⟨⟨Z476,(R Z5335 u93 93),Z476,Z476⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5706 u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2950 121),(R Z7704 u119 119),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4745⟩,⟨⟨Z687,(R Z5412 u117 117),Z687,Z687⟩,⟨(R Z1839 u40 40),Z5994,(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z3341,Z4866⟩,⟨⟨Z907,(R (R Z5517 u93 93) u117 117),Z907,Z907⟩,⟨Z2260,(R Z6284 u111 111),Z2260,Z2260⟩,Z3710,Z4990⟩⟩,⟨⟨⟨Z141,Z5246,Z141,Z141⟩,⟨(R u121 Z1265 121),Z5632,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2674,Z6694,Z2674,Z2674⟩,Z4309⟩,⟨⟨Z499,(R Z5352 u100 100),Z499,Z499⟩,⟨Z1586,Z5777,Z1586,Z1586⟩,(R u126 (R u121 Z2998 121) 126),Z4786⟩,⟨⟨(R u7 Z723 7),(R Z5429 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1963 104),Z6048,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3439,Z4924⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5538 u93 93) u117 117),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u126 Z2377 126),Z6358,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3763,Z5014⟩⟩,⟨⟨⟨Z293,Z5297,Z293,Z293⟩,⟨(R Z1363 u28 28),Z5650,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7012,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4421 u100 100)⟩,⟨⟨(R u92 Z578 92),Z5370,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u1 Z1674 1),(R Z5853 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R Z3092 u58 58) u64 64),(R Z4813 u93 93)⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z5447 u100 100),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6124,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3519,Z4949⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R Z5568 u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6422 u99 99),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3829,Z5046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5206,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1126 u94 94),(R Z5588 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6518,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3884⟩,⟨⟨(R u65 Z430 65),Z5322,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5688 u100 100),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7538 u119 119),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4699⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5400,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R Z1762 u100 100),Z5960,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z3260 u111 111) u128 128),(R Z4844 u100 100)⟩,⟨⟨(R Z890 u20 20),Z5502,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u111 111),(R Z6224 u111 111),(R (R u107 (R Z2237 u99 99) 107) u111 111),(R (R u107 (R Z2237 u99 99) 107) u111 111)⟩,Z3649,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5231 u93 93) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1203 u20 20),Z5611,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2660 u99 99) u119 119),(R Z6628 u119 119),(R (R Z2660 u99 99) u119 119),(R (R Z2660 u99 99) u119 119)⟩,Z4255⟩,⟨⟨Z481,(R Z5339 u93 93),Z481,Z481⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5740,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2955 121),Z7774,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4749⟩,⟨⟨(R Z701 u94 94),Z5416,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1879,(R Z6002 u99 99),Z1879,Z1879⟩,Z3373,Z4887⟩,⟨⟨Z915,(R (R Z5521 u93 93) u100 100),Z915,Z915⟩,⟨(R u107 Z2271 107),Z6296,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3735,(R Z4996 u100 100)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5252 u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u121 Z1277 121),Z5638,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2683,(R Z6710 u119 119),Z2683,Z2683⟩,(R Z4371 u93 93)⟩,⟨⟨(R u107 Z535 107),(R Z5357 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),Z5782,(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,(R u57 Z3029 57),Z4793⟩,⟨⟨Z770,Z5433,Z770,Z770⟩,⟨(R Z1975 u101 101),Z6068,(R Z1975 u101 101),(R Z1975 u101 101)⟩,Z3469,Z4935⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),(R Z5545 u93 93),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u126 Z2386 126),Z6370,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3780,Z5019⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R Z5303 u117 117),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u92 Z1370 92),(R (R Z5659 u100 100) u117 117),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u126 Z2812 126),Z7141,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4447⟩,⟨⟨(R u92 Z582 92),Z5376,(R u92 Z582 92),(R u92 Z582 92)⟩,⟨Z1712,(R Z5857 u117 117),Z1712,Z1712⟩,(R u92 Z3117 92),(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z5452 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2136,Z6154,Z2136,Z2136⟩,Z3546,Z4953⟩,⟨⟨Z1077,(R Z5572 u93 93),Z1077,Z1077⟩,⟨(R u104 Z2498 104),(R Z6440 u111 111),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3835,Z5050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5210 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),(R Z5593 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2589,(R Z6530 u119 119),Z2589,Z2589⟩,(R Z4065 u93 93)⟩,⟨⟨Z453,Z5326,Z453,Z453⟩,⟨(R u92 Z1443 92),(R Z5693 u100 100),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R Z2926 u119 119) u128 128),(R Z7604 u119 119),(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩,Z4734⟩,⟨⟨(R u30 Z658 30),(R Z5404 u117 117),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1791 u39 39) u43 43),Z5972,(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,Z3322,(R Z4848 u100 100)⟩,⟨⟨Z897,Z5508,Z897,Z897⟩,⟨Z2242,Z6240,Z2242,Z2242⟩,Z3663,(R Z4979 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5235 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1219 84),Z5615,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2664 u99 99) u119 119),(R Z6646 u99 99),(R (R Z2664 u99 99) u119 119),(R (R Z2664 u99 99) u119 119)⟩,Z4271⟩,⟨⟨Z485,Z5344,Z485,Z485⟩,⟨Z1553,Z5744,Z1553,Z1553⟩,⟨(R u121 Z2960 121),(R Z7793 u119 119),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4771⟩,⟨⟨(R u7 Z707 7),(R Z5420 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1924,Z6016,Z1924,Z1924⟩,Z3384,Z4893⟩,⟨⟨Z943,(R (R Z5526 u93 93) u100 100),Z943,Z943⟩,⟨(R Z2294 u100 100),(R Z6324 u99 99),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3754,(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5256 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1305 30),Z5642,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u84 Z2701 84),Z6848,(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4399 u93 93)⟩,⟨⟨Z548,(R Z5361 u100 100),Z548,Z548⟩,⟨(R u30 Z1620 30),(R Z5828 u117 117),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u121 (R u107 Z3047 107) 121),Z4797⟩,⟨⟨Z776,Z5438,Z776,Z776⟩,⟨(R u104 Z2070 104),(R Z6092 u111 111),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3489,(R Z4940 u100 100)⟩,⟨⟨(R u84 Z1019 84),(R Z5550 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u126 Z2393 126),(R Z6390 u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3805,Z5033⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5308 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,(R Z5664 u100 100),Z1393,Z1393⟩,⟨(R u126 Z2818 126),Z7373,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4483 u100 100)⟩,⟨⟨(R u92 Z588 92),Z5380,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨Z1726,(R Z5863 u117 117),Z1726,Z1726⟩,(R u126 Z3197 126),(R Z4826 u100 100)⟩,⟨⟨(R u65 Z845 65),(R Z5469 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6164,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3564,Z4961⟩,⟨⟨Z1082,(R Z5576 u93 93),Z1082,Z1082⟩,⟨(R u57 Z2512 57),Z6452,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3859,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5222 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),(R Z5597 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2610,(R Z6592 u111 111),Z2610,Z2610⟩,(R Z4105 u117 117)⟩,⟨⟨Z469,(R Z5330 u93 93),Z469,Z469⟩,⟨Z1461,(R Z5697 u100 100),Z1461,Z1461⟩,⟨(R u57 Z2946 57),(R Z7671 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4738⟩,⟨⟨(R Z674 u46 46),(R Z5408 u117 117),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1827,Z5980,Z1827,Z1827⟩,Z3333,Z4862⟩,⟨⟨(R u84 Z903 84),(R Z5513 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2256,Z6260,Z2256,Z2256⟩,Z3675,Z4985⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5242,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5627,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2668,(R (R Z6664 u101 101) u111 111),Z2668,Z2668⟩,Z4295⟩,⟨⟨Z489,(R Z5348 u117 117),Z489,Z489⟩,⟨Z1560,Z5751,Z1560,Z1560⟩,⟨(R u121 Z2964 121),(R Z7814 u119 119),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4781⟩,⟨⟨(R u7 Z716 7),(R Z5425 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6024,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3390,Z4903⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5530 u93 93) u100 100),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6344,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3758,Z5006⟩⟩,⟨⟨⟨Z270,Z5274,Z270,Z270⟩,⟨(R u92 Z1328 92),Z5646,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u84 Z2710 84),Z6859,(R u84 Z2710 84),(R u84 Z2710 84)⟩,(R Z4411 u93 93)⟩,⟨⟨Z573,Z5366,Z573,Z573⟩,⟨Z1640,(R Z5834 u117 117),Z1640,Z1640⟩,(R u121 (R u107 Z3058 107) 121),(R Z4801 u100 100)⟩,⟨⟨Z797,Z5442,Z797,Z797⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6112,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3501,Z4945⟩,⟨⟨Z1046,(R Z5563 u93 93),Z1046,Z1046⟩,⟨(R (R Z2423 u39 39) u43 43),Z6404,(R (R Z2423 u39 39) u43 43),(R (R Z2423 u39 39) u43 43)⟩,Z3824,Z5040⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5313 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 Z1426 92),(R Z5669 u100 100),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2829,Z7459,Z2829,Z2829⟩,Z4585⟩,⟨⟨Z594,Z5392,Z594,Z594⟩,⟨Z1746,Z5867,Z1746,Z1746⟩,(R u126 Z3207 126),(R Z4834 u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z5490 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2177,Z6178,Z2177,Z2177⟩,Z3608,(R Z4966 u93 93)⟩,⟨⟨Z1103,(R Z5580 u93 93),Z1103,Z1103⟩,⟨(R u121 Z2541 121),(R Z6484 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3863,Z5197⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22459 ok22459)
