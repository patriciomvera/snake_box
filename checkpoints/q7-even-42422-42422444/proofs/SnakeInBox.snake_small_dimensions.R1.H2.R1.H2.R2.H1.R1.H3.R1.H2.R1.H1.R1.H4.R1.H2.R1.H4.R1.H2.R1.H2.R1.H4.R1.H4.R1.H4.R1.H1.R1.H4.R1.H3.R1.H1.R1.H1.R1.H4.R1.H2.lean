import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s39222 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 774704907143184412) (lf 7674566191972782178324) (lf 155653)) (node (lf 1044936280432230564) (lf 1008892085954936860) (lf 8560118005998136262698) (lf 1044936280432230564)) (node (lf 15638077641) (lf 8486403099391829803072) (lf 15638077641) (lf 15638077641)) (node (lf 1908967) (lf 1130507971483648042) (lf 1908967) (lf 1908967))) (node (node (lf 112710479126669) (lf 1008906381418037302) (lf 7010483406417541988374) (lf 112710479126669)) (node (lf 3959857203) (lf 1008900882987483180) (lf 936853181466984510) (lf 3959857203)) (node (lf 62128917192781) (lf 1026930673720262728) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 5682272789415183171592) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118209782145171) (lf 1053954472319729740) (lf 8560289131788860375062) (lf 118209782145171)) (node (lf 12416639157) (lf 1026919678603984948) (lf 12416639157) (lf 12416639157)) (node (lf 15101255881) (lf 8412724221582542372950) (lf 15101255881) (lf 15101255881)) (node (lf 3195149) (lf 7231952413996934955016) (lf 3195149) (lf 3195149))) (node (node (lf 123708011454621) (lf 8412490002516081475612) (lf 1071944679626948640) (lf 123708011454621)) (node (lf 869299194036617376) (lf 1008906380545622070) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101206689) (lf 1130488178260787212) (lf 15101206689) (lf 15101206689)) (node (lf 3244363) (lf 7231817308207136849932) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335435) (lf 1035913685262712860) (lf 6789167512429386874900) (lf 1335435)) (node (lf 1417261) (lf 810742498443296812) (lf 7010591507102250238000) (lf 1417261)) (node (lf 120410416439491) (lf 8486484164185122619456) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411962027) (lf 138001057890360) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9731940489) (lf 1008908580441292858) (lf 747680006213517334) (lf 9731940489)) (node (lf 31339638464533) (lf 8412535051706494795828) (lf 8191291228506517274698) (lf 31339638464533)) (node (lf 1008921229322190992) (lf 8265105227498765598796) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798679) (lf 6789095448238279049224) (lf 7986798679) (lf 7986798679))) (node (node (lf 1261038683465875464) (lf 1008923973335646294) (lf 7231952423892539605018) (lf 1261038683465875464)) (node (lf 105015911276699) (lf 837769593765707830) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 8486511200076538052698) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 7674728314962298044424) (lf 3440925) (lf 3440925))) (node (node (lf 15235080355) (lf 7084369465202851627036) (lf 8191183121224739258404) (lf 15235080355)) (node (lf 55531042086981) (lf 8486367067296275890234) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 1130488178931875862) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359063) (lf 7231889365801174908940) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 1035922481624170540) (lf 8191183112428646236180) (lf 4630814725)) (node (lf 130304007577765) (lf 7379562415175108132908) (lf 855785088968278072) (lf 130304007577765)) (node (lf 1495239061920055308) (lf 105561572900928) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856929895) (lf 1130534361910591562) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10134659219) (lf 105562176880704) (lf 8191147084731138834454) (lf 10134659219)) (node (lf 31339772796967) (lf 864790092957876276) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 1053954471447314508) (lf 1744981) (lf 1744981)) (node (lf 2056413) (lf 6789140484234552836104) (lf 2056413) (lf 2056413))) (node (node (lf 1286173) (lf 119856096591962) (lf 8560036935707285307424) (lf 1286173)) (node (lf 12685058205) (lf 7822338321638029361206) (lf 12685058205) (lf 12685058205)) (node (lf 8265136760400524181660) (lf 1026943868799320160) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3424565) (lf 5682263784414951669772) (lf 3424565) (lf 3424565))) (node (node (lf 12148056197) (lf 7896071240443822080028) (lf 7453313359374526644262) (lf 12148056197)) (node (lf 125907840311429) (lf 918836587021303866) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 1130496975293464602) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 1071933684510670860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899020805) (lf 1035926879402246196) (lf 8560289130689348747284) (lf 4899020805)) (node (lf 516139) (lf 7896161321232462676012) (lf 1071957873766481976) (lf 516139)) (node (lf 8707854109071898132676) (lf 8043744296414825070664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344877774) (lf 8559919828922833928200) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117108525670547) (lf 1035937874518523976) (lf 8781505945485701529622) (lf 117108525670547)) (node (lf 135802505322647) (lf 8412670159695316156468) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641470535) (lf 1008922873220038740) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 7010528434717234380808) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638221) (lf 126452897808486) (lf 8191183119025716002848) (lf 103914654638221)) (node (lf 35738356228129) (lf 8043744286519220420662) (lf 35738356228129) (lf 35738356228129)) (node (lf 123160269373646) (lf 1130480481410842632) (lf 123160269373646) (lf 123160269373646)) (node (lf 3547567) (lf 6051207673089068548108) (lf 3547567) (lf 3547567))) (node (node (lf 12416589991) (lf 8412670146501176623132) (lf 1044926379994955814) (lf 12416589991)) (node (lf 57729259987013) (lf 1008908578629353530) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394278) (lf 1130534359092019232) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3441003) (lf 6051225691885624573972) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 837755301926486044) (lf 6493992585651732906004) (lf 548899)) (node (lf 1044936280432214152) (lf 1026906485403975708) (lf 7453340383171314171946) (lf 1044936280432214152)) (node (lf 1044949476249731208) (lf 7822338327135587500096) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908937) (lf 1130517867088445482) (lf 1908937) (lf 1908937))) (node (node (lf 112711552966797) (lf 1035927979182309430) (lf 7674566193072293806102) (lf 112711552966797)) (node (lf 12282405043) (lf 8634112148975479734316) (lf 8781650082664010203198) (lf 12282405043)) (node (lf 1513271053890756684) (lf 1035937873914544200) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 2023603) (lf 6493929528659879837704) (lf 2023603) (lf 2023603))) (node (node (lf 117659959222406) (lf 963886877818667092) (lf 6272613645666841002010) (lf 117659959222406)) (node (lf 12953526453) (lf 1035926878798266420) (lf 12953526453) (lf 12953526453)) (node (lf 1843413) (lf 1008923972731666518) (lf 1843413) (lf 1843413)) (node (lf 3522835) (lf 8191183105831576469512) (lf 3522835) (lf 3522835))) (node (node (lf 123158188531868) (lf 6715425576528734748700) (lf 8781695102167609573408) (lf 123158188531868)) (node (lf 5033730115) (lf 1026920779055136822) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1130496974353940492) (lf 7181475939) (lf 7181475939)) (node (lf 3490125) (lf 6272613637970259607564) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 85771236130844) (lf 8191120062033862934548) (lf 1597603)) (node (lf 26941055082509) (lf 7527091331768779194412) (lf 8191183127821809025072) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 8634085138372831739968) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023324234498218) (lf 1130531062167699512) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10805715081) (lf 102263910432826) (lf 8560036930209727168534) (lf 10805715081)) (node (lf 1387139475112755220) (lf 819754096684089396) (lf 8781695136252470034526) (lf 1387139475112755220)) (node (lf 5839167571) (lf 8412697194487219961932) (lf 5839167571) (lf 5839167571)) (node (lf 2023639) (lf 6272613635771236352008) (lf 2023639) (lf 2023639))) (node (node (lf 1270046982634954770) (lf 1035945571099918422) (lf 855768596293861402) (lf 1270046982634954770)) (node (lf 9224227824150620029082) (lf 7822284278442500816950) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224362949183415074970) (lf 8486529214475047567450) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277089) (lf 909801896486158344) (lf 3277089) (lf 3277089))) (node (node (lf 1351717) (lf 8043600157037493141532) (lf 7010528451209908797478) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 8265042167208377647162) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603338648727093284) (lf 1130496975025029142) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3490135) (lf 7010591487311040937996) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221568645) (lf 819754097288069172) (lf 8781505944386189901844) (lf 13221568645)) (node (lf 130303739076749) (lf 864785693971841068) (lf 8560145035292481929272) (lf 130303739076749)) (node (lf 114912724082829) (lf 8265060189303468556360) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 5534653800828964536328) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403111059) (lf 918844284206678088) (lf 828744799506333718) (lf 10403111059)) (node (lf 34638307581975) (lf 900818889037381684) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531270608053633044) (lf 8486466160781729382484) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1810621) (lf 6494001586253917896712) (lf 1810621) (lf 1810621))) (node (node (lf 18143888187405) (lf 1053965467167572064) (lf 6789194540624220913696) (lf 18143888187405)) (node (lf 35738356244535) (lf 8486421108292781178934) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701911) (lf 1053965466563592288) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359031) (lf 6272559594774731063308) (lf 3359031) (lf 3359031))) (node (node (lf 125906229436549) (lf 864776897878818844) (lf 8781478932684030279718) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 8486457139288823463994) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808365607) (lf 137999044624410) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457381) (lf 6272568606372032331796) (lf 3457381) (lf 3457381)))) (node (node (node (lf 900799099506311300) (lf 98965375664180) (lf 6272586621870053474326) (lf 900799099506311300)) (node (lf 909375) (lf 954857687458938924) (lf 8781560007372927746104) (lf 909375)) (node (lf 8707854107422429315212) (lf 963880278936961096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211025) (lf 6124985639985762959368) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136348821) (lf 109960491827272) (lf 8191237156723686408214) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 8043744285419708792884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672278) (lf 8634112170965712289876) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293443) (lf 7674611221371986198536) (lf 3293443) (lf 3293443))) (node (node (lf 8117288054694580748428) (lf 128652189499498) (lf 7453340377673756033056) (lf 8117288054694580748428)) (node (lf 106115691421873) (lf 8634040096878999814198) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510338129) (lf 1130491476527284232) (lf 6510338129) (lf 6510338129)) (node (lf 3342661) (lf 6789077436038792790028) (lf 3342661) (lf 3342661))) (node (node (lf 15637880999) (lf 8043744272225569259548) (lf 8560289140584953397286) (lf 15637880999)) (node (lf 57729259986953) (lf 1026922978078392378) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846502) (lf 1130504672546062372) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3482023) (lf 7010456383720266088468) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 954848891969896476) (lf 8191093040436098662420) (lf 1204357)) (node (lf 58827831877675) (lf 1053928082228723740) (lf 7674728333653995716650) (lf 58827831877675)) (node (lf 1486246156249423938) (lf 954868681635692608) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 1630363545429098538) (lf 1130507971886301232) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046286980976582794) (lf 100064618856502) (lf 6125057705276382412822) (lf 7527046286980976582794)) (node (lf 12550856883) (lf 1053936879261270060) (lf 8191291225207982391364) (lf 12550856883)) (node (lf 123709085573321) (lf 7896161338824648720460) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 675614715594063880) (lf 1859795) (lf 1859795))) (node (node (lf 2214780937) (lf 1026937272601968724) (lf 720660607472500762) (lf 2214780937)) (node (lf 1531963) (lf 7379535399074901999670) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1026938371241181270) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 855758700689211400) (lf 3408153) (lf 3408153))) (node (node (lf 3422871587) (lf 7527082315773431414812) (lf 6789167521225479897124) (lf 3422871587)) (node (lf 15235326147) (lf 1053942375879884854) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 1130485979774369812) (lf 15369789635) (lf 15369789635)) (node (lf 3260753) (lf 720652910891106316) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1409359877) (lf 900814492534374444) (lf 7674638249566820237332) (lf 1409359877)) (node (lf 97318390292645) (lf 8486322023603420708908) (lf 855780690921766960) (lf 97318390292645)) (node (lf 8634058124478159274122) (lf 8634103152771341254720) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726117) (lf 1130517868430622782) (lf 15906726117) (lf 15906726117))) (node (node (lf 14027071633) (lf 954868683179196480) (lf 7010528442413815775254) (lf 14027071633)) (node (lf 101716973625493) (lf 7822284277342989189172) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916739) (lf 1008918475173527628) (lf 14295916739) (lf 14295916739)) (node (lf 2023657) (lf 7231844327605877866504) (lf 2023657) (lf 2023657))) (node (node (lf 120407060603027) (lf 117657073221718) (lf 8781388857392947822624) (lf 120407060603027)) (node (lf 12953559227) (lf 8486367065097252634678) (lf 12953559227) (lf 12953559227)) (node (lf 14832853197) (lf 8634112174264247173210) (lf 14832853197) (lf 14832853197)) (node (lf 3309861) (lf 1071931485487415304) (lf 3309861) (lf 3309861))) (node (node (lf 10773348927598900822020) (lf 819740901605031964) (lf 8191120071929467584550) (lf 10773348927598900822020)) (node (lf 117111747289283) (lf 900822188511789114) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307766132901) (lf 137998776188950) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473755) (lf 7674674273965792755724) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074183301) (lf 900818890580885556) (lf 8560172037099036901396) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 900814491930394668) (lf 7674728341350577111096) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 918844283602698312) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735147) (lf 6124949611188743929864) (lf 8523735147) (lf 8523735147))) (node (node (lf 14161240211) (lf 963880280480464968) (lf 8560117995003019984918) (lf 14161240211)) (node (lf 93696104703966975552176150) (lf 8043699249423435006004) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916693) (lf 8265123246295321624660) (lf 14295916693) (lf 14295916693)) (node (lf 69826438225983) (lf 747672309632122888) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88521223397517) (lf 123154363039840) (lf 7674638256163890004000) (lf 88521223397517)) (node (lf 106115691405495) (lf 7896161326730020814902) (lf 106115691405495) (lf 106115691405495)) (node (lf 1576329145255452758) (lf 1035953267077333092) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3227961) (lf 7231790286609372577804) (lf 3227961) (lf 3227961))) (node (node (lf 1324114369164140578) (lf 8486403079600620503068) (lf 8191210143922015158310) (lf 1324114369164140578)) (node (lf 47833655337027) (lf 8265105217603160948794) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798918) (lf 1130531060154433562) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408231) (lf 7231799298206673846292) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1663115) (lf 900819990092513334) (lf 7231817313704694988822) (lf 1663115)) (node (lf 1369155863667154988) (lf 963864886713696300) (lf 8560289150480558047288) (lf 1369155863667154988)) (node (lf 16040730831) (lf 8486484168583169130568) (lf 16040730831) (lf 16040730831)) (node (lf 7584161841) (lf 7010429355525432049672) (lf 7584161841) (lf 7584161841))) (node (node (lf 954862087519248530) (lf 963882479503720524) (lf 999881586957139990) (lf 954862087519248530)) (node (lf 1515577) (lf 963869284760207412) (lf 1515577) (lf 1515577)) (node (lf 16577716439) (lf 1053958869493825620) (lf 16577716439) (lf 16577716439)) (node (lf 3514795) (lf 6789194527430081380360) (lf 3514795) (lf 3514795))) (node (node (lf 8117414157133615890572) (lf 9329164400) (lf 882793492593016864) (lf 8117414157133615890572)) (node (lf 106115691323553) (lf 8412697182392592056374) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457250336) (lf 1130504670667014152) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260743) (lf 7674521151578461880332) (lf 3260743) (lf 3260743))) (node (node (lf 15637815461) (lf 8634040082585348653084) (lf 792726997603581994) (lf 15637815461)) (node (lf 57729796874249) (lf 1053944574903140410) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243913) (lf 1130507971215212582) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506547) (lf 6125039689778361270292) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204359) (lf 981870490002604060) (lf 7453232284685629177876) (lf 1204359)) (node (lf 1053936882281627786) (lf 7822230229749414133804) (lf 7674755355251759988778) (lf 1053936882281627786)) (node (lf 129206509478091) (lf 963875880890449984) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407546245291) (lf 1130525564072607792) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695889) (lf 900822189384204346) (lf 8191093041535610290198) (lf 1695889)) (node (lf 12550824083) (lf 7822239241346715402292) (lf 999913472794427462) (lf 12550824083)) (node (lf 123709085524113) (lf 8486457149184428113996) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 8559964864919107715080) (lf 2023543) (lf 2023543))) (node (node (lf 3825475605) (lf 116557561593940) (lf 7453232287984164061210) (lf 3825475605)) (node (lf 1414164371814563866) (lf 8264979114614571089974) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275482) (lf 1053959968065929302) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195163) (lf 8560145008904202862600) (lf 3195163) (lf 3195163))) (node (node (lf 12013838499) (lf 8486313007608072929308) (lf 7010591500505180471332) (lf 12013838499)) (node (lf 1613893) (lf 7527136375461634375738) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 1130496974890811412) (lf 15772442819) (lf 15772442819)) (node (lf 3424597) (lf 7231871351402665394188) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 963864887586111532) (lf 7231952420594004721684) (lf 2483134469)) (node (lf 103915460059301) (lf 7084387488397454164012) (lf 1044931877553094704) (lf 103915460059301)) (node (lf 42336231399437) (lf 1035933474928508992) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 138002265882694) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 1008911878707740736) (lf 6789194535126662774806) (lf 1543675923)) (node (lf 828761849185206420) (lf 8412580087702768582708) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14430134419) (lf 1026932873683042380) (lf 14430134419) (lf 14430134419)) (node (lf 2056427) (lf 8560009900915381501960) (lf 2056427) (lf 2056427))) (node (node (lf 981870491076804746) (lf 1008926172627337306) (lf 747685503771656224) (lf 981870491076804746)) (node (lf 12953559221) (lf 7527172402059630149686) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 1053962168028708954) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 8560226073697495678984) (lf 3522861) (lf 3522861))) (node (node (lf 125906229436579) (lf 837755300114546716) (lf 8191147093527231856678) (lf 125906229436579)) (node (lf 125907840344261) (lf 8412634134196832010298) (lf 125907840344261) (lf 125907840344261)) (node (lf 1062977070778040484) (lf 1130534358420930582) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3277151) (lf 7231979437793722482700) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122439) (lf 963869285364187188) (lf 1044916484390305812) (lf 1122439)) (node (lf 401447) (lf 8412634126500250615852) (lf 909828284765225016) (lf 401447)) (node (lf 121510062301325) (lf 8412670170690432434248) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040935654) (lf 7010393326728413020168) (lf 16040935654) (lf 16040935654))) (node (node (lf 5704491029) (lf 1008916276754251848) (lf 7453340372176197894166) (lf 5704491029)) (node (lf 101717107859607) (lf 918833287546896436) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295802005) (lf 981901275455766612) (lf 14295802005) (lf 14295802005)) (node (lf 925793) (lf 8560036922513145774088) (lf 925793) (lf 925793))) (node (node (lf 121506572230805) (lf 125353654616164) (lf 7231952427191074488352) (lf 121506572230805)) (node (lf 12886466742) (lf 8486457137089800208438) (lf 12886466742) (lf 12886466742)) (node (lf 123710025162959) (lf 1053968764158951526) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440955) (lf 8191020978444014092300) (lf 3440955) (lf 3440955))) (node (node (lf 11879637157) (lf 8412634117704157593628) (lf 7674728331454972461094) (lf 11879637157)) (node (lf 1468229559387750471) (lf 8634058113476532584506) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 131407277777063) (lf 1130507970812559392) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309929) (lf 8191029990041315360788) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1207006483456303108) (lf 954863185889493046) (lf 6125039690877872898070) (lf 1207006483456303108)) (node (lf 12953460881) (lf 8412724198492798189612) (lf 7453367415764194721854) (lf 12953460881)) (node (lf 1071978771065200842) (lf 8412724213885960978504) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 974899) (lf 7674512142180183867400) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 1008918476045942860) (lf 8191264178321450680342) (lf 1237015)) (node (lf 4362543157) (lf 981883683269722164) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951382) (lf 8486484176279750525014) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260681) (lf 8191147077034557440008) (lf 3260681) (lf 3260681))) (node (node (lf 6510092321) (lf 7822194192156302082076) (lf 8781532972581023940640) (lf 6510092321)) (node (lf 106115288670369) (lf 8412724203990356328502) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025113761) (lf 1130517864806744072) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457353) (lf 6125012663782550487052) (lf 3457353) (lf 3457353))) (node (node (lf 12416589961) (lf 8412697168098940895260) (lf 828755794622611498) (lf 12416589961)) (node (lf 114912455598217) (lf 7822320312737077985344) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621357445551800392) (lf 1130525563401519142) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3187075) (lf 7010483405318030360596) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 810733703893778460) (lf 8191075026037589147668) (lf 286725)) (node (lf 1044931881714614408) (lf 1008892086894460956) (lf 8781478934883053535274) (lf 1044931881714614408)) (node (lf 14027399305) (lf 8633977051981774651456) (lf 14027399305) (lf 14027399305)) (node (lf 15638257865) (lf 1130511270018580522) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552868493) (lf 1026920779659116598) (lf 7231844335302459260950) (lf 112711552868493)) (node (lf 3557187619) (lf 8634103141776224976940) (lf 999903577189695550) (lf 3557187619)) (node (lf 62128917192777) (lf 1026930674659786824) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056439) (lf 5903633718300100444168) (lf 2056439) (lf 2056439))) (node (node (lf 100065692762246) (lf 112159515082828) (lf 8781650060673777647638) (lf 100065692762246)) (node (lf 12953526455) (lf 1026919679543509044) (lf 12953526455) (lf 12953526455)) (node (lf 1843415) (lf 8486511197877514797142) (lf 1843415) (lf 1843415)) (node (lf 3244301) (lf 828737102924939272) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454609) (lf 8486276978811053899804) (lf 8560226086891635212320) (lf 123708011454609)) (node (lf 869298094524989600) (lf 8486529194683838267446) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1013431976714698912) (lf 1130491476795719692) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342667) (lf 693631313126834188) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 1035913685531148316) (lf 7231889370199221420052) (lf 1597579)) (node (lf 26941055131685) (lf 810742499382820908) (lf 7231952435987167510576) (lf 26941055131685)) (node (lf 129206509461699) (lf 981890279399964736) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411765419) (lf 1130514569493037112) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10805715085) (lf 1035930178205564986) (lf 7453232285785140805654) (lf 10805715085)) (node (lf 1387139475112869924) (lf 8486322028001467220020) (lf 8560289160376162697290) (lf 1387139475112869924)) (node (lf 1008921229322158224) (lf 8412679180088710447180) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798647) (lf 7010456377123196321800) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261038684136964104) (lf 1008923973604081750) (lf 828746998529589274) (lf 1261038684136964104)) (node (lf 105015911211163) (lf 837769594705231926) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675210) (lf 8634085152666482901082) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522845) (lf 8191237149027105013768) (lf 3522845) (lf 3522845))) (node (node (lf 12013887651) (lf 7379517370382741323804) (lf 7231979450987862016036) (lf 12013887651)) (node (lf 46734412128261) (lf 8633941019886220738618) (lf 46734412128261) (lf 46734412128261)) (node (lf 1603338648727339076) (lf 1130491477466808342) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408215) (lf 7453250294686092181516) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9463472261) (lf 1053936880133685292) (lf 8560117993903508357140) (lf 9463472261)) (node (lf 103915728511117) (lf 7527136367765052981292) (lf 7453340390867895566392) (lf 103915728511117)) (node (lf 114912724082885) (lf 7822338331533634011208) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574827) (lf 1130525566220091472) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403094675) (lf 105562445316160) (lf 8781442895090918227990) (lf 10403094675)) (node (lf 34638441930791) (lf 7527172400960118521908) (lf 34638441930791) (lf 34638441930791)) (node (lf 186922681647172) (lf 112158642667596) (lf 186922681647172) (lf 186922681647172)) (node (lf 2056381) (lf 738665110377365512) (lf 2056381) (lf 2056381))) (node (node (lf 18143888236565) (lf 1026943869403299936) (lf 7453250305681208459296) (lf 18143888236565)) (node (lf 12684992669) (lf 8043699250522946633782) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1035951067114553440) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 5903624713299868942348) (lf 3473717) (lf 3473717))) (node (node (lf 15369412773) (lf 8265006121918684200988) (lf 7674674288259443916838) (lf 15369412773)) (node (lf 125908377182341) (lf 7896161328929044070458) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 1130500273828397082) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375461) (lf 5682272796012252938260) (lf 3375461) (lf 3375461)))) (node (node (node (lf 145140366778372) (lf 98965107114036) (lf 8781650059574266019860) (lf 145140366778372)) (node (lf 909355) (lf 8043735273822407524396) (lf 7674755362948341383224) (lf 909355)) (node (lf 8117504253868195217548) (lf 8265105225299742343240) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211049) (lf 5534689829625983565832) (lf 7584211049) (lf 7584211049))) (node (node (lf 117110136283283) (lf 1035937874786959432) (lf 882787995034877974) (lf 117110136283283)) (node (lf 135801968320663) (lf 8486457135990288580660) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470487) (lf 8634103163766457532500) (lf 52232641470487) (lf 52232641470487)) (node (lf 3219847) (lf 7231889363602151653384) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682637) (lf 126453166243942) (lf 8560118000500578123808) (lf 121506840682637)) (node (lf 35738356162593) (lf 8265105215404137693238) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269340878) (lf 1130484879457419272) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178821) (lf 6124994649384040972300) (lf 3178821) (lf 3178821))) (node (node (lf 11879637129) (lf 8486457122796149047324) (lf 7674755353052736733222) (lf 11879637129)) (node (lf 40136939708425) (lf 1008908579568877626) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071984270166999206) (lf 1130494776941264932) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3457387) (lf 6125012668180596998164) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1161964990027153412) (lf 864776899690758172) (lf 6789140490831622602772) (lf 1161964990027153412)) (node (lf 1400875) (lf 8634112140179386712092) (lf 8781505956480817807402) (lf 1400875)) (node (lf 1663051) (lf 8412634137495366893632) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1130525563669954602) (lf 1925227) (lf 1925227))) (node (node (lf 6346382602072256233604) (lf 1053942377691824182) (lf 8191075027137100775446) (lf 6346382602072256233604)) (node (lf 12550840499) (lf 1035922479812231212) (lf 936856480001867844) (lf 12550840499)) (node (lf 1513271053890756680) (lf 1053952271484534856) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2056419) (lf 6789077433839769534472) (lf 2056419) (lf 2056419))) (node (node (lf 2214780949) (lf 981901276328181844) (lf 6789122479731647971354) (lf 2214780949)) (node (lf 12953526453) (lf 1053941276368257076) (lf 12953526453) (lf 12953526453)) (node (lf 1745097) (lf 8486529212276024311894) (lf 1745097) (lf 1745097)) (node (lf 3162391) (lf 8560117987306438590472) (lf 3162391) (lf 3162391))) (node (node (lf 123158188531856) (lf 6862999529118679597084) (lf 6789149506826970382372) (lf 123158188531856)) (node (lf 5033746499) (lf 8634112154473037873206) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 1130500272888872972) (lf 7181492323) (lf 7181492323)) (node (lf 3178833) (lf 6789122472035066576908) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 819749699509993516) (lf 6789194534027151147028) (lf 7158066364012550996100)) (node (lf 11068262641749675245580) (lf 7822239236948668891180) (lf 8560118009296671146032) (lf 11068262641749675245580)) (node (lf 8634004080183119200394) (lf 1008911877164236864) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 1130534360702631992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11879456905) (lf 102263910547514) (lf 8781397859094644441110) (lf 11879456905)) (node (lf 101716973740197) (lf 8633913994989921583156) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107603027) (lf 981896876469731404) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 6493974564656153624584) (lf 2023607) (lf 2023607))) (node (node (lf 1270064574820999186) (lf 1035945571368353878) (lf 6125057710773940551712) (lf 1270064574820999186)) (node (lf 9224227824150619963546) (lf 7896071254737473241142) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 8634103167064992415834) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326241) (lf 936823494653034504) (lf 3326241) (lf 3326241))) (node (node (lf 55528894341157) (lf 8264961085922410414108) (lf 765703200816054310) (lf 55528894341157)) (node (lf 97926681115943860034904068) (lf 8412616119798322495546) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108474425541) (lf 1130500273559961622) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359067) (lf 7231952416195958210572) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000375941) (lf 819754097556504628) (lf 882786895523250196) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 864785694911365164) (lf 8781505964177399201848) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 8486421118188385828936) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523751535) (lf 5682227753418909384712) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013723795) (lf 918844284475113544) (lf 7453313350578433622038) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 900818889976905780) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 186922681532436) (lf 8634040113371674230868) (lf 186922681532436) (lf 186922681532436)) (node (lf 137454792966332) (lf 6789149491433807593480) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 1279039888305635348) (lf 1053965467436007520) (lf 7010555469509138186272) (lf 1279039888305635348)) (node (lf 69823350956091) (lf 8633995060882726027318) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451415) (lf 123153758945376) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408183) (lf 6493920523659648335884) (lf 3408183) (lf 3408183))) (node (node (lf 8412526040113556504708) (lf 864776898818342940) (lf 7231979452087373643814) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 954865383100809274) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 56631493189671) (lf 1130514567479771162) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506533) (lf 6493929535256949604372) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1155211) (lf 837769595577647158) (lf 6493947550754970746902) (lf 1155211)) (node (lf 1450033) (lf 8043744281021662281772) (lf 8191291218610912624696) (lf 1450033)) (node (lf 8707854109071898083468) (lf 963880279876485192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210993) (lf 6272559592575707807752) (lf 7584210993) (lf 7584210993))) (node (node (lf 117110136283269) (lf 109960223506504) (lf 8560172038198548529174) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 8265105214304626065460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104419007622332438) (lf 1035944470044786772) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3318163) (lf 8191120055436793167880) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939732) (lf 128651921178730) (lf 7674701306558673305632) (lf 8117414157133615939732)) (node (lf 106115691421857) (lf 963870383332311094) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332689952801) (lf 1130494775062216712) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 7010438364923710062604) (lf 3162439) (lf 3162439))) (node (node (lf 15637733513) (lf 8265105201110486532124) (lf 8781650069469870669862) (lf 15637733513)) (node (lf 57729796874309) (lf 8634112156672061128762) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1130496976098770982) (lf 1908841) (lf 1908841)) (node (lf 3359091) (lf 7231817312605183361044) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335429) (lf 954848892238331932) (lf 6789149498030877360148) (lf 1335429)) (node (lf 7181131819) (lf 1053928083168247836) (lf 909820588183830570) (lf 7181131819)) (node (lf 1486246157188948034) (lf 954868682575216704) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 1630361895557480490) (lf 138000521019440) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046286980775231620) (lf 100064887291958) (lf 6272631657866327261206) (lf 7527046286980775231620)) (node (lf 12282388643) (lf 94566456623148) (lf 8560226106682844512324) (lf 12282388643)) (node (lf 123709085556937) (lf 8043735291414593568844) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859763) (lf 7453160220494521352200) (lf 1859763) (lf 1859763))) (node (node (lf 3825475607) (lf 1035944471588290644) (lf 6789140494130157486106) (lf 3825475607)) (node (lf 34638576050203) (lf 7527109351664846848054) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 8634112172065223917654) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490073) (lf 7453340364479616499720) (lf 3490073) (lf 3490073))) (node (node (lf 6644097059) (lf 7896017197248293535772) (lf 7010528450110397169700) (lf 6644097059)) (node (lf 14161633475) (lf 1053942376819408950) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 1130488178797658132) (lf 15369789603) (lf 15369789603)) (node (lf 3342673) (lf 7453205258689818394636) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 918828891312324652) (lf 8191147083631627206676) (lf 2483101701)) (node (lf 103915728511147) (lf 8633895976193365557292) (lf 882802288686039088) (lf 103915728511147)) (node (lf 1679437) (lf 1026926275673751616) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 1130525565012131902) (lf 15906726093) (lf 15906726093))) (node (node (lf 14027202705) (lf 954868683447631936) (lf 7453250300183650320406) (lf 14027202705)) (node (lf 103915996881045) (lf 7896071253637961613364) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 8486529206778466173004) (lf 14295916691) (lf 14295916691)) (node (lf 2023609) (lf 720650711867850760) (lf 2023609) (lf 2023609))) (node (node (lf 120409073885339) (lf 117656804900950) (lf 6272640670563140157472) (lf 120409073885339)) (node (lf 12685107381) (lf 8633941017687197483062) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 1035947768579670106) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 7674755336560062316552) (lf 3162407) (lf 3162407))) (node (node (lf 11611185315) (lf 819740902544556060) (lf 8781415882289246978086) (lf 11611185315)) (node (lf 125907840311491) (lf 7822338323837052616762) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 1130514567211335702) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490139) (lf 8191183108030599725068) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221666949) (lf 900818890849321012) (lf 8781532965983954173972) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 7822338316140471222316) (lf 8191237175415384080440) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 7896161336625625464904) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 6272523563778688778248) (lf 8523735143) (lf 8523735143))) (node (node (lf 7748434236364146507923) (lf 963880280748900424) (lf 8781478923887937257494) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 8265060178308352278580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117112149942421) (lf 8412697198885266473044) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040497) (lf 7453232278088559411208) (lf 1040497) (lf 1040497))) (node (node (lf 121506840682651) (lf 123154631475296) (lf 8560081971703559094304) (lf 121506840682651)) (node (lf 105565935583414) (lf 8043735279319965663286) (lf 105565935583414) (lf 105565935583414)) (node (lf 1576329145188302934) (lf 1053967664647323748) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3277113) (lf 666609715362562060) (lf 3277113) (lf 3277113))) (node (node (lf 12282290339) (lf 900805694897848348) (lf 8560145025396877279270) (lf 12282290339)) (node (lf 56630687899719) (lf 963872582355566650) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 1130534358689366042) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424615) (lf 675621312663830548) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1155085) (lf 900819990360948790) (lf 7674539171474529533974) (lf 1155085)) (node (lf 12953460909) (lf 8265123224305089069100) (lf 8781650079365475319864) (lf 12953460909)) (node (lf 14966972619) (lf 8634058121173113978952) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 7231790284410349322248) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954862087049461892) (lf 963882479772155980) (lf 1044917583901933590) (lf 954862087049461892)) (node (lf 35737953558581) (lf 8265123228703135580212) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967038103) (lf 116556689178708) (lf 14967038103) (lf 14967038103)) (node (lf 3178761) (lf 7231916385199915925512) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 6641602571436743295004) (lf 7674728328156437577760) (lf 1318945)) (node (lf 106115557171377) (lf 8486484158687564480566) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321437) (lf 1130507969201946632) (lf 15101321437) (lf 15101321437)) (node (lf 3293511) (lf 8191029985643268849676) (lf 3293511) (lf 3293511))) (node (node (lf 12416491657) (lf 963856089681149980) (lf 7453277332776530870314) (lf 12416491657)) (node (lf 12101532530700077023300) (lf 1053944575842664506) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129454227529) (lf 137999849930790) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539315) (lf 6272613642368306118676) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335431) (lf 1008892087498440732) (lf 7674593213570546450452) (lf 1335431)) (node (lf 1053944578930204810) (lf 8412526040109193527340) (lf 8560199070791429079082) (lf 1053944578930204810)) (node (lf 120410282221763) (lf 963875881829974080) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307900334283) (lf 1130534360165761072) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1695883) (lf 954865384912748602) (lf 6272640665065582018582) (lf 1695883)) (node (lf 6863008549520194945170) (lf 7896026217641687826484) (lf 1044949469739221062) (lf 6863008549520194945170)) (node (lf 1008921229322191048) (lf 8634031101774372962380) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523800679) (lf 8781325793804024987656) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825377289) (lf 116557293273172) (lf 8191102050933888303130) (lf 3825377289)) (node (lf 1414162721943142426) (lf 8412553067204515938358) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558295504352788506) (lf 1053959969005453398) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 8781505937789120135176) (lf 3244315) (lf 3244315))) (node (node (lf 15235063971) (lf 810733702350274588) (lf 7231952429390097743908) (lf 15235063971)) (node (lf 46734412161093) (lf 7822284280641524072506) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442787) (lf 1130500273425743892) (lf 15772442787) (lf 15772442787)) (node (lf 3473749) (lf 8191102043237306908684) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630618117) (lf 981879286095626284) (lf 828743699994705940) (lf 4630618117)) (node (lf 95119232770189) (lf 8633913990591875072044) (lf 1071953475719970864) (lf 95119232770189)) (node (lf 44535388872717) (lf 1035933475868033088) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 138002668585030) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 1035933476472012864) (lf 7010555464011580047382) (lf 1812111379)) (node (lf 846776247694688404) (lf 8486367063997741006900) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14698569923) (lf 1035940071998275660) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 8781370829800298774536) (lf 2056411) (lf 2056411))) (node (node (lf 981886983818403978) (lf 1026940571136852058) (lf 7453232291282698944544) (lf 981886983818403978)) (node (lf 12953559213) (lf 8633977046484216512566) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 119855224062042) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 8560289124092278980616) (lf 3309873) (lf 3309873))) (node (node (lf 12148121765) (lf 837755301054070812) (lf 7010591501604692099110) (lf 12148121765)) (node (lf 117111478853765) (lf 8486421110491804434490) (lf 117111478853765) (lf 117111478853765)) (node (lf 1044961022799544484) (lf 1130491477735243802) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3318163) (lf 7453367388276404027404) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 963869285632622644) (lf 8191291198819703324692) (lf 1237127)) (node (lf 516145) (lf 8486421102795223040044) (lf 936849882932101176) (lf 516145)) (node (lf 130306155323533) (lf 8634031099575349706824) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877774) (lf 7231754255613330292744) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 5704687637) (lf 1008916277022687304) (lf 7674701301061115166742) (lf 5704687637)) (node (lf 105015642841255) (lf 918833288486420532) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330671253) (lf 8412724220483030745172) (lf 121510330671253) (lf 121510330671253)) (node (lf 925761) (lf 8781397851398063046664) (lf 925761) (lf 925761))) (node (node (lf 88521223348365) (lf 125353386295396) (lf 828750297064472608) (lf 88521223348365)) (node (lf 12819316918) (lf 8634031089679745056822) (lf 12819316918) (lf 12819316918)) (node (lf 122610245099727) (lf 1053968765098475622) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473723) (lf 8559955859918876213260) (lf 3473723) (lf 3473723))) (node (node (lf 12416508069) (lf 8486421093999130017820) (lf 909818389160575014) (lf 12416508069)) (node (lf 1468229559387742274) (lf 981886980865081402) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 131407143526567) (lf 137999447277600) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342697) (lf 8559964871516177481748) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1207006484530044932) (lf 963870384875814966) (lf 6272613643467817746454) (lf 1207006484530044932)) (node (lf 105564995944592) (lf 8486511174787770613804) (lf 7674728344649111994430) (lf 105564995944592)) (node (lf 1712209) (lf 1008916275210747976) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 8191020976244990836744) (lf 811091) (lf 811091))) (node (node (lf 5838659603) (lf 1026932874287022156) (lf 8191291199919214952470) (lf 5838659603)) (node (lf 1405158271937331252) (lf 8634085131775761973300) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101255893) (lf 8634058128869695373398) (lf 15101255893) (lf 15101255893)) (node (lf 3293449) (lf 8560081958509419560968) (lf 3293449) (lf 3293449))) (node (node (lf 1297089473536073756) (lf 7895981168451274506268) (lf 936836688792567840) (lf 1297089473536073756)) (node (lf 869299194305118384) (lf 8486511180285328752694) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305041) (lf 1130525561388253192) (lf 15101305041) (lf 15101305041)) (node (lf 3490121) (lf 6272586616372495335436) (lf 3490121) (lf 3490121))) (node (node (lf 15637881009) (lf 8486484144393913319452) (lf 7453313361573549899818) (lf 15637881009)) (node (lf 15638012101) (lf 7896107289032050409536) (lf 15638012101) (lf 15638012101)) (node (lf 15638257893) (lf 1130534359494672422) (lf 15638257893) (lf 15638257893)) (node (lf 3219847) (lf 7231844334202947633172) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 810733704162213916) (lf 8560009907512451268628) (lf 548869)) (node (lf 1044936279761125512) (lf 8486529180390187106332) (lf 7231979454286396899370) (lf 1044936279761125512)) (node (lf 128107132035209) (lf 900825486107148352) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 138000118366250) (lf 15638241481) (lf 15638241481))) (node (node (lf 95118293049477) (lf 1026920779927552054) (lf 720658408449245206) (lf 95118293049477)) (node (lf 3959873587) (lf 1026915280557473836) (lf 1044939574134489150) (lf 3959873587)) (node (lf 1513262256791060552) (lf 8634112164368642523208) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2023651) (lf 6124994647185017716744) (lf 2023651) (lf 2023651))) (node (node (lf 117657878806662) (lf 112159515197516) (lf 6051252716781923729434) (lf 117657878806662)) (node (lf 12953526455) (lf 8634112153373526245428) (lf 12953526455) (lf 12953526455)) (node (lf 1761481) (lf 8634085150467459645526) (lf 1761481) (lf 1761481)) (node (lf 3260685) (lf 7453313342881852227592) (lf 3260685) (lf 3260685))) (node (node (lf 105563922071696) (lf 774704905331245084) (lf 8781587015776552484896) (lf 105563922071696)) (node (lf 1597507) (lf 8634103147273783115830) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1130493675819008012) (lf 1859683) (lf 1859683)) (node (lf 3375437) (lf 6051252709085342334988) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335443) (lf 1053928084040663068) (lf 7453250299084138692628) (lf 1335443)) (node (lf 26941055131661) (lf 6863008545114027376684) (lf 828759093157494832) (lf 26941055131661)) (node (lf 129207314800843) (lf 981890280339488832) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207851638955) (lf 1130517868027969592) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879456909) (lf 1053944576446644282) (lf 7674593214670058078230) (lf 11879456909)) (node (lf 1387139475112869908) (lf 8633895980591412068404) (lf 8781650089261079969866) (lf 1387139475112869908)) (node (lf 1008921229187940496) (lf 8486466156383682871372) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986667575) (lf 693629114103578632) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 1026938371845161046) (lf 7674674281662374150170) (lf 1269787)) (node (lf 102816351084699) (lf 7379562420672666271798) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675162) (lf 1008926170815397978) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 8560172030501967134728) (lf 3178785) (lf 3178785))) (node (node (lf 15235113123) (lf 7822239228152575868956) (lf 8781587017975575740452) (lf 15235113123)) (node (lf 97926090784102505085681668) (lf 7527172404258653405242) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603338648727339044) (lf 1130493676490096662) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424599) (lf 7674611223571009454092) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 94567329038380) (lf 8781478922788425629716) (lf 10000343173)) (node (lf 130304007577741) (lf 8043645201829859950636) (lf 7674701319752812838968) (lf 130304007577741)) (node (lf 121510062301387) (lf 7896125307828606435400) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584211051) (lf 1130534363252768862) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013707411) (lf 105562176995392) (lf 7010591492808599076886) (lf 12013707411)) (node (lf 34638441930775) (lf 8043681235024925491252) (lf 34638441930775) (lf 34638441930775)) (node (lf 186922681647124) (lf 8043744303011894837332) (lf 186922681647124) (lf 186922681647124)) (node (lf 1941725) (lf 8191093033839028895752) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236557) (lf 1026943869671735392) (lf 7674611234566125731872) (lf 18143888236557)) (node (lf 7084401006900703232156) (lf 8265060179407863906358) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690034775) (lf 1035951068054077536) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506485) (lf 6051198665889813790732) (lf 3506485) (lf 3506485))) (node (node (lf 15369281669) (lf 8412580074508629049372) (lf 8191183122324250886182) (lf 15369281669)) (node (lf 8412670172896167502018) (lf 8043735281518988918842) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616103) (lf 1130504671874973722) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391845) (lf 5903633724897170210836) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9731907717) (lf 98965375549492) (lf 5903651740395191353366) (lf 9731907717)) (node (lf 516135) (lf 8265096202707324796972) (lf 8191264197013148352568) (lf 516135)) (node (lf 8707800064226900869260) (lf 8486466154184659615816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913489) (lf 5682263782215928414216) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626117) (lf 1053952273028038728) (lf 7453367393773962166294) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 954862084565925940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 1026937270790029396) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 765686708141637640) (lf 3227907) (lf 3227907))) (node (node (lf 103914386137229) (lf 126452897923174) (lf 8781478929385495396384) (lf 103914386137229)) (node (lf 35737953509409) (lf 8412679167994082541622) (lf 35737953509409) (lf 35737953509409)) (node (lf 122610177982670) (lf 1130485978969063432) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195205) (lf 6272568601973985820684) (lf 3195205) (lf 3195205))) (node (node (lf 15637815463) (lf 954848890426392604) (lf 8560199068592405823526) (lf 15637815463)) (node (lf 57729796874311) (lf 8634103149472806371386) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108013067185963174) (lf 1130496975964553252) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3162479) (lf 6272586620770541846548) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1106053) (lf 900805696441352220) (lf 7231862348601457147924) (lf 1106053)) (node (lf 3959791659) (lf 1035913683719208988) (lf 882798990151155754) (lf 3959791659)) (node (lf 58829979623499) (lf 918839885556187200) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 1130534359763107882) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7526974222789667537028) (lf 100064618741814) (lf 8560009908611962896406) (lf 7526974222789667537028)) (node (lf 12148170915) (lf 1035922480751755308) (lf 999906875724578884) (lf 12148170915)) (node (lf 114912858317001) (lf 1053952272424058952) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056403) (lf 7010438362724686807048) (lf 2056403) (lf 2056403))) (node (node (lf 1543675913) (lf 1008922873824018516) (lf 7010483408616565243930) (lf 1543675913)) (node (lf 1515701) (lf 1053941277307781172) (lf 1515701) (lf 1515701)) (node (lf 1843401) (lf 8634103164865969160278) (lf 1843401) (lf 1843401)) (node (lf 3277079) (lf 8781478916191355863048) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 7084360458003596869660) (lf 7453232293481722200100) (lf 2617548835)) (node (lf 13624713411) (lf 1035927977370370102) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 1130504670935449612) (lf 15504023779) (lf 15504023779)) (node (lf 3211601) (lf 7010483400919983849484) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1089541) (lf 837764098019508268) (lf 7231916391796985692180) (lf 1089541)) (node (lf 1351106279510458404) (lf 8264961094718503436332) (lf 8781478938181588418608) (lf 1351106279510458404)) (node (lf 8634058124478226456714) (lf 1008911878103760960) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9224435015574619766954) (lf 138001460543550) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 14026940553) (lf 900825487650652224) (lf 6494019608349008805910) (lf 14026940553)) (node (lf 99517816152213) (lf 837768494254080052) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619411) (lf 8634085144969901506636) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 6789122469836043321352) (lf 16577781943) (lf 16577781943))) (node (node (lf 1270064576834265106) (lf 1053959969877868630) (lf 6789140497428692369440) (lf 1270064576834265106)) (node (lf 9224218816401005428890) (lf 8043645207327418089526) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305051) (lf 1026940569324912730) (lf 15101305051) (lf 15101305051)) (node (lf 3195173) (lf 999873890375745544) (lf 3195173) (lf 3195173))) (node (node (lf 10773132750418740527108) (lf 8412535038512355262492) (lf 7453250308979743342630) (lf 10773132750418740527108)) (node (lf 112713432342723) (lf 8633977048683239768122) (lf 112713432342723) (lf 112713432342723)) (node (lf 125909316706469) (lf 1130504671606538262) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391835) (lf 828739301948194828) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074117765) (lf 837768496066019380) (lf 7674728321559367811092) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 7527172396562072010796) (lf 882806686732550200) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 8633995070778330677320) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438324327) (lf 5903588682303826657288) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161207443) (lf 954873081225707592) (lf 7674674279463350894614) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 7822338320538517733428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832804051) (lf 963886876006727764) (lf 14832804051) (lf 14832804051)) (node (lf 8523735135) (lf 7010510420318724866056) (lf 8523735135) (lf 8523735135))) (node (node (lf 1279039888305586188) (lf 123154362925152) (lf 7231916398394055458848) (lf 1279039888305586188)) (node (lf 69823350956087) (lf 918834387058524214) (lf 69823350956087) (lf 69823350956087)) (node (lf 1576312652513886294) (lf 8634112179761805312100) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3178809) (lf 6789068428839538032652) (lf 3178809) (lf 3178809))) (node (node (lf 1368103) (lf 7822320292945868685340) (lf 855775193363628070) (lf 1368103)) (node (lf 8412670172895966150788) (lf 954865384040333370) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 1130517866014703642) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539301) (lf 6789077440436839301140) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1269899) (lf 864791193073483830) (lf 6789095455934860443670) (lf 1269899)) (node (lf 4362477613) (lf 8412679162496524402732) (lf 8560226100085774745656) (lf 4362477613)) (node (lf 14027448523) (lf 8265123239698251857992) (lf 14027448523) (lf 14027448523)) (node (lf 62129856716849) (lf 6493920521460625080328) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810733704834072708) (lf 109960491941960) (lf 8781532967083465801750) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 8412679166894570913844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967038163) (lf 1035944470984310868) (lf 14967038163) (lf 14967038163)) (node (lf 3326211) (lf 8560054936911655288840) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615939724) (lf 128652189614186) (lf 8560145022098342395936) (lf 8117414157133615939724)) (node (lf 106115691389105) (lf 963870384271835190) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338081) (lf 1130496974085505032) (lf 6510338081) (lf 6510338081)) (node (lf 3211591) (lf 7231799293808627335180) (lf 3211591) (lf 3211591))) (node (node (lf 12416589989) (lf 8412679153700431380508) (lf 6789194546121779052586) (lf 12416589989)) (node (lf 44535120437257) (lf 1035930176393625658) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243941) (lf 1130500274633703462) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424627) (lf 693635711173345300) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597573) (lf 963856091224653852) (lf 7231871355800711905300) (lf 1597573)) (node (lf 129205167038635) (lf 85770363600924) (lf 936842186350706730) (lf 129205167038635)) (node (lf 113813212455107) (lf 8043744292016778559552) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407546245347) (lf 1130514568956166192) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1187979) (lf 864793392365174842) (lf 6493992586751244533782) (lf 1187979)) (node (lf 12282388627) (lf 7084369478396991160372) (lf 1044946171204288582) (lf 12282388627)) (node (lf 114912724066449) (lf 8265096220299510841420) (lf 114912724066449) (lf 114912724066449)) (node (lf 1728691) (lf 7674521149379438624776) (lf 1728691) (lf 1728691))) (node (node (lf 3825393673) (lf 1053958870366240852) (lf 6789149501329412243482) (lf 3825393673)) (node (lf 1414164371814629418) (lf 7822257256844736544822) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 50033349713947) (lf 1035945569556414550) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522841) (lf 7674701293364533772296) (lf 3522841) (lf 3522841))) (node (node (lf 11208532131) (lf 8043591149838238384156) (lf 7453250307880231714852) (lf 11208532131)) (node (lf 15235375299) (lf 100064014762038) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 1130491477332590612) (lf 15772475619) (lf 15772475619)) (node (lf 3375445) (lf 6789140486433576091660) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630585349) (lf 954857688331354156) (lf 8781442893991406600212) (lf 4630585349)) (node (lf 97318390292621) (lf 819749697698054188) (lf 7674728336952530599984) (lf 97318390292621)) (node (lf 44535388921925) (lf 1026926276613275712) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726061) (lf 1130531062570352702) (lf 15906726061) (lf 15906726061))) (node (node (lf 7674638256168252833928) (lf 963875882433953856) (lf 7674611229068567592982) (lf 7674638256168252833928)) (node (lf 846777897163571364) (lf 8043645206227906461748) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698602707) (lf 8634103159368411021388) (lf 14698602707) (lf 14698602707)) (node (lf 1908921) (lf 7674566185375712411656) (lf 1908921) (lf 1908921))) (node (node (lf 120409073868947) (lf 117657073336406) (lf 6789149504627947126816) (lf 120409073868947)) (node (lf 12685107373) (lf 864791191529979958) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 1035947769519194202) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 8560199052099731406856) (lf 3309863) (lf 3309863))) (node (node (lf 12148056227) (lf 7084387479601361141788) (lf 6789194543922755797030) (lf 12148056227)) (node (lf 125908377182403) (lf 7896125300132025040954) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 1130517865746268182) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162463) (lf 8560117989505461846028) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221798021) (lf 954862086109429812) (lf 936830091722801172) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 7896125292435443646508) (lf 8560172056890246201400) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 8043735289215570313288) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503584177088541573222) (lf 6493884492663606050824) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1220629) (lf 981894678989979720) (lf 7231979443291280621590) (lf 1220629)) (node (lf 105015777091751) (lf 8412634130898297126964) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804037) (lf 8634058127770183745620) (lf 14832804037) (lf 14832804037)) (node (lf 1040481) (lf 7674593206973476683784) (lf 1040481) (lf 1040481))) (node (node (lf 86322065875085) (lf 1035953267949748324) (lf 8781442900588476366880) (lf 86322065875085)) (node (lf 105565935583414) (lf 8265096208204882935862) (lf 105565935583414) (lf 105565935583414)) (node (lf 123710025195735) (lf 1053967665586847844) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359035) (lf 7453151215494289850380) (lf 3359035) (lf 3359035))) (node (node (lf 15503646887) (lf 900805695837372444) (lf 882796791127900198) (lf 15503646887)) (node (lf 1468220762355195970) (lf 963872583295090746) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 131407277777123) (lf 1130494776672829472) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457383) (lf 7453160227091591118868) (lf 3457383) (lf 3457383)))) (node (node (node (lf 42334217805837) (lf 918834388870463542) (lf 8191048005539336503318) (lf 42334217805837)) (node (lf 11879686289) (lf 981879284283686956) (lf 8781695115361749106744) (lf 11879686289)) (node (lf 16040714443) (lf 981894677446475848) (lf 16040714443) (lf 16040714443)) (node (lf 7583965233) (lf 666607516339306504) (lf 7583965233) (lf 7583965233))) (node (node (lf 7822230220957683957892) (lf 981896878281670732) (lf 1071939182068809750) (lf 7822230220957683957892)) (node (lf 3825655861) (lf 8412697181293080428596) (lf 3825655861) (lf 3825655861)) (node (lf 16577650839) (lf 8265123247394833252438) (lf 16577650839) (lf 16577650839)) (node (lf 3211529) (lf 792708305905909768) (lf 3211529) (lf 3211529))) (node (node (lf 4362346525) (lf 6715389547731715719196) (lf 8191237162221244547104) (lf 4362346525)) (node (lf 106115557171361) (lf 981884781841825846) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321425) (lf 137997836664840) (lf 15101321425) (lf 15101321425)) (node (lf 3342663) (lf 8559964867118130970636) (lf 3342663) (lf 3342663))) (node (node (lf 15637880997) (lf 963856090620674076) (lf 7010591503803715354666) (lf 15637880997)) (node (lf 12101532530700077006856) (lf 102263038017594) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13282160193960349040712) (lf 1130514568285077542) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3252619) (lf 6493974571253223391252) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 1008892087766876188) (lf 8191102047635353419796) (lf 1597575)) (node (lf 8633913990596238000266) (lf 8486313016404165951532) (lf 8191291210914331230250) (lf 8633913990596238000266)) (node (lf 129206375243971) (lf 8265123235300205346880) (lf 129206375243971) (lf 129206375243971)) (node (lf 130307900137643) (lf 1130507972423172152) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695879) (lf 963872584167505978) (lf 6789149499130388987926) (lf 1695879)) (node (lf 1482805) (lf 8043600170231632674868) (lf 1044957166320730182) (lf 1482805)) (node (lf 8265082710607389065360) (lf 954875278705459276) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800663) (lf 5903651732698609958920) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825475593) (lf 116557561708628) (lf 6789167515727921758234) (lf 3825475593)) (node (lf 105016045559979) (lf 8486340043499488362550) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 117656200806486) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 882780298453483528) (lf 3277083) (lf 3277083))) (node (node (lf 11476983971) (lf 810733703289798684) (lf 828752496087728164) (lf 11476983971)) (node (lf 55530505183301) (lf 7896071256936496496698) (lf 55530505183301) (lf 55530505183301)) (node (lf 8634112179769926238370) (lf 1130504671472320532) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490133) (lf 6789167508031340363788) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483200005) (lf 1008900883859898412) (lf 7453313349478921994260) (lf 2483200005)) (node (lf 130303739125901) (lf 837764096207568940) (lf 8191291214212866113584) (lf 130303739125901)) (node (lf 1495239061920104516) (lf 1053947873438023744) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1067481769849749676) (lf 138003608223814) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1812127763) (lf 1035933476740448320) (lf 7231916392896497319958) (lf 1812127763)) (node (lf 846777897163456660) (lf 8633941016587685855284) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14698569875) (lf 1035940072937799756) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 6272631650169745866760) (lf 2056379) (lf 2056379))) (node (node (lf 8043618171440365453450) (lf 1053962168901124186) (lf 7674593220167616217120) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 900819988549009462) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 8486529217773582450784) (lf 14832803997) (lf 14832803997)) (node (lf 3375413) (lf 8781650052977196253192) (lf 3375413) (lf 3375413))) (node (node (lf 11611185285) (lf 7379562406379015110684) (lf 7231952430489609371686) (lf 11611185285)) (node (lf 125908377247941) (lf 8633995063081749282874) (lf 125908377247941) (lf 125908377247941)) (node (lf 1062975421309026468) (lf 1130493676758532122) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342687) (lf 7674728317161321299980) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1368199) (lf 1008905281637974068) (lf 8560226080294565445652) (lf 1368199)) (node (lf 909361) (lf 918828889500385324) (lf 999900278654812216) (lf 909361)) (node (lf 121509793800333) (lf 954873079682203720) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040935630) (lf 7453115184498247565320) (lf 16040935630) (lf 16040935630))) (node (node (lf 46732801187861) (lf 1026930675263766600) (lf 8191210135125922136086) (lf 46732801187861)) (node (lf 105015642841239) (lf 7896161325630509187124) (lf 105015642841239) (lf 105015642841239)) (node (lf 990909030104334484) (lf 8634085149367948017748) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 794689) (lf 6494019600652427411464) (lf 794689) (lf 794689))) (node (node (lf 103914654638229) (lf 125353654730852) (lf 7453313356075991760928) (lf 103914654638229)) (node (lf 1581121) (lf 954863184077553718) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973774) (lf 126452293828710) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3506491) (lf 8781316788803793485836) (lf 3506491) (lf 3506491))) (node (node (lf 11208532105) (lf 918820093407363100) (lf 936839987327451174) (lf 11208532105)) (node (lf 1646665) (lf 981886981804605498) (lf 1646665) (lf 1646665)) (node (lf 135805726941351) (lf 1130514567882424352) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359083) (lf 8781325800401094754324) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1207006484530167821) (lf 981884783653765174) (lf 6493974572352735019030) (lf 1207006484530167821)) (node (lf 1466419) (lf 8634085127377715462188) (lf 8560172060188781084734) (lf 1466419)) (node (lf 53331750395977) (lf 1008916276150272072) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 8559955857719852957704) (lf 811059) (lf 811059))) (node (node (lf 5838921751) (lf 1026932874555457612) (lf 8560226081394077073430) (lf 5838921751)) (node (lf 106115288719541) (lf 1008905280094470196) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430150857) (lf 981902374027870294) (lf 14430150857) (lf 14430150857)) (node (lf 3326217) (lf 8781442887394336833544) (lf 3326217) (lf 3326217))) (node (node (lf 106113677893777) (lf 8043555121041219354652) (lf 999887084515278880) (lf 106113677893777)) (node (lf 869299194305118368) (lf 8634085132875273601078) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15101304993) (lf 1130534357481406472) (lf 15101304993) (lf 15101304993)) (node (lf 3162443) (lf 6789095450437302304780) (lf 3162443) (lf 3162443))) (node (node (lf 15637815433) (lf 981870488190664732) (lf 7674674290458467172394) (lf 15637815433)) (node (lf 13490495625) (lf 8043681241621995257920) (lf 13490495625) (lf 13490495625)) (node (lf 15638257893) (lf 1130500274902138922) (lf 15638257893) (lf 15638257893)) (node (lf 3416479) (lf 720657308937617428) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286739) (lf 819740903416971292) (lf 6272631656766815633428) (lf 286739)) (node (lf 1044936280432230536) (lf 1026906484464451612) (lf 855777392386883626) (lf 1044936280432230536)) (node (lf 15638012041) (lf 900825487046672448) (lf 15638012041) (lf 15638012041)) (node (lf 1908965) (lf 1130514568553513002) (lf 1908965) (lf 1908965))) (node (node (lf 112710479093893) (lf 1035927978913873974) (lf 7453205264187376533526) (lf 112710479093893)) (node (lf 3691405331) (lf 1026915281496997932) (lf 8560226103384309628990) (lf 3691405331)) (node (lf 1513271052884082760) (lf 1035937872975020104) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 2023635) (lf 6272568599774962565128) (lf 2023635) (lf 2023635))) (node (node (lf 963870385950048390) (lf 963886877550231636) (lf 6125039693076896153626) (lf 963870385950048390)) (node (lf 1515703) (lf 1035926877858742324) (lf 1515703) (lf 1515703)) (node (lf 15101239497) (lf 1008923971792142422) (lf 15101239497) (lf 15101239497)) (node (lf 3326221) (lf 7674674271766769500168) (lf 3326221) (lf 3326221))) (node (node (lf 123156108116112) (lf 774704906270769180) (lf 8560289137286418513952) (lf 123156108116112)) (node (lf 4765294659) (lf 1026920778115612726) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1130494775330652172) (lf 6913040483) (lf 6913040483)) (node (lf 3457357) (lf 6125039685380314759180) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 85771236016156) (lf 7674611227969055965204) (lf 1597587)) (node (lf 24741897609229) (lf 7084369473998944649260) (lf 7674674293757002055728) (lf 24741897609229)) (node (lf 129207314768067) (lf 8412724209487914467392) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224444023324234498250) (lf 1130525564609478712) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14026940557) (lf 1053944576715079738) (lf 8191102048734865047574) (lf 14026940557)) (node (lf 1387137825643986964) (lf 819754095744565300) (lf 8781695125257353756746) (lf 1387137825643986964)) (node (lf 1728595) (lf 8265123241897275113548) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 6125039683181291503624) (lf 2023655) (lf 2023655))) (node (node (lf 50031738724379) (lf 1026938372113596502) (lf 8191183115727181119514) (lf 50031738724379)) (node (lf 9224227824150620029098) (lf 7527136373262611120182) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 1008926171754922074) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 8781532959386884407304) (lf 3211553) (lf 3211553))) (node (node (lf 8338730055520019054755) (lf 7896026204447548293148) (lf 6789167522324991524902) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 7822320309438543102010) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603336999258325028) (lf 1130494776001740822) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473751) (lf 6789194529629104635916) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11074084997) (lf 94567329153068) (lf 7674701299961603538964) (lf 11074084997)) (node (lf 103915460010125) (lf 8633941012189639344172) (lf 8191210153817619808312) (lf 103915460010125)) (node (lf 130306155323595) (lf 8043699260418551283784) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574823) (lf 5460866824533992112136) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161191059) (lf 105562445430848) (lf 7231952421693516349462) (lf 14161191059)) (node (lf 31339772698647) (lf 8412616116499787612212) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531270608053633044) (lf 8412679184486756958292) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941693) (lf 6272640657369000624136) (lf 1941693) (lf 1941693))) (node (node (lf 15944730714125) (lf 1035951068658057312) (lf 8781415878990712094752) (lf 15944730714125)) (node (lf 1564735) (lf 8412634131997808754742) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1053965465624068192) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522869) (lf 6124985642184786214924) (lf 3522869) (lf 3522869))) (node (node (lf 125906229502117) (lf 8633941003393546321948) (lf 8560118003799113007142) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 8265096210403906191418) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273252903) (lf 1130507970409906202) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424613) (lf 6124994653782087483412) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13490004101) (lf 98965107228724) (lf 6051225692985136201750) (lf 13490004101)) (node (lf 909351) (lf 954857686519414828) (lf 8560199078488010473528) (lf 909351)) (node (lf 8707854109071898132620) (lf 8634040106774604464200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913457) (lf 5903624711100845686792) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670533) (lf 109960223391816) (lf 7674728322658879438870) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 954862085505450036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672326) (lf 1026937271729553492) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260675) (lf 7453250292487068925960) (lf 3260675) (lf 3260675))) (node (node (lf 6936696433977169445004) (lf 126453166358630) (lf 855771894828744736) (lf 6936696433977169445004)) (node (lf 106115691421881) (lf 8486466144289054965814) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 1130488177992351752) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 6493929530858903093260) (lf 3227973) (lf 3227973))) (node (node (lf 12416508041) (lf 954848891365916700) (lf 8781559997477323096102) (lf 12416508041)) (node (lf 44535120453641) (lf 1026922977138868282) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365787996326) (lf 1130500274499485732) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3285391) (lf 6789095454835348815892) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 900805696709787676) (lf 7674584206371291693076) (lf 1138821)) (node (lf 7181017131) (lf 1035913684658733084) (lf 7453367404769078444074) (lf 7181017131)) (node (lf 1486237360156401730) (lf 8634031095177303195712) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1630363545429098570) (lf 1130504673351368752) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7527046280383705464964) (lf 100064887177270) (lf 8781370837496880168982) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 1053936878321745964) (lf 1044942872669372484) (lf 12148170899)) (node (lf 123709085573325) (lf 109959619412040) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056371) (lf 7231799291609604079624) (lf 2056371) (lf 2056371))) (node (node (lf 3825393685) (lf 1008922874092453972) (lf 7231844337501482516506) (lf 3825393685)) (node (lf 1581241) (lf 98964503134260) (lf 1581241) (lf 1581241)) (node (lf 123159665344712) (lf 1026938370301657174) (lf 123159665344712) (lf 123159665344712)) (node (lf 3326231) (lf 7231979435594699227144) (lf 3326231) (lf 3326231))) (node (node (lf 2885984291) (lf 7379508363183486566428) (lf 8191102056431446442020) (lf 2885984291)) (node (lf 14161584323) (lf 1035927978309894198) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 1130507969470382092) (lf 15772459235) (lf 15772459235)) (node (lf 3244369) (lf 7231844329804901122060) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 864785695783780396) (lf 792714902975676436) (lf 872488965)) (node (lf 1351106279510409228) (lf 8412535047308448284716) (lf 7231979457584931782704) (lf 1351106279510409228)) (node (lf 8634058123378647646346) (lf 8486529200181396406336) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224444022773874507946) (lf 1130514569895690302) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 11879587985) (lf 900825487919087680) (lf 6789167513528898502678) (lf 11879587985)) (node (lf 103916265447573) (lf 7379562419573154644020) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698586323) (lf 1008918474234003532) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 7010483398720960593928) (lf 16577650871) (lf 16577650871))) (node (node (lf 102814874558611) (lf 117656804786262) (lf 8191093047033168429088) (lf 102814874558611)) (node (lf 9224227823600260169882) (lf 8412580088802280210486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853205) (lf 1026940570264436826) (lf 14832853205) (lf 14832853205)) (node (lf 3227941) (lf 1044909887320539144) (lf 3227941) (lf 3227941))) (node (node (lf 10773348923200854310916) (lf 8486322014807327686684) (lf 7674611237864660615206) (lf 10773348923200854310916)) (node (lf 117111478853827) (lf 900822187572265018) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307766132933) (lf 1130507970141470742) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440987) (lf 7453313345080875483148) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221601413) (lf 864790093830291508) (lf 8191237155624174780436) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 900814490990870572) (lf 7453367412465659838520) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 918844282663174216) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960551) (lf 6051162634893771505672) (lf 7449960551) (lf 7449960551))) (node (node (lf 12013756563) (lf 954873081494143048) (lf 8191183113528157863958) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 7896125296833490157620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916741) (lf 963886876946251860) (lf 14295916741) (lf 14295916741)) (node (lf 8523604031) (lf 7231871349203642138632) (lf 8523604031) (lf 8523604031))) (node (node (lf 88521223397525) (lf 123154631360608) (lf 792721500045443104) (lf 88521223397525)) (node (lf 69823216705591) (lf 918834387998048310) (lf 69823216705591) (lf 69823216705591)) (node (lf 1576329145255452762) (lf 1035953266137808996) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3211577) (lf 7010429357724455305228) (lf 3211577) (lf 3211577))) (node (node (lf 6912663591) (lf 8412616103305648078876) (lf 7453340380972290916390) (lf 6912663591)) (node (lf 8412670172896167501956) (lf 8043744288718243676218) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 65427854647335) (lf 1130525562596212762) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359079) (lf 7010438369321756573716) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1400971) (lf 864791193341919286) (lf 7010456384819777716246) (lf 1400971)) (node (lf 62126769446957) (lf 963864885774172204) (lf 8781587028970692018232) (lf 62126769446957)) (node (lf 14966989007) (lf 8412697192288196706376) (lf 14966989007) (lf 14966989007)) (node (lf 7584161873) (lf 6789068426640514777096) (lf 7584161873) (lf 7584161873))) (node (node (lf 954848892909928580) (lf 954875280517398604) (lf 936831191234428950) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 963869283820683316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134423) (lf 1053958868554301524) (lf 14430134423) (lf 14430134423)) (node (lf 3416479) (lf 8781415865796572561416) (lf 3416479) (lf 3416479))) (node (node (lf 8117414155484147122316) (lf 9060728944) (lf 8781505950983259668512) (lf 8117414155484147122316)) (node (lf 106115691389089) (lf 8265123229802647207990) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510223393) (lf 1130500272620437512) (lf 6510223393) (lf 6510223393)) (node (lf 3227975) (lf 7453160222693544607756) (lf 3227975) (lf 3227975))) (node (node (lf 11879620745) (lf 8486466129995403804700) (lf 7010555475006696325162) (lf 11879620745)) (node (lf 57729259970569) (lf 1035930177333149754) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498697) (lf 1130504672680280102) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473779) (lf 6051252713483388846100) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1138823) (lf 963856091493089308) (lf 747678906701889556) (lf 1138823)) (node (lf 837764100167843978) (lf 7527082324569524437036) (lf 1071950177185087530) (lf 837764100167843978)) (node (lf 120410416455883) (lf 8265105220901695832128) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407546245323) (lf 1130517867491098672) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187975) (lf 900822189115768890) (lf 6789140491931134230550) (lf 1187975)) (node (lf 12550824099) (lf 7379517383576880857140) (lf 1071967769371164742) (lf 12550824099)) (node (lf 123709085556881) (lf 8412670172889455689804) (lf 123709085556881) (lf 123709085556881)) (node (lf 1126035161941164210) (lf 8191029983444245594120) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 2214764553) (lf 116557293158484) (lf 7010510430214329516058) (lf 2214764553)) (node (lf 1414164371814629402) (lf 7896044233139708969014) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275530) (lf 1035945570495938646) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162395) (lf 8191210127429340741640) (lf 3162395) (lf 3162395))) (node (node (lf 11476967587) (lf 8412526031313100505116) (lf 6789194542823244169252) (lf 11476967587)) (node (lf 1017928978064244931) (lf 7379562422871689527354) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15504007363) (lf 1130493676355878932) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 6789149493632830849036) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 963864887317676076) (lf 7010591491709087449108) (lf 1409392645)) (node (lf 130304007577771) (lf 819749698637578284) (lf 936845484885590064) (lf 130304007577771)) (node (lf 44535388921869) (lf 8634112159970596012096) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 1130534361105285182) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 963875882702389312) (lf 8191120063133374562326) (lf 1204243)) (node (lf 846777897163571348) (lf 8265006135112823734324) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14430134467) (lf 1026932872743518284) (lf 14430134467) (lf 14430134467)) (node (lf 16510681272) (lf 8191075019440519381000) (lf 16510681272) (lf 16510681272))) (node (node (lf 837755303000948874) (lf 1008926172358901850) (lf 7231871362397781671968) (lf 837755303000948874)) (node (lf 12685107357) (lf 864791192469504054) (lf 12685107357) (lf 12685107357)) (node (lf 15101305037) (lf 1053962167089184858) (lf 15101305037) (lf 15101305037)) (node (lf 3375405) (lf 8191291192222633558024) (lf 3375405) (lf 3375405))) (node (node (lf 15369281699) (lf 7896044218846057807900) (lf 7453277330577507614758) (lf 15369281699)) (node (lf 117111747322053) (lf 8265060181606887161914) (lf 117111747322053) (lf 117111747322053)) (node (lf 1062977070778040516) (lf 1130525562327777302) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3244383) (lf 8781478918390379118604) (lf 3244383) (lf 3244383)))) (node (node (node (lf 7231862348606289805445) (lf 954862086377865268) (lf 999880487445512212) (lf 7231862348606289805445)) (node (lf 401451) (lf 8265060173910305767468) (lf 8781532985775163473976) (lf 401451)) (node (lf 114912724033677) (lf 8265096218100487585864) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411994831) (lf 6789032397843495747592) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3557007381) (lf 981894679258415176) (lf 855766397270605846) (lf 3557007381)) (node (lf 105015777091735) (lf 8486421107193269551156) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803989) (lf 981901274516242516) (lf 14832803989) (lf 14832803989)) (node (lf 1040449) (lf 8191102041038283653128) (lf 1040449) (lf 1040449))) (node (node (lf 103914386186389) (lf 125353386180708) (lf 7010591498306157215776) (lf 103914386186389)) (node (lf 12886466746) (lf 8412670160794827784246) (lf 12886466746) (lf 12886466746)) (node (lf 123710025195727) (lf 125352782200932) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391803) (lf 7674512144379207122956) (lf 3391803) (lf 3391803))) (node (node (lf 1035927981061849222) (lf 8265060165114212745244) (lf 7453367402570055188518) (lf 1035927981061849222)) (node (lf 1468229558448218178) (lf 8265123232001670463546) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 135805726957799) (lf 1130496975696117792) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178857) (lf 7674521155976508391444) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1206988891270258692) (lf 954863185621057590) (lf 8781343815899115896854) (lf 1206988891270258692)) (node (lf 106114751766673) (lf 981879285223211052) (lf 882809985267433534) (lf 106114751766673)) (node (lf 16040845519) (lf 981894678385999944) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 7453151213295266594824) (lf 974931) (lf 974931))) (node (node (lf 954862087519248516) (lf 1008918475777507404) (lf 7674755344256643710998) (lf 954862087519248516)) (node (lf 4362543159) (lf 981883682330198068) (lf 4362543159) (lf 4362543159)) (node (lf 135804653068439) (lf 8412697199984778100822) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227913) (lf 7674638242969750470664) (lf 3227913) (lf 3227913))) (node (node (lf 6509830173) (lf 7527046286976412385308) (lf 8560172043696106668064) (lf 6509830173)) (node (lf 106115557105825) (lf 981884782781349942) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321377) (lf 1130514566271811592) (lf 15101321377) (lf 15101321377)) (node (lf 3408201) (lf 6051225687487578062860) (lf 3408201) (lf 3408201))) (node (node (lf 15637717129) (lf 8265123215508996046876) (lf 7231952432688632627242) (lf 15637717129)) (node (lf 14027399365) (lf 7527172407557188288576) (lf 14027399365) (lf 14027399365)) (node (lf 1621353597059760200) (lf 1130517866820010022) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3449251) (lf 6789122476433113088020) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 1026906486276390940) (lf 6494019607249497178132) (lf 1204363)) (node (lf 1053944578863022218) (lf 8633886968994110799916) (lf 8560289142783976652842) (lf 1053944578863022218)) (node (lf 129207314784459) (lf 8412697187890150195264) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962059) (lf 1130511270958104632) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 113259362467974) (lf 981886982677020730) (lf 7231871356900223533078) (lf 113259362467974)) (node (lf 31339638579237) (lf 8264961099116549947444) (lf 1071978764487606342) (lf 31339638579237)) (node (lf 941365585509941392) (lf 8043744298613848326220) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800631) (lf 6272586614173472079880) (lf 8523800631) (lf 8523800631))) (node (node (lf 1261038684136980500) (lf 981902375839809622) (lf 7453250302382673575962) (lf 1261038684136980500)) (node (lf 105015911276715) (lf 8633913996089433210934) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 8412724223781565628506) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 7453367386077380771848) (lf 3326235) (lf 3326235))) (node (node (lf 12013854883) (lf 6863008536317934354460) (lf 7674674287159932289060) (lf 12013854883)) (node (lf 55531042054213) (lf 8412580091001303466042) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 1130507970007253012) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 7010528436916257636364) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630683653) (lf 1026915282369413164) (lf 7674674278363839266836) (lf 4630683653)) (node (lf 97318390243469) (lf 837764097147093036) (lf 7231979461982978293816) (lf 97318390243469)) (node (lf 1495237412451287052) (lf 1053947874377547840) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1957999) (lf 138004682096710) (lf 1957999) (lf 1957999))) (node (node (lf 82814444134824463330082835) (lf 1053947875249963072) (lf 7674638250666331865110) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 864790092018352180) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 1053954470507790412) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056429) (lf 6493992579054663139336) (lf 2056429) (lf 2056429))) (node (node (lf 981886983751221386) (lf 119856096477274) (lf 8191102054232423186464) (lf 981886983751221386)) (node (lf 12685058221) (lf 900819989488533558) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 1026943867859796064) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 5534689831825006821388) (lf 3391797) (lf 3391797))) (node (node (lf 15369347237) (lf 7822284264148849655836) (lf 828753595599355942) (lf 15369347237)) (node (lf 117111747289221) (lf 918836586081779770) (lf 117111747289221) (lf 117111747289221)) (node (lf 1062977070777794724) (lf 1130494776270176282) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3408225) (lf 8781532961585907662860) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 1026919680147488820) (lf 8781587009179482718228) (lf 1122313)) (node (lf 352295) (lf 918828890439909420) (lf 1044936275599605816) (lf 352295)) (node (lf 130305886822541) (lf 954873080621727816) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040902862) (lf 7674476113383164837896) (lf 16040902862) (lf 16040902862))) (node (node (lf 99516339626131) (lf 1026930675532202056) (lf 8560145016600784257046) (lf 99516339626131)) (node (lf 105015642742935) (lf 8265096207105371308084) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1008922872280514644) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 6789167505832317108232) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682645) (lf 1053968765970890854) (lf 7674674284960909033504) (lf 121506840682645)) (node (lf 35738356228145) (lf 954863185017077814) (lf 35738356228145) (lf 35738356228145)) (node (lf 123160269373654) (lf 128651317084266) (lf 123160269373654) (lf 123160269373654)) (node (lf 3350935) (lf 5682272791614206427148) (lf 3350935) (lf 3350935))) (node (node (lf 15637733541) (lf 8043735265026314502172) (lf 999890383050162214) (lf 15637733541)) (node (lf 44535120453701) (lf 8634085135074296856634) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365787996386) (lf 1130525562998865952) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391851) (lf 5903651739295679725588) (lf 3391851) (lf 3391851)))) (node (node (node (lf 112709673787525) (lf 1008906381149601846) (lf 6789122477532624715798) (lf 112709673787525)) (node (lf 3691421747) (lf 1008900882047959084) (lf 8781532989073698357310) (lf 3691421747)) (node (lf 62127843418185) (lf 8634103157169387765832) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 8781316786604770230280) (lf 679987) (lf 679987))) (node (node (lf 1252047979033059346) (lf 1035940073541779532) (lf 8781587010278994346006) (lf 1252047979033059346)) (node (lf 12416639157) (lf 1008905281033994292) (lf 12416639157) (lf 12416639157)) (node (lf 1761493) (lf 981902374967394390) (lf 1761493) (lf 1761493)) (node (lf 3178765) (lf 7010591485112017682440) (lf 3178765) (lf 3178765))) (node (node (lf 123705863938193) (lf 8264916049926136627228) (lf 1044923081460072480) (lf 123705863938193)) (node (lf 869299194305052832) (lf 1008906379606097974) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123709890896033) (lf 1130484879725854732) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195211) (lf 7010456379322219577356) (lf 3195211) (lf 3195211))) (node (node (lf 828759099600830600) (lf 981870489130188828) (lf 8191183124523274141738) (lf 828759099600830600)) (node (lf 128106595131529) (lf 8412616123096857378880) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 1130504672948715562) (lf 15638257865) (lf 15638257865)) (node (lf 3383707) (lf 7453205263087864905748) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p39222 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x379a9eec6c30d060c3c1bd93db83e21ada9ecc30f16654f5e34786830d722e4c18382e88633083418c53d583f207cc6e182231b794f46181830915492c1636186c10d761af403693af1c1e04ec9da93a706ae2c14039817126da4d7a582ce0f275e1b0c34786830d721af49e8836d06b60adc17581d51616196458293d38c8e36e29e8c6c31b164ddc9d38382a76b383c34786830d721af41359385274e0d6c9da82eaa79f0a141a78316a693028c9a44d95822204346ca93771afd4f3635c93cb88e219726e5cdc10c1a372a963d2c71acd4f2635c93c788ee19729e2d35b276e4efa9e1c6b90cb94f06238809ea77f095c9dec2591bd54eee2e08658a77311dc2b053b784d64e1435c86bd06b64ed60ea86589bd3382c7028de926a94ece35e82d706b54ec60509396a75f030c99e53a78d7a4e9a9d6c05b05ae040a996c281265936169d68d851b114eb611482251bc91bde3fa86f6a70b36e412e9384a65b0a8c9968316a7571ffc3aa53a7a74e0d5a9d4c5cd09ca344a9d3c30306b5287e35c8c37143e191c61f4d85844636129d2c04525e14e8e35e868f0d064d94175835aa74337d42e68e38a73f1fec380535d8d024d743e1539d809a022a9cdc18107054e663218d34a72f01ac021808aa72b260c4cc81ab14094e4e3218a0ea7231af435c8bef0c862faa9c7c05b00d24e3636186c12717010c022816ea6a711b49a953898fea1dba9c3c4730ac94e1639d8db92707099c6f6535380d61aec35c9352a703056c0c2537d84222fb29b9c38b09ca0f6a9a6c025043d388e05885810315383e036934c8e7736e4131873b26e24d6c6dc825d1bf937a605b80bd267a37026cbc60d1c452876038846d013d1cee50e81db0e75287e35c8c41187a193461c473b943a36e435e835b05be287a375c6eb0e75287e12e8dab1c1e077408a8d6e943b01ac6f08db90d861afc35e868f049a0d5c1ad82d505be0ad49a08383269237a46cb8a1d143e0a841318dfe943f09746cd4a1d8d72288c50f81d50c9a28726f4c6c30d7e09341c1934926be37a46cb535f9b56383c0878d9aa69301ac0ad93489bd301ac1118da91bfe37a4045804b1b4937a60ad8da5821e36626cbc6c30d7e09340358da51bd24d7c045815b1b2d1b8e371877f08214d7e0258d97821e365a385c7f90e154d5627280fe8e3b1f9c38e53418d861af405193409bc31af435c8de09b731b0c35f86bd0d724d549b9806b26be4d846dc824d1bc3067410f4db9a6aa1af49be936126fe38ac9b68de105be36e29bfc6bd06da0b541aa5361a6aa4d849bd8e1aa6fb09cc1aa537b8d7a4de61398356a6c309646fd535fa6e64d5411f8e1b04764d82399d35f0e654dde0a8936aa6eb1fec38c53738d7a0d5c9aa827326e31b0c35f86bd0d72094412a936380de065c10f5355a6b638349aa936d26c54dbe3fc876aa6db1af49abc37106ad4d569ad8e0d268e4d5c9aa8de11c5636e60898db8a6d71af435d936980da04ea9b3c68f0d06016c02e82eb268d4d8e12b8e1aa6ab4d6c70686bd26c6386c1b6835505aa4d529b2c6bd06de0d5a9b1d35b26c3095c706535f8ff21bca9aec7ff0fd54d6e35e86b926b301bc10d535785be4d5612f8dfaa6a7112421653518dd61cd23efc7fd0fbd4d3635e86bb26994d3e036934d819204fa9a5c1f107054d26025808aa68f1af41ad534589b203ca9a1c3e70ba14d061c18356a67f070c97e533d8d7a1aec99dc06d027d4ce635e8356a65b4cb43aa41a1833e068434b5311867a14fc9885337810211aa99ac12702951cfe3fe873ea6671a841e984e6a6630a2415b532f833600aa3a4c7ff0e911efe3cb87fd0f7d4cb63ff873c8fdb12ac26247b381fa0b3a3d6c7ed0d011c8639087998fee1e62377c0fd0a321eb437787a309d11c4e05883828de31bc4389475d862e1ecc3e0875ca6571e543d5c7ff0f554ca6187837ca64f1e543d0c7ff0f414c9635e832906560a5c10c5323854a4c863a286f10f3a131298fca870da62a1298ed3150d2d4c6e39087418fee1d0298cc4ad0a314c5e2818564a62b0094013859ca62714fc040817f02d94c460be808102d94c3e35280fd09d14afe34592bea61b0cf436544a58c6614c420f84608937126c04c84a4a61712a426153098022009c1e353078332065c97b5305a5ee4c0e0378197043108e60cb8239042d4c0629b8186a5ff0ab406280eca5fb0c2497dc33905694be606080ec865b1af419a832ca5ef1af419652f586761b2a979c099030d4bc602c80a900d14bbe3b8870d8fce1c32976c33305160ad2975c09b013a00aa0cdc19903361a5a974c6a90abd4b9e02c80b125cb100c03452e388ee027a970c0c7097d4b7e29b8466a5bb02a40c352db81524b6602c83fd00d11ed63fc87b4a5af030407752d58a6e11aa969c46f09454b4635c86bd17e54b3e1bb92cd815e09ea965c48525931dac3fc878a8aff15fc36552c79aee144c6bd52c580e20e3496245798af211bc2b043f980b202b41fc8068a58b110c2368428a58707240dc802aa58314fc1a186caa57f0cf495ec53f0d954aee0ce82168f8b1ff43e252b98a6e1b2a24cc40d0a3512462488499013d4ade0688138a56b12c4259802aa5130a141a48314a5074a2494185cd23a14ace0ce81d6a56315142568516a55f11f495552ad84de08b2955c3d307e5) (ReplayFast.packedGroup 6 0xc5a115c22b06360c643aa88a505de384435d86b90d7a04fc0128257043e3802177ce0f114a1b0c35d86bf0d721af439b82ef143e28cc1bf813f26ee009410f825085df2294361868f0d061afc17782e91bc2076c181824d14751cde45286c30d1e1a0c35f835d14762a0c17782e91bc21cda541c35d0d721af45558bd925a128ce35c86bd146528ee35c86bd14762a441a58a4694672aac5d14a1f8d721af45828a3a914b1b0c35f86b900de01ac12888428eab0c6c6e1875506330c6c18c8dc3276e09646df473783b6093218dc22b0d1e1a0c35c86bd06361cdc4528e0f268e4e9c1ab82eb04e60754547865927a62a22452c22b06361a0c452827306da4d6c6e093e517bd2296115933906351cde18d86b90d7a4de4548431b86361a3c34586830d7e1ae439b8dc7146609cc55588a50696357c18382e703b207940ea8dd10b72356c2f68d54914b0c6c39b8dc7146609cc555868f0d06287c0ea82e703f622946e84a1f8d72196450f8dd294671cdc6e3831b0d1e1a2c34186bf0d722a441a5834f148e28cc1818a8f05ce07640f281d51ba216e454485ed15051cde18d868f0d061ae4707873703c20bbc5528aab04e62c16548834f14652aae35c8aab06920d3c61f4aab8d722e4c1a58b32954b1cdc0fd8e35114a1ae44b5c6d70db6357a452c6b90d1607b435f81fb0b720c3c0f08683186230f42f685e5186d1cde707806d06361aec34786830d721af4174873704e62a44519834f027e36bc70e80c3021e367a39bc68f0d060ba418d86b9114a2ccc61f834f1b5e1cdc70e48a58d1e1a0c174831b0d7222941a5834917252296347868305d236bc45293db0d723874361868f056a0be455248a59c3a1a0c39bc2c727ca37c218dc6c30d1e1a0c35c86bd25a228ec1398ba326720c6c707873705d22c7c1a68daf1c3a0b1c1798df11556076415a47378d7a1ae45f892d10d1e1a2c34186bf03c207b40fd82ef0b722c7c5f2834d1c6a17b42f28bea86374b4435c86bd1b8e0d3458f830712d6371a115c68f0d061ae435e822b25a2229418d8e0f268e4e9c17581d517e22fac32c93d286372294110935b063608ac6e08737160a2f7e12f8dbe960b1b0c347868b0d7e1ae435e81d903ca36f415a85b91b0a2aaa39bd36d1b7607e49d98736914b0c6c11592d10d1e1a2c35f86b90d7a22946e38b0503da07ec6de85b917ca06ac55592fd05fe2e8c5ecc34d163d2c166e386b90d7a229c11086c30d1e37144b58ba3043637045828d8b058636f415a8dbf044e4f6455593e31b012c1635c82210d7a229c6e3896b043637043478683163e4f7c55ec1d905cd25ae968868f0d061ae435e834d27ce2c7a452d2d10d861a3c34186b90d7a383c4b582e9163e22945d1834d1b5e387417982c7155637c415a81df0d6d229635c86bd0d1e1a0c70782e9163e229445386bb17b24b4436186c10d7e0df413c8bf1027e04ec9bb809f0186060415b8bdf1556151c17a8e2708de11cc2338e2509022ef24b5d2d10d721af436b8de4863708ac968868f0d161a0c35f86b90d7a0c6c5828e0f12d6364c7088abd17460d3458f82ef05fe076c0f48aab1bce16e46c2c1ab17c92af61108abd1bfa383c6d58e1112d61b0c35c86bd06060dfc58f8d850592076c6f64d9392d61ae435e8d931bcb0c3c5d14d938d721af41378bf092d7088455e8e0f25a21b0c34786830d721af41bd82e917462c7c1a68e111c0238741b2822512d63762582cdc304560c6c3aac25b1b8d0c6e110935b063237046e18223044a36f46c0804d06364d949d993d51b761cde6d081111acd0c6e9c286bd06ae1ae435e88a72682371445286c31b260e0a18cce0f275e4ed49d3935e84571b0c34786830d720c643aa87ff0e6e0c6c6f293d71c1e4d1c9d782eb056e07549e8806d0d761af409d934703aa4ed49d786c30d821a2c35f86b926da07640f281710b7219640398db927ba2c1411581ab1a9a191c6a9422b841a08aa9eec6b9161a35540d5822e9b27023c36086bf2692027c6c9847508e2046c23092db1acd4f6634586bf0352088c2dc81e51b854f5e110935b041a37029e8c659270937969d3831a9b4b0a04151431b8636371c1108abd041a380255ec06d0d721af46d2496ba6ee363a18dc2210d721af4106831b057e0d3c1a4896d12d630fc55e8dc1043a00940ce8dbf0592040c6d04abd8d7225b41a382210d1e1af470793dd25fa2c3455e8da5843a009499e4abd8d161afc35c8da91bca0b2416281ab1bd637fc6aa81e90b710c6e10682210d761ae435e8abd06960c6c9f0806d1c1e04fc10d80c31b5236946ff4abd841a0d1c9eb8e0f27c10c6e18386b927b10c6634786830d720c641a3820d06360a1414093e11c1e4f5c1a58abd27d2076c9e882ef16654fa6707806d0d861aec34786830d721af41748aa5056e030c09f4abd8d1e1a0c35c8abd27a24bf41748aa4957b1b0c34786b9157a2ccc17f82b4a7c3088435c86bd26b237029efc2210d861a3c3418dbd0446089c6e18d8127be0ad49f093e785ce4f960f286b6a7c7371411086c30d7206ac1508c311b264d241be53e19b8a1b0c35c8b33154a0df415093491b254f7e34586bf0d7207ec2dc93df16662e140d593d0a7bf0c0c17f8abd035630c26c5c3470d860dec6e281d9058636fa6c2c20b06f24ddc6c28d8b044e)) (q (ReplayFast.packedGroup 6 0x37fa3baca1f0e021dd49e18e2d1c6e37c435d868b0d061ae49a047758eea287c7188df10e021aec34586830d7211c471685e9277638da9a0c5e92775287e9a08a1ea7b302cc6d353d587ba128a9ddc5cd1a6234d43218d32a6834d046c846cf86261b3c5ee53418eea11c41328df69c671ae49dd4e0d8eda36f63fd877e8eeb1dd450f4da780de027a6c7c07108591dd63ba84771b21361e057809e9b0b02bc0c347758eea38b43ba82651be51dd63ba8a1fa78636423bac7751be2364438086b908ea38bc1c58a1f17a34eec6d94a1f8eda1fec3bf840f086e097c6c78aab1c011dd66c8809d01361ae435e877509be09841328df91bd6139410f8da7004a04123bac47501360f9c35c86bd04c209946fd8deb07162aac10d83d51b0e08843ba8437143e38e2380ce0d0e0236145e893c3268238da5e8cbd10e0236f4719938527a31aec2b2868f0d061af41ab835b06da13cc1754e339b0a38347164dbd8e024f0a6c2cdbd0e0238346c28aa5278638dc39d82631c0136166de87011c1a4f0c6c24dbd97a21c047068dbd1c664f0c71b939d84c64e729d0c2df06b54e7655286bb27a21582719cdbd0d762f44380856127b22a9470693c31c6e38cc706870117a21aec2b284df0ac2159c6de83e7278638dc1c583d50ed61fe43c5848b090a10dc2068aa50d72098c3258d8912da02949ee53918d761ae49c1c071086136f67068701278638dc13393d48e0338345e8870108ee38dc6de9341954a098c7024dbd97a21c0470684771c6e099c6f947019c1a2f44237870108ee38dc6de8aa51c3b098c7044dbd8e022f442378e0d08ee38dc1338df68e0338345e884771c6e098c3804bbd977a38745f9470197a211dc70687011b7a2a9439d8e009b7b2f4423b87011c1a36163b78e36977b1af45de476f84ba4e0a380ce0d0d7a1c045528e01273a0d6a380ce0d17a211dc71b847308de1a2c34185e90e0236f46c286c10d7e01cc21b84670edd36f635e93a1177b4e445f6476f8d721af45de8bc10c9a2eea380ce0d17a211dc71b81270ede1c046c2cd8515564d026c2ce0d17a211dc71b82671b0d1dbe7068bd108ee38dc2398dbc8e0300bc1c5843700f21c0c38087f50ff61dbc3c68d84a7bb017404f53d980e21aec35c8431071a007421686bf25a2027c05292d49c1b09847064d858d760f9c1ea8d85090939061b189bc9c1b09a45e893c91c1a01bc6f08e40a7af096c1328deca7a315d47044e4584c6391270ec64717e12f465e88e1d1c8a4f441318e0aa7a301bc6f082671bf1387670e8bd127a2098c71b53d58d7a37c41ab936d06da4f4e6ea811d1bdd4b4603886bb0d724b429e8c2611c394ede1c680a508d54b4623680b31c6b38d42184e1d97a21af49688e1d154a38041ad873b273b0b7c9b693639b5204446eb4e1da6c62f449688e371c3a01c435c86bd0436364412e826706ae09cc6f653798d72190c3239391024e282a71bcdb91c6d4d8e5e88e0d2683099c6f552d197a24b4499ecaa517bd4b465e88e41868e364271cc02f00f538762898bd11c823874719c2631c0d38760378de11b7b099c6fa4bd19bba1ae45e8865c9b670e2c6c5c3e707ad2f465e8809b1b1638cc6de8e0b0d7a0d6c5e8825704be38646fc936d05be377c0888db29b7b1af41ab8de11b474e746fc4d8b97a2026c9b182611c152f4635c93cb0d7219746c58da31c3a144c36086830d7a1a3423a8e391c5e4d0427c8db31b7a13942a38bd104ae160c9b68e149c3b144c35c865d0d721af404d84751c5e4cf47034da384c2144c35d86b91bf638740388475003a10c26c5d2d11b4636dc9bc8e330222377c6c5936d154a386412b8e0a9c6b007404f4da39b46377623a93c29b47368c28992d11b6638bc0888ddd27464db45528e1504ae381a6d1c5130d761ae435e83131c6a006c00b801d013a087c6d152d18d7a4b449bc8e3306b60b7c6fc86bd06ae4e769ce93b384be382a9cec6b90d7a01bc10d825904e638629bcc3131c1601bc9b1cde104ca37e2968c51300b638d496886b90a264d0423a865ca6831af4717835b05be097c6fa52d18d724f2c02d86c10d761afc35c935f00e211d421692d1086238041c693b308d6027c0529340a6bf1ae435e8e071c5e01bc99ecde104360d5c6fa825904e63852968c6bd00de1ae410f80290d7611d42184e358626387635c93cb0a261b0435d86bf0d7237ec0388475085a10c4014838d08d61ae435e825b013e087c0528dfc9bf7381c0378de104ca37d26f3c581094536ce6db85131b6537963fa86e49ba32f7c70082631c6d36f634685430d0613e435d86bd17ba2f5428984e51b6536be1158dcb1ba52f7e1308bde9b4710c47034d9597d6364e12d8e009b23364413382691be136466fd82651c6d362e71993a31bbd361626f85670abd2fae13082571c212f962b584e517a12f7e1348e0c97b315ac2454ba38d721af46f393631bf92cce02d84f302091d9e3fa8766963f03049d64b058ebe1dd2555c06b0d721af411a821a954b01bc6f04a838dee1c0a51dc4ad0a8a14623fed33d018605c23abc7fd0ead04ee361806d0d761af409d86c1267a030c0b880731c1e36546c881171b4528ce3c98a1f8ebe1c1a452c6d3187d1e5e03580a5047e4e723aac7bb0dd11cde6e38e0f1b5d0c6e3fe879686330a0415242ef8502) (q (ReplayFast.packedGroup 6 0x4ec10d8d7303fa04fc6c8421b8436364239dc05925c9086e10d873a97bf349c36b8c1c97af04ec1308d6c87f301241fc4bd18c8234d25b9cb7316ea17b45b84bcf8c0601a209fc68b0d061ae409f4a1f80b2287a555c581030d287e2808068936b010c050806b0d821afc9cb808f271e0ff4230499f816611bc04f476b80163794381473b827609946b5442d933e0d344da421b8d161a0c35c81fd027f179432c413b885a04ec09f821b1bba1cea10dc42d027604fc35e835b05be2a949b6821b179e11d450f421b827610b409f92d126da1af41ad82df154a1ae410d822b1b82098c109876b1ba504ee216813f0d7a0d6c16f8aa515564ebc09d8bd1276a04346cd4bd19b56095c6d4413b955610b49b6813a955710b410d822b0d72360c6e082570426370c9b693cd0ed719746e68dbb1b421b0434186bd0d1a11dc6e784f90b062f946e44737a6724d1c1b682ea827f10b435d868f0d061ae435e835706b61cdc0368e0f027e4e8c175802506da087c55593628e6f1af42168357043636fc12c8dc326da0db46dd811d1b8910b621687368e0337c4218caa5086119463368486885b194499e842d27ad19465e893c288632fac328442d8ed610b471b82630e0210b63b586c10d761afc35c8bd117ae2a945e78bdf1b0611ec038842d08624edc9ee4bcf8d861b0435d86bd179d360e10d8dae97bf086c1158dcd1ba64b446e54bd78ed636425e8c76b17a21af435c809b0d7604fc012821f17bd2f4610d82691ba51dae3b5873784361cdc6e386bb0d7a01b409f80c3021a367a5e7c06d26d604fc00c80c317a2027a3b5c2610ed62a945e74bd1814a02bc0b84bcf843637047078da90d761af4036813f018604346cc477f87aa1dbe9b786f28e03086c35d86b90d7a371c700806d0e011dae9e1809b04ca086c35d86b90d7a36fc6f58701a69a04fa367d3750ed9086e10d876b270a1c0412b87010d9e4f34704806f1bc209646fb476b8e02086c3bf8aa51b291c0610d876b0e024e123b5c21b1c221c041348e1a8e03086c36793cd1c2d1b3e367821b1c261c0455282571c091c0610d8e1304b237ca367c21b0e021aec34586830d721b3c3b7873b26c217a43b58ba31bda17349cc8d308edf1b3c3b78aa51ba11dbe3678d908ed719b45d146cfa786086c3b58aa50d9e1cec6e846cf88ea11dc3b58aa507ce086c38086bb0d061ae435e868d0d9e0d6c15f82df09f21dbc12b8bd119f6084c5e74bd19c3213946d5476f9c16381c6d4838b1bd213943878b0507a91b3e10d8beb0ed62a94367476b84361dac3b74ba38d761ae469d8d370c9a34ca3b7cd910ede4d823b5c47704361dac6fc82591c311dae10d876b04162aae9df825f1bd91dae35e847501360f9c10d86b91556087c0128197174609646fa8de30066018c37987f90ed62f425d1c09d043638545d1838b0066018c37987f90ed60f5426f84e5020a36aa555d3bd1bf91dfe10d877f1be20964708477f84364f5a38cc56909151b3e10d86519b2637f210dc71904362a9435e86510d9e4db41ad82df0efe4f0c50fcdb904c64d8a3bfce0504c638fc2388e3a8ca31c6410d8aa50e021af4367835b05be1dfc9e18db9155619449ce8a1e8eff1b3c10d86bd06b60b7c9b68719154a1c043bf8db91556194450f846f1c391946341868d0a8613e43284aab8d9e086c35e835b05be2a941318da88ca31aec35c84e519f6194467f477f8d821aec34186b90d1a11dc2388aab0b0613e47048db50efe13941098cfa8d9f086c5528bd70e32086c55286cf1ba22aae23b84711c851b3e38c821b154a1c043678dd08eeb1b6469d46cf8d761af42388e310d9e382238cc7750e322aac9e182631b712f5e9e18dd08eeb086c5528dd127861c6610d86bd0e320d6c9bf82df0eea36c408a8e208eeb1c643ba8db904c62aae10d86bd06b60b7c9b68aa526c5287e7228e0a8eeb1c6410d86bd06b60b7c9b684770eea377c0888db68eeb1a3438c821b0d7a0d6c16f868308ee13e423d936d0d82160c55287010d761ae43ba877f042634e4691854919f51dfe35d86bd17ba2f5c2a48bce8eeb1a3434184f908f61b042c186bb1bae36a42b584e519e91c6610d8aa51ba2086c55287010d761af423b87191c5a38143678e3c8e3311d435c877504c238bc32c838b07ce1c042e08db30ed61db43fc87fb0de61c643bf806308260004109812c8eeb086c5528a1f08ea1ae47008dfb1bfe19641f38aa50b8236cc3b587f90de6018c08e8115023600b401780350eea36a46cc8d891c06056c26c92d6943f078410d47759bb209846eb421b8eea1af41ab836d26ce1c0435d86b904362aac50f8df701664b449e1809f1bea36e4037893d0c1a37aa50fc21b143e1dd2555c21b0eea4db438086c10d761ae423d93d10b06287c6ea8df90ad6349c691865d1a4a190c6dc4a1f868e1ae4133865d1c6d086e3ba8a1f1b72026c35e83570d722aac131821b1bd52aae50f877504ce36e250fc09b0eea1af41ab86b908e2287c6fb825f1c12086e139821a943f1dd49b6847708e21b042c1809b0d7a0d5c38086bb0d72287c71e8ddb0ad62f5c6918273043629cc1088e04943f1dd49b686bd06ae0db49e9877508ea0d1c12f8e3326be0e2c6d986bd06ae0db49b687010eda1fec3bf840f086e287c5558d83023a363250fcdd7023a) (ReplayFast.packedGroup 6 0x8fc0468dcf0a7637f26e4c24504f50ede12f83b71da6380489d811d022e04448e0901921462c7c6e44e0588aa37f2700cda9015e098470091ce89fb0de40579380876f36a40f780ab1c0a01140fc806923820edc89d81132146030413091cf0206041416e84fd01e6382e0778e0986820ad21dbcda901563814022806904c2473c1b8850d0315090e055804500d207e40f782432692056c12282731b9e0624046857f076e14dc2304e059b524064702913b023207e48e04e059b5207bc8c69019223202ec0c781ef231a00f40fc91c103fa0a848f28d7b23ae476c2d08e03870e06c4374c7310dd138061b88dd3030937f61bb86ca9bf705843654df988de100c2514df781e614f40b64243848605949d8424f848a093a6fac343259d37ce3d785169be30db40a08145228602bc0c24ded84ca48226f5c289056937a600f810286e70dcc3654de5950601e26f1c6330c5937862c785b69bbf0db416b83529bbb13f40824dd386ae0d6419b8dd2943f287c0c54ddb80b6027a6ecc5870b4d375e18981289bab0de40c24dd385224bda6e8c36904f5373e07780f7018a0ad26e6c65f0cba16543164dcb870e0f526e4c261239d371e06081069b8b016c9e04dc3871e0f2a6e0c4770cbd36fe17082dd0d2d36ee2c7862c9b6f16542f24db585020c526d8c43b00f136be1e5863725bd1f9e1b780a3030a05843f34dab80520f2239dc04301421cea6d4cda9236e097c8f94da984ae09648d64da3804a072a6d0c0df036a00aa6cfc5750945366e27981089b3318b42c7859b03953656188835a9b270c440944d918a761b2a6c6c19b0395362637b806297a316cc1034bcf8dda1cf23f3c2d70fcd1ffe1c383d6849f116c047424b849e1b1c1254247809a028c123816101151fee01280cb056e072a1dcc3b90c6e4afc2db47f98b660f2a3d4c7a90fd51fde31a82508feb05049d847f38162061a3f8c16102c61b2a124c2490d950e3e1c8838f0d2d0926026824908be023a3f7c24917a11fa622f86ca8fcf4eb406592f706a91f963a4873c85db0bb40824169809605a2176c6af05cd0b96172868905d91f8e02d8bce8fbb14fc98047d382764b1a3d6c7f70f591f1e3fb87d28f4b1fdc3d247c18fee1f1a372c7f50dc91d463fa87508e5f1fd439746df8ff21b7a3bec7f90fc91d863fc877c817f1d8405f47478ec21d1a39cc7610e711c8e3b087228e2b1d8438a47a98f821ea23cec7c10f391e263e087888ef71f043bd47db8fd21f8a3eac7e90fa91e1e3f487868ef31fa43bc47c98fd21f22376c7ff0dd91f663ff87dc8f9f1ffc3e7475f8ebe1f6a3dec75f0f791e4e3af87928ed31d7c3b447bb8f761f62398c7bb0e611ee63f387b88ea71f9c3a947298fce1ca2370c7fb0dc11d963fd87648e5b1fec39646818fe61a023f5c7f10d011c263f786808ddb1fac34040bf8e1202fa005c6ed00151ba6374800a8dcf1b9c00546e58dca002a370c6e100151b7e36f800a9b07014497f423980de08e2214c0710851024e0358092811f01ac047442b80e210aa217c071085d18a635c862883af01740eb421f80de087a10bc06f042d086603782189b0301bc95d421d80de0872194c6bd0651149635d85248c5b1ae431645278d76149a294c6bb0a51148e35d85228213016c084406980b201a2046c06b0119022e035808a812301ac048410780b6041a082c05b020918ae35c862a8c5f1ae431746278d72189a197c6bd065d0cae35e832a864f1af41934d7d80da4ada09cc06d027104de0368136827b01b409e452b8d7614aa218c40b086135ee02492da9af301749594d77827635f26bac13b1af535ce09d8d789ae304ec6bb4d6f827635d26b6c13b1ae135ae09d8d6e9ad304ec6b64d67827635aa6b2c13b1ad1358e09d8d649ac304ec6b14c1d827635825f5c13b1acd2f5e09d8d7282d3056c0b44bd1848e1b2a5dec59900552ede0608102974718cc3654169814601ac046808b030a05a431d833b049929ae31b86ca82d3028c035808d0116061c31d82472571059e0b486c902cd276e19f863b049926d64da814502863d524dacf93028e3ffa081c05b0205208e2bb81868eab16040c447378ac2158c25a85288e2f1b241bd443184361a3c34184311c1e1cda218c21b0d7a10c41ad45e18a9229aa218c21b0d7a0d5c3aa871704361a0c218936d0d861b0434589b502da208c11585e1279217a46dc86bb0d722e8c4ed86b9024e284c9bc8a1093b71ae435e8bbc8bc308ac35d868b0d061ae40fe813f0bc236e44ed8513174734e45d186471a61276e9d98df8936b02ac10d86830d1e0bac9b3806b013e26d49bd821a936b010c035808f272e26d4246938e9047086c341843126ce4db436186c10d761a2c35f816d176e4f242f48db91b5e18346f58dd71b1238140a285cd104627ec4cf840d08ce276a5dbc6c104364db435e83570d7e2f446dd8dcf1b8236bc6c093cd08ce37342c1856b086e2edc108827314ad1e0e3af878297a3086c38b86830d761a2c5eb81fd027e17846dc8ba30c862f425ebc6bd06ae144c6d147178d7a086c1ab87170eab09cc9ad4717827635ac12f8d6c8e031fe438b443184361af41b683568437086c2188e1104b21c02218c21b0862086c9eb473580161d5439a421b8276086c0f18d7317ae086a5f2c02707992f5e5528bd68437)))) (q (q (ReplayFast.packedGroup 6 0x155443c888090fb0c3c04a93ef0d9214cc1ad818706f921e636c888e90eb1824287455590560c3ca0b8de90aaa14248338807024e20ac038806b0046003c037806d10f221f429b887500ea3dec108888b048622141e6943290fb21e48338807024e20ac04a801f001e01b46cc850d01de01a406c8e65022a3f0a2aad067100e0c3c04d8071003e003c037806d10fa4ffc29685550a4e14a41ad869127c203bc9f4837d0d8e18b26ccc07100d6003c037806d223a3df41088075044e222c43a91130c6646546cc53fd8a86129ca044f7980e201bc121806b0046003c31993fc9ebf3df47af82c71ef150ce1d08f80928b01c403782430c5a25142c283a128631faca17c79d098550b63ce87ea922324541218910a85714fc23354298cbe18baa13cff71fce05147a6542590020254036883d030e05dc88553fd88d2119c24983ca9f1b3e247c6831327f9508e3e48742a84306fc125541f84fe035c152541584fe0a92833c33d00d601b4a0a4fe580e201bc03690670486209410890691fca042c8845067900a0884007802100da072c40f81ab1fc244140859066a83b3fbc0a28f44a7fb01ac03693fd1f19506e0a49064a83316242d253e99f1208449f453f7903224f41088f88a7d30d6c9f48f8c9f1301bc9fb8f89028a051c7f94f89a7ee01ac0378f4902863e22a0bc35b0435505629c818102d94ffe038806d0a5e4ffa42bd41501b2035c42b5415900a036c40954139f863cfc0a28fc4a8231a943d9540fa812248aa06c74528171e7496354098d4a03f406c84e9264e1312a03c4ab280b036c9915403854a50063a3879e9bef01ac00f800f00da37dc0b353ff895e14a29fecfe305923f0c83281491ebd4fee2ea86969fc701ac03691071fc605247bc475b8fb61d6a9fcc7c90b454fde035806f00da3dec88481491fc94fd61a788c6a7d3222c1a7896c928325041a7887ca21b00bc70a4f8d80d601b47bfcf7f27d23fe40a38f8c9eff3dfc88653f380d601b48858f7d02923f9a9f8c4a308cd4fbe038806d096a14a29f6c7e5059d4fae36483829eff3fa40a48f7ea7d3050c0a28f4ea7cf013c04741a38346069434b53e5a4360d0c04653e387160f6c7068412a7c315dc2b153df8166128236fc18d0dbd4f5e21593830a624ae20d6c18d03594f4e0528235011d4f461918136a79b14dc22686caa79340fc1f69038a78708c49dec197042d4eee1bc836f24614ede0238068a04b12d481253b58b12169a9d9cda7013e01b497b48fba73a23241cf88faa73b0e841cd88dca73310dc21a8f50a72f18bc3198428a71f02c40518f56a1eb43cc87a85c521410b4e1f3876f07b10b2e165867905a54e06289840ea6ff0144079537b8e3a4de63828078a6c718cc31446e18dc21bd29b0ce9b0c1a3a4a9afc0550055165e2cb86ad0d2d4d3604c865ca683170c1eb533d8192041a99cc28906820ada980c323042d4bfe12292e5814a023a96dc37d02be1b2a968c35105220c9a718c3471c614b3e2c385a4a58f12a426252bb8f9e1f0a95cc4b50a4903de061813681e303dc00880f0a56f029c25052b38b461f043f043cf8c760f161e28015079d486e053808ea4331a142dc52138e8e0a8a907c6930b7947ce14592f6a3af0c6c3e285a30cf6130a8e7c4af09b946de35784f8a32b0ce4365518d85120ae28a1c339056d085610a832ca2771e643ac511f83020df288cc531083e148a851c533204b04cc29250198b2600aa7d1c7af0f3213127c9c7650f19391607384dc9c87164c2c8802a9c7f12bc2914e3d866a1b2a71dc17f013d38de0e182b49c6709cc1bd4e3182e60df2309c5890c2538be18786b68a3712ac28d4e2d86460d6a710c06b0146027a70ec6c70d92118270dc5310a513866027808c9c2f4e7c3b64e1587160fa4703c3d70edf1dbc0314e0589ca4dcc97780fe9c0714e40b84df1808602326f6c4710cb5377e06481029bab156c25a85229b77032409b4da98132197c58fc5950cb9287e067828b026d155625a852d0aaa148a3f3c0c3029e04da39ac03b087601ea1dbd263058e43da121c6311b7506c609b936901a2148a03bcda9076e46b40d88ee700ee450c08e8117022247ec121902489fb1bcc031407783623b9c703807723f6045408d90b3204a03045db810509be1abc277921306ee3e8c01784fd015e381c1ee83e707c6486490785810936061c0c5853f1c0913f670380630de64dbc1ec83d504ca171c1c283872412486c90782dd00a613641fd86970b560f2a1bbc0af06ed090e8598b1f1bd901de0d88ee7223e090c27e8fa3005e0de40578265241237c40c581fb04f6486c11080770e061bdc2c0806307e24862121c1b11dce409408690b3015e0de40c58dd50a72090c0b783371bbe37b2121c7e71bd906c605581ef232a0634121914303f247ec08c9025008a07f4034921b07ba0ff49079213008216842e3838707ae1db43b9872d26a206c417a81d0848707bc8ca818d0156447c70381f923f6380c812804504863e8c0fe803924361cd485980c1020a09949048371143d1cd605e82c71af6483c90985c7070e1cd40e84e0383de465405d803d054235ec90781ef232a07f490d85a11c06484a1bbc15b06ee0612709c371031538460198062977b166c5de4e0f8a221592700c59d0d2d0dde1bb8379015e4d240ad804b048a) (q (ReplayFast.packedGroup 6 0x1a407e8fc9215e046c743480f8a06205c04a80710046007c007806f0486207c284850d102603bc4078069079603f41cf8fd11d1e15c608d90c6876f0c3c477850320ce37a41db8511024e01b40358f5f00ea007c007806f0a121434077883d0afa16042bb89450ae21efc48088f3042203f483447bf80e201ac011800f1b5e118a2b8c095001e01a4038802300de01b41218f7900ee0f2c47980fd11010ede18788ef0a06419c038806f00da15c41db821100ee1efc284850d00e201bc1218de900d6008c00783cb103a14dc296857b123e23d407e8f70903b3de440e4845813601c403786850d4e50a240ecde900d6007c00780ef103a247c48588f500ea036407e8f3e903b37a4038806d0a4e0d6c2bb8f8c8f7f140c038806d127a24b49ff852d0a4e14a49fe89148ae30d3c28489410a5a140c038806d0a4e14a449a93fd12390ede4778de900de0d6c1db456981b24b1a1dbd1a921620b1c8fa420d8aaa0c3c6f4809b012a01ac011800f11de08341db881d108a2444354887d0a0a1adc85b849d078e15c448788db127223e4255839b098615a43ca87ab0a2e10dc7b891d9058e49422b8c30f1bd21554477820d076e207442286d912320c3c48885051bd21554477820d076e207442286a90d6e42dc43e893b0db223a40b986d9127e240c255847d0736130c3df85709297057c6fe493b861e207419e892386b60df2488c20d2235242606a84c4908b0cf404d806b00de01b49ff853d09fe05b40b788390aba03a4488894510b60bd48ff8313044a1d741b89228903b0edc106830f11de15546f4881d27fe13fc4848816903b211440e86d9104d21161db820d061e23bc2aa8de90136025400f800f108a2424282818701de20f409389391216235c0bb80d9127e128c24190009213026c036891f0aba3e6a422c30f11de37a40358023001e21f443c883912121adc44588d3106623cc03a839b078e15a2419c5311b3115a67b68fab058e3e621dbc20d061e026c04a807100d6008c007806d0a860edc9ff887d10f2149c88988391246205c484853111160f1c24e88f311a601d41cd847d1f790ede1068555061e37a404a80710046007c007806f20e60edc2b488331272206448f893d09fe1414121890b030e03bc46b83cb127605dc06c839f1ff520ce477807100da01bc03b86b7012a007c00785131066061c077883d10023f9419c934b057920f6036806b1ebe3f8c9f982c728363f0a419c095001e01b427f850b1246205c0c3806902ee41d488582c7220d15a6839809500de01b430588330ad213fc41c8923102e061c108812702ee44222b4c8ef012a007c007806d0ad2200441c81270a0a061c0778069284a41d41638fe28ad3222c1088095003e003c037818701de3e2440e8f730ad215b48a24833812a007c007883b123e13fc0c380ef27ed0ede18788ef0aaa37a404d809500de3dec29f90710942252c1db883b127224fc47a8211090242d48d782c723f90ede04d8095094201c4859883d108a20cc240840d076e478a859c07100de084488e90b323f60b1c8d6511d881a23e436c89029297252c36c8968a0e33dec362807100de18ac04d807100de37327bdc33d061e083483986b7282e01ac036816f0d9641c47bd511b92461b6449850718a8641cc18786b71bd2026c011806f0c02197c9cb869109f241c2839c6a920e3247c491854712693deea0b86cb01360254038806b0c12181c31e84a31b321364231488180d601b47b888f51196144c740907307da41c2106c20d1102150c7bd911380e201b429985269ee3444c7b884351ed9444e21b843921cd22064408554a16f14fc6cc488189be0c3c4778de901360d6c2b1888091df00840eb88ef21331a9c35b488180de01b44a2875d062603f485b420d89be15541878de90136008403688810aba083435381d706b63dec4a2875d069e250409388288ebb491c86e82c723a1083626f809b110215742aa830f1bd20254007806d0eba142c03481871f4a03f483a820d103a151440c420d80de049c41d893902ee083483d5075a0da419408e8e809f4b03f4867908b023a3a5a7cdc127128b449c83a82c722351d766f4830f0aaa22043ae86b711de137c04d855d128a3dee7bd89390a96254a7bdc5450db224fa7b9c09b012a128a4a2cde900d601bc4888f73128a46c41128227237207c48c74f7380de42dc1128227218207c484c494580de0b1c8ff8225044e48a40f891a092233ecc7b982c71f3523be010860103ad1d7626f809b0aba0a14036883d100220d441d812709561514893851920ea0b143ae488189be1554187807100da4ffc43c89450a4e14a42a184a7110220f436c884491031adc6cc809b012a01c40358023001e01bc445849d078e2204409890f11de233c03a847d1f4a3ef4108839d122122066cc8f7b0db222026ccc07100d6366420083fb08c5366604d809500e201ac011800f1b32026c04a807100d618dc9f84f7b89be503c40e4d9989460f2c2314945861e137c43c93ff0aaa1a94142806b0046003c03786c50a62222c1e38d9911b620f440e890f11f20e6c03a84a9128a3e84108894a9b3314c49ff830f09be21e444586d9108a2464440c8811205222e30486b69103026c04a8023001e01bc24e83c711d20e6c23e820d242121e604d807100da1a1c2b1852a8aab) (ReplayFast.packedGroup 6 0x22ec47dc8ad11f63e647378fc58226398a7ccc05b00b20464754c10b1d1523ee02d88ad00b23a0c733810f1d5922ee00c800d01de0d0407948ad915a047408881171f9922b64568ff7022a3f12456c10d023641fa1b3c907230e080c95e809d0ac21aec2b184ff09e2025c02d86b51f3223ec24e8367115a045c0869085211a0fa446680db061a2142456c907013a461c2b184f109fe158435d82030d6a025c95e8f9911f612741b3830f11763ff480283e911d61b5c45648bb80b646a48d643679f324af402e8059003a00347548e671cfa39a473a85c706ce46b41f08e7307963f8c45d8179128d0d9e02c805d1cd20d9c1328e709d533aa419c833d10053aa695e86c700ba016400d90711d4e0c344018343066e085c12f8ea8a0e3017402d8059003a003445891ad0216036c06c8e851d223a642e383e11d1e0f2c7f1882190c2449c41048fb8d6a016c02c830f11f63ad474a810b1cf13e6600c800d055e03ca47dc05b003200348a29089021a44fc8004203813a158435d856309fe13c47cc93e90d6a3e3418788fb0a62080c36548fb80ba007400683c720e245148c1917b22e644f48c785c7119a23847f188faa28b016c0889145235941c602c8eb51e723cac79083e12359080e04b863b04f6017402c830d23a2080a7ccc09d0ac214442b184ff09e2025c02d801d003200340c5818702823e3418786b725a247ec079815b029e41cc30383cb20e23e6492d90cd1f624494928802f017a0f8c09588cd0e3a4e749bc4f99813a017402d8115214a439c87783e310e2180432f8f98a0e301648388f06a7e718c421552d180b601649598f07021e3a52959c11b021a43328fdc05b00b240fc73c81151fad461e04b92b323be241c8fd92b30d6a13fc02c91871f1a3cda8c3d187061e4b428c3c111230e45f41f488d101fa0c1c43852b3920e3e3495951618222458295ec09703160cf40c352b3a4d6016c02c92b2a3f70164483805b23f63e3495e53e9813a025c2519068a3f7241c02c809d012e1ad48fd93e909463cda9f4c30f00320034968913f24254b4602d910121e2422c1f491aca42704340889002a3f7025c8ef51eb8b8e221a8efc30f031543ee78490cf021a4102483c09d0a0a158c96891df120e42648fd4907813a14142b192d123be142c02c8d75012e016c00c800d120e3a5c88090f121f60fdc25090e9006a0c3c0c5908b022e38547ec90f901de03cc2239126920f027428285630a16016400c800d23d64fa4182830b242603cc07e8e7b120e036c42c53e9813a158c04b8059003200340c58eb7021644fc73d51eb812e0064006810d02220c3c0c59003227f0c34079501d812e017402d80590032003476b90a7022a043408891c5203a44fc079830b0315477e04e805d0b82197c9f491e923be170c8f553e9a7d24a742e2929ea7d3171c2e692a8a5a3016c02c86b508024af693592b3a1f6045479b521390fe1b54448520f92661b5449051fb92ca1b544a351f591d61b5446c51e38d561ada8e8c00d003618dc31d81caa37321fc0bc886ca3631cfc15251af9fa6171c7ed51ad91b205e445651a98222045c7ed83e91fa5463e8b983ef230522d649081791169451687783e921f9449e1a092bca23b14cc365511b81b63dec889d401063122c648681791161442627493270985441e02d8059216f432478190b38222456a83ac639038e483c15a507380ba016c14482eaa0e3007400683cb00ba016c02c8e951daa3c84163887110ee0e7c441506980b6016483490cd1e0e04448af506980b601648348e9502263ad2834c11d022a42227f2c9210dba22d27f1c05d0b1a17927eac60707953ef646c86dd11593e6e35087a926653e6602d8059003a00341638e9521de43fc2e686070796439c1f1860111c13e3604e809709453e262548f7b264e4c3a7bdc0db258d3dce3b987bb0bed3db631186250bbd3d7e3488695034d0cd610f821905220cd41944d89890a36243c74dd5808602840344daf8132062a6ccc38d08512f9619b92bc93c3144c0964997817a03fa4a2c4b712830e5434b493b80a613641e649398a62105c6ea415782ae03da496c183092e160a48fc34302da380c48ec0c32675245623a861f072a10aa488ce3b11e91ec63ed87b0921f0cc496848119022035c06d89e09023265c06c8ae09007243c40180db1021243e06c80d710a9053602d8105003e027a03ac0750299242e35e83310d952406357869691f30e7c33cc5890b4519de33b8679264523d629c858291e70e7c8eb48ef8d8e1b1446dc16d02d6012c04748a1883e11a23c4c7890f95226e2c492b30c1d2206320858b0c1d21f61a1863b011209420a6c14d0e42132241ec01117c920d692b8f0d07c64982412cecb237a0f8c8df481d8b12169440bd2130f99204e35385ff0d6d203e035806f04e620260dd824a8aab42e48da82c924410836106855511421b6445448018f2a1e84274455590d637a4038806b003e003c03690670a06202444e8509113603bc25480d901fa50247e18fd52826150c289857d0a4e227a1dbd0e121a60b0c855420d9bd2155410690670a060edc41c880100e201ac00f800f00da142407788350952036407e94091f863f54a0985430a2615f4293883a876f0c3c28190671bd20edc40b880f104a084404a801f001e01bc284850d01de))) (q (ReplayFast.packedGroup 6 0x16e2a1ac019001a03cc89380eea8673ce4a1981fb1ded50ce02c805d04b23b5291ac05d22e647649f48379246950960fd923584b248d2a0dc1fb246f096491b540fa57a1b2a2f3c4a320b9178e2f386850bc54ff631d92f4a7ef017412c901aa7d3025c0c55367a03607ec12c9030a5a3431c0889158a3f73e348dcd25b235b0f8c92847f9803a00343fc511187ba3e320b2c16501153e468fc822524493e0e7c19111028e3e427c1c14902863e0a883c11122e13f5602d9085021a3ff27dec63b011211aa779c1fb04b23bca74ec33706ad392e1c5840e91ff23c41e988fe9c0f381c7338e47028a3992703ce071c9a051c74e4e078292050c7254801835616a22b8c09703162322101c09700b2080c0e788010d6a381c7de857103163f541f383df1e0213644644fd58d6a441a2b8c3dd00b2007400685711e063f54418457187ba016400e800d07ce0f7c2b850ed90623c0a7dece07039e080c7de90ed05ee3f924abc01d001a0f741e5805d00b6245c4ab8961125e0e7c1e990e3058e4752876c203039e381c7de907305f2218c241885c9fcb43b443f4fbd9172120c4604e07900218240e78fbc9003073c10188010a0a13fc7de809703160064006936723d64e74089810b116203cc186890780b23c0c1f28f0a9163016445848b5860e478a458ce7d07ca39d2400c1cf120e20042858fbc9003200445880fd039e025c0c588b50dba1b5446248b5803200348fd887e9163073c7f24801a5a2241c0e780970316080c23d80592372381c8d681170a1610244588399116a1a942548801098d381e04e805b27d1000e00480031c0d46e648381cf012e062c04e805b23724fa62b1908aa5a34b440e780970316017402c93e9057e03f445a8ea705920d6475753e9839e025c0c5809d00b24fa42b18eb6a7d3241c0e791b9812e062c00c800d235a46e428591fba0e603cc18388c8920f073c04b818b040647ec48386b726ce47ac45a939d01fa0c1c8dc539d80b6016474c83e51d214d9e02d83f107ce43cc088917ea3d7016475c83e51d6540762c385a2912f12a4999483187ce0fb492645719faa3c020e7c203013a025c02e805b00b20064006901d0d6a1ac40e7907305ca0bac9b38695106203cc44b850509f215848fa88c9030e4af429986cb23d623ec2b8914507be3c0c8e8c10f1d21451602d80591e02043c747457187da04342b848fb91f644f61f383ed209523ee02c88e59cea0f7c73948c980b6016447d4897906244f243ac6d912dd20c680e86b50406027427f850b0ac647d48a2805b00b20f9c1ef8f091d2e3c8c08784d91cf5073e80e86b50406016c0e7887510620f9c1f68897023604547e984d921c5225e02d90c9249a043426c903a906321d409d81cf0a1613fc80e86b50406027402d88d910e2234407e860711ba4e74867855d095e14bc472833d0d96225c41888c90902239a418c85100b6474431d9097035620c244bc13b0d962394074889691cb236404b805b030e20340bb907e912f016c00e800d0036137415b82bd07920a2c0dd8633112e20c410c88e5042242ba9cec87111b204ec04e809700b6046c08e82f50c02214447088e70902232429d91950c66196c4728641211e3f74074818690eb073c285901d0d6a080c04b805d00b6016443a8ed11d963a1408781131cd23a9c26c81871d9e03a41ef885105ea21c243ac1cf0a1613fc80e86b500b6016443a887111a203f4745860127ee238243ac1cf09fe40741018875090624bc44680fd09fe4b4604e805b00b2158c74b487580b6016443f892101fa3a441e98601128d073e80e86b500b6016400e800d25a2181c43a86090796073c43f88d9121a4e744a141cf8c12007400682030c0e0f2c35a860127d221c40e788e0a7ef016c02c82c71d2e3a446e085cd1d354fa6241805b00b2245c4468957273b0e7c78082c71d1d43b6241888c90eb407443a8203203a4b4430386b5003a003428283cb23ea0f9c1f6924d003a00347ea811500b643a487183e70c0223846e085cd21d94b4680e86b50406017402d8059003a00640068d67227a137c28292d1273a4fa408d81151f8e427c07980ef078e47ac89353e980ba00740068fd523794e7604b805d00b60fb401a939d213a46fc088810d070e44d480983d5030e056c3b681411f2e4e7c6d8539d806a0fb402e805b022a42849bcc063070e1dfa968c05d00b2359c02d8019001a3b447658e85021e044c7348ea701e603bc0ad814102be39448ca91eb1d9e0f7c1c3803b08760f5494ece1700f147ae00e800d0b5e0f2a89ec875203944263c9848522031b64243501d840611ec02c91a9227a1414285840907320c3c02d86b70d321a9c4839145203a47ac88485c7220204549385109910e244c49484a901fa44228f5c05b00b23c2474b8f3b058e47aa8d4c6ab060a1ada89ed13d061e46a28fdc059231e4a741f88f2ca353080c02c86b7120e45148c7c3e707ca3cea8a2c05b00b24974796811521e144f602e805b10e244f48a2830b0d6e1a9c48388e1214e43c42e39100a28b21c489e885105ea45128c3c6390d95451602d8e2f061e241c867513d81fa23443548e2ea113036c26550738d5641c618090729f332f3c1514b1f902e4b3a483c09d0d52158a1b3c5e5163e179a101c09d00b6016448391870ac613fc10192bd06ce) (q (ReplayFast.packedGroup 6 0x39f602c8f0300b63a2c272809d160a0f6c2e085cd0cbe3c32157c1f50562064c02c8eed1cfa3c7473a82af22e5059689b86cb22ea0592157c05907d63cac6b783dd0036453436582af22ea427c19b913f842e44fa8a6c09d012e016400d849f0c7618cc10c913f84be3b9273ec5091cf944de04e8097217b116c24f4e7d83260ac402c90bd1ce60f8473e50bd8032003489f4d6984b235a2776c019001a15ec29a853901de3bb27fac05b00b23a3c7e5c3df1d293bee1f294389ddb016447d8e789cfb0ac402c8019001a1ad4284830d01e639f273bc2591df5379e12f8eec9ad3097c76e483780b6016474783e11d3207ec2f3c2591d1107d615881930ae60f7402e805b00b200640068ed11d963a147348ecf09ca0f7c1f08ed51db215ec2f382af117645d40fa80ed09f605940fd8337106e35a476445e780b201746b3809d012e006c365849f03f618ec3198ec90432367a158c05d0562179c1f78de7237e1ad48f04de78bce0fbc158805b1bce39dc2c08fcb1fea405a84fc019001a03b280bc11121913fd602d86b5022243ca7e5d15b22fe07ec12c914e9cef02746f3809727a9379e2f383ef07da0ac492d941b253535ce114807a916316047c645e783260ac492685e725160fc4947805d23aa07ec12c92328bcf0f747c68193056249348258019001a142489f42b18326016c1f183e70bce22c48dc82b1218d22c61f483e707c6064c02e88b123b2509494948b187d20f8c0c988b107c6064c1f485e70b0204448bb805d226e07ec12c914c9163016c875805b00ba427c0fd82592179179e1f383e303260f7402d85e7116204447c690e691633e3491a45e787ba47ea158c1110b0245620c9c3dd013a025c02d801d001a405c0c983c709b20ac42f383e707d23f6c82e8ff50939179e02c83dd003a00341e384d9013a025c4588e790a121272158c6b51bcd064e6f383dd003a0064006819309b245f41e580f30562179c35a85b88d170c6c26345e78d1635ca0c9c573202e379ca2085e71f96064c73b83e920ba3fd62c08111200939de219809d00ba016473c8e691cfa110c2e38e7726e60e2c3b68dbd0822099c305865d1cfd064e6f381931bce405ca208ff50bcd40c612c8f4a9feb3f2c0fd90310b023fd4088805d04b23fc27fac1111fe940c69fb90309f97016402d8e6307d23f6c9b381fb1f954d9e02d805d04b23f1a2f3d441202e379c1ee805d28860fa42f38f8d26cd179e04e80970bcd510e02c8f8d1cf1510680b83e71bce0f9402c81931cf950d64a684fb125d405e6f394352882415402c8e7507e2405c82c544180b235bc1ee9046a87b191c2e8543b80b61a4434284f8a86b01646b783dd222250d4823c4d9208d50d602c858100b639d494c8fd2a867006499d833702714a660888ffca5231e7c3a382a89bcf4a441ee8de725314a4694883dd013a025c25185811191379e94883dd013a025c26c94331bce3fdaa19c05b1f9a01640888e6ea523016494884d91cde4d9681d83e7207d4a4602c8d6d07ba4a44823903ea5234a441ee805907ce39bc94cc0591ada411a948c0591ada0f74823903aa51b1a2427c5213a6ca086a8bac019001a0cfc1a180eca05f06ac154901ba84616a279dc09d012e115424f4f33868609ea76bc537078d059604b800d02c935c602c8d711ad5367e02e805904b2095c7634d6980b2006c11082171ad2393c1118e529ad308941148ebc8ae7080c6cf83dd00b20074006901b0ae615d46ba8f091e5a3b5c79d83e11ad13b5e02c8ed703f63be276bc05900ba096476b4d7389b2484a2b9d01b1b3e0f7402c801d001a45d42b98d751e6e0f7c6b4d02f1e4515ce6cf8203203645d46b983dd0ae63ccc1ef8d689ba308cc6e84d6980b20074006928d1ad235b48178f00a51b017402c801d001a359c8178ecea42745f4a1a4d6980b235a48be8ef39e4a0164779517d89b241826b4c059003645f435e86b9043e097c6b4517d8d96097c02c8019001a006c15788bb01da13641a18337042e3b8a6b8c09d00ba016400e9391086310c46b84ef79dee3ce2799d175203601646cf8f071ae650ca77bc1fb04b23bda72fcf330872397a6b9c3dd00b2007400683e507c23c846b9902ea2eb406c6cf83dd00b200740068d6f1e5645d41f5902f1e3945d602c901b00ba3b4478191739e5e441e0fd82591de9406e101901b07c60fb402d91070aea1604878811122f9441e02d929921de15dc088917aa037367c80d8202a0c3007400683cb0c6e0f1a82bd17107ce45ca817c4d9205d411e00e800d205f0f2c1e386372869406e09d83dd003a0064006901b09b20f2c1e380f301de18dc893501b80b6406c1f3928d21c615dc883501ba0364a448738577022245ca80dc5750b0243a40889174a0030f8478048f791ee11fc4a64d9fa002016473a8d9f20aa0fc482c903b202f017480b81fb04b240ba6cfd00120ae0f7404e80971b3d40061ee809d012e50f41f383e9200241746cf9060a00350f4a1d83dd24263e341f3809700ba016c7eb903f20360444800818b06de0c0c82382c910fd484ea1e83e7242615d4a1fc6b5207d484e02d905b1fb21604909543d80b239ec02c8e6f287e01647379111287950fe2ba943d9cf222c40c9c05900ba39a412c81fb1cd906460c981910dd950ee2b38202a8730f8479054378b1a) (ReplayFast.packedGroup 6 0xdce0fa80b903260594478837307d2160402d805d022e41e484681fb04b241f21b9c05b00b207d46b188f1032602e441b876b0af605941b98343067e1424401437380b207d402d805d1d0a358c05c809704b23a241b9827a906f016c02c805d1d0a0f7479d883691e3016c0fa805911e23a5447fc0b9273a07ec744805d04b23a12397c7030e5e06ba478c1f503260fa402d83e721fa02e447881fb217d23c60fa805b03260f9c02e8259214922c602e90a503f6096485f482180b63fd41f183e721cd205629d84dc83eb059408681f4855f0f7c79b41f58326059408582af01720f7402c86b503ea11ec45888f107c23ac2157c0b90d6a0aba1bac4ab09850abe15783dd0172064c0b28375021a205447f801d001a0f2c1e3906110421acc7f148ff80b2484c6b2482180ba016447888210b8e3b544588ea69043244c06d80d91041205635983dd0a1213fc10184e5102a249447885f3125d23c602c8f3911623ae240ac09d012e017402c83bd1fc612744948f390b8e3b521bac10b02c90abe0b2810b03260f941f383dd0172016440a82af06ea3f548f54375812e016400e800d24264fa40c392bd06ea0f1c1e484d50d9616bc31c808f1cc10dd61bc921300ba016429f86cb08be23c2157c81503260f941f383dd017201641578eab242623fc1ba8e611dee117c0c08dfa86eb017402c837508be07ec4784375a426017402c837491ff02e41ee82af03260f941f38059003a00341e4890711fe3982483d213012e003477b808f030218e46fd48ff87ba007400683c90172484c0c983e700ba01642d783758d9607ec1ba8dfb11e3394412c8e54902b064c1f380b9102a39f473b84fb120e159c1ee801d001a15dc6b483c911e217f447f847f286a0f4c4b048f187ca0f9c02c8f35231e10dc27288f09ad301cc1f283e708f6017402c801b25be18ec31982191ad2379c76c4d6980ba01640fd8d9f1ad23b2273bceab27d20de435a83e507ce017402c8e771db13aae02c83e723d607ec75583e700b2017412c8ea69cfb0f7489f9137003a02749c881930172205426a86cb07ce017402c92bd1d4e39f48f5513f813a0074006844d27e60f2289bc1930172142440a4fd580ba39f475348158d6a0f741f39061003a02740398815272200341e3844b1faa0f9404b805d00b2006c8f58ed9279a0dd40c28343066e085c6f34fd58d6a503c8f5481587ba418400e800d078e11ec04b881525be14fc0c389078d6a47aa40ac01d001a0f1c83084668ff3147c09c476b8af61b2a124c57b0945073e42c83d310c102e60b280d5119201640c983dd00b602e474583e711624aca05cc16501aa23240c9809700b2043412480b909ca3c242bb81cf0315092602c816501aa23240c983dd228a0f7c4588f06817301640b2810d01aa23246b683dd012e01744588f070ff202e42b88185055e09243658fd503fd092602e80591d96006c1a18337042e091e12f8ede8173017402c8165021a3b2c1ee80d5119222c478387f91d8206344838247003a00343b580b9078e0f2426a85af04911dae02c8165021a0f746b680d5119222c478387f900ba3b2c15781810ed637f412c8ef08ed703543639061057a13ec40a80d710b102e60b2810d086602e406a88c90326025c02c8187028214fc124845f089a395c782807907161daa3fcc165021a03541ee89070ff244dc2848570a26f00341ee801d02ca043448385b307921fe426a805900ba3b2c00d91370c7618cc10c81f11ad144de02c8d6d001a006c97a91950395092602c816501aa23246b6940e848f01640b2810d01aa23246b683dd012e00dc01f803d1cae3c04760845d048e0922779cf3b013a025c0068457093a4f9415786ca88bb0074006845d1de53b5e93992650c1a47fa0c9c19302ca016c76b9107821a432277bc097001a06140c3808b011a15f422f92f49daf064c0b28ed707ba22c435a8ef700ba441c8f082592471441e02e83f1246e477284fd09f07da0fbc94d509fa5160fc49474fd5812e0074006827b0c7618e41e44ef783f60de402d93e90b023bdc1f8810d21dd3bde02d810d21e537ee04b93e9030a15f46fd4ed78326059476b80d51fa93ad62b38eb49de713541e34eed8a62119a40dceb510353b5e0c9811702c93ad62b582028a6b097c76842b1829201e2157c01d001a14d476b419380b20ac40c9816500b63a4402e8ed11e0635bc1ee801d001a042c759857d1d6a1b2c776863b0c720f2488382ae9ddb017402c8ed1012e09641328ef5277609ea75ac05d00b23b4404b801b06ea061419b8343227d0ac60c9805900b63a440b2858102163aca0c9c05902ca3c0c02c805b1d22025c08591df1d65059604e8165012e0f7425182b10326016475a8f031e020f7c7834eb583260ac435a82ae8ae73ac475a83df1d650abe02c81f51e3a3cac1f58f2e83eb3bec79283df1e710596158819300b207d40b282af0ae63c7475985811e560fac8b9457380b215cc75885811df63bca2b9c05907c215cc2c08eb91cfb09640fd8eaa8ae70f841ef80591ded0abe0b282b1032601647818f011d5a0f7c2c08f0682cb07d415881930ae60f7402c82af1ada39bc7818f0107be0e1c783857b1cfa3bb40b28e569ddb1c1c04e809700b2006401d826504be127c77f8edf086601e40a0814527a23a826e8c0971ba1))))) (q (q (q (ReplayFast.packedGroup 6 0x349427f93670a16341c9338d43253e31ea61fc63717c928b64878c3f145a10ba61fc3bd0c6e30fc48754478c021ada76cc60121313ad62998eb51db218dca2354a787a641f23d2c7af0f4a4c3aa52c30f219d528e1c6842ea9431e943d7549f82ee052aa4ec545095a162c13f8f9aa86b151ca1a549b8cfa0a9aa4cc04b014a022aa4bc15509b9525610c92f68f8f152c68045d38fc21f1c2e954938a5e12bca48c055291f014426e548d8d7a0a443558696987f30fc10c542fa85e19e2a45c4a929130e7c47c942fa85e1f2aa43c6c908d54cde29f9336a90b075c0ff54839a4e1b746124c4d87420e7c626548181b6131261fc593187d2f9635e8be4a8ff01541e54a2d80520862366c6d514e628b453c84ab04fe1a7c2c487090f5a1f6c3d786cd0c1d51f6051808aa8f7082c30954798f761dcaa3bc0db28e151d6148890f06a21aac182845d05cd51ce2d19471a8961f2aa37c6ab060a0b9aa36c58b0c9a477a80cc5bf0b720f0480c48cd81722332a35c27f0545515ea1182a8a88f0cdc2989447082e04cc75a85250d221a5498285bd07820864a2b801b1b4d51a635e83370d95515e0409456a7934f241535467873e132aa01d4031ef551963cf87150245518e2f583070d6d518613f82f30545517e02680929d6b14cc19b8eb492830e4c4a0545d8bd638baa2cd4590549516e0928524a8b3512c3a254518b1619343074ed9a8a23b6479d83370266515e079816ea8ab0cc414883510651514e3438524a8a3009410c544fa8460a9aa26c1bf0499512e3ce84caa8930e542ce5447897a04d4292544588da10aaa21c3a12615510625584a919ed38f635e8e3ca87b11b425153e586764f92a1cd38308da11aa779c071005603b477954358a9233da722c53b077e3912a19c30305c91f063f087c10cf15096a1286d30daa337aa12ccf30db233828b9d41722e5506e3698d48a82f1b5436c8d5ea81f4fdca04cafd0da62bfa9fbc6d50db22c3a366c6cd0a2d4fce013801501e534a63268d28892b125404f53e584e609529eac4b700554f4626493cd8f3a1f2a9e4c67f09894cae958932b258d4eee05884a2a57b17ec2c692bca73b1ad4756539784e606fc12a529f8a964a7a9b3c5fb26cd4e462a28f88a51f4a3c67753678d4e38ba95ec6a70bbd4a7e1e9929ea5674114336903ea5234f24737528f8c8e33a28a4d227229215ac914528b8c86193464352678c8619346a152398c861934675523780560a6491ac4b90d2d48ce255851b242b4cac2614d038a96340a909c4b9020246da908c54b1f4948069008c130da63042900c6d70db633ca8fdc64119d947ae3698cf0a3c32b9c3698ae4a3bf0f4c2e851758b161a8489fc281285930b661686db0dba45d2616cc2d0daa1b4c6154c2d98821b646164c1798361b5460b4c3f832e16f255bd13f15fe1b5c55b496b873e4c2a452c96b1149241e4838c8a914b229461e4c2998521b7436d8d46985330fc61451b985e6505261fc6d5187d463e8c786d30db62b028c7cb0f0dae2afa8becd410da634fa8bacd4b0dae30aa8b9cd490da6351a8a7c39f2769453694884caa28b17cc47c49cf87a6273a89fc6dd226f1b545605111833a087a85fc0c301e922063ed8880963f17b458f491f8a72247a6d0c1c11b411fee06087fa8bcf11d42f3507d8d3650f2419d3ff106541d62378562924b11ec49248f180d623c2709c0af1c2535ce01c8d729df70fa477d47bf8a6e1efa450c531114106b601981aca04b12a4a0447e381521f8a764c5331d9139f62978e7c856300dc1584fbd8a7e3ef27bcc5371ef121e635488789feb17b49674fe38a664092127c0a7049d35c602c8d7100ba359e12c8d669fab1af4a0b4f8da42a48441f18ee89e773aac76c808e9e6b01340e54ef79b1e10ac2578ef3871a137276cc01304313b2609985269d6b04cc292869525ed3aae04c8219005210aa749c6091c5d3a060c088f49cfb04cc40d4e7785220b9a730c00303a137ee34985e49be34e5c31443778d2a0baa0b4c37702d1379e14583330651367e05380909ad311d4311865a9ac7014407a4961a4ce49d4306920092530e849da492587ce427a489c9071912190464649078c8e190c64248ffa5ee08c498248f799120e7465e48f180b2028497148b1814237c241bc04525ad206e257852490070d6c1ac833125ed179e31193d68af702b4202806888bb067410c43ff80820fac2d083a686f303249d64373867e41d20fac6330b3210743134195832a075a0c9c04f0115059602483ff00d104a697a81848173016c02c81f50172064c02e8373025215ec7428e8327d20de42f3412982ca045c0b9812906e607d40c9816501aa0f7404e809700b6016400e800d08ba39240a48803093a208474a83c7103613540b8480382ca07d402d805908ba39240a4817302520dcc06a83dd0fd2206c7c68e948fd314fc0b8445d80b207d402d812906e6358c0c983dd2222208474a845d1d6a1fa447b412986e607d40c983dd013a025c094839907c6128c7fa412981720dcc95e805b00b207d46b1819302ca0f7404e809700ba006c2bd8e851d063a3c4018e95093a3bcc21984431c923a4c01b814907160ac437f87010ec2103c20885110c1650cc74080bb0252097c188821f1d0d200e02c81f500b623fa2bdc05b07ce0fa488888b121f9) (ReplayFast.packedGroup 6 0x2b4ea1684c8953f16245698adf15fe2a7c1d084ab0d3e50c413e923298af4ed41ce8c56a29b14145798b6f18da45346685513895654462f994889be71eb46f9550f9a12352c67092c70f361f24a0c8ff50bd642646a254ad866e0094a56550d99c234247bd8afeaa171bb43e194189c6b01c471a54c9873e50c2933d2672992352aa84c27f05ea036c15247ad84fe1a943d655078ef61f2a9a5c6a9066e0a2c185932b056a0adc35b814f2695541699e8107004a540e14c9494a61f1ea49875501861e3b627d2d5010a8a28ec3d78799258e3e945af5501999e34743f6879b0f923fd4a0c8d170bd64262a7fc40b08c553f607482b6a9f706a415a54f98a8e152467e54f79a7628ec68e4b658d3a1a7c5b245e18a8e1782a7ac5890c2153ce39c87cca9e304cc70d90a3082e158aa73c1ab1039539639f8710a9bf004c01280f2a9bb11d44a09382892b123424a451b8a361ec430754d189924f3433c540784fe0bd4a0354cb8bde4b3aa63c749059d531617a946b835651aa8a6c39f01b60bd48a6547b8f961dec1fa5233881a0e841ba92330f3604943ed947b25ed52f61c783c8a8730a2c19b86bd061a0ad415b863d260a0564365514d83564532663cb5701fa331a3d2c4ad0f4916c635e949525ee00942d847a58a8a1e9451d45b1805212fc0d1459387420dd421ed3cd0b5106e60dc94250b62164c0998125087a30fca1c4ca1994203f45a24c17982e329aa1cd40f22e64fdca5e84ab01b63e8a2d8c593185a10f40dc85b12989164ea1c8c2d087a30fc0dc83372656164ca1293f70956181c9959425281e534413e86890d6e0bc4a025439985a51d421e8c3f037214143029439024a04cca62940f22e65094a5e87af0f32532c7bd82f516c552f69fb94c7297a1b4c65754cb81b61d043cc82a51ef609fc5b154c58266049461f833705160c2c15b86b701aa1a9c8b9942527ee12ac262879b0f2a1f6c3d594c70da6532aa1cc605066e53729fbcd2727231b4c692532b85160c2ca734c1796de2bcc17a8c16a64709fc2559322982f2dbc5798c6d04fe036c1cd9458956f05ac0b68a2d809603ca21ec1b9284a28b461f8593156e305c36c86d5198634eca0b843d191d305ea3a85050db21b549fb8d1d1a764e445ca4ab78dba1b5455b8c2929063034206843d180e141460b80db26553cee3508eab895250c2516c1b9284a28b414586d90daa30fc0dc8337185a16c418594e5056e141406a8cc31a3a34eca0b840d265528b661f8337051604cc98292ed25ee52546f385330d7a53c43658eab298a53340c58a2d1d6b02642b14eab8a66149c79d8eab2939164e19b81330a6606e475a85932872533434a82990a5211cca6f459383723ad419b81330b2614cc35e94f30d5212d42ad86970a520a64a6f54f38a661af419b86cb026606e42b1809b013211cc99288ef0a520dbc34386b70c0a143aa78c53302661af41b7890b11de026475587371d91528625b92c2a563528495854ef8172239aa76c4731b1d38de1868e36a9d712dc34b54e988da363aa73d305056916c619b86bd05160c2c15a82b7260a16c40ac9194a9cb0c2ca71c6b729c31aa428754df8856005407994bea9bb164c717830f0d124c14a4a92f70b7606741fe8204a9b71b4c53454d98c8647eaa6bd4bf009e05baa6ac4ad0a8a4c3aa69c54309f150e609983370a6606e42c9829128725232a68c593292a4c140098029078e16eaa67c6890d6d53361ac8328a807036ca015439897a52540099438a99734946578d43081a5142a64c6411a89531e65894bd1a4d531619b86bd02da23bc0358099264a374c79d8736945b12d43578a2ca98711cc21554c187364c2a75ac1330a663ad4293478784fe0b3a21ec4ab073611f420684c3087a1e1c3cd46e78e3a1b9aa5fc16b02de028c04754bd89561262a5dc01300520f1aa5cccb1073631f22c9c6930b265252a1cc0f3287152be2398562a7e301ac038809501364fc2a55c0b910a1005e036801729614fa600d809e885f15247c443c380da0084a4a41c9820a0b920dcc3370a7a07241de83b5078610bc14580e9056e52a415d830b037252ac9f494aea967162c32086108bbf19742ef41c98a7a0cdc61f842f051603a415b84dd29520aec18584b109660724961809727d252ca217c42f281d52dea5b8af90a8a2bc2a5bc5490a8e2ba2a5ac37d03da0dfaa1cc33728714a962a3864d081a4a92a59c08f02e152c6194832b00de0a5aa57c337052e00aca56c12f292952ae19b94a902e205ac9f3812f012e00aa14bc297053200aaa54c06d00d605baa4ec18b02d950e60b5816f0146062a9b3d43908d14a8617a8b7ca1f30e5c015442f8a7a10bc2578e7d026614a423984ff0ac510be21784ff0abd28b635e82970b261a5a217c42f187e45cc61690f928ea30b427f850b09364a8436c8d3b19863474647840d0a8a28b2950ccb11a4e2e0420682f51a9632c463e849b08fe0c3c93150f9987e1b4c36a8d25195e1034a3a8b7f09fe341c2a580fd021243e2932c48108fa31d27d9c5fb213128b623e92a09103499492984391f6510be21784730ac110be205853d22e630b461f8a2d1b1e10bc23a8393071a137406a88810daa1b6427f93670a1634ec5ca8d1d1aba52746474881985a52a46a58b8104fe0bd49b382a51a8a22043a154a98da6)) (q (ReplayFast.packedGroup 6 0x1b4c57b45b183720cdc14c87a7114a06e419b82990b621e9e0c087a706424ca2534c6d314a124263698aca8b6306e4148828b04fa48045628a690956143455a89090b62325436b8a92921312ac0d58909073e3254574cc8f15bf1b5c6024a6994d2143456f8c570b612b7e574839f01b62b7a574cc770dae2ff2534c50d14d12b1619b85390d7a1b2c34a8133214614a4228857702d92ad62558589156a2bbc5648aa70d4a532255ac6db2a222aba534c58915d22bdc54e8ac509521a949ae9144948b2ad436d8af68d9b19048ef43c38d9a0f0a520c63d23292426a1c83748d9b140c0dc45b1948a2924a898a408a37536c53343c387862df228cc1df05d513a625486a501fa1b3427481250f4605ac18d8908845f53cc11744c386160df21e1c6bd066e06e429c86cb295a31cc5aa94750a1a1e9c092933d0786146c2d884ab14d20e7c26187950f5614642a586d31a3129a66338d23167516c66658cd116b5146e2868cf11a36357c5c98c8d09561a941cf85f30d9a03f48eb85430f463a04275845507a643ac3008d5a878706e46398b55295a1e9c092850d28ea0f0c369851b095616c43538d31073e50bc2f78d151a462e323d3c1b903020cdc29c932b156d16c628d84ab28ea144419b85b1024a34c41cf945d285d146e2c48ccd18ba1a742a584ad0a361a9c91c8ceb0bde0f4c99985d10faa1e9a28dcccd095a51d45ae8511066e16c409286cc878716240dc85390a1a51d419b83c314d212ac65686990d4e33eca888b3f11d6294464489130bda50bc6f9839915960c2c99582b7024a055428d87b129fd32b6a3a81b9195a54446828b3f18d63b26a8d8aca94d306e42869475066e317c5348ccf123633cc5af85f3095a1a946f98ae72656049436685430f623a026f9c589035609fca854d3198d22cf4691c54b0d9933462a584ad0d992d564528c73037248042558cd10d4e143464a8cfb0dae30145aa8c3899f7323c5aa8d5c99a34804255851103720cdc2d881250a1a325465686d7183230142a5839f242a1462656c5891526323c1cf942f098617ac3cd86b70f920c342d381ab161d325636d86d32a22301a639c1b9192a006c65686990d4e14346688c7319f634e466a8d371a620e7c2f983d30b0e191c8eb87d10ba133466688df30da633fc69a8d2318ed37ce67e8d3318ea12a45aa4d23895217b4a444cada8ea06e46568d390da634da682c181066e0c2c15a93db0705337604c8564995b0cdc6688cdd16ea33f42548cad2a362bda66ec6d319fe12a4a88850d18ed334666b86d319b132b618582b70d6e035428685eb29a20e7c63a4c9580362f3e5e78c578dae305e36d8d3a979f30943698c2280370cdc1e181b902665254989801b013e105c2ab8ec896fb06e419b85390d7a18f43654b55873e17bca1747b1892e123c04f44998f62126257dd51505452b7e0d5944f27692a7e1d884dc946706d40e0802a8b2f12dc2cb49299466121240bc7610dfd1f060e082ba8ddf1f04a7a46cd8d4a1bba2f4c6cd22f906e62f481b922fa17a40dc86cd8daa1b646ab45e98bd213fc61685e9285a3e94a3a83372a3254142af86cd1a0a2bec5be92a11a46352407e854b29491b362f49519185a51d4a168fa50b12503c9fb8817035624a425686cd14e72e043698b7e8d9b09fc17a86cd1f3124a69878d08902f2a043698a7e8d9b1a7c3528d088bd33e9461694750bd24d2c4948adf0d9a29f466e8cad15f62df49508d23035612ac1d0827f01b60a8ca0084c88d9b06e461685e9269624a456f8fa528ea0cdc2828a73153e205c25586cd16aa2d12366c40d29fa06ac3668a8096ab09fc17a9404902f32545328b5503560bd413f881718ad29ce60b8cd0925345cc61685e926963e94a3a8589125229cca12940f0956036c6f986d314fe2dfc0d5869f04fe2f3c1534df39a9654442828c7c94e7453453949298a7e30b40998fe327de24e498885430406027a2f4cfa5185a51d42f4921115be50248b9942527ee162425589290da632bc6838b7f081a37ca494c5891a122a045c08cb10d4a06ac13f935d12514846a1885e99f4a30b4a3a9173284a16242f493f709564844a0794170f3e1e743a393e90da629fca628b7ea7d334245c086a504fe1faa908cfa5066e17a49fb855f22e630b4a3a828b06164caca8282b5056e053c0d480d50706543c0f786d31a0e48445bf45e9866e45cc7d28c2d026653c499593110d0e1a4434a83c325ee5254105845d27d2105c76484770bd2499ca7a87e10f32505ea0794252a1a3dec987c6d31a0d3e967d284ff185a3e94a1694752a321b6436a940f282e34745ca8d3b0b121a942a284ad04fe4c3aa8ccc2d15be12bca784fa5985a51d47d2934b2a321b6436a940f19e62e54a038d3aaa3f0e841cf8c4eaa3330b436c86d5026614cc56f93ef12724c444b7809e9f4b30b4a3a8fa52a31547666c951b84fe0bd4a0155198db21b54a0794171a3a33cc5ca827f0b121a9425486ed0f2a3dea7d2cc2d28ea0cdc145830b2656541415a82b7024a04cc0d480d5029e0e0c2af81ef0db21b54a0b8fa51a75545e3f282a498af24a462b54fd874224a4a7e87caaa2b508c9da4df38a9637caa7ec79d06e931261d0839f189150e69e693b4a86306e4a1c542d866e0a2c074830b056d48ce18094fc95bf06e4299863d1215) (q (ReplayFast.packedGroup 6 0x55360648104a5f3011497c554b808a03caaa4c0a903153dce2e38f7307ad551e1c694c2aa870cec719553f883e386a8d8c0db2361545e06e9414948701540e54787aa8e0c3c521878714aa140caa14787aa8e54fc50b951714a60c1c51480db0d4a1e1c52f5517aa92142452b478784fe0bc41878a4301fa545c3c35549aa8e0c3c36e8a42aa8f17ac35b86a714b6551c52b850d149a17c452e468b8f460e6434555478daa297aa9fc5eb243229641868a5f0d6e1a9c52d85ef149a1434a9f5219861a070ca6782b50d8e4862aa2c0d90995550e36e8a56aa83297ca9fc6d514ad54f60749338a8cb519426554538d722e8a919c2892465486690c86b6a41f0ce4907543b8672070c907540d884e148a992c6d314014ade1879501256d4b3ea80830f0c0e4ade8d48d7904014a4e17e9330a41f0bf46f5516188924ada838c5cd0b8a497a823c337065601bc5f286330c764c927e3c43507fd39a61c583d49c6f4d6410b81a50c4d25461b586ca903714bc40d494d86361dda436c2f505f221b24a4d40d2829251e30488b492871b7416049378ece0e9a43ac875241d24860868117211521d610182c10a9221d2486d0cf22c23c2246cc13311730cdc194487f8c4610aa42ed45b0295208625484e68fc30f8c94947ad8a7a4c32376c87b0a922242370c2c50586429a36fc6af20e117fe349868505d515c614086ec89fb00cc36f84fc89c71b8403142c180ba016c00c800d0582138c2b8850b121a17fc186885d01e6036c7e345ff89c615c402e805b0582080c2a185051242142c02c8e850c1222d443f8019001a427408d811d05ee25447e390791172152c077815f1c5e24dc0a794528ae3138c30488b50bfe21fa271c2c10406150c04b805d00b6016400c800d11b202e4178857109c6248435484ff09f224342538695021e04540898e691d4e131407988bb01de062c3cd8e091c6e38bca8087c90352250c2f592cf128d15c6160805d00b6016474290a107d215c485444e391b202e4160820300ba016427281151da10b06101854300ba016c16087ad10fe1aac18388b505d625342f586010c0e182434a827d128e250c46c91b70b0e248435083d309c61c243ea907d12a11eb616082c7017223642ffc50501fa2482160cd71013a025c02d80590582182446c84a3017215c48778e9107da046c87190471fa515c604e80970c12128c46c8601128e181c00e800d10420f4c1e584ff12410b06101809d00ba016c02c88b510fe15c442e830d040a06a40e1895112861a7c2ff82f7058222e471795010d52251c4a6865f1242161c7fa90f509c24d722ffc05b21a243242e39099128d15c614e85ff0ae202e428588d88ae3217400c800d121a03cc06d85708bff0bc417a91e310fd15c6101854300ba016c02c8fdb1cc63f4c1f485c711b2251c35385fb0bca17fca8089430b0a1654a1d863f0ae22524490830709c221fc3d6825f0fc253d22fdc58d00ba17ea2ffc05d0bfe178a19ac1a306694e5e19d939698e714cc63948a18c6622827f1c5331fc5532619994c8a5b70304082495792ae02e2232c33d25b5118e23286c508c554ee029930901dd54e60ba8720aa6f01140345535867e06ec15a5533867e1b2aa98c053078d54be05893c0a6374cd498d83188e4312ac06c84c50e424cd2a96c21f04a55276036806b293954ae035807108d154a608082eaaa4f346c6a485451a715496343868901a5005e19b806d00de374c00b55238142023a9b6d36d04355486349868505d154662ee8696aa2b0cf40c08e02aa27155c2c1550f86ae0ba2a86c4af09664ceaa85c17102da030c9bf550580a603caa7fc295267553f6015812f296153ce25b8396a9d71abca7551ed868205c40b680df23d908b6108822c9d5322b47568ea91cdd4f169e28d6aa9e3158427c51ed80da00aa8c8c06d00de4bda7ced1ed232208a47ce549d812a5272a62c071298928961a6834b14493f8e0988fe28ffb1ff436554db8e6e149a8ccd2211f5208a48cc4db1807636c2a68c1970439532614582b68ffb1ff40b654c5871a00aaa56c3930851528608282eaa46b47dc76f83e323f124064809235294152961408f9aa8bb52bc29454398d3e1e1a480c28912010bb617682e496230d2c588543185d650b60668696a82f0f941f88f02a46b1abc91a540981be00aaa02c28d051e00aa9f4c29327d1500627a84ef0d2d4fbe25a914c94ef2a0453b854514e14fa614a802aa7b732c42068d26a76b03a415e534b8d5e12e414a8696a66712b42a59332962f0d2c1a68b168f0f0d341798786978b0d2c5e2532b88fe4aaa988c053078e03cc144838e97372e6c1a78b28978b2f0c2a58bc4a61f1aac90852a1818a031c34b52158c6a1ae436545fb8bf61a9c2f25211852a0b9a8efd37f02dd4536299852296330a0413f8b18a0370d3c3ae4fe3897a14927d2c48324ca311a7ccc63506861ae46f9c5390d9534c66458d238da63232682c6d3149d2ad600f8ab499f7111c3654a4999f61b5c3698a4899f72a4c36d8a4a99a331a4656c6d318d50a8e80d82a2992b439c74783e721c52fee5fd80fd164904861f1812098e704cc2944bfd829e53325bec4351b112d5610393b704010f0e1e1850903712b1625584a919f916c651982b487870f0c2d88b7c956b003c07994a88b6306e428185b08f4f) (ReplayFast.packedGroup 6 0x155610982430136198401081d70aaa25523a0c09b0cc2258c4b3888912be190c1a68f1a8ce3090c04d865d257915562e38926865719c419586d7112615544b488468aab0d24121896d00d601bc10892891f3e47bc3ac82290e82464ca3081c310d10cae4b486710bd60cac41688a904de0cac4358de9012a01ac007806f24322134179855503e601a4282889d01fa425485682271ecd155601086b70aaa1a9c0eb46718bd60cac4cb867111290cae037806d065e0cac34486930d8e1adc0f985b88ce3265c12188bf10de25a4417821111864fd4037867123dd265e035806f110a083431c833b04a125a6035806f28410d9e187888e8427084c29a836691fb1a246fd48799e8a16847a8483980e201b4343890310f10d9e04d807100da0d9c34386a911fa20e4495c563120714b429448fd86ce01c4343806d0a56008435381d700de1a244018845012a003c359888f11fa143403448fd812a007c00780210bd623f448186c50d8e18ec13d820103960adc034949d0a1603ba481c06b003e003c03780211ca61b2429d853f120607bc12881cb01de0ada481c09500d601bc495820091fb196448143678bd60d9c35b478785f20bd443743678bd638bc04d809500d6007c007806f00da07e40f9830d03ce092c03483671b6e1434285840307fa5524aa5816710ae1e1c4cb89668f0f01c4035846300de17ac7c788fd2732403c8138f570f0e4132481ce9f12d223f647e85ed120525a60388ea312e2253c4b492a5127d3a8e2f6895d8da6257274fc9630da6259a729c07100d6119c20193f08427084c29ac5eb1169084e1098535124e171c4b385c70da6258a4cbc6d71179249e04d865f0042075c0388ed300da01bc763849d1db6170c4af862f0d26200c1308ecc8e6f4d847434553813601c40379428893b3b1c3068eda842701bc0368213093a1a243568802893b17ac1b38213093a0b6ca808358893b01bc24e436781360d9a24ec06d03aa200a1e6c4d90795084e29a806f124e37a410983cd0aa6098474343cd924e37a4109809b0046086c04a807100d6003c037806d10724ffc1308e531dce265c39b85630a62141424e83cd1d7a3ba24cbc06f00e23b9c0358e530046003c28683cb0aea3b8c2318efb1db920e604d93170ac1154e4938de9042601bc2a982611dd5154e038806f0aa6098477345538b8209849b987710f721c34272806f00da3a7c05e8513132e20e41a7855284271704038806f00da3c4c7518ee11d863a341098f169d8701c4789806b1cb2008c0078ec30a1a14241e585751df63c3c2318edd8872232a761c0711e2601ac72c809b0046086c04a800f00da1cdc2b085630a624ffc282849d079a3c5475ecefb086e232a109c0bd09ca144c9b993e30eda4dd410989e09257094c13d49278d4e518a447c8852a860832442c06f00da0cc4195483f80de01b419991f2907301bc0368e9f1d0e3bac367d3730d9e2782415ce531d7a08a476e4535910a17ac35386b72a0220ac03785351dc920ae00f830702063a44186806f1dca025403581e103b63bd41258ec3044620ac41f80fd0b4220e478e8503111e062c7594885910a24aa447c01f001e042c9a28e74910b56c400f95b5110a56c400f85ed11d20c1c081888f1d2203f42828930910b237c28283070206249cad98884ab6b17bc2f88958ab6703f474855b18bd61adc04d8021108a1aac33081d712ab3cc42e28ed0925725542f5892b11c617cc4b1492b812a007c282850d020a24ac74880fd11120c1c8d48f03031640660898eb28c6f18dc80c55af8c6e16daad6c027097604dc70d55ab882e155c291424380de01c412155a984a6029404655a7846a4ec2ad2c4750cbd568e05493b68f1306340e8444188821e242d44cdf8da6337aad0c13328a9559622480a72ac94d769ae85a2ab3f4c94501559da6de1d8a70cc4571c314a7673484372539566e21b8d88ab33040c01281d6ab2f14eca295595a38e434416492489c670c3c7195593a54200aaac8c0f71c35563e1a383149b57004c6d5558d8096024aac5c1bf0c7216e2ac4c4771b0d1b362f886ccab0f1fc422f863927cd56161e685070791560e2b5817aab031b14363816caaff1aec29786caaafb1b143648250aa47010ca91557b809a486a94ac34f050a0c527bed2951efa051c88555798186031c29252a78a7a137294bc2ff1bd54a560a48f7ca3cf49042e391baa3cb0adc3618696974330ec5d0834f16611e1e11384390f0d476e18181d50401443e1ce85a29f1f3e3c8f292950b9a4a9a7c7cf8f23b6170c8f34f8f8b8e171494b4f819f02051c0a18f8e9f033e040a4910e9fdb3fb47a9482790521b4c4134db78cba36dc32f55779fd605147fd4fed9ffa05147f64f7d9f16050c7be472f807208a43978d72aaeb0094076557380460f22ab8d2a101d955be19e816caadb0c8c0d8556b8a2204e2ab4c5b31485559e0d18216aacb11b424f4beba6d62faaab1c3e71fa5558609b955b8022556a18bc285062d3f16510831914793f0e08c8fc49ccb3f0c0888e649f8b05cc4568fc51d51557e7a5955d84ae3d22aadc0270791555e01480272aad556612e8f5caaaf0a6c1c75555a056097482255538216044c7a651cda39a46fc1649240a39b0b1c16291cca5b3012496c55518ed21c1aaa7c6091ba927464e885f31419)))) (q (q (ReplayFast.packedGroup 6 0x96412f8f4b27b23d22588c38f26bd0b667a682d91e7d28e602c80a90aee37e47a98f571472101c7ad821325c625a251ccd7b1ea215dc7a980a91bf23d5c9db8f45132e28e2525c0c9166528fe1f28a399eb626660fe8f4b04b2266251bc3d70b8e3d6a49ecf4b127a289612c8f46927b24f47a5803300c61bcc9b78a250b82235c7ae847708ea3d647aa8e6909ca3cfcacc8a2785be096c7a74a259b663d5423a9558943302a49c78e47127a38424f1c0331c2926d60838f3e933307ac7a34997870e24f4109896910f23d2c339899708ea3d544378f931f8d265e0548059013d21e66bd8f51070e24f40f788791ee6078c7a349699af63d441c38f5d04ba19947a581ef124d2556339848a927b0f9c1ef8e47126b35ec7a849278b863d4443c83e1268251e42fa492186460d5a46bc25d1e950f6e2e6838707b5234e18e88c78686085a461c5d727f522fe15a933100a203ba45ec9d91952325c6059539177122de7be9426916740348118223205922be5d08bef06922e3a456cb89186a0d245f448ab91562cbc1a78b9e91570d341a58b1a91472e841a6834b1639227644e8a2714720d3c525489d944a28dc1a48a3e913306541044895912a089c1118f66912b3d8411290948a6b14d480f8f490452401a29ac5352abd224e449897901b625ca449c0d701b22862447c53f08c12226968811d022a420a442c04b01e91b8e21a886f0c1a1b8c3c6487380a603d2437c435090d21ae1c683ca8dc30bc4370875c90b7278c06d89988a2f036c06c899c895712ac7d185168abb15842ae809e90a7033c09b484f815a54da426c34d1621212e5af8bcd0692304a420cbd516da0d2460d483b915a3aa47e18e67021e3a0a41cc3e707be3c92417d26d21fa044c8c14829802600a41e5480781d2201a407d321054d202e0ea8206900f0d0429e94a88fcb12ac06c84c48f0f01ac036853d2add1d66815825720411d06035806f0fed157635d809b00e201b4a6d4535844e089480443c786624642165c63b2581084e29a8741059620fc01081d70aaa0d4c109889510d6228c18688ab0f0e0cb617b91e684270b2c2aa87410426017c1e3832d1179155641f880f04190f1e3a082cb0426017c1ae83c7065b20fc1a9802103ae026c038806f00da17ac18682050aba06ec3ac86b70d52211441c85650cc23e3c19692830a26155441d43c7859620fc1ae83530e8200840eb821300be17ac444830d069208141e381bb108208444af88450d6d1d0616585eb061a42622aec55d27ea21ba2aec7870692224a1e3c06b00de3e7c017807100de482470a920685970b2c1094313a2ae044486242cd8d4a03f4a6342cb8bd60b341658535062615741e383371bed157600f8103012a003c03680ed030a017c3f2810d022e4192189c55d003e14d408182cb0bd60b3404a800f00da0d4c40380ed030a1d041898787021a41ba189c00f003e03b443488ab062620a23a0c06d0e8209847f448078bd60b3429a83530aba007c08182cb00d6003c03683c702ce03cc27f86d71156224c49a834901fa41ba2aec01f0a6a040c16585eb059a017c035800f00da201c1e38df702ce0cdc06a855d01e5201e4278095003e003c03680ed030a202c06b87e59cca3f7a3c3c34b069a21aa3acd1290b8e445a165c5eb059a01ac00f800f00da0b2c1e38df702ce0cdc06a80f3116a13fc2ae87590dae224c434893511560a141a483190d4a03f49f647598f0e0bdc425455d909e21bc44a88c70f0e0a0418c87e50d3e0d3c16784ff01fa22da1e3c5eb059a22d4011800f012a062c00b85030a12388c28687bf078e0d9c44c8873115e214c46788d305ee446a1b3c5eb07d2427a165c5eb059a02540c282ca859b01bc03691a91c5e0d9c34488028597026c04a82cb10ae0b3427f814c859b4ffc285855d00e2043408b8921210e421428987588597003c00f80ed00e201ac03682cb105626d41f4806b003e01b416688530a0a041442d88ad28260c1c07e884a859b17ac41783e900d6007c03682cd115e14142858105116e22cc456941309ca3e24183886e859b01ac01082f902ea3d0c7fb802f060e38542e085c703ae3fc2165c00f003e03b42f58805105e202c45a82f9003e040c403874104fe0a9439e874905960d3441442cb859a2134088825f05952136038806b1ffa3d0c8868ffe859b1a8c16682cf0b8e4a62417c01f23520c3c08188ac8eb30fa446b474180de3fcc0888fc88bbf50747f0458d9f0a44140a38fee86270254037806d028205d406b81851fbe3fcc1898ff88abb026c9ff850909fe1572109c5350425155644f821112790cb619685c50b8646aa196d2170b8e46ca195c5c71e61084e10985eb06560cb42c6958b0e8215542c68243013601bc03685df11091d062c687412b1608323a0c58d2b16155604a827a865b0254196832b04f617ac195832d00de01b41b3820d06d21d6497b432d842618e4195882f048601ac037806d0bd64e5cac58693065a0d4c2aa8741117920be2f5882f2b1607e434286b6905f07e404a85eb04f601bc036888f06d20834a6792f6865701bc03685eb06560d643ac8802905b3e447d6482b9f063fb23acc6891c5d177e40186890bbd19c641586711c9e088c72a4671844a089c75f432b84260cac4cb87590ce2155445e475984260cac12186710e82) (q (ReplayFast.packedGroup 6 0x79c0038f43146e09647a3892b83c2289c081487988ea2c723ffc1e102091df61ef87fe8e330674aae470f8e1e4f7216cc111023a0b62387c0af1e8604743be470d8b1e16f2367c6cf1e963d6c2388a250bb2197a367cf5b08e202cc36781fd1c8e180c25181fb1e9a160443c46cf9eb611c405981e51e8e37b46bf8401093e128c319876b04ca2c6c12f8f4f1ba23d2231fc63504a9184e05993c08bbb11dc9f045db8c46087a27bc51119b90cd67168f40863b187c16a42e38da6153a16ad383085614c429242778b9a3d4a0f0c0251afe09dc18e8f5d03c2075c16a8f3f0196033427b42d5803e0064171831d1eba009413b81e103ae195c04f85d91eb617047a980b705aa176c19a8e4707d203f408a811107b23d347a18b0503b61bf450c8f44866b001c0f383348bb74d5407f8f5909be158c2bb8f430222554c0f38e4685ab007c00c82e3063a3d74012827703c2075c32b809f0bb23d6c2e08f53004e0044387870d160a1be416a83e507ae1e141ec800507160e1c7ac84df00c63d547a885650ac6391c30b851d0a3e54fcac281dd286d0b567ab938f015a3d0c0888e4683c309dc0f08f4b04b63d3c16f82d51e7e3d3408a8e47000e0cd6aa98f4283c307640f081e303ca3d147238f5b1cce1c647ab431d84ee009431f826904ba3d3c7a583351eaa0c747a981d703b2170472a81e51e8a391c4f18f5a866b09747a582631e9209a47a7863f1ea60b8c13b801f004a0cd40eb81d91caa07947a28e471eb63db438c83591c5a54947ab8279087e376a19ac25d1e9609a47a78277063b0b7c16a8f3f1e9a078c08a8e4685c709dc00c801f05c63d74131825d1e923d2c22e82311e8a079413a81e31eb6027c72387191cca3d5a188c33501fd0b8e13b80b7004a0c74238847708ea3d5c7a98f591eaa0c440eb82bf0bb60b8c79f84e526aa0cd69778e6885c7009413b831103ae35fc06480cd05c60b7c7a783351471176e1f38a3f1c8d0c4618e8f5308ea3d541c584771eb211c47ab8277016e009c0088019003e35fc2e085d91eb60f941eb876d26ea176c188829713c213dc0688f408bb70c742e084751eaa11dc7ac8f5304ee02dc012821f1e9209847a7835b27420afc7028f3e863b09dc00c801f004a027c18e821f1e92095c7a5865b0bba184a18ec01f003209dc01380111afe0a5c18e865b09ef176ca8c431d804e0c4405b80cd097a034425c8f3f27063d047aa86610b823d4c36785651eb109de7a382671eba0c7432e8f4704be3d241328f4f04ee0c8c013801f0032004414b831d04ce3d740128d7f0c4236547ac892b097248dc27b80d2925724ac25e85649b2b3d1c12f8f4904ce3d743118f550c1609947a7827706463d0418880b70a26278438f878308260e2c7a942779e8e09647a5801f063a09947a78019013e097c7a48025042e09dc1ab431d9e8e097c7a482591e9609947a782671eba00946bf831d06b64d5c1ab821f052a3d0c1b6862128620b8451bd5531e7d0c761338f5d08ea3d547a9838b08ee3d6400c85e71eae097c7a482591e9609947a780b7004e004400f8311052e0c8c18e8f410a26278438d871f27121e0c209860b11fe3d140c686e50066391c0fe8a3f146d179e1338f5d08e22c6a1bcc5431afe0de416b93ad1e82042405b80cb0972137c27a8f530d2e0f9c2f38f551cd21db49ba8d9513c1179e9d6802705ae04241bc85e71e963a7c7ae826703c23d1a74fc4750c3e4f5a2f3c25d04ae3d742f38f489ccf3d340f28f5b042639949ee80af10f1399621f8f529cc307947ad4e5583fa078c2f14db79b6e394e0f28f469b6f17042e68db69c9f09947a74a3984c23d224cbc6db17b125a60cb8231043124f61ef8dca926b1b5c2a749278346087a3c2c4e507b11df60f08f4c8e33084c05993dd08e211b47a98f5d1eaa170c0f18e4703b2278c7a2465587d2171c730461383b23d122fac0af1bb510fe01983f100c61bf43c986fb0f761bcc3be936f0e323d7433285c32682122c24385f505a636cc1c38f55087e11cc3c28f590fb2152432a82630c251c6601983f100c61bf43c984771eb219bc38c41e983d607a40f281df0bb2391c7a68f451ea6197c49e8879823a3d0a437c3890821001e6bd80071ea625a47ad81dd1e8a24d47ab81e31e96084c02c8f51070e249a003cf531af63d444cb8f4712d23d6c10980a900b2171c1f0838707ae4e243c780071e7e376ca9784751eae3d5443c8f4b03f319cc43740079e8e25a47ad85c71af63d441f0838714723d641eb877326a21dc43868007058e3d340fc9030800f07440039354932f3d741338f4692d325a47a381fd206125a672780a900b207740f58f451eb6084c04f8f5312d211c47ab8935932e24d24b4c96925ce3d5a2fcd4790bf1393e02c800f008e01247a28f5103c607ac7a58f5b1ea60e1c4cb8f57124f54bc7ae8667124d38462e38f528bbb026404a85dd1c8e2c7470845dd8bba384612b8f4a8bbb02bc7a180b31eae00cc2e08d7f1ea60b4c26f826104c63d3c7ae85db0bba38440888f3e9c230b7c0838dfb819650b2399c73300c536de6e08f5c99530db41ac4c978222040c79f49b589be13944da4ba1a6de2e8416f82d51e7e2ee608a8f4c974335e47a985c10bb20f641f48f5a9257188c4958564973f3d340ed8f44963b0164055809e9637) (ReplayFast.packedGroup 6 0x4cc2b286af0d7a0a446d48697192e32a41ab813308ee13b42b24ca982da55bc74e4c978a6614e49dc4c7388ee4b8c6d3806d1ba655bc8338533277126fe06b80db137d2ee6387859d262a004c07642a385020a8a261c33909852e8679084371e3d2e7e7b890e4963b014c9f983ca963701cc44a9093045242b2582c073044a3e7231bc013004a03ba2f2c025005252ec31b83ca8bc7014c6e141e78a1a1a9c022860100d21adc0f385e50b2a4d342f14ae38c0222d242dc85b01b2035c5714abd8146024251fc0a91b4d28e68958f87044e44ca51bc349069e301a373c18f0dce375a3b7c3e30edd1dfe3bf81ac944f05b4025816a944b0144026816e8edf1dbc734475b842252ca308c0c727a90c56308875b0629286631a92f48273030c09c49e38146012c04649e19a1226d636c8d1c9333035c17a811f29ca50523bac7751a4d0c06180933085571adc155869692572c5c59547ff98fa1ffc6a548fd91fa24367d29265195523f663687ff1a49235e31a827a8fff120c23f86d319611f6e01482168f7300ec0a2937b025508be11785a48f13390c2dd47839a5e34a469547338742168a398c3bf10291cb619c920f00a24a4a38ec33f03764a5a17ec3390512483c17e8abd06f51c662358467071a4e0a387c027002a03b2384c70901b2036c4cd470993ca035c572470581b2036c4ca46fb8d8e0dea375c6eb1fae433408d8e948dd71bac73c8115207d1bae087810d1e0d1b3e2a28d1c8d0333e42a48d208caf3494a7c8d3a8cab0cc41be45e78d920df22eec29129fd174e48685cf8b9e422c08a8eb68b9f04740898e968b974bcc2b14551a8a2162c2e9454da2063cf4086906289fb0cf488f44e1a35251bc21fc1e506f5104e6828a5086f318ec24f43358d724f1c6dc431181664b4a16cc0dd2226132a14fc6bb0a6254ca13bc211252909c685194af18e5092620f8de2846700ac95a83b1254d08c6053808a83f71a4c34282e683db41b40a28f6883d310dc289812b0e3e1c743c18705081e001403c41e186724a4a05fc6590cbe11d4316400783c23cfc0038e47017e04447a140bf817e02bc7a5825b1e9e095c7a4825d1eba09647a381e11e7e001c7238f5303d21bcc5d084df09ca17747ac41e9817e001c72380af1e963d4c12c8f4703c23cfc50c8115173d078e2b5855083c302fc0f180af1e86001c72381e1192e02fc0f180af1e8607a47a3800705b2391a0f4c0bf03c602bc7a180b31eae1ffc0038e4709e63d6408e82651e9a0de47a741e39e9628944958f4a83a300d41f68062817f02fc51281d11eae017405f81e30d9e55620f1c0bf0426027c238955883a3017405f80071c8e07447ad821307e2027c0f18f5304ba3d7438c847708ea075c7ac8f55057e07a45138f3e83d313941888e6900022c1437e81ac83c73d6c7a985c1000e391c1f880bf0ce609747ae847708ea195c7ac8f551b661dcc9c486eb0f1e25545ec85671e86062c1ae825704e23d24110845c83a302fc13588d703d23d7205fc0bf1e95063624f824927f902fe0f18f5b1ca6078c05f86cf066902fe0c68f53000e391c7ab83e703a23d240378da727ba3d1c05f82651e9e0db41b888c883a3078c7ad825f1ca502fe05f81e31eb6001c7238da704f6016c0fd82311e7e3d347a282c70bcd06367a980bf03c63d6c0f881e51e8a3d1c0c68334835b0f9c031418d800e391c01981e10d9e11dc7ab8f5905a60f9c4da82bf0bcd02fe0f18f5b000e391c0f68f4703f607c47a68f45006609dc7a985cd0b9e172c0e88f5d0d9e09ec7ab822107ce36dc0c680631eb21bcc37a936f0ec21cb40d6829f046611d47aa838b1cd213f427084e50e121a043ed80bf04be104a119c5cd1eba17046bf865b0c6a097c36582331e9109de13b81d183c607b47a380071c8e3d6c0fd8f4d04ca04740e88f4e84ef1b2436280071c8e078c7ad81f11e8a00cc0fd8f4d03da3d1c21f82771eae09ec110825304163d4c2e685cf0b960f9c6db8f5d00c606347ac84750de61bd47aa936f0ec21cb41c58e69035a13f427084e5053e1c2434087db017e104ea7a8513082510fe7a9843f1eae1b2436280071c8e078c7ad81f11e8a00cc0f68f470b8217341f38db71eba018c7ac827b0de6094c9b78da71ad2016c7aa8f3f09ca39a221fc1ed1e8e078c13b418d831a00cc03181af0e621bea13bc6cf04ee3d720f6ce6103c7001c723821303c607b47a3805d0e1e07647a28f530b863d74309843e83db38440f1c1e300b6017479f8f470a9a07b444382c9058e3d3c6548f4c83db078c0038e471ea60fa402e8f4700b63cfc15f85e71e8a07b45dc454d800e391c0f18f5307d201747a3805b0bd623f42a682bf0d5a0bac0f68f450bcf1e2401987328a9b078c0038e4700b63cfc5dc81e3195201747278f4683c7084c0038e4703c63d1c38781d91e8a3d4c0038e47006638547aa846d087f10fc7ab41e383c60cd61338f5c83c7084c0038e470c263d5c04f84751ea63d546d9877326a238540198f4503b23d1c0038e4703c2099432a8f4f057e325c1ac81d186e23d0a003c9e11e9607bc7a281e31e8e06344cc8f5b0426001c7a1805903c22c742f3826704ca097c7ab8f5d1e9e3d2443c84771c223d4c7aa8f5907ca0e2c2b583d70ee21dcc3dc935103a20afc4da854d0a260cd24f0c2591e8e))) (q (ReplayFast.packedGroup 6 0x76460801d20e61aac02d805d06ee478c175827d065a182436d88e6865b17ac05c909f0a0614243038601065a0be4430432d81720be442c885f10aa0b0e25486a10b0e0e7c9ae42038da6223204ec58707a6168c95d907c803b0b0c10186070c020cb43768871110e0274281850910f60f4c00e409d90e2027404b84a31fca062c834401d90e2220c02d8059003a00341e58877073e3c7408a90e28ddb0cb417b88c08bf7142427f8874865b230416186db29dd0bce6b88019001a03bc45d8df285871824101c8c1012e017402d805906b20b0c28685050582080c376818b02f20bdc3078313059241fa161c3591182017402d82f301720cb41618fe10bf60fa48e690d68bf7017402d80591d9a0b1c74642c38172017402d805920ca0b141618e8507d24282196c8c106b20bcc05c832d11063b84436884885e70cb402e887111d623741a685fb1fc223848f382f31dc22142196c05d1e5e21c4475834d1fc21adc353832d11c13cbe05c86b70d4e1aa479782f7110d3cbe05c805b00b217bc851906510f60f4c87981151e5d428e7f0928507a621ea84fc05b10ea4256a6982029d073a0c1f19084a127222474788c582263ac2460c8c10da62312837d4710b5141b62c384aca0cb0d1c02e805b2b2a0b1416190a89fc3017402d95951fc2474a755c39f1d553ce628289258a1a21d241cc5870bda168a3f0c8391e721f8494d4839924a20e47975063a0c62e942408baea0c711f42418bbe9eef1a142dd4af3886e38e2501d16321a20444785463f8fd214fc363846a8bbf092c7ad863f222116362c685de93d727dc4f5854b140516362c6814902863dda575d4b715d62bca116c739045940c61118f94a04f10ec01d83df070e1df4ace83a6a03f43fc13190b4a01f403c91d826323e1403e12b825d242d147628e84732959402695a84dc8ecb1db43b283a89ee33dc41b0836321713dc6862836521753dbe35d86971ed312f425d802a973f3dc45cf8f6f087643da0f6d07f20da432c7b490cf03da07a2803c6d71a393ffe336848a9fe70cec1c14ff1a31245fc2e69140866b0cd410d4fef9ac621cc2de4fed8c0e22d2738c5750935385e70b8eff021e39c270bc10d022a40da64ccfcf218a046c7464c4ba4ce351a43fc47510fd07e61f581f88e6b24f470b873495ff01bc97149cb8642214a4ddcc4b19320e7c659442d885a272c4dd4aeb95fe152c57547c78f8e35027f4c5470a8a31aa7f0c2c721bd3f7e02c80452b253f262cc84270c5d3ede2128fb69f8f1a4430d85289f87026c21285270a524b8c348862e9f6f14b42ab85269f4b096c9224fa3856e0a3c0814f9f84ae47f27cdd1c304b2489a7c9c33f03760af27c8c0b3094538367258e0d1cd11cce17f9338895b0e84a3887328327119c0c98460881b12b4093840c929b4c2c4a683f29f1317bc2c3910e9f0f12b42a28f9a834f166c0d344c99c8613227c2c39f28e51c6636486c70e313e0e4268bb09efb003cab94f7380d6092a28bc51713ce035c5734f6d803e03b2216c9cb08593d760d981bd00551b9e1c386e693973d744e5834f13413d9e1ee80629ecb444c3f64f61a1a2425c2d090c69ebb0d2c1a489b29eb7140c19d8c2c9eb33d648a8866723093d66339866522a93d5e2818c2c9eab4914910866d24953d4e429931d026d3d461cf82d89e9f181cac54f4da06e455c08590c49e970794888824a9e93556c7a04f4784ca09848d348ad89e636ec95c48ab915622b27a1c6891e853d1606581069e871a3c34a89269e8304dc29444e7895a152c2734be599f22f9241cc3e510713cfe20d95ac9c670cec71943c38b3e0f0a437c43510dd3cc60598db694331ae450c4a3f80b228fa14fc63b053d21e603888789e4b02cc13d4a9f8a762a7a790d37127893c4e29695aa9deb00bc0314eeb88da458200bc023002d24b629b892c9c7f14bc71f49e382b6278a774c403109d3b9e0a781389bc318c46f04ee18c0e486270cc0a71c313b7698493109d870cdca7e4ebf852a50c23fdc0110ff5005e007801698db14cca344c6198c231dc2a48c6c9d7b0cc4a584ea980a24cba463c337118d3a8e027838d089e0f2274fc3690d953a76311930286ef1a1c1bb4e95a1da496a733d507255d2f960dc863b17c9399619e827902fa0e0a730c47d1cab443c1ce947a9ca7390c4b54b0d83aa50ca585cb0b0da62c3271ec63b1c791de6a60839b0f361de49554e4fa64e13aa723c3a11c86510a3c4c1b70f11390e9fc879a9c2b161c2f785d09c2318e419d82732899381606e814a9bdb0f141e5804f25bd34ae2d294231a55375e69d8127142937469018fb7044a48b2189c3131dfd36e68b290d302223c326dbc47109450bb617681029143107cac884bd01de014c02588a0963b197c3134b1b89b22c721e6c0530799225658d88951ec936a6057818a9b2b05dc07e89989aff014c26c930901e534ae14082a69a53515c7fa4d278c0e46a2307d135213a04447654499868248ca206c40d0932183a480c289120133e63198be48e1b18c43864cab896a4462654c03b074a554403c47c583561f1439f949b0b493276a8f8c5d073a327264bc279070531ce07384d921f11b7e36f95011b811b7e64b8ca908ee0d641ab8337026604bc0b88565277231cc00684fb0dbe03ca639cc7306b211dc64b8ca906ae) (q (ReplayFast.packedGroup 6 0x1bb415b83bb075e2ea2606cc0d06922f028ecd1e7038206d48ec51e78682382415e80e5175147661a0885117520ada8e9c35905160ccc9769303064d0aee14682ba9e570374a2c4f1d8c76364277dccdd0b05375e6eb8bf4876b0ed4146909e86cf0d9c77d8f1d07d63caa8e7d4171e0e0fa492d51b39baa08228d7cd2f0a8a34428d5c70928b141a61409068a3270e6c65b517b8dae30ca8b2c39b197145860c081b8a2af026413d5151a43656028a0c397174544ee95080eea26701340288170a25b14e4986512b84e6016a492c6d3191124060e281b700551c4e9bf95050b7512869ef8713094116464928591120144a62a28d44a23f4c549504f5f9ebe003288bd3152695169e9e685a6a22714b4365510f8022023a886c7c71a3d441640d847321d943fe5dc9570944f289c047956ea1f338dc31550f78d66558440d50ed895e14bc7a0cf41018614a2872c2d705d5432e0278170a16b1aec2578696a15b011426e50a99276102241ec83d08110b5e14482d7020a030415b509f81d6427a851d0cd02223c1a83ec4af20f94286aa6816aa13f038c015509584f20e02846c3510ca941fe2ab85231e263a042108425288941f635d94931b1941ce75f94a0a0d312a406e880ea0cb060c64b506185160cc497e830903824c14a6480c301dd406614583092a694026213862698c731842a3854b18c53f9636a8c7a9f070c247c94b978da62ec251bc53711f521364268b25109a28dc5cb484d9f060d244268b3e9fc3068c10e4fc382ea26627d7c2f905ee2a5a7b7c0d30e6200aa230c53b0d2e537426784609ed302640c24e5f809e4bfa5cfc8750c5d1bbe5cf86ef022a39767b48e5d086e10d47d54e5da49e10ec7d746ef8dde397c21a843b1cb93da67d89263087249427aec257234d3ce699d816e9e5f4cecab74ef381d25322761c38f00193af60d582a281130d0c0444ea9840a080474dc0ab00d13a3e6bd8dd51c053a16a5e800c857718dc15d4e5b84f2027a729c0a501210036006900895ff003457f4e3d801a3dba71dc00d1ed138860068ea89bf700347ae4ded801a3af26e0c00d1f8531ce0068c728bcb00342f24611801a1842488c00d122128760068a1c962300345884613801a184a119c00d04651576006855c9b4f0034a974da1801a56226c3c00d1d8535c600694c4977b00348f64901801a24025d4c00d28091ec600687b0974700349f44495801a1252519c00d14650a5e006829697430034a584b1f801a3bca4cfc00d1b4d25be00693b292cb00346c3495b801a38824abc00d1c75250e0068da092670034971492f801a267a492c00d2585027e006809e89230034248402b801a00aa48dc00d2569245e825904f09ca3f423efc7df0fa123ee31d953291d738f467c83c28fd7502c3f548e7835634aa470c211062923760d8852691ab1b6463147e5867a14fca294317824e1f9489d831691a309f497d48c98db22ea2116c22d2831094e184833904e606ec46440898c76022412948cd84224ab2116c22d0f9923267c9820911834e941c148bb98ba1b6c5fc489199021b6c5ff44a59bda12922cac249064654fa124c633083e092431585951b8122360d58b1e910f14c420f82492ada149a441c00d1ed25034015487b90ea1a5a43bc299051603b243ac00d177916c600685b090e314c45d1486d87422fe2433c5310c66242a3c4c00d0f11218e0a7818490b3139439a4851801a0394a0448499d6204640898e7325b63a3a406cdfb02091bbe5d08e5a8d9b0f8c8ec43a58b161b32179ce99023a4232160c1131d35080e80c8e90832304540898eb881730e1c1d2409786e20b9202ec6330a6e465202dc33d2735016689691a10ad6467a006cf39001a0b0436c86d512dd00761f1917a80330844377400d8172025c178801d1ae2017402d8059003200340c8820320e60b9428480f310c621b441d80db0b0215f41b586eb0d96418447d4203840622420c8c1910172007428182f3101a5404770850912ad203600e86d32a023b844b2895b0be2073c284891a85e724bc3698932850f12a4a8841cf873e161c72941918172025c17a8097003a5404281805b00b200640068859039e03f47488509023603cc7e940b991d61b4c47340978172025c281850523e9025e79c8849119a02e446884a910ce007402e805b00b20064006809720e621c407e86a5213a4324745850f101a035407782f3258e13f48308795068e431c3a48191070e00d4a08828709c5203605c801d00b623247e6818101b2203204bc8cd0172234400e809700b6006400680f3295621d446480db0302208c4284867861e0072431c8630da6219a436c9170da6246a424c50b017214248fa46b38a5e473a168c0bd05a11406288842885a31444095401d918200742808925003b007418682d08bf71a5426e42d190da007417880b911c2007417894ab0172230402d8019001a1ad435988b50bf621c446680f304fe212406d873d0e8a1d243ce87ed11aa0b4407e88d10a0612d484a42d18d46016c8d782d090db007417880b91182180443688b5061a21c4a55827f0bf62334a0186dd11a2140c160486d91821b7428682c08a0314044a148618686022431d825490bf0d0c31c8df290ab17b42c393f890a33f3481d84e52081212606d91b88ddb03a41a092a70d2a0ada196c8891e01) (ReplayFast.packedGroup 6 0x30a43e086591226434c47080fd195923863698b3e85ff0bfc13b475b906a238432086431a2e03f45c747158da62d7a17fc30b18521f0419c95011dc2196417f86b704a61a2483082b5056e07040778027079a1c5447089b70eb617cc2f88d0a8eb749d43ad86411a1526de25480fd136d238686890c707c2432238ac65911c2331c2f994d924e90bfea8086591dc20c2c61487c1067217ac48390610e2a0bfc3ad86d31a210bfe77084a905fe26dea8887df8da62e2217fc4a90bd63b8407e86a51b5a434c35886410c860bfc6a847158616241c830950118521f0447087df16a2333c5e1834f050a1c523efc0fd0fbd238632c8d0d23f6434a3ecc47f1ca91d6e8a287c30fb223444f7897b0eb626da468c0d91abd0bfe2c4839f218e4d7413e82fe8e2b0c2ca80890719921c5453047df96b22c5451583a50fbe1d6a38ac58b0c82238213bc30b18521f0413b8c8f13a62cf46348c5d0ad2036407e90250f2a1e7c7e685430a961d2438a8c75023e14b40b99579098603bc1a3805111a2504213bcc291a2609dc4f980d92a023b8468a8d0f0bde357e1cf947111f109de614830b0f8209dc4d880fd2a02285432c8a0d0c9a434a13bcc291a2615a43ca93ab0f361f543e4830b067254047708d5f0bd61adc129868920c20ad40d4914f1aae2e1c542827717cd357e25494891aae353c34e946c9a273334679830b0f822d7407e95011a1b196491c90d299d318ec0944ce3a516323a66dc6412725195e6838d4b0a96195a665c6d918cd1b3ea7c86cf0cad322e3698c7c906320c41ef8f0098cf1b546474bc78daa355a532ca6519b600645e349c7938e322c6334c9b856a0adc02892d699171414285850d1852322c6a38a11172234646778d5f0a924092645c50d11e531fe93091c90b8e49d221ec39f087a25aa633c2cd138d0dce02983cd004e03ba166c373059a316e6a386d51abd313697993ba972703f48694b85a3521aac144920f06160ce417e81df21c92da622390751c7d2d6ea248e3f0b960e0a4f8c4d10d2d0dce16688f2838f0dcc0e3880990120af24a6d4711071241e19c82731f0640640dd91051b9d23ce36c941a8d3f241c64642cd8a06142461482cd172233bc68c8c8b250612a435280fd098a1e543d084eb07a654046ac42cd8616140c2848c290f823b8416683c50d3e2d6c62d91f519c6326c1ce90c68d3f0b342848c290616140c3e0830b1dc214241e285032a0225346268e1f0672196492b89130be6495495e857d0b024654928863d0cda09cc91142cdaa020c2c281850918521f041668b5b18b6332c8fa8ce907a64322166cee12a020c2c2818339059a38bc34492fd056e06a406a869f095231fa34fc4c50f361b4c3e48d551fea356a166d5010cb214dc770830b0a06142461487c10bd60b340b985810aee2e144f88d1b16d2319c6868d1301b21a7c323839f11e6161c93794650fa24d0a5c2c5eb172632d407e8b3b170a073c5c54cb5a1a6433433690b8972705cc0f892fd25da1a5495c42cd8a1230a4185850306720e0c1be81f1068e4bf415e827d01aa31fc25484c50da61e541668b928ef311fc3bc4c7f8da6346a4a6cd4d196a343463f92370be211fc1cd894ca57b31341c181fd06594ae650f8525256b1b4c836ca1317e61c8469c4c2986160ce490781e105121aac45f91a9018214624e3cc290a1a271a607c0d9180717b483649c7938e30a47708c03187a30c42f98509181e0e7c06c84cb0f361f2480e8c37255b1a9c1869446a54b4e7475c511d826200aa1ddca1f077521b61ce886c8dd31aec88e41af8dd206ba94dc27d29f54a6628f9386a3fb47f415b529582ea4862949c10d20854a26083883aa50703645085265870e1dfa91dd11f01dd38a671481fd1ad948de6a683d318fd048609084eaa467036406d898e824304842634a899ab209bc5445219939205e450051fd8d2a47f21d7c807075d23ae29f88ea90e31aec43844e78d3a139a1cac02107290c76348831c80bb1ae402e521785ea507a7e3c6c51f8d3d0e18f8f429e8b0b747a24a9f89622a7a639d38d00224dac36186c10d7a1aec02180451e712c162688c7289c30c1427045518c9a154245fc289117d1dfe1f3877e8edf00d43b745e584d62c121cac0130bc90c761ca831ca367028cac35143a6b6559a1d2c6a107494446025936693b7495492f83df24d920260298dce8f83371c083828f22850236184901904e6276c404808d22221f02648c39f073a2d0407e8c90a20b012c0228f4b03fd02361398f83061206ec19f81d501d620247a5808d01460e0a044c21f0111276e0dd89db22222026a9a81bb03fe37547a18808a1db43b421580f722092ece238849e8f8306ec8d988088d5b1a5425984b114660ae22f1c39f1681165e1cf839d17650bfe2f187c11b8507561a093b482030a2435682ff03aa0bac0808597146548262518462a40f117c7015203a13e28cc15e51fd851a427c3988ba8a3eb03f466551f386120ce434a84b3096216c28f8c1810a725454061956ea3df40640dc513384f622623b4c0c301e50ea6899823f847e4b92005c00b0ed20ea28f6c6431aa1340e13f8b20915f545c5bf4859a48a4904862923f1f52216492348a3914622ba44cc899040d1a0634085471a050ebe18483ae826b04d4a8143bb81ee0ada1d7c0e90682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31942a58c709d4f047408a908f04ce41e2101cec71d4e064442483e104053b1e44483e307de064492f4ea79e1640047814ea583e246a274ad50129093a26211809e9d0f46a4a808a38973f127c2388a1d01362e7a663c6ef198d2eb68df83e723852d1e05f8628855f3c8c1578f2c8bc7178c5a349618c5218ac0388874920f0ce418583828fe74e9415e475d86161adc34492fa8aff15fc3f9432b8b8a0caa366c96124be434493a93a924e10bce8c58f97044e469a166d22524460f8c77842c98dc21d7486782c92389094e12f826704ca482a107c20f04a60c2419c86b729c61a2483293b70569094e10783390612241a107c2cd0a1e094c107906106120ce435b91a91dc21a1c34482b5056e0704077802701860f2c3f081730afa15dc2c0852506ce3a247528b3b069e2eb20c8c19105e509de13b86cc859b0ce4743920f0a1e4bf414683092a0252140f2820f059a4bb472a82bd0d2a3a540b983710fce15f42bb85251d4a1b4c5c88d191a6e152c3704ea5a0da33c274ac3091d0e4bb490787e09d133a245088b9119de2fc418b8d369d134ad48f54e87867207c418481bb20c22e146344e6d804e00540774e6b9b9e0af272ccfa11f7618347df476b8ed61ec431e4e5586721f041448c9a98c71b4c59e46cd8d9a3b52630cc6318c23fa463e459398be320c628859318ed394636788c18da61b6463e46cd9d9e0f7c76843018a1e060c2be808b1e42254213bc27707da0f9c8ea42778d9a4772107c27705e20ce410786b70d120ad415b830103de2302180d5010602338c19c827705e2083c12986b70d120ad40da91a90cb241843e08a3903b2394408e8115211e42ac1b8826521c1338e4898ce2893b12747694e5186720bc435b8689056a53448d486590fc20dc4728825f04ce3bba728cedb04d23b3251cc1d7040d083e13b82f10672083c483c1f7057a01146e7420faa023b84180865904ee0bc419c8e55120e4184107811d022a04ec5c287c11ca20aec287876b0826521410e85810c7a116c0f28a389cab540477083010cb209dc1788339041e241c8308b85023a04543e08e55057a0aec28784131b9e521410e802d0096079472c8a399472099c8474e598ace04ec1b8857d1bfa18f42198d89214a099486d4e55920e2e148308e51867237ae0f88c68998f313c63ac6d318a1083ea8083010cb209dc17883390a1e241c8308c751bd60aec2099485043a07941078eef04ce3b1a63ac2f1120e418419c90650d623b84a8081f1038253446638b85021231d2180cee104ee0bc419c850f20ca0c048d486b704a61a2483082b5056e07049db80ef004e0f2c1b38dad8b021f861ad84c286cf0d9c3f048bf9e523cb4752838927010c06287827705e2241c830833906021604261838303e237ac1ad47378e6e044c1638ea68c8b3b8c793860d1e3d0c0619c827705e2143c83283012a6e143c1ae827705e20c0431b88bf0d620ce48328ee12a020a74663872d00a21f04a4281e50c8a1d4417d8dad1c52393608a8d13192938a61788e351c520f7c8e68e909c5332541628f0e9b5b0bc46d648c5918a3252322c33904ee0bc4a80850f060218dc77090650d62331c3968051290a07943e080150022003c2d8868f009600b44839061043a22fc2b38e29098619642be91950c7a10cc3228115192a0fb480f46458f1e1c0c71a86451c9339441328e589c6b3b541328f149c530ce413b82f12a02143c1808ee120ca1ac4663872d1b5b241c830835a9a270fb41f190ee8c8b01ec244820f0c8a3bba686ce4902263932663c9070672022c0778dcf051e031c98a81f10d2e32b6790837a860322fc287827705e2241c830833920ca3b8415b8301057a1a54347828f0aaa07c40e08a3307060dec045857d0aee04dc4a885250c7a118c20a8e34917f143c770827705e20ce466383cb004e03bc15e81f107061604287833904ee0bc46638ee10796009c07782bd03e222fc3e0890720c21f6c8328165195a31d663a810f1d0e095c7444cc982360454ab14cc780a6015415e4cad85e2046c08a95630dd531d673582571cd931a61ad837a98cf4aa490f860d254530a69db806901d60af25add1cf16b520c674a8831235a3c1a46ac4d9076247f217fc50905fe1424a808659170a15545a886cf1226235418587c121a60d6c26185cb24e62dee27292608d9f319c63d42ff8d9e0bfa5b4c6d91a112d6e785926d07ce497a367d5010cb22e142aa8b510d9d1d6e32186411a2d1b3e1858b850f82540419c835b09860dec36786b70d120ad415b95a309b21d6a367d50106160ce43674b51a3e60234770830b06721af414592ed29924c140e081b501c6135c26c813924061b2c31e8b690836148c2318eb501151b3e0f881fd057a136441a86d924cd195e367865685ff0bfc530cd070daa347217fc30b06720bfc2618a2b9b0a0dea17fc08d1dc254041858339145646a435b855505fe1a1c34186890d0a4bb4a649305036a135c26c909f02721b2c31e841b072d28aea808659061617ac3588a2b1c524e12515c08d1dc254041858339170a15548f982ff05164bb4a6493050d2e06d40f88b5b02710bfe9ac87c105fd27be36c8b7a93a71a4c1cb49b7a13e0ada17fc9b701fa42bc86483d305fd26de5908b8d146a0f4c10891f885ff4df454542778a1e540417f82770616) (ReplayFast.packedGroup 6 0x1aa427f86b701fe483c14482ba81ff0c2400d86a90d6e13fc07f833911aa20cc438829f127241843f0896518d123264648bae91ab0c242aa801b0d521adc27f833911aa0a2ca6492ed193618dc0e081f10c22241c97994f091ab0ce43f0835b14551c2e36c8be28a3301ac03880950136482207fc30900360ce407f920f05121abc163c4ff23520aee64d851881ff0aec184801b0d521adc27f849b09be0ce41ae829d1dc207c40dd81c103be0f141bd945f0f2e0d6c14594c920c244ec07780b701864bdc3128cc7106209dc26d82c705f61d3438580fe85770c2400d84ff06720af46e7800f05764bb474a82790986027a422c69f24e91fce04a81870705130e1ad92f309851e5e5db8fa28e6f1364a9d408d8e6e02341f183ed25011cde93d8f0f07ce49da376c8451d310c2e26d830b0ae6042c1e143a99056381c1f18f81000e0ea40a28fea893344f482683e320a90c2e086830b07510f0e4728e7887533fec1f18ffc8617045c0888fd107c63f4a180c02707950176ad187f280370174184801b06720c0415e405d8612006c02e833901ca4e9464b80688037017419c830b0752126428784fd003607843cb401b9dc201741d483390616126428786ed00b63a9402e83a906720c2c24c850f0dda0ab427e805b0a7e514c00d815511fe0d6a00dc05d07520ce418584990a1e1bb402d81d90f8214fca2984fd12d20ab4833818102da4ebc3d88a370b061b7c0f8909906b6006c1e1856508e6235434f87371b7123565ad873783222d446a6873717051bb618584fd241e271a24cc80711aa1bb21d4c05d061612641d48ee112dd0ea602d853903020ce415e83a92a2925be02e830b0932016c4b78ea5241d25be02e80e501be126428483c5061613f402d853920ce060419c8bad055a08fc3fe82410c7a21d461486b70d0e0d6c832894312de108c1cb4c2983e2016a5d6c30b09fa271e976835a8933017418583390a1e126437689c703aa3bcc6f54b8588aa449a02ec30900b929067738de6908b43f41f690ea811b3c441ef8f1480bb017419c808d185209e405483828ebb5534172408d9482023402e83390eba1adc4e381c1036a1a1c34288451d0e2e144444a4180ba2eb452045d98bb207fa5d6c33909b20af40f094c91bd52906046805d0672290490792fb057a155434a8693051a03ac4448e95170b09e474483969483017419c808d0d7206ec0e081b503e22e141da891b06f622242cc86b10d2e0a2c1ad49c786721adc34484d9056d1cde39b8115023a421c83d860d211d1b365d68eca89b732546898e48876b20fc106408d811a142402e42ff83221b348e3408d867201744e392fb051a0af4075808d241e4bb410688890d1e0bfc1da84db0762290217fc33900ba271c97d828d057a03ac046920f25da083444486930d1e1a543e084d70eba0bfc3658e292a023b8474a81e50c7a3cfc2af8dad04ee393413288c506e238d478883df1e1d23162b988c5022639267e58e909c53318c24d4b519a1a0caa4e3d501011a017419c82ff038607040da89c703e21adc8d486870d061a2434285550f822d4415b888909ae1b2c31e8f3f25d236b426c8c6306cd36b632c869f18c2338e79e81152205318e2238396938f0ce4483837b170a01740c3809516a20d6a4dbcc63167d0236046805c85ff01741ae82ff138d1a7e671869e91132ea44db420f8a7611a202ec339041e1ae4184805d11124bec15e86890d26011489d4c7184e60e0a444c05d06121c3619c830183de568c1c1405d80ba0c2419c8301241e0aec74a462d9eba46d2101c3c507960e3431980270b32080c31643018e1a017448381bb03820ce4184837b0602083c28781b51d0e1ac42bb8b850aaa419435c8c710c362222638c6b9013e11e430a8889a2761e5ea64835a8e1b017418483390a1e16041c142f38c6a4f92101c21701de532202ec3091caa083c19c827904e6080c90782bb10124bec97682bd0e1a1a54349828f042e373c025950103ae143c02e8dad06b6130c2be8823026e2d1c292879708263b3437786171112094c179488998e2045412990912136089c7b1479784ee20c47268c711c5209942f18f0e84073a942aa81f103b21e5c0e081c304f20c2472a820f0d720ce4a8086b729c61a1c344805d056e0f1407780c304060dc42be88230b02379c3658525013e0d9c76686ef0c2e2224638ce351c9210ec76782651e1d22261b3888918e13b3659c8c51174a3b1c80d4c7198e23a9e9398267238931c66328ec718e239c673885c50b8e4982738d1bf0b864722638d26d24aa10ec7da488986ce045444484750dde2ce476386e0911322248538267220522266328ec721ea22242e185c72155222687e90eb08763dd2101d50103820ce418481f10d6e1a2415b80ef0186070c10794e300ba0f142b38ea50aaa07643cb82791caa130c1ad809f25ee3edc1018367111211cc663488986ce174c63288891d8e1bbc6b48c7103220cae1958ed10b863b6a444c367111200d46868a030c1e31c42e38d6924b61bbc6c44d0d8322047408a90850b8e41e2101c1f10612538c19c86b70d120adc0e080ef0186083c752855504f2540402e809f1f6e070c1e281d90f2e39547388471143a080c2e98c651f1e31c475388491a1a10e4763cc51188e152c6224c719b7241c43074c659912)) (q (ReplayFast.packedGroup 6 0x1cb68b3811321ad1c3638692448e4312542ca870d07ca0fac93b470da1b6044c8b546f98c7a55fa370c84d06270c4c370811d02263a32370d081022a3aba322cbff17ee30044de8c05181e2fe2308c1011baa02ac00d433985162ea43ed83388bdb228c2f788aa8b2b49041f292448b2330cc23f8c0a8aab09eca4244c59eaa127408990bb04ba438224ed14b22de19b48b54495a1be45b40899248883b076461643db9dfa430c08a922c876b53a41cb43398d2609c45d44309893a195a17fc217168d07660ec850d003107861ad84fc83b30c2400c833903b2078415b42fd8b322584975865e83b300640ec829d8c1246a2138c41d1bc50906108864d0629076612081bb076a07040da829d07b612540ec8e3b04e1076612081bb076a06d414e8851092a06e42cc82ff06720ab40eb86bd0612076400c82fd1116241c1d7868702be053c4a883970c3a4bda261c35b0701125618481d91189108632091ec875f0ff41fd8206862f5174292429d853a0bfc12082ad03b2070407780c3048206d418480190672241c3048c6914724bcc51f92f685ff0c24409801885fb29041c041d98aaa09040dd81c104f20bf406f894303b206e443a8103013e0f6c1208019037606e421186bd03e207bc15681c306120ce440986b70d0e09c41cb92e907ee11e417f83af0c32252c18b43afa5ee053c18b42ff848206ec0dc86bd03e207bc156830906720bfc30c894b03210bfe97b814f032107662aa824105fa250c13c81f106121adc34381d90a661f8404f87e7084214a20ecc309048207c400c83db0d6e070c40987c103b24ba417f835b075e127416486d90da62e021d7c65705920eb65ca86d516fd0bfe184824103e2006417e83af07b61adc974868310264f0c2aa894303b207bc06a81c303760d6c2328019075a0bfc31e43ad8fca0eb432b94250db21b4c8be832b180632c21d6d1e904be487a17fc3ad092a102217ec2410aaa0bf451980c7067206d418481c1111207c40f781c3037600641ed82ff0b96157ca5a835b125e41842ca883c85ff0ce412081b5061207042aa82fd11120f6c51980c3018e06ec0e187fb04f207c40f7801905fe41846f38371013e130c212852a8987204c0c88317862e174c24ec49d096e17b4a1a91ae896f1a0469a85451a2d127619585ed22190cae3408d44862f195c2e941918322280a17fc309048207c419c81b50382155417e888907b61adc3428019102628cc06180c70376070c3fd81d903de03549e184c30cbe0c5c20482ff12750c5e32f93c303b207c40f793df05ff4d8c16a852b05fe0c5c0b9837122e6509425b8657158a3b5c26286e10f3e26c45b98b210e464cd218bc1d903e207bca5a83470ba60c5c1958d0d1ce10c5e3408bef19da2e3c69a8317141d0bfe17f8173093a12dea1286d927ee1b4cacf872117c5127632b8c6718b50f6e282801885fb09040e0802701de0a76285801884ef11c49ef424186124bec00c81e18d12222a080d3b700d2011415e40198612006200dc24b04aa18d4493401980321c3400d40ffa1d60f7c879401b80320ce415e93a50706006419c82bd008a3a6a00cc01b06720c2407f8019241e1cb4080818120ce14e402d81e10d7e1ff4052823f013e1ec42ac8e8083c3016c83381e101be0a249078339225a164412091d920ca53ac04f85990ab21dac7404101803203fc18481e1241e04048d481f1067232b40ad89068203006438e8019287600640f080d500361abc07f83092a7a0a24396920f057e0d7414e8dc3020201b4037806b00e2025404d84a308c646a4a8082fd03e2077c483815f12a218f4305807704ee23a446588e311be300c4674277906209dc17d874f0ea636f437c825f1f1a21bc771920d00c206b215ac633168d040600c872d0512006c35780ff061254f46e181e1241e0afc0a084df06ba0a748ec8101070a53ac4a2859923de534432c91a905fa07c40ef890705d605a40af814f12a213cc31e8433056a1a7c69883db05f61d343a9936f0df20f543088ef51f810f6e9308f0d24ae1dbc93442b58cb20d7414e82b505f60b3412c8824856b1d3c3a68dbd273e4dbc15a84b711aa127432283db117d235603080791cb20f8c80744b7896e184624e825f1ddd12de03080791f820f8c7df42b5882201da00cc0ff0612006400d90670672476483282b5004e12dc04f933f0206156494642b581fe0c2400c801b09f6419c19c91d920ca009c25b809f0206156474084f90f62287434283c529e5006600d830901fe00643478339056e21c415a861102b607c4656461183e2241a072c07100d61bbc46540198aaa006407f830923b206ec13980291d2900667708019076a03fc184801b0672239415b82b501be039446a81b910ea039419c86a9120e1a5c0a793070c21239614588d580320c24462c33918d1006600c8309003607c4438c6a90d6d20ce8c98ce480330c2407f8e090d120ce400d83b503aa4bb48f382bd0d6e09e4a8085eb051a085c349869501aa2edc04f84f908e611dc3178397073220cc6658c8b003120ce41986d910e21b4c6a0487191e6499c6af8a64906700645e391731abe509200ccd3f18962f8453f80191a8d0b1e418829f9c9a231207fc0ff0a06006a07fc30900360ce407f86830d1e0ad4163829e85770aec35b429f9faa03fe184801b0672) (q (ReplayFast.packedGroup 6 0x754770841d0a060ed443780d5003603a42f582bd004e12ec0838511070a0054014865906aa159c10e863d0866106c4818155029e0c4c0fe857b03ee1c34161833908a2103c3b0878b09123d54089849c88a3490c0899168867343648589081112a18347b88a4685870ce48b742bd857a4a6c16143b5883a3b8401381d5003614e41da8f93056e3ce43478df30c7a114422f87ea882b385c64c43bb88aa318a1dac01b083a0ed40ec83550a72140c02e92ad03aa3b84a9a80d501d238240d482bd17ae37cc31e8659004e041c01183130aee16044ab841508f10ed620e801b0a72140c02e802700524ab40ea81d9055a0ed4044933b26261552161c5b11156228c3a982c310990ed620e801b0d1e37cc349827d0d2a14e4281805d01d2035401381071dc207540ec92ad078a1f841dd863d076a056c2bb8221078a07641aa842d8cb2023442c869f21c2045478d4339a496044c3cb90e083ab07641aa92ad083a006c35c81d51c120adc0d481c301aa037c0748df30a0614343198107078a0af419c91d900da01c404a855302023f1c2d343398036075415b80e9083a143470481c30d7237cc31983c50b3210b420e85030a1a4ab400d81d51c1254d42cc81d90352070c15b80d501d21ae46f982bd0c660f1406f810703820d5429c83390d6e1ff434383970846125402e933b0aca2354046861b0c4249dc93f85c318c90176080805d109e3bea24ad0df2492125408a93a51e310ce62868633078a140c0fb83390b4f0c4c0ad85770b02188404686ef1d8d0ce635c86b112810af62d888ab109a0e7c2d341d580364ab4349855323b2005420e853903aa06ec0e188cf0672109c2868509078a20220eac88900364ab4349855323b20054147868904fa1ae420e853903b20af40ea80d51f323b846f9850d06721adc1e28809084e108c30e83bb112215ec080805d1df5224628683c51f3200541aa933b0aca235404688f50826056c46f861b9176186c44848dfa40a468c1138fb891ab16048a848cf855a06ec1478339118b4ceca5f48bf83ae3aa23fed2ad03b21ff2444c5030839214609985330976109c294484b8da6195a30cd4f71a95056635e8329064e056430c86ca8ffb185408087fc9083195c19586410da6549a25bc4b724724a3a120ccef19d633cc5e58a670b120902417d27f24ee481493c922f239618342e68a89186d02260dd80888fd71a544e943bb915616c445187530b0e12a435087ea86930eec1a4927707d64a021ddd28507764a1a138c5990fb609c22d3c8ab0b62228c3a984a90b0e169c2634621a1ba3c5c08a92468c2b026432f42fd8cb2188430a82fc90131a5434983970aa647623fec65f22ae22623fdc1f701191d4e3a988408eb700540148071128238f435c8d8e8ea724ac1a78b1717391d3e68e875b1a3512de67991fb19e10cae25b832a8e43109c1cb45d99e324a1c1f392848413176410446e1ab520932322c6d322f5186e64e839f074231d22d8c84b17360d2c1a68b148b2f075c102442d884e12ec1cb43cd842e378a00dc01b04eb143420e42038a5a516a0e3c6910aa6246a00dc01b020201943e08e6b0376006c08081d900ca1f040e38e6b03ba07dc0e180ad01320d6402e841d04064ab435b8689056e39b41e6827487770f7c93e434987ca0f8493d42758cbe09d442683490a6e514c34f916f2496044c87043498c8a0aae36d86d7191d09d639085ed114620bc4ed8ff1022603fa0e3c28b038e5322101c7fb0205006e00d828b03b2532497681c1083a14240e3c0ef0186533200dc41d03b2006c007801f012a06143a9850901dd006e3e081d906aa1074101953503763e4c0e386950d1e1a241468dcf1012035400a804b05563da42c085770afa1e5c3f3801b0d9623ec292827511ae4e0c28192ad03ae0d242d842ab9f260354a9a868f038e07641aa841d0a064ab46e38a370b2d080e3e081d906aa10741dd8f690b0215dc2be861b057a0adc0da81c303821a5434786890d260a3c09b852528fa1e5c95682ab03ae197c2f586e1040621441aa87fd085a22ac44592008dc34ab420e8503057a070c0ec83550dc2514c3a78851909a1a7c70b90e08e9f136c41881150e9b043c1e146e186aa1b844268ecd1c2e1bac7b5843b21a91b8626d8831021e0d2230dc3bb0f823b841b9863703b2107495681d71dc216041aa9349043615f430d945308c64b34a2481ff11320704358913a8c37076420e92ad0a0615f42c0835504361b2c2bb81d901aa2edc77083490c6e075c1aa934904364b3431e81ff1132070435880ef227655e430d85b18dde3b321a4c355069202321ddc41d07760adc147850325110eee3e08ee106e610742818dc703b20d54370841d10a214dca2992ad0a06371c3e081d906aa0b1c2ba849706263b846e381d9085a22ac3a685ed0ba61ac43a78011002a16c4445869511120eec292488b91a22292444c84b178a2e6a3a7cdcf01de022c15680c7262a1d3c34b4851883a4ab42818dc71dc203540ec87c106aa165e2cb885090df1aec889485186aa1b822cbc313069322ac45185ed107a161c2d18f89073e165c5a08349181120f63e5879d28ce48023fece170dd643146648e8c8fc30ed42c194ed072d1f06284841c8edf0f8c8ad47539bd220ea3a7c35517ae2fac6b28c1d028a10b23a6c5ed0321) (ReplayFast.packedGroup 6 0x106c70d914d02aa41d4a15401b836a0d0418681d900360a24399929701be3d5c0e144c583be22d224ac09500d1070e35581c18d6e077ca5041b5861a125419992ed036a0aec00d41b5838606d4186801b092a4bb419982ba836b0c3424a92ed038206d426294c883870c3424a8333051654d497684d303861be2269c49505160ccc18694c900364bb40da953506c2070415d84c5907e038c48d8875291a0d7a15ec69d0d36342a159c01b05120af417582b319351256444849484630a24998918d0d861b240da81c3038208c224ec6ab1dc20a2431b8e6d25c2167434b86c3252e0aee355828905751256186801b05ce0a240ec86ab25b6543a173c30d00360764144918d116a1aac0ef835705cd12260e982fe88a3114436d86dd1a7d0e5e1cb802a88a3309c36c8c32885b1a442cc83c909b90f6e5038be719ca54e4696420f9f0255dc00341ad8c5218ac2cc8428806700cc0d640eb81d6038c10743bba62a41ca1dbc4770b050ed63ae8328872f38ec390437392c201bc43a900900550af614482e703b24bb41ab420f8d921b0c363820f0b3a00ac34b84d32a5508c6356800d23ca4c5415e420f8d8e0ec44a0820f0462387215cc2891142107c15c81b5079a1a443429119228609220a5c17502950d968b28c8286c304e4a4a401d8ae6415c1f6801c86bf0c3400d434b9272107c58e433f86b20c9a19cc4550c790b568748e9707c643c202ec05d1e910b1643592de857b2c4415c428f8026165a13ac4d906e509060248068803709d400d41079e9a041c08c81131f9d041e7fc810f2101006e0ec801b01132ba436986db180d006e956841d03b2006c199833f06821b2436380890566070c0e087c104820f141e58027071a140c1b08355020e10549d883f908cd09060ec801b06664ab404481c30f821074281836106aa0af412081d900360ccc9568089038610743e0850306c20d5415e81090671090605693b68113107400d833f06821b1c770808904820ae4344828d051e142435b83c5058a4ec4024857b1ae24b7a162c01b066607649568ee1083a140c12082b90a120d841aa828f020e1052120c41d01123b8400d8341011b14241b94089883a140c77092ad03b2006c1998355067e0d0436486c30d8e0b1432c808d05720d2c34a8689051e0d8435b8fe10bd6041c1af93b103d607f404480a925e2160441181371ed20054235852505aa20bc12088bd07360ed2120c39f240102269d882b9051e041c1a583610cb20d541b280ad048202241da8f4d01b23f3c0898ff884830ae4147810706960d8413e83550482287c1cb43b58cb212dc92590e1021e41221cbc6591efe28741cb882e86cb041c1b08355026e3dfc26283b684830d54120888b076d0d7e04682b9051e1074281801b020e0ccc0ec92ad1dc21b241a5836106aa1052046c2c5083a140c00d8333067e0d0436486c70a1202349d88ee9274a0d7c1da408d83b2006c19992ad1dc21074281850906c20d54046858103b2006c1998355255a10742818ee10a120d841b242c5a55a006c199833f0d8e0b1415c8693051a0bfa044c9c5011226b21dbc9b1011227221cbc39f0da6279a162c41d0a063b8495681d900360ccc1aa833f06821b2436186c70a120d841628396876b4e94022858301de01a40638f4119b90b161da8ee9274a011441b93b101aa140c77081d908d60d2435885eb03fa44ec2c2870d098a0edc6a785911a1e0f4c16243b7993a20f42d143b5808a1854034439786aa140c1b0808d0b020d966e3831286c322ac45185ed0b62073c3a9435f88d6160c73694c2869717ec15c43398b020c4a17ec8ab073e16c2162d16724620d9492042c385860d3c1a68b9885872c4c1a58b26858301a40ff42bd8ff60d220e3c1c709b907562cc82fe83771b24363846b08d202b450e4159a87a11a2074c87505fa01bc4b0408985ee3d3202ed4a32a8e43da00dc41d0a1a022414581d92a6a474c044828b2992006c5db81d9083a2ff441f91d90a722144074888900ba0d6418940e980360224a6480df25da070441f887523b22144145841d03863bcc35e8347064e22246f98cf902b218741e280e90d6e1a1c1cb40e9883a006c29c80890516532402e8bb703b22ff477992ed03860f141a3832902aa4ab40da81d7035217ac0f880e90aea174c0dd85930da236e41ed835f17f60edc59241bb82021b4415b81bb06c20d8c16641bb83760754756876f22b10ade60d8c351826073c61d41d5858a04545c48c91109106ee7419082820336e4080811d058104068bc918107c63aea074c53911ea0b1c3778543188e311459c84e91885022620e850d0036107429c80e923b252a406a8021001e01ac5de8fd51bd2201c04d809503aa07641aa92ad02023b842818df307960af40dd808906f2023407241bb8c7a16043df40e9883a14340ea841d00363b841da84bb10de03a47c982b70c7a106c8a687eb0aee481a074c01b255a107428183b5097621bc01381071dc2005401481d503b20d5406a80e9057a0ce445f86b703761a1431e83bb083645342bb8659092a1c34161869f0b2a0f94396433983b24ab40ea8ee1083a140c1da80d5003603a415e84bb004e041c35d802906aa0ce411095350376022434483c50c2210b215ec8ab114621342f782bc885b0c4c0ad85770b0210b219cc1d9255a)))) (q (q (ReplayFast.packedGroup 6 0x10742c8848f010e3a042398431225a1f8422f88e50bfe450417548e5820a4c546df40b580ca01fc05a476b8d76016c27e833d04e61dac1b895131cb5237e34885ff062f553418b42c18e6221ec1604895953e1cc4975445d86a2550c22e48758966133c2688874876319c408a8894845f399414e806917ca13fc2af86ab0c4e46a42f59501003609ac0f2823301c24b6c99d80972ade174c039832b15d6161c1174233867a13fc3558a9f04662e8c98782eb06e242820dac4af1c8a06d418b83b1223921d600680871e71218617886eb0906332423f867114ad064e31980990832123c0c9471d8aca24b404f462186620da40f281fb05fd129647284a48c1b140c8d4818100b6399484681e50b221f8431040818c66016c95f8e5b0f6210640408e8088ef1ae434884890fc1104e732829d00d213fc35586271236006c50c81cb0fca208c0ff84131cb64a9c07088750056108c38e44139636556c20941a7ab4218342b18477072e21841e44097812e07fa0cdc6b90526074c0cd81a3034d23562c388e6919f036c6af48bf917e1b4c46f82f9121e2c2a45fc8cf11d222fc46a81cf11fe2bc246fc90311be238c60288bd1879243e48188df11c622f456448f991f24aec1d247e18d561a4434a90728837553444541b58d6612bc2978e4501c200ac20d81b51c7e14a43f0907508c5241e80e87cb0ef61f0c3e786a107a64aac3348e1492072bbc17c8c18872f1acc07380e110ea0e5a264cf57099123a660382f91595237e60882f915c91326355801b05e2237c616850d0d6e2b8c2f588e909921b4c47f8acb039e2bc247fc2f901b6301c60d839f11f712a49e888388993161c8c782f901b6301460c839f09521322474c8bf0da6238a472c5752231238e61c82f9160d237e61685092401235660982f915cd233e58782f91881231656182f917ed22fe58482f9187522f635085ef11f24aeca3648a9873a399c7c4486590ca253c4b1893111d222a42c382811f0e24fc9ff8919073e3cea448ca8b1a2a321c4488b069177327436c8c48914329440d58aca912306ac21e488f8c2a09ea117c1ab045d222e2978882911318cc29d84af2232107c75a92d30325220e257831690f71cc4386486f8512382c8c6486b8a7e05ba430c2171f91216621e8bb120d22752428c0510395212628b883f8da61c223f9c33b0fe520f60de81a90b4a16a42c295708c6f02142c945a9835206cc0de86370b5120de0fe81f710c120be0078023079654aa411c3511ced20260ad814f28aa1ba2403c06f1ee5189e012829303a65282040c63325be189c6f1808115fd129620f863309491ff65418ef48c1b14cc7f1860c8ff718cc20c90f90c661064238888e869718cc1a546e3a07240ac810903f207a411433686e28fc314fc22f94968fa71a0c36542999bbe040c14c88b88f831fbca8545918b2215ca3dfc33120ca3c4c04f47a98a9227a23cbc0511b4603b23c4c2811a051dbe6d58a42868b3d6c1a2423f847e54b23aec01b161d177e13981ff27ca092c2ef86fb06465152399c587294d180e30191da8df3004c37c431d88ea0c722bcc6bb0af2086c9b68f2126ee1f4a230d0b508c11cb69b58f528e432a7c7b7471d81c22c12386c01b1b191c161fe8e8e8dc70e2437142d785ae04220e7c5f3039d183630688828df300843c446e983be3d2a370c0991b811b7633c901d1ab51ab626e80571ebd055e40d815721ed1a0648e81708c6f0e640064621a0ce14e483f809e8c37508c400461987420e7462f46119d820f8c8ce460d80da01c4293423f809608fa2b8c4a90ae117ee26583750e0917b625786b30fce0c5a2d3cdd70c310ed635783b48b33191c5094595a94611e2186c4af0a5e0c3485a45938a7a00440738f388b234cec887841c8ae7060429c833d144d15569508fee8aa30d7c35944e98d8632b2262c351043d1176148833106a2243c22e83b4893b48440e4441d830214e48f88f2e88270cf4462440b891207fa1edc33d0dd10eee139938486bf1c3c876433398fa11fc658430d90a60c5a173c753109a0f4c45142bb88e2064a15ccceb199a0f4c62e42b794aa0f4c52642b3977e2f845e98bed255e2eba11fc21f0dc108c634086470cad088e35c887a83870e3c0e141d9a76206ea0e6c8750c6654aa0e1c19b1c01070651294be811b1a94046404d809a08fa075cb8701c71b645bc40df8db22c82046c7a929a9006e9568889061a006c14592ed29920d7c04680df038502360ec8c2d06be0c3400d92ed0666142415d401b861a006c1a0835f05121aac399929701be070200dc2b706be073400d808d128e143a00dc6ab05121c741868ee10036038ca5081d301d6131494b41cd811a0d7c35582b7061a006c99886c70d92251c9f882310a1d023615b830d06be1c7435593591dc2006c0ec85370a1a1adc2f585090cb20ae406a849d011a0acc35d81e503d6077c91d929700961b1c96a84690b02102c0e6869f082619c46e8811d2262451c1119154839b07349008d5f114907360e682e7186a30c461782bd0aa10b9e32286db1aad0ae618686ab0d6e0a247709331231a1b0c0ef83bb03850ade20e801b06be1c740ec86ab0c660c34770850d0d6e17ac28482b905ce0acc24485850112035415b8f8524010ade1ed8645056d0f6e36d83da89a714241e541b59c76) (q (ReplayFast.packedGroup 6 0x131422e91a90036167c1b8938505de1eb431e863700d2003406a80e113c62024a50824b04fa06a4119832b0cae2baca278ff4846708cc77c825d1e7908ce08a90a704b24302105c169003a1324a80805d0cb20bc427f86ab0c4e46a42f5829d0036167c119829f03fa07ac9c2838305de1f8436485ff04161c3c7ef420b8abe13741cc820b054e0464087908a854f3f640899002853f0bc427f859f0d560a74a80801b08820a7c08292db262a0d7a119c4c900ba0bc427f801d08ba157c2cf81692a0219643558627098a46a42f5829d00360dc4979818712b64e1405482ef046655f412586e9107a06a43f082eb0f9a09f46c1874709ba503c1cc82a70416046c0878e96846719641b893850abe126c178863d12a2135426b874d0dd6153434f8cc9055d05a626482f109fe007422e86ab0c4e54042cf853b02d212bc0da822f8e5a222a0b4c53b09920bc435584ff0c4e007402e845d23520a74a8083bf067a399443a809f1c8a01a40b4838304e607940f8823325b60b04425822f14ed05a61788e651c8a01a42af86590c4e13142cf8371270a21f4177870d012e0b6c34b93150b3a22541c8816905aa212c1d88a7685ab1964671869f05aa045420943bf803a1324a80805d0cb20bc427f845d0d56189c8d4829d0036167c48193690b3a0a841df81fd06be4b6c26c82c118c20cac32b81010c8223ca1afc35f101a359408c8d60877f167ca80829d0d560bc427f862708ba4da4150801b1206167429d865923524e1447f8383101a0efc1af84d92542444407643bf8d56553c0f581bb00923afc015435f85e220ea150c01b120619641b892f32776256c9c2938308c60bbc1df84cf16362e8c390405d85e2132427f843f003a117414e801b0b3e07ec150852f095e0d7c02e855085431324178859f003a07ec27f91a905420bc422e86ab0c4e38cc10e843f25e6363c55e829d0936086ca80855f0cb246a42cf81c91cb6077c0f582ef08521cdc1598ce30ffe1a7a214c55f09361964178856d19c61a7c3758cc90827097477c42ef820a4c5440641fb89fe10fc22e86ab0c4e540400d89030b3a0c3421f91a9053a07ec150c38103ca07220fdd2f32776396c4ad871906f50076264801d00e70a441a8833109c1007603986b905e21aac26484ff0c4e46a42f5829d2a02006c00e853b28a618cc9fe862108ee22240fd836b042e0bfc9b485850d260a8406a92db0bfe07ac160865715d6212c53b81ab1a561c2a160c55f0b9d0a86264853b28a60dac17884ff053a1ae49fe88890abe54043558627235218cc31085eb0b3e205443d872107320b7c10581ff0582553c05688610036503c150912f0b1a15bcacf41fb9112157c319801b0d720bc431385eb2ace0bfc0fd952103be07ac96d88150732082c17782a1281d0bbe808811b1d890a86150903304ae40a2105cc610656195c48381278da62da200ec0730d720bc435584c909fe189c8d485eb053a540400d859f0936104c1a3801d0752157c253836b25e6061c32f895b0152049c50c87f705e6133426b820b03520bbc21485850cf6161c6df86eb0a9a503c33489191a8510a600d82ef0abe126c2d2940f0f864eac6da842920c617865f086d317c510a682d811b1e6d0bbe195865715d63fd436987c327561b646da8be2824f197c2af8347093617ac00d82f1042e0754362812725b61c3c39b84291be217fc0ef82b319c61bbc43086690ffe313a159c2f118c23934377867114be178452b41278566049c26e42b38d2212c46f841278abe126c2cf83990ede556c6cc81050c5e16142d187c30f964eac3bd82ef0ada338c43088fd0cd20acc6eb81270daa4c92430d23d04ae48722b6c49b18c2218432b44a785e2167c14e86ab09fe0ea431391a92a02006c47f83830d920cec474847705fe026434984a709ba4b6c17581eb053d129e0b28440875314bc186888b01ee04dc008842c803b0bc400d859f04e6394c1b881e503fa106c2af936908820a7c96d801d0752047408c8e7a8753400c08d8eb6803b126c630801d075215b4acf429f8abe126c17885d3053e3182220d55b1afe041441d441b8a5e237c186441389fe46a4a808e33082607941c086fb25e610c40ea441389fe0722039c6b905e21aac26484ff235217ac14e95010036167c19e853d0fca399450c849b087e027c0d383830836157c20e86e10826129c3f0950d09a207ac0b780730e9a126ca07891908821b4c63d87ff9c9a0aba220ccb115021ffc63e839d0356110248cc6d90daa35745fa8d1d191e161ca52474d98c2136c726874c882713fc21f853d0d564a9c07380e108260b6c11146e1aab64f9c6bf8f388837189c10b83470d72006c2cf84af0bda41f420d86e1073235ec04b812505b61a5c2c2890f8b4617763e187cb27561dec177d40f05de0acc369870a834f14f419e86b90c4e0dc42c881e52a9a0bac2ee81a7072e039c865443f867a46a421f81c892071c3c54f425184a209540cb84c483ab197c87c84290052075247fc6c70705239636488e491d31b24363865f21f210a41c68029002a1c3c00648e591ca1c5a473c6fb11cb0df49798e5a8863106c21882e48b2309cc13c837111de3a7a218d5210911107629e934f020a4b6c25994d7254d072698781c8810f140c22e86ab2352540402d84fd1cca09cc0f281fd1cb6) (ReplayFast.packedGroup 6 0xbc4251805d0cb6071c19d82732afa020c40387f323be3df427f810510ca1bbc3698904838f003404d950100ba196c14e80950946003c010801b0b3e072c0e3897112a621a44b3884711da25b42418641035646920e3c00d0da61b544a7405d801a01ac037805d067609cc3fb405d8b3e0034007801b0042072c35c829d0136025425180692a0201b4038806b003e01bc178865f0aa618ac36286c70c663f1c2ae8f7d00ba2ad427f843f020a164407282b30ffd017603780710136197c31586330b3e3df43628213003e003c01080ed038e215c02e40878a72021a074c0770afa2862006c00d0992167c17880e9039b14e40e680878ed6021a0e6c18100ee1ae43f2860c81d30bc400684c90a120a74a80801b01d20cec13980770afa160490a8659010603c4424859f078a19640e684b70d3e0e7c12e902c839b167c1e2903520be414c33a8c9c81d30034264850905e2006c03fc849005b14248d485eb0a060a74a80801b00fe117401680e91616357c08ec11d159503a601680e9039a075442c8c6b1abe346a0eac6d31122161c69589b917e223445d741cd83562c2c6af88a1023b1b4c56440e981d22944548948b14e103a63698985149e2344547407f80e6142400d80f10d56140c31391a90bd60a74a80859f005a04740f8821703aa0f1403f8e53000e07d40e6900d074203a20fac1ab044e03a41d0902283ab14dc319862128a5047600d9501053a140c8d485eb0a1201cc01680f10b3e00741e2807f023a073407483a120dd07363e287d1039a19ec33e880e839b34ac2568ba517762f045da8733177d0476a8091a90bd601fc03986ab0c4e006c0d481ab01d20e8410b88b281d32b643698ada80ff01fc256858715161b4c546407f94ba1b4c52f401d8a6e0074a29402d8a3647840d587c50fa200b4695858719d61b4c676402d974e2f245e58bc30e662f3200ec5032a0201cc36384770d92142414e82710326129438e400d803a1324016800d05e2540414e91a90cb217ac041807f284a22ec265879b0f9219e480e88f31ab10076006802d099200740dc9501053a46a403f85eb003603a200ec4c905e2003401681d5039a006c14e91a9003a01dc2f592f3013e256c05485df0352212408e41cdaa02006c14e91a928ea17ac0e641d5805a003426482f10036540414e91a90bd619640419475039b2124074d40f284a03a4265879b0f921b7433c88010daa29f2041c33b04e638cc1dd863b25ea01dc12880830fb903a6119839f0b12161c642402d899200b400686b905e2540414e91a90fca17ac074863500ee1fc417981a900fe0476a1288bb20dd03a62f5801b00ba01fe00d940f01b6509202ed40f284a22ec265879b0f92200480e8a7b0db22a2a016c05d005a12d426486af05e254048d4819b00e601fc31a807725e6256c32f82f3037a077c1b98091852a54a203fc59f05e2132402e802d2a0212d4357819b0122003414e83c52352006c07880e922860abc42481cd1ff601fc089811d2b3e3f447398dbb2a9e083a0e6d02306e2095c81640e9896a1abc0cd950103ea0bfca9088e51159024625a853110ce54fc88c834b143222b4a9093010491022e24c83c2805b003400d80f100ba13242cf82f12a020a74074908d00ee00b41e280911ca60abc9b4808a8123167c1e2801b01e20bc447f936903aa0abc04c80910117083cacf807f0daa145a03fc49b1ff641342b5904f022613cc7e84077867631c2016d08d0c664da48d485eb053a137c00d807f0d920e0c13c81e503fa396c20c90f91e62212407881cd08c6022c009802d079a085c2c28077041608cea079425073e232469588a103563412105d04b209a39cc1c5877e839b09c42cf83990796004c1e685850b461f2ca25942480ff18cc105908d23520a74a8086b928a63a7c03f80b58132106415d90f880ff18cc13885eb003603c42cf865f013e158487c80b5039a212403f41cdaa9e06ea03fc01b0c66484c14f8691039a46dc03f82df0466405412c902c816b0f2c96280b4841746a4a80838106fa38cc31081e5052651ba074c4c9053a5404006801b01e2167c17892f30cbe03a42a083c51432082c0fa8371055e212415342af91765092153d02d04ba414a105c90b03a907d636388e681d31324a8092f30cbe46a42f5805d0d720034178863303ea082c1a8837112a215840c3895b242602a40748dfb05e503a631992f30cbe006c07890f908960a7c2c2859b01d2015c0d485a5281e50943e587cd0f3a1d1c42493c88467503ca128233073e232214fc633056a12249de81fe846716142cd80e91a5606a402b420b89920a74a8092f30c6646a42f5800d06ba006c17882bf1c66239472d890b25e6197c0fa863308664eec078859f12b611ac1cc83cb28fe004c016821705fe161442480070a6a01ec381875105f6168ca3b942482d3107c29891190a4e1a1c34886952a9a221c174405d801a132400ec29d0a1d0036264801b0b3e0bc4a80829d23521aac27f85eb0c4e007422e805d068e13140b4800d0a5e12bc44581250e5a0f6c31e827311fe17b43f381510732092c2ee85a8801b05a426482f109fe007422e86ab2352167c105833d001a0e0c13981e50c7a1074175868f0f5900362649501053a05a424d805d05e213fc2af801d0cb2082c732809f0b2a14f419e86ab0c4e))) (q (ReplayFast.packedGroup 6 0x20c4a9080752a9a14943ac92330a2e31542a58c52812f0c0c355950100e646a4006850f03f60d1c0ab87e1029a1eb429e8e65013e08bc0b4865905de0bac13e809704e6020c03b81ff0352063444185ed024a0e640d381a90bd2003457d940e834f2c2c9968bf10da62fca0c6c49b0cb207d4418855f0cb21a7c6309272812f0c0c35582eb04fa540432c91a90a1e14f4732822f067a189c039800d053e063404b855f0ba60cac63086571b72183c2e486470c8206d46a44169867a143c18186ab00e646a43f28635053e069c0ff414d82ae07ec28791a90bd60c0c355950100e6003420d855f02d219640a6808300ee126c96e8250829b0c0c0ab86ab03f654040b482ef0cb201cc287841b0abe46a4006814d06e207f42e988411b7105360fd815702d20c0c3f0850f235206b496e83830d9208bc04c814c845f01a40b290ac829b0c0c0fd92dd07061b2447f91a92a9e055c355950102d20bbc17582950c4e01cc287841b0abe1f842f5809f00ca02b45d18b1f029a0ba43f541ad80e60c0c355950105de0bac287841b0abe46a42f5800d03fe0a9c6c186c50d9214ec41d857f04a105a6181850f0d5601cc20d855f2a0200340b4807714324bcc9dd92dd09aa197c4188c611d4d05a603983030a1e1aac20d855f0c4e54048d4800d042e05a40d6836906e207f4acb8441093620c463091c504be47fa0d6c0730606143c355841b26d2157ca8091a9001a07fcaa792dd11fe2d1c34985ff29424be400888b70af6567c8a4807504ae3e7416041698d56189c15381cb0d8a00445a386932941055e0fd850f23520c0c35586272a0201cc16d81eb03be07940ab833d0f5a14f41c181690cb2087c0d68083049620240428e84835b087c3d6833d070614f4006818d0c7a157c43a86970b3a2a7c1c7934900ea318442582cd14ee095c7ce416986060cf4732850f0d56189c039800d0fca18d424d821702d242d41cb8585073217a4287853d110604943f28347235217aca808073121d05a6287853d0abe1b840b441578d5654040fd82db235207940f580732742143c181862702ae4bcc03b8217035a20ec5dc89f0835b0c0c97983830d9223fc03b850f00e61aac00680b50752126c2af844102d320c4630807482af1aaca8081fb05b646a40f281df03d601cc9d0850f0606189c0ab81ad02d20e0c364822f002a1c3c761422f8b3a1a5c268883a835b12bc1174169a77607ec16d8073274246a40f581df03ca1aaca8081570606189c2b1850f0bd600349b482a104a1055e181815705e6256c03b41578ac6540432f850f06061aac3138073001a085c03a8275070623fc23b81ad02d2055a0d6c50f035a4da463086570e4236e458d866b059909d6287836b2776565c1d48c610cae20c436c86d304ea0ccc37541fba3520c0c0fd82bd83d607220fdc2d5060607ec0e442518bd2094416f839911ee20c42c3869f18d631dc6288bb113aa103464641fb80e60c0c21f8e330a1e46a42f59501001a36040f282bd070207ec97985cb277638fc03a8c6110620ba61cc82df8bd2094436e87c30f56169c47986d927b6499c44d42d586060724181843f0a1e1aac313950100e646a40f2838125e60af4a2481fb061a363a15ed501060610fc8d481e507024bcc32f85cb0df601cc7198d810a1e003421886292a424b6c3ac807515d6195c06b86d913d501d6914825723fd00367f68075001a25744ac4075803601d215dcf59230646243369152855f1b5450a42338a8e1ea203ac0750a0608ca0dfcdfb049502463578090810f31e41e98d3c80eb06fc2868fed055e06fc03a82f104e60034aa1835106760e0c28491a92a0217ac2be8a190cb2020c04382bd0da60aec58041bf9fda06fa0fac55f0b2906fe0df800d08a106fe03a827303ea06fc9678e10858325f44bd854b130d0ad60fb85bc80eb3fb403a82af801a191415740758466140c14e8fed001a01d4040cb010da62c0a03ac2b501020bc4119800d235254042f5931f010e07344088074810f320c6888d5719ce32e43bc8d5080eb0af43698c811a1e33945038d4f106632dc2548f7b07a601d43ca81130f4213aa040c23305e20b04040808685830ad411982f1001a5404039801d058234446738a0917d235446aa84a922ea15a2160c2bd0da60aee6878ce51a9e2f9c6a98f7b0952162c89f42b58a1208ca159c58f168d0abe58182f918690a9e35584ff0c4e1f840e58a43291d0a7e35584ff20fa189c0e58f350b2509c629f8a6a84a3196436a86d318f64fdc6a18c4b253e341a124c3b307822e8a119c00d1fda17a2105c6471aa907d600685e883ab35c423341c7873e390a0acc159093506d669c8f871a35063629e83db036a18f20a6c7191b210396178909280bb13bc6df400d801a0634286805d00362b8c28480e50a0622fa072c59f001e008c1e5801f01e6025404d82f10a060534034806f1ef22e7c0ea80e5021e136a0c6cc2d00bb003404d80950046007c007806d0036167c17894552a020a74034805d20ce140c28480ed029a0f2c42b8d6103aa196c0fa8083031a071a0fac09b0cb6084c0fa820b0d3e357c25b420b9fba045473f41f58426257c42188a711aa2c2a0eac095001e01a400f806f1ef22e7c0e3c08b01c901760068095001e0a74034950100da515404d807100d6007c037801b0b3e) (q (ReplayFast.packedGroup 6 0x1e4c12b840d090a3ffc8d38385086621fc8e443c1814a46d405891c3076e02641e0848512aa3ffc21991c723923d74209c91510fe35a42eb875a881b0edc05891c3014a46d47ff91c901423b2c6c583db8b8218521e0c78f271202948da80a11d9602c48e1809904ba095c8e491a70c460f0421583851b16170433043c181423b2c05891c3089e0f021e6c6f71de90f0e0a29114878307448de43bf9d9600bc05891c3076e566a1dcd013034a47021dbc3dd0162470c36691bf01560f7c1f291b5237a471c1d983b584ba47221d9c3b32382012405591b5071a02c46f7825b2376095c8d3887f0c4635a42268f430bae17542fe84611b850ece0508f97015646d405891c3013210dc1c581f7231635cc37f87610822182c32e41a58282051488a80c30ff102c60568ecb014e3e5c01780b1226a02cc8da80951bde183c08b839720264b6c06084df237e0ecc03186f326de096c12b8dcb07aa46ec8d391bd070a01740d2805300550ece0568ecb016244d4307811720264b6c27a80c1072e37bc1ee882500a6136476e80ef170a54121d8c60f022e13cc1d4d2db20250e5e89a8ecb0c1e045c5db901284d7508c6d2422d850206aca0c8211045a20743e1826b05e24eacac7837a872318141dc438faa0238cc32c83ba87130d5c10d4373860601da1b5ce61023612b21afc443093614241e2435da4e62dec869435196360f1422f9514865f00bc197434b871210e4197d381102e01e2195c4d92a0903fe195832f01fe43f2197c3e107ca439a195d0f321de0fac871419f833e0cfa190d21b0ed205c2186c0132ae9090e8c283e52301082647886de81a7193c208406f8a22157a010c01b0d720084011c50300390086186801b00e6003c00f906701da0cac010833b0e810086039830d20ce090c007801b003e03b41958021060600340e583210d8a18cc104850d00e201bc317800f003e03b4121809b012a008c16f83c9093e10b442b80d28413026c181865f0c060b7c1044321813601c40378320865701ac0368303001a4d5c45b88268643373487c430d8a060c3218ac613076d0c36181801b0d72007400f81052a422c342a943019bc20a8217fc35106620a441da882285f70bec179800d05ea238217dc2fb0032047217dc2f300360bec00686db05ea2c9217dc6db155d0bce17d8c8f05fe0bcc7f242ff801a0bd459e42f385e62ebc2848c5d0602140c6688c8f05fe2cf40398ae885ff036c13f80fd23621c443a5811f282250e40b983470caa3012179cc8f05021b3c1798503167a334417a834f28221d2c8d882fe8603323c1878ade854b1cfc18d82a485e70bcc17fc50918b90bce17982fb80362b22179c00d0502140ca018cd085df181c71742eb81ae05dc98d42e9869e0c52152c2a50cfe520216fc00f09290a5e14b832e85ab21bca8242cd82e205b4061954a858348640bb929518550af60dc9358856701ac0388466854f3c1478485131d4107d60fa83e107de3aca150c1970036072a14fc1ab1bb10a7621d92cb0ef909d6190829a84bf0f7c24341c18fde0702128c44519f5088e30a818a83f732043698c8283eb45c41f48eb0839b1af41aa8bd705ce35ba0dac3f107ca3c420d6c0110601069e6d793ba831b3eb472b83e31f55060e959902a82af18448cd409788e2197a041cc2d003b349c00e40758c620aca00ec29d0039015e12c902a805b009400881ca803b0c0c35591a92a02189c04b81cd0a12007432c802d098a01d4139808300ee160402b954f03ee092a02bc3c50d560bbc078805681a74a4437140578cb2003402b4075803a1aaca80802d0606189c2628659012e073428480f12352003403a954f03fa07ac069814da056096480940d3912605a46e8407fa07e40e41ef903a80eb00743559501005a0bbc1818097039a1424078883b2a021964181850901e200342be81830aee16044a8809f08f218f4226805790621a7c8698f0d021a4112016d1a906060af403983030d56007471980972a02073428491a9093a0c0c313821d0cb203c400681e50702160417787590e1205a465a810d1e1900761818097039a142407886ab0c4e540403991a9001a03a410b802d2a9e07f40f5801d11fe2d1c2ff954d116e015c40889ed140a273c81d401d86061424074801d078a03c4039800d0b02034c02b8811207e40e481d83df0299015e181850900fd00b604b83030d56189c03980e9042e073402b87e100ea055c72d802d0aae10942968522805b0c0c07481cd003a1aac3138073042e015ca80807502ae394c72d82790a120f14078800d26d222dc0168831031a184c23685ff0c5d063641880f11b8a20d40b48263204105a638485170c8e216a016c30301d21424039800d029a27344c780db0059055e18186ab0c4e54040ff88ff03962d1c00881050bfd01d6181850901d200741e28073001a1604069883102ad015e03a830300e603a48d482db2742077c0f28303039a1424078807300ae20ec069c52d030615dc04f842511b9015e1818509039a00741e280f12a0201cc355800d26d205a44188d9f0b02015c47f847701a505a6181850900e600340abc07f029b31644088c6f158e3d945d540d381a6088a03ac3030a1207348d48e33003a0f140e481eb1c660c0c28480f12a0201cc8d4800d03ca36041c086fb0e2e15dc2c08b4708ee) (ReplayFast.packedGroup 6 0x2bcc8e040958132256c7cb80a91d9600bc05791b50162470c1db918b1dea08a437a825d04ae4e7c8e491a715e601ec16a91c08097144406981e3222a012c7cb8145028e44d480980a9015e025402881fe812b000428880d303c644540258f97028e404c06280bf103603d2025c0bf00021a5428881e30a4a14c436486c5103614ac88a80d30282025405191350286404c062804b2b1a2214156828b17520a34213823e83c700040698141019e04dc19289cb02733d1c8dd40d3817e0a7409c9135015208247cb80bf238a0efc8df80d3238104e61048f970162470c05f91c500020edc2b581e32376097c84e8289027246f2144c43b125236c20f1c0bf238a02c48e1856b04123e5c144958306c646d40558ecb03c646fa144c0bf238a02c48e1856b076e1c9439587b50f26153c24286d1086e47249a691c10c463d1a104c001014a46d410482e304bf032c16e81028413028c050860e817f0ac4104825f226a00040508f97017e05140a491152026214c0228876817f0a248de80b1238602847cb8209000202fc6d886ff0e020e147a289cb19ba42741689114870b02ac8da8209000202fc12f91350d261a246f791bb07020d8c4e0880d093a427407e89a084130ac40a08289237a097c1db80b1238602ac05091b51f2e10ec6d887070f2619448e4820905c7096c8dd428984be0b8c76580ab014246d4144825b2376097436f91c88513097c89a82e31d9601240508f97070a0ff405580bf00020edc1cb8f4505110e5e8da913523760e047204385800205040a28149222a404c50f84d9217d0d4e1c691c085c7017c158c25f017e000434986891bde2034307425f817e02649f040bf856246fc12f91bd01423e5c01d80b1238610ec26f893d0eda36f49cf80be8563137c12f91bd0162470c76591bf006a499212fc25f09e60a2684e8001051202a409c9134851300047658385021a404c062805309b203bc079817d05160a241a940f58282006c07a425fa376025404c825f226a25940d2425fa3760e5c76580ab034b096c8da41398216404c00d80c5065502fe0508f97015244d4158901300f20ec40a081450a2200ce09c9114800300cc05891c3237e0ea47cb80bf015602a48da9135034a46f421d803b0002101c8e3867304be1e3c3c693891b7a4e7c49e83b109be13da000c0b1238602ac8da83b70002472433682f2800302c48e1843b076e00049dc8cdd0ace137c24292c91279000605891c308760e1c1db851105c6445428f91c11c1a137c00042e38162470c21d80a9226a02ac8da83b7028a1ee4654825b016e02ec26091bb2026082402280ee834b02fc05591b507523e5c05891c3034a10dc8e0825d05c647220d2c0bf07fa02ac8da83a91f2e02c48e191bf076e06948c58d730e0e1e4c3288487239219cc1d991c6834b02fc1d48f97237e00cc6f783b9000302a489a80b123860edc75a8cdd0ace1444242878d26ea36f49cf83b11c960ac400091c12026147c0d2812b22290ee61fe804909e213b434b85ad09fe370a05fc3a91f2e3b2c05f80b123860edc77a91090df902fe1d48ecb1f2e0edc1e6803307523e5c05891c3087646f404a8099077244d44b291b5076e1e3c05f8481075e0bca05fc43307523e5c05891c3087646f401984372382551c28e83b71bde25547ff91c72392245416a88c30c2e02fa1dcc17307090ec615880791c960ee21d4c0330142028c1c2439789e6044484e4385a26a0ec4765403380660a768df80990162470c8e2856b226a256c7cb80af236a0a748e08397070a0ed21cbc29d2382026405891c30ad644d44ad8f97015e46d41cb8221045208948c591a71d3a0ed21cbc0990162470c2b5913512b63e5c0548ecb076e1ff471c429d8162470c2b59135015e46d404c895b1f2e02a476583b7071610dc14e8af30e061bfc9c487611cd21514207429d8162470c21b83b7044208a4112918b234e4c0c3058411079a1e02019d1c5237e00cc7cb829d226a02a406983bf2381034e0548ecb005e034c05891c3076e36241c2c0af236a02c48e182e385aa3d7214ec0d30162470c1db81e31d9602ac8da825b04ae46ec8d3829d0f1e1e349c48dbd273e0b8c8e0838b086e39a49c0840f09ca4454288909d06464d3a171c0b12386188c16a8d732316065c98185db04420c8c1e1807c85ab10cc21d887f071a46f214ec3b70162470c04c848512aa10cc21b91c7082647020f1c0b123860edc04c81e30f1e1edc242848b086610dc21d91c1237a366428882e283c7017c0b983b70162470c04a8def2712183c08b83972026030496d84df0d5e13bc49e83d5237a0e1402984d91c420b52069c0b123860edc8e4825d236a02bc05591351d96078c8e0838b086e12143c7878d078236f406941e3a39209748da80ab1d9602bc89a83b70162470c14e8bd90f1e1e2c1e087b50ca6078c307811709be0ea214ec25d236a02bc89a80ab1d9602c48e183b701321924325829d237a0f043c787b7090a153c21985111b310f061db938907b21e1426f909d022e0ea2019d1bf014a46d41e083b52382028476580b123860edc1ed803323790f6e01a8b7c806702948da8f5d009e470405280a11d9602c48e183db006608ec5e882a080673b2c019918a87b702c48e186f326de0f6c6d943c1814a46d405891c3076e0f0437986fd26de))))) (q (q (q (ReplayFast.packedGroup 6 0x2ba005c035226a00246ea83dd0086056c8098151222a02ec0b08163028246fc0008def0146101c8de86cb070e002c6e480ae801300248de803b006e00e484e8f97006a44d40008def01463b2c086901300a601548dd8033030a36a4431814102ba057c2bb91150d96471405e81e904c247048d3838d0c3a08dc5d093588067000401a9135001246f401d8037007242740518ecb021a404c02a84d9006613f403e4033807600d489a8037213a000400491bd0072028c765810d202601548dd8f971bde061c0a0814f08ca445405e8033238a07a413091c1234e187411b82bc8067000413091a715fe00ca01cc2e5213a000401a913506e206149ab83371b5214e400d8def01463b2c365810d11ae404c431832b1ba6009411b8218806f00ec00491bd006a44d46f78037007200fc08280270022042435881c91d7e384c2d584d2807f00dc8f18108807300d489a8037007604242868e13039100de7cb803f176e404c01b8ddf222a051c01d81030022137c23d8001237e00e48e0929d07ba01a43664039806a44d46ef8103004e0044012800100aa46ec13091a700720a646f6818480ab0dc41ac403f807600d489a803f0a06384a01fc03f1f2e00248de803b00aa01740a09013006e024426f82ed0526471c1098001237e0f9494e91c11ae2012476582d31ce211d46ed403f9f2e00248de803b00aa01740a09013006e137c23d8035226a00046f781651d9613bc1fd91bf0d9a4a748e0807b0272384c6df84fb0b5600fc21983c480f71abc01a91351bde068c04a807b06e2248204ac8c7006a44d40b785391c2601ee8dd8e770071017601a91350a06361202ac009237a006c023c0c1065500ee00491bd006a44d46bd8009237a081c0ff85b300aa3b2c01d8f97006a44d400083af007e10cc21b8353079100fe01780630dea4e7c03c8d890282159c0c3403b88f600041ee8b5502ca1b32004c00907be46fa004cf9700123b2c21d803b03a2362437e8793220100267cb843b007600fc0078011008e462c02e91c70b4201ec8da8d730e5e1c0c004893680f746fc21d803b006a44d41c39027074e39c43b18da126de471449e84e509be041484e405d887600ec20381fd236a35cc381870727121d9c3c991bf017224f424284c109be159c287403f800201a420391c7000201a401f8f9703de462c21d805d0ece0ffc1c391be80bb10ec3c7866f090d01063888122807f471c00d8f97087600d489a8001236a0804339803f222a121c3c6939f1b6205040c38507217e1c24809403f8ce610ec243843b00761e3c3c68767273e36c403d8141028e08841129013234e03c415084c10b3e0eaa01ac001006a3b2c01f909d0216404c05180451dd246fc8de806923860e1c1ef84070036471c04a9115017a01047cb814508760a246d8805d0f7202c42b58707095646d43c981f8808300fc84e810b202600d476580450002028c8de8ee9238646fc1c383df0036025488a80bd00d2101c00580b1015e01043fa40b1807e42740859013006a3b2c0228001014646f477491c3237e0e1c1ef8069080e471c0f7918b07fe1d9c3c7856f0909002e8e380010866023c110804103de4f4c005918b234e0e841d1818f035d01068da820104763d72005c1ef27a6462c8d380410b42063c00540afa38e46d41008673090e095c3c691a726ea065c11d8d93042d025606180ed01e605040aa84c11f2e017621d8ca8807f00d4765803f00ba471c04a91c3000205948de954d09be101c0fb81fd237e37548c591b51f2e08a439a409580ba471c01f806d006a3b2c00081fd236a37141da405d807e553426f806d006a3b2c00085eb014601748df91bd23860f846e584030ee64edc5aa87bb2316184c2d08e710bed0176aa684df0002028c52591bf237a47141f0893d0ad64e243c7895517b212148da8665086a472443c91c0807f00d47658001222a025480980a3237a00fc00f801100d20f7420184072386471c8df83870162471402e80ae8163000449991bf239239c49a086650bf102be000803f002201a420191c307ba009c00f8025014646f488a9013028647142b582891f2e02bc8dd810905c200040088069080e1ada057c34704b609848da91a7046a569c6c38216807f000405191bd222a404c59991c5007e100c8e191bf020a01761ee814309be24f43b893890e521e3c4cb9582807f2ccc8e290130002028c8de803f222a050c0b98def276e375400d8f9702ce0d2c8e080af238e07f48da825b2376040c082805d063a0ed2057d18b237a1684082803f09be46fc1c383e11b9648cc3b240a382ca0ff40248ea903de2d5204ac0351d96000402280c1003601a46ee954a80fb006c078403580be05cc8df81172026183c060810509be006c19591bd104a00d49bc404b8696470201cc5db006709a48e44001800208247cb4001817e471400091350162470c2b583b7012a12143c68791273e1ca4019958300f200e4017918b1d9607bc8da826d00f900ce0519013000244d40258141028a00ca04ac0b1238610ec04a91bc814702c48e180bf238a000489a856b076e00dc0a48289237a02544948078812b012c05891c3013210cc21b8d99238100060008095033202644ad8f9701523b2c05791b50162470c1db8ef50dea096c12e8257273e46ec8e491a71e860c7c10b86230442) (ReplayFast.packedGroup 6 0x1a143e9862f0c7a142484c8321002607142cb404b808611bc29c846d05e21adc34385230d4e00341ac821b0b02142400580990036226413d83430f821b2c2cb8205046e09140cf891e8017010c237809b092211b404c853905e23754034953700360044284800b0d6e0b340b38687066e148c99d4043813214e400682f10a1a012c35b84fd0d061a243538043066e0cfc3658d79009e01a40098b55046e235c10c404f801a0bc435b86a7009613f43448043066e0cfc6bc85390d061b2c04c804f11ae25a4102404f801a0bc435b86a7009613f43448043066e0cfc6bc850d01322d52021c04f05e21adc35386850096003428181090a1a026417d806325b2010a031c00d05e22262027c2f10d6e1a0c29c804f0b06018c6fa86ca80c70bc435b8683009613f43538685001a140c08485090a1a026417d806300870bc427e8367276e54dc2dd804280c7026413d885f079d013e17886b70d4e1a0c02584fd001a140c08485090a1a14e42bb801b00c61b1c029804e80c7026479986ca80bb548c166404b8a720034178850d0a120d641ad86b70d4e0cc448581810032012c029cdd50599012e17d801905e200341b38351187e16d4a5d8596802f003400b835b002e14e417886b70d121a0c28183370d964644025805b1d02060404f8565014a04ccac0404b801a0d6200bc2f10d6e1a2428184fd0096005c46c85651221012e281800d02120bc427e804b0d6e14343538503001a014c37584150ea6228c42683d31992474473a405385e2140c28685090d6e1a9c025804f02fe13f434c80d505f6003402e8053114501762ec81b525020fa478a405386ce0e6400687530b6212a41e984c70f2a1e84275811504c2267c772404f85e213f400688f510760c4c2a180d50ea6228c2d8884d0952225c345836680970bc435b850d0a121a9c28181410ace0034084804b274a54dc47a80ab19ba399400d865f06b21444aa582fb004a02dc09881d7009e0aec4718ff1048617142e19138809f0bc40898f7102f61c9c9ba812b20ee0974835404b8a060034178850d0212375435b85090d4e54540258355009e0e643828d7b0d8e23d496c81670a86337432f851f1dda0beca5d81d7001a0d5417881070ea6228c2d884a9112e0f4c3d190f50636043c263404f85e214346ea95150a06003408486b70a121a9c29c8685009e1b1c1a085b708d6010c0068faf118a21345fd8bff10da4352021c00d01fe0d2408788a3115617bc021404f85e214346ea95150a06003408486b70a121a1470193e12b4616ec17d80ff06921d4c17e810f122d012e6ea82df001a0bc419b8e0325e2568c00981d712ca0802021cfdb20ba41641ef90511af6044c802403f8a4235f201ecb0f0daa2bf201dc497266d00a60148015039500e666f8ce0806b162c3268211050a0ba2019c00120e231fa018c5112705002623e848105e5000e07880ef00a24bb2000c009238600d489a80010b02061c0a08035226a00248e1858100063e5c0188ecb005e37bc019814f02ba057c88a8039237a00ec1ee84011dea471c10391bf0de61bd41c3936f273e4d0403c91c9086609da01dc0031f2e00c4765802f0012470c00092d309464714236804a8073006c1fb8b1b14d635fa019c035226a00248e185811c4600cc1fb93bb067a00c47659013021a42740018009238637bc04d846f08da00dc9f7803902de032499d82ff1bbd00e6229849a806f006c00e8108806700d489a80311d96404c086909d0012470c0018f97000246f401983dd08023bd48e38207237e1bcc1098613070e4dbc73883d68067388c19e85810016126c064886a8063000c00491c3006a44d400084031dd24b9c0088aab001716040d392d30946126c19e846d0a7e05bc5f2933b1c7e4fbc28740038012470c001845b006a44d401981631bde00e47114003806e00248e1849b0012470c01a91350066056c809800b1d9646fc1fb91bd070e10048e383dd02a2445401880bb00d6138c0018da71ce100de01a9135001216048e140338012470c01a913500022aaa005c0090e76470a004c009001600d489a80010afa061a004c0330ace002c8df800908f600d489a80011bde00dc76586cd00764d2455e947d202610cc008804f021a12148de909d0f1e0e1c082938909be0f5201dcdef000200d489a8009001604a411e82450c5900de4588ce9276100ce0058035226a00040c3400ba37e002423d8035226a00046f7814102b605440b19013222a02ec0058ecb0d9a043484e8033031600dc8de83870076471401e91bb007e0f5426f81c9021100fe3b6937504d204ac8e4851312b611d48e0403d8062058401e84df0efd00f6035810905ae007201dcb3309e6033418b855e806f37bc01b803992a237f40d291ba806f013c00080368067002401a913502c2058c0008def0d9600cc8de804f006f117c97f808f236a08f47ae4033801200d489a8151222a056c809800b1d96159c018847b0d9a02ec8df838700c6362427186fd086a000c3c9895b2382122c23a86492391002e00580091baa0f740218035226a056c8098151222a02ec0b08163028246fc6f78037006637f41b881ef04e64bfc8dd918b208e117ca29803d26b246f437391a68067471c0199134806f553c004403382a205840b1815b0bd608048099115017605046f781c10866)) (q (ReplayFast.packedGroup 6 0x276915809503ae06740ee824a812b09640004081a3524264139889880fb49c42e3925c80f31b1c22f958102e2030c195406381b600e2007c00f1ed9005e03e801705ea503c28182f70c12181c17d809500c62afc55c8ab30a12073c5584063813a005c17a807d0c0e020400b82f5281e029403c83310a120254351807d0c120bec281858700c62ab45728aef050a3aaa031c0950b0e01f400b82f50c12503c28180a50fca142417d85eb00c6073c3698ae680c72b740318992814b005c17a940f0a1201f404a860905f6181c2f58503014a2c045768ae10ef22b52052c01705ea503c284809500fa182417d85030b0e02940718add159e03fc60140e3839e043c56640a595ca2bbc0528ad8813b005c17a940f0a1201f404a860905f6181c2f585031616020404e875d15ca22f4577409d8da62bc447c8ae6812b01f400b82f50c02058458340798a6e514a00bc0790c02005c0068b8d13de005c178816d05f2038c04a80790bd600342818509013a181c3008b67171a2e0c143843d171606ac0748a3081c701e40068601166102763008b58812b01e430482fa80c70e7c7219544802f01e43048017012a0bec284850300f2003430380630fbe2e1a031c0790bd600342c3806316d62d740e3856880c70034031800d039e1c5204ac0950202003404e8be50291027603c860905f6181c00680e309fe03ac17d800d023604545c08b4516c60e7404e4115801a0bec08d81150da62d3a08ac00d022a018a08dcb7f16d604545a640e380f217ac00680e316fe2e1c5ae8b4d0b0e0daa071c00d01c6161c36980790bd600345c08b5f06d62d3a080c09502da0be403c800d0a06182430382fb0202268459a8b2f165623ac593810f873a3e24a83810e820301e430482fb0c0e140c04a800d0a1204044d689b11366269c0aa89a482030bc419890650a1201e430482fb0c0e140c35e800d00b6060429c9067225a07f4084809f06a20c5407282c702021ec42f1811b073a191c419409582da005c03c800d0c0e02545c480790c120bec0d28503001a14240bd8b6c834b00345ca409580f2182417d86070a060be400681a50b0e1b4c3c48b6b0a122d7406d839f0129069600682f1165e07844d64149829226ca0b6c079001a05b4a808aa3034a182454b41a5801a01e4a0786070a06010c55085091536073c54c416d801a2a5436d804281c30384a0740a1a74a01a4050816c834735ec375419f81ae503a0ccd3a509b9065e36284dc83271964422406b80e201ac72e88311195063e96e93ea818b137c4f585490189062e6ca951b0071061e30d946a8097012c4d280db1311061622a849a82f7073c5af41658c2a2eca0b1c6071a0105863698b0882bb1b4c68a40dd8daa283c06e8cec824f049c5304155873e02720a4c6d51355051e00d801c81c30c642f040c58a8a27fa057c02501c203141b0408d8f4a02bc28a808c8007030c3f3814f0005051618d91d7261627b208dc5e30c320e6c5ab40e581ca0cb207fc11b01fd050e00d84ff010504e600683051ad904d609492f4826309aca65412b84fe2232058c1f5016104a635c838e819f033c13a41198a6e064a08ac5ef1151044e01286f8821f17c499540ff8be61f6207ac0d7293d03be13e821481db1b4c17940d38d523a4a05fc581034d02f6376810d20ba0fb482840bb8176274450240bb8bde17c450340b9937e2632058d17f22ee0f8c75c40afa562535204ec5f3013902964b593cd1f11028e0128134812b1a742548ad2812303c441d407d80f20bd4005801b281d01ee96e889880f3002c00bc017001a29ca027c3711171010e00d8aa6802f003436a86d91729002e281801700160034178850d0a12426400c80f10086013c4d189af134e26944c483d301b641642f889b0809f010c006804f16d6018e3698b6c809f003417890990086013c5c686d3171d013e00682f10a1a005c00c800b0a1203c402182fb00961adc34c868707a641642f88b5d172a12a496387950f3e1e843918897266613ac2a18b75022614b442e404b81b2035c54c40438a1a0bec17a80170a1a00640218af10da62bba021c509002e143400c82f523c203f400582f10a12005c286801901e24264006804307a6216c0848fdb07ca0f841f48fd71fa20fe47314043895203f400582f10a12005c28680190d6e1a6417a80f10d0a1a1c00684eb0f461d5c18d8569298226744c8804b0212010c7e9857702324212025d4c1132226542fd87ed12d60e64ad78810808714dc40285250f7e04949e7898a802f002c178850d0a121adc35386870d32006c0068043002e3ebc5924017801a012c17c898915462a6454d83d301b215a43ca879f0f421c8c410814b0a86080c00b404b801a2a545958b2913422cdc5988f7b09520f4c3ca879f0f421c8c41084e709d6150c59681130a5a14940928e0480870bd417b898d155e2ac45598abb095215a407e83d31c9d005e54d8aa90a962a72005c04305e21adc00580170d4e143402583431e4a00341788063015a01a400981d716a9012e006800b05e2005c35b86a7009602cc05688988097003429c800b05e2010c28680170b021adc3e986a706f242f40b88ee92265010e178805b20ce396c005c2f10d6e0bc402584fd0132026c02187b1225615cc006847106b60c8c248801903020cf4005846d0a72) (q (ReplayFast.packedGroup 6 0x14240628b4315a2324c64f827f0d4a005c07e91b10e960b3c1a39328818b142400e85030112006405e802301d603144758c3f15ea2dc46698cf716ca09fca2080db002e03f40809414818b0cf40c0830f124500d601a80c5003a0224a708e2f0bd603843f280190046052457b8cd71a6e233c69640e1867a09c434182ee806b022400c801d017a13fc084803517ca2d0c6538c9f093603f44868017061e433201ac4ff003a14f406287e52a020c3c73280e127fa02f4075814916ea2f6c69b8d33006a29d2070c089003a1a3472280eb0abe19640348d75046235da062c155194d02f65e79501017a03ac3698d32817b03ac5e783051a4e01cc00d800d003a1b4c6968af717b602f489581c8817b02240118a75035604c2044c0eb0a1a1b549c8407f8be2008a030c47f004500861cf8022803b0074011850d00410076010850300c201fc284801d02ea277c044951b13523fb457189fd13f2073c4fd401d8042140c030807f0a12022400d8017003a4804a8d80e9165a1f4445a8fed15c617ac61180eb183e1ccc610407f803a045460a40618112008428480ff003603c42818017003a01fc35a8061198a03a4388811f024603e402f830716c209fca2c839907de40143aa80bc80c3007400d801700421424078808901fe01fc2b380e100c20c1c06287110f46047c07e80fb165a2d4c4d4911b1ef6500c33b879f05061c8c0a5812d0e361c7c37287bd07a224d441040e1803a006c00b80210a1203c404480ff00fe1ad40918711116a031607f801b002e1cfca0a831b1ef62d4a03fcff70eaa4d947378d7b00fd022600d801d14890086090801d811201cc0068021003a3fb44a3802302922f6c4fe8cd71ea234b200ec0890a16008c27f8021003a46a42f58073060a00345718fed0abe05840708819018a043a070c0eb0036035c0aa8cf501c2348468f87430faa1cca0b0c55f001a24fc32b810f9c4e050a010c01b281e007600d80eb0f4e022400680730a12143401180eb1fda2b8c0108659003603c4281830501fe3674822801d0f06058440c8f51113d03fe06b80db13bd022600d814915ee0524044850319fa03fc0a4951b16e903fe0a480890a12335a044c0ff0046006c04484ff0d520554a0789f716de00e413f80171e560e7c0e34089821e022407541c785de347a087ccf50db233f2044c6d50036503c4fb8b6f04fe005c90b80fd0e7a26643a48173011250442f0834706624ca207fc50b0a1a14140e380ff01d6043c0e541c78036071a0e5c6d519e9043e36a810e83931b5469241c78a1a503a0e2c0ad0aea37e20c9c0ad1b6d02560f5809481db03b432686411aad04d66a684211a9d04762cc8a1081db082c6a940238036008a044c69d069e1eca011c0ed023a04d4728802301120beca8085090a0633446038c5f167e036ca84827f01fa4c8c39e8fc301d61d244ea8c6d109a5042044c089191104d60448ae31911022617988c101123fb42818cd10a12006c17986d30389022600d808903260c3c011813500ee0bcc2be88c0832707ec17982fb0da6230456588a10a1234a406d8c5e804703b401182ab180d008e01182f3032618d4691402380320bcc48482f32a02249401182f311c2071c0fd82f305f609fc4468a68838f008c17d82f3061e54040c9863105de2cec35486591226071a0c9c02305e6540430581930bd60c3c48982fb0cb238bc35489b7038f334401181091725071662f8ec9136d064e17986d305f6182c0118019032607ec5658b3f0b1209fca738a510c76314436c8c7d0a0614246688e4718bd064e187950105f6181c0c9402380e60bcc5cb82f3003224240e281c70d7e18e48d4827303f60bcc2f5800d00320a0440e81a9100e03b436c802318f907160e28d30838f03b435581c705de07ea0e3c073003207148d485eb0d8e2b2c6468bb1045a29420e2d1a90bd601cc00680190d8e1b14a2986350c620bcc0fd80ed15962ec462888a105461b6430c850918f9070651281ca837b14dc41784930565046e08d836681c73e7407190311f4d06d631882b51bc106be19e86812add069619e9328833b1b54507417b86564a22062c0c513d608cc4fa416d8d4215c20aec15d1a2d058666a864319ad055636a80ea82931b4c075412181d61b545ef411b8d6a20c208ac17513d1043ea8d8b6e81ff2d4c4ef818b198903ae00d8af901fe2ddc0758c770a0a142ca8e8cfe81ff006c57c80eb18ee003460b8c2500e6142c2828bdd19b2446c67f40eb8036005c57c83dd01d633fc07f8cd90952036c62b8c252a02143c69a8d3b021e1cfc8d8831904fe2f740398b76821f1a841e987a30fa213ac1d280fd1a7200845bb4101a3621d1438887a30f3a048207fc5090ee903ae27f80eb1a5e006c57c8cd918ae0e7c61290892a021e6c69d88551a6903ae35482ef0a06520a074c0db0549038e7ce85e5044e465a052c4432a6102761809302810301dc04080a504e6027495b824a813b1adc3428f4f04e6006c8d486a90152027484c81bd276e0774973850d0a16000496e80e31432196401980e9160e33ac68a8b8d1aba10bc6a140e981d248b4339926e81d31994333922681c714cc2af830904b248a2052c6b70d121a0c8d48081014a550a04ec08100ee1adc344868323524264aa18273013a02966ea850d25ba1fc40a8823d1005) (ReplayFast.packedGroup 6 0x7940f886ad029e07e60fc812a846f142c06786b5041b06840f941558a1607ca035c6b5019e142c284806a8137068435a81c3019e142c28484ff028e01ae04d85190f0e4eec035406d8d6a070c29e84ff039e0554036814683a34b4c0f941558d6a0cf4067818d03a208340aa41c3819e14f428580190d1a13747329537046d033e29e833d0a16006406786cb03861ad47328241046f005c6b641c38a7a0cf406787d31c5d033e18780cf0a1614247328241030a06840d9c25702a23c0a0d0c50b0032005a0a8c25724be08dc92d407982e201e472f40cf89fe0cf435a86bf0a7a1364a5481470212142c73282410a1216bc30086b1099e006400b8269107605440d0810d017a06cc50c9543019e070a0d0c019002e1ac435a81a903420dc40f28e1704db099400041a1834252120a8c4d9099e006c00b8d6d0f5a14f428584ff02de46cc0c2815084d3142c00d80171d1609a4863823d219109a600d80171d161364285801b002e09b40c286ea84bf1a9407e827f0036005c06d91b10e221d2c08f8e31059d08d600d8189058203c47fb404181b603a4020420d8fce248a100c23504bd07e6153823d04d101c63698a8080db01b403841e3839e07e2015c1e3041a08040154023845201fc011410d9d82425c086900a84db08ec883903a82a33a8c0a8820d00de09ae07982a7047609a692e91230a26496212dc15d0a9644a212bc257046a08fc783425784ae3c2a123c2471e0208ec9264247848608e4781422b845640e2103c20d29860072102d23f047a49020cbc1970b7d06860d081fe84074944783823d24b501c6038820c8243036c09041f588ea14020f1c203040e0832096c0af003a0476102855c81e7096c9314093823a282a047c0931cca023a06acf0d24ae08f49304089a07e025c822405b8036005c2868509061e006c06a805b05de181c342806501e21c4c73280e1018607d2032c12d2085016e281850d0a125404187801b01aa019429c8181067a419c029805b09fa39946b68e9f028e0224084835b03ea0f1472d812f1c5a078c079925704c647da079c01b045603cc00981d70002091c130c23d04bf405c8ad422b9cde08f481d40658a1a1424187801b01aa03c4096904300ca40e410dd03b047a39bc0a6c1fd03d605320d2c24320750196284801b01e20c3c06a850d025a410c1e2853720760694a1f823b1cde07f41208d7b11fe01920d2c50d0a1206b41e2830f01aa006c0788d9d0a0616041fc8455037a051c0bd412d825a40e481d8235047e39bc81f80ad048104b6118903a8237006c42440d58a12006c06a8848822b02bc0ab40d581aa54540968539030204542c1833d02d6046c28181a48237049435c822b26a6086c9a393a7001a046c9e58d971c550696833814701aa545429c8181022a160c096912d08b6548c19e816b267a0c3c41d411581aa060429c833d02d6049412f81150349097e0969067001a0c0c02d8e5b08e615640a3822b066a365c08d411581aa4d1c896801b030204b4a8a830f0a1a140c73280890aea375404793e70229042e866810b22bd096e9358513224907e60fc815684b31b5c08041218242508c14f4257847649b212ac3dd0bed09361ee83d680470fcc011424587ea008a121c3df004508fe1f28022847b0f8c011423b87ce008a11cc3ed004508de1f88022846b0fa4011423387d6008a118c3e1004508be1f78022845b120c011422987a6008a113c5f30045089628884be844314442b042198a224da210ac511267504f6288813c803b149400e42118a4e0072106c5290039082e20b801c8413107c00e4207884e0072102c55b003904ce099801c840712ec00e4201897a00720fdc533003907e6297801c815f12d400e40a3814602ba05ac6330169046e35e811a814b0e3405241f5825a15ca0c9c405032506d62c781b483e720c401141e381360c520f0c407045d077635a915a816302c401141db853638020e8ce7d003904d67f1801c81db03b409a41cf895e00720e5c6bd05221a5a0e4c6db1a1d071e35e8388826304c416541af995600720c6c6b30039058634687e082af148c00e4155903600720a5c2bf05863032045c01b1605022601186c70d8a1afc284818120ce022402987b1011505264578a00827f0e6c011413182621afc19e8273049a2a9412a80850d7204fc0a4814b06f608049d183bb0fc619620a5c36f0435052619e82730d7a0dfc1b9835a827f04c435f833d04e609345528d671ad504c619e813103de07740f9837b077607dc09f4131826209cc6b6800d0d7a0cf4634413184361b0435d86bd06de06bc1b681db04764efc6b5412d861e44aa08dc6b9001a4d646ff408b8a12046c47a801b01e2022a095d253249e144c890411b823604ac1b3411b9b36003408d408b9092022a095c6b5058d01966ea8065058a11aa090c1ab055102ee05d8022822b14340118011020a0c2a087c9ed134e04ac4bd410198321b4c60d40ffa5b6041425984dc81f714c400e40eb878e0832062cca501fa2d2205ed4910e190226896818100f100d611c8b46803b2f3c0aa93f70112006400b801d061e44ac01a84331cca15cc19e8181017a0224491812f09fa38b429c85030212142400c8053004620ec0bd8a2d26fe03940c6839b246a055c1138a62806b022400c801d067a02f401a81810a06)))) (q (q (ReplayFast.packedGroup 6 0x100c1fe954b016e01d4935925b24da171c12d4075800201bc03a95a500660574133835c80eb01bc72e81ed018a01f403a856b0f8e06ac52b40759f16442c0f4915c80bb0cf46384053867a0e0c139833d06fa014c191812f0012006c6fb88130a1a00dc1c181b900ea01fc362805d0c123a4c72d8685010618bc04b8409065601e2041c6c5067a006c2368423081242a403c407f968e1a147494053867a014c1be4037867a0df401b850d17ca014e4a3835a806f14fc19e837d00360024029803701c23994a80800900b6143c3548be500360cf429f8ab50fca021c03f8083042a0472043c7e50a7e0cf400d800902d6447c55b4083813e01fc10a80af0416055a03fd117124501ee17786070d0a56ba038c01b00b6503a035c1770245018e737823b2075010e3548e2f03fa034c6ea830f0a060fe4056849b0946056429f92f327d500f600d800929bd0066031940e801f1a0c7174009861e13fc285800f09aa136403580190a12002419d8a19007a04a478e91872ab601dc9798d7b0b963bdc0f1956b002e09aa01ec00f07f20cec26a806b0a1614240c28c4d25ea0df401bc139268d00262858019002e003c00483f909fe35b426a84d900d6142c2848185189a126c9f8803710750026035850b003200f400480430106288406b8984808701ac28580190a1213fc51a8a6f14fe28846ca8984801300f427f850b001e136403580190a12010c0388607077a002400b925b00ca095c6bd8109021501c600784d900d6142c00c850909fe005c0388a79143628bc4c08d9514d901c61138071045a49b40848086808700f403580830086035c028c6d3130d00f6007839900d6142c00c850909fe00f400686ab00e646a469386270bd655a4041807b00a201fa041c00d09fe142c00784d9207e367481d814704760b7c737407f940e266c75e89b880f7349c8d484ff0a16003ca8084d9073201ac00c8509008601ec03f822d2b3d01fe69391a9001a003c26c806b09fe3894a1f919f028e035c0d5881e8087142c00c8509281d00f6a80800f09b201ac28580190a12005c021860700ca00f4a0780d72b3e08b4936807f033900f601e80d700c30abcacf40438a16006400b84ff001e54041cc806b0a1201842f58083011a02740218b0715de08a407e81092191027604e8b87140e3654687409d830e40bc06b89b0811b503c5bf81871a7d021ea1f81a30215020e03086b10a16006400b84ff001e540426a84d9099e0e64035850900f6567c1168e2524b602f48cf93950452043c4c9407b8bd6005ca0780d7207e40ec817822d010e058a030c50b0032005ca80800f09b20e64035850900ca01840cf80bb2b3e08b49364061802e014405d8a071362061c4cd405181ae00f2015c025005a165a007c06b0a16006428480510d6a1ac4300800f05be07f40c7807b0d860cc404e81eb01060634387830d109e01147ef90ff01ee00ac30f801703420002004c08d0012018453f408d9452285c52b8a551b2a25da041c0510d6a01ec36185090a16003c16f8019013a13fc0418331067601ac0fe818f0c0207dc05184dd096212cc09e80171baa4b7445b808d01c6085c0dd8013093601a404c85011cba275c36c89dc811b26044ba897312f6260c4bf827f0b0e0232051c05100f61b0c2858019001e0cc427f86b50a120b7c0419537274a0d6c84a409d80a21ac4177407b80a2003c0fe86b500d6142496e8382801f014435a806b0a16142427f800f00f6313424d853b01fe20ea03dc0510d6a142c00c806c801f142c028801900d61ad4284800f189a01b2007c50b003201ac00784ff00f604e40a3407b8a16006403580510d6a01dc30387970c02135c1868509290a09e4a4c807b06fa1b1c0ac806c80f7014435a807700d618042858019061a181c3cb948504f2142403d801703e6074450e81e280f7014435a860100d6142c00c830d00ee181c3cb948506b6135c03d836904f213fc6e3850900de01b424d8a1d28a6028c00b80e504d20274ab582a6813b08f48594051a3520c3c067805111fe0e049f5807b92160d6a028c0cf1c5e1a1c1879501235201ac28580190a1213fc13c80511d3604240f795370e62065c0c6849b00de005c032810b281e035c05d959f24e215ac8b14051819e0c3c8d484ff021220ec07383691c5e1a248d4807b01d60c3ca80806b0a160064387830d0b2e1e5c0288901013a030c97b835a81cf033c03d8e2f0d0a1a1ca80830f235201ac285801906fa179c36384dd0b6e0c343cb8596819f01ac2848d8500d6142471786872a020c3c8d4850b1132063c0cc407baa020c3c8d4806b0a1209cc03d807680d70c3c035406d802e07ca035c06d0a7a033c03586b70d0e1374073833d0a16053c1c18e9b0419053e036853d019e01ac35b868709ba142c00c93a5002e0552036c06b09fe14f406786b70d0e1374774833d0fa646a428580190a12126c5f2844720ea248c0f1814f002e04ac153822f047a497a035c6b503861eb4067853d067a142c00c85091cca01ac6ea81e103fa07dc0f580690962073c37d938b2a1a2f94191849b002e092c28486b50a16038c000806d03ea0686133809ba4ae49bc121926080db3974aa0406b8d6a39940e187ad019e14f419e850b0a1206840e8806d013601ac11b849b08b61f945f282cb088e0d6c15e837b06fa) (q (ReplayFast.packedGroup 6 0x167414d81db044a50040484031893600a40c2845327e2110c22b8003001a1aac8d4803102724ff401e8f91006e3ecc2d58249163a1a5c9ac803501a204da01bc003001206b44148137042e00da01ec003093600a4229803102724ff48d486ab001a110c22b818508de11c471b81b1006a3a7c0f28253000100d6001801b001200dc2d985ab01c6155445b8034806f000c00d8009035a20a44399569116e038c01a4031a35217ac006849b0052110c22b8453030a0e64004847b0006017c0fe80ad038a3ba40248043032609147f984a30362540469381eb07961ddc05a88b700021f6c018814512f100a624d8003005200dc1c1892303fa46a201bc33b03b100a6a80803d006e00a435589230d8e056405984c2805300a401bc49b00061b2422280fb27d6248c10c8311001a07e2014c49b000600a436388ff088e248c188800d036200ce0fc82108053000c03b849b00f61adc01e800908d2056423680370166185484a84e906b60034014820926b200cc0ff82db03a6512434b80af0a1d00ce03b8003003600240ef802d0002358c0198031006b01444c24031905a374404985cd19b62832014c35b070613a403b801b044200d4ab3803f009e00a4018404f801a1adc0ef800100ee000c038801b0012066c42880330456567c027882d1ba2173406e404f8daa261a01fc00903fe4e8427c850e806b1a441c98031006a102a01ec49b0006006c22c8eeb014e4b4c0d8805d042100de10c803f04121cb2019c20f105608f4703402b85d601c200ec071003600244dc8a0713ca27cc14080d3004246aa007c0211299000e00e86d30056007401b8181001e2f94001801b001200cc01c94b90666005c00c92511afe40fa019c6d9003900ae00e86d90056034c0078073006e060419e8071001200e4684825f170100ae369801c804b1a6c34e815c803b002401b8181284a006c00b8037003a003c0c080090a1e01cc5f2817d00e2009401586d5280e2e52015c00900e2006c5bf8caf04fe04fc00c9458804b07ec099812c803b00dc0c080d314c2182400d801d002e020200ec00f1026182435b868900e600dc0c0833d005622641b88329004a1ebc3cc801c805700dc00791610c121adc344818107fa019c0da801d0f2a1eac012804f001e1adc3448073067a0dec40182a1256d0096092813314764c642a58d4a803b12a4a408070801f007436a801d0066007400780370302009469385e8804b0034004942500e20a0406d911b28b2008406989b4803b003c0068009006e06040b9833d00e200e42f08281003a036c020940328b204ec68480d3297200841388d40803b003401b818102e601c4140800900720cf406d80412806516409d86d31a0e034c09f8021195e09c469f400f803a01340048037030205cc007942500e200ac06d80e928b21c440108025023d00ce36c8bf480570a0413f8b22804b01c4069802522362782012cb2301fa2f52007c00f006e060430385e8803b003c01b81810c0e17a40078609009a002401b818100e2006c36a9425163200640109458801f006c00b86b70d5200dc0c08127001200dc0c0942500e2446c01b8181067a01c42f0825f01bd000e01b8181067a002402980d31026100420191a90d6e042483a8687003a000c0a9804d001e1284236847102ae00ac10a802503ae00cc01e402b806e014c20091a90806204c0c0800f11320dc400e81530d6e1a1c0699075067a1284236815708e2013434483271af200cc000825b04ca491a007c053080201340408037003a054c35b868701a6060483a91a9001e100c409833d00362f941c8825102ae00ac10a404d8036005a00ec01b002e014c1fb84010d6e1a1400e86c50b6e14fc19e803703021284236847102be07ec0699075235204242018813054e04ac0268033032a04342f48f610b424a4a026c053080200dc0c081fb02be034c83a91a90212100c409803d84b643ea00ec05308021adc01b81812352100c409833d00361f4c00e84a102620e4422d816f007a07042cb401d80a6100435b868701a600dc0c09075003a0cf43e986850d1246a408483f71026006c246846d08e20154194804d02de00f40eb80170066020412d82171dae2204164862f1695015602984012352100c409803700aa2262026c053091a10048d4840310260cf41ad837b049e01341474053806e05f40c0833d0012538c287849b25a6128c358853f17ca11b408a805300ea05bc6ea845b0af21b2a03ac03703020024287817d25a6538c358849b17ca128c29f846d022a014c09887e5067a006ca9b857904e21b2c19c805d802e07e2029c2150972032427c4037867a0e0c1398053006e0cf41c1800900ba548c05595371c0607f4a71406f9eee1ada036c39502250176029803700b60024a718607078a126c02cc01b00d9014e01b833d0706204c02e8609128e014ca91804d051e023a029c01b002e014c0b380d300ba00dc19e8e6511b607ec4a38109070601d44a38813007a075c00080d30a1a1824037807900fa096c02c81910b8e42da02cc47b07fa07bc7ca80592336425c21d8ca080fb174c0f791a080f301bc03c803304b6174c201926a80f3025cad280f280eb251c19e881300a6059c01e81d70002034c286860900ba00dc73288db03f601bc4778e930d0a04240a08071003600240d485970b72) (ReplayFast.packedGroup 6 0x1604002803d00fd00e62868dd50a12006c1fc8d7b000a025401e9241047e492400c8607005b00e41e240158a1a140c76c8dd50a72142400d8015048235ec05582cd06860cdc03d8091105a01b410b40158a1a375429c85090036004c19b82cd0b0205fc002802d048608cc00a925e805b017c2868093047e495400ac1eb04d9004e28685090a06015400981ef03fa42640378015000a01fc0488077249900562868e9b18e602aca9b85390b02010c03c401380aa14346ea805f0a721424281801b002a15d42c08ee9015a0b3403493b70686004c083808300f6038c10e81b500ee1434863925309ca024a00ac0550a1a375429c85090a06006c00a81e72a6e552c9d294df27e6026406180c711ea0b3470783430082081c10b81b5005a1854071809b00f609749104015800a01542868dd50a7200547de863f00824bc4ad1945300260874071807b00ff48fc1219240802b14346ea807f2b4614346ea82df00fe4bc40098011002a028c0df8f99043d028e00280550a1a3754284801b014648fc7d49037233210ec50b80db14a5028e2868dd500f6085c071407f80aa140c47a8167020e4a6472e807e8143081477f409f9d163c247788f0306c6139402e409d8a1a06ca030c09d0c8e190c36d8060813b32fc661864d19750126024954f03a9024e92682411e0501c6a17807080cf1b6c033406d80da20a203fc09300fe2d3a036c607036e01b203eca85059632da03bc077004201f204bc021027e016a028c6d300a1000e00180b8812b000c0e340938006052a048c00305cd023e00180be811b000c0d3408980060732043c003111d021600183448107000c3a940818006191203fc003058501f600188aa80f7000c44e407980063c9203bc0030b6101d6001835680e7000c524407180062292035c00304f5019e00189c280c3000c61b405d8006040202dc00318150156001835480a7000c560405180062cd2027c003166d011e0018c34808b000c61d404386860b2c0b886cb010a4bfa020c6c7290d00f60018358807318fc3f48049035a20a43638d71285500be0768021096d006619580391635001600d80171c4a00647838005005e1bac101832b1636054401cc6b10b564a82017c0030036005c017915f007a140c6d4922709fe00e43548019000a3894277820300820f145f282cb2ace3e7a020c01b002e001400c8f070c0e054201ec01b002e38940828109003e033401e8509028500f6355801b002e389414a8697000a00648f182030b5606b2017c0050036005c00c8f07022e428c81f804703e50016304801b002e00647838409000a457c08b90a3008e40fa002c0030036005c92d860924da00142e1926f0b82143411140058a1a0064304850b0072006c00b925b24da3c1c017859f04aa1f5c3af936f0dfa09340028f668073000c00d801700323c1c0c480f122be045c81f402f8006006430484090036005c93682130a1a1414783802f219a011c81f811722be36bc9f08109020a17d493581351016096a017c14100321824285801b002e3c1c07c81110dd6457c0ad93f321523ec4219802f1bca3d9a00cc0030032143461640198006006c00b803d0032042c81f80451d36489c01c85092a9603c4061853901420cdc1ab8fa48073006c00b803d0032042c81f80451d36489c04a801b002e00f400c810b207e00e428784d924a249b4118925a807313fc281850529c6006c00b803d0032042c81f80450a0a3a6c04a92268033006c00b80190d5200e435b40198006006c00b803f207e00f48af80410086143400c81792402036c89b40438082006c00b803f207e553401e8dd502ce2122020c01b002e3894284850b05be050c084403f8182552c27f92da807b02a400d8017006e1434120925124b608c4936803983d607f47cd40378006552201ac0b10bd61ad40ee92a5047a4562018c003185900ae001918e8053000c12c401d800605d406b8ff71ed2160432f903f030607f4031400f80061c2411a4009a402000e18780710052036c00786090006006c00480f1002e410c00e95010cc619bc044401d801e034c00e805b000601c4004802b007233345ae8d9513c900ae00e805b075a00ac007800900e2034c02d818b14c100ae001801b001e005c03880db01a600744d8894913e5003e02d8003001e018402d800929c6181c2f4800900b6509400d80090006016c007870929c617ac038802109961e6c3e486791002002400d8003001e1c24265879f0e8e00ac3918071003a005c07a921705b251640928a35164203bc5c8402b801e016c00e800300e2006c00b8148801f1b4c014805b0012538c30380030036145c015800f0bd100ae02d95010db23512014c00900b6509200ec94700e600a400680090006006c0788031207e00d4116801d0daa2fd200ec01b000601cc00480f1128e00a40068031207e00d4116805b0a1e137c693801d1b3a46a42f5807106321d14378879d006e00f481c84cb205e0f140158a6701f64ff201ec23900d500de11680710012339416c81770472010201ac00d00060024693894700e6016c03880392b3e178416c80210bd100c60048003023500a600180290b023132014c05b0006002424d802908a6110c018892306b61b0c19d838106223e440d880b50422538ca8083810006006c00486b103fa181caab81ad1052))) (q (ReplayFast.packedGroup 6 0x6c008902f048e2b3c56b800f15b1004e002803100062b8c28685030a12002c7f68001078a001c0068cb91966328c02d8cb714b2191c114826f002200a40439224800b000c0188fed000e002c00280010a1a14241e28019001a04fc039801100263c02005c0190036036c0154005806214340018fed0a1200041e2801915c6003481c8021027e26ec00f81a5196e191c002816520890006003803100062b8c00580010cb2046432f4001803600c42868503000614248f185eb15c63fb400c800b002a03c4006800103ca555200ac51702d2204442d8709004a0084013400180060034000800b003600c428480f104ce2124822400b800600c47f6800b002a005c2868dd50a6e140c00d803f2a9a05bc0b385810081005e00191e303d6005c17285ff291a01d2005c0310a6e001c00c80030a061aac313850d001a00741cc80210046514c3198cf90ff600ec0f9808f005a00a400588d30c565594019954d005d00ce001800d0a1a09841318ede8017000c00680310a1a0e6404780350aea001c28180a100160984035809e801700c4286808f0aea140caa6800b2aca00be96d8166805b000c571865e8053000c00680d480470e6400180311fda2b8c286800d0cb203b406a401d800600346b6801d0da6008a013c8390b0e1f0c3e785d10db608a402e40238062000c571800700323fb400d802b0866140c001800d0036008c03e8a6f151623ac2c380db147a3f140b6873c8047000c8f185eb001a036c011902f1a9d008e001800d0242020200ec0070032000c7f68ae3001a006c00e8d5d1aae2a4c0908b0e803b001c00c800315c60074043802701b600c40018ae3004e3fb42818023151a29c447d8a868047000c0188fed15c6478c2f585030a1a00348178d111aa2008c02340278062140c2868003001a006c0298b0914462bc4011c26f0452489200ec003001a00640188fed0a1a006c011801d24ae2c6c82280db0db6014a011c0070032000c0188fed15c6140c0068cf9004e0dd43cd87c900463444045911b17d1008e41c8022804f001c319820921f1008e00191e30bd6003400d8a8d1612036c817401d800e00640018fed15c6478c2f5801b01da23ac36e87cd0e7200743208a8d008a2c245f781ab11990076001800d00362c2c54881211ab5001e00191e3001a001c00e8837004d0076018800315c6001c7cc8659003a00647f691e30bd6140c286801f004603b436e87cb0f3a00a4a21874e805332f466186411981001e00e8019000600c47f685090a1a003400d80f10a2e001c1e29039003f00841b24007800600c4284801d0036145c07880190a061aac3138fed23c6143400684330a6e18ec014903b207206b40168e6f00c600142ba808f1c320d7c820883b000e40f4aa6838b116e0cbc7f3401d8062142400d801f003a18ec41f80310032000c00e850d0a0614dc01485091fda06f400d80f10d56189c8f1800d207206b40168063000a023c24784971bb620ea016c3f9009100a600d80030a1203c47f691e30a1a003401088110435007600d80310006142407880191fda2b8c8f1850d001a00a4010813f012e32dc4ec801d15a900a6018850d00063fb428483c5003603c4006883f2071007e00c800300623fb457191e30bd6140c286800d1f32196400f8021004600a470f82cb00c200b42c3864d0c8e391c68c402d82ba12a4038402980061424286800d002a0f14013cd6d0595008e00185090a1a0034715925705960f1200fc03100062b8c7cc865900323fb428485030a1a00340768e2b05960f1492b813f1966328c1149260803300c428480088027000c0068d6d0a1a140c8f1801b003207cc96d808f04c20392008c0030036478c286800d1baa07f40fb81eb01c60004008803f0025005e001816109de0dda009c003001a015a008c0030d5617fc1bb81cb2285002e001800d0065000e01180170006004c6ef84f30a0a140c27f800b003618040818bb7003e004401380cb035a0164046849b009a35b4a009315035e07e422482510c4a059c0428803052d005e00986a90c0e1ada005c003021221c40018ddf003600fcaa786090212140c01b8167001600a40028017045a22dc03340298af60044081402390e2004e0848002801f008ca8388388017006c27f8017001d000e0188ed9009a142400d800b0026145c00185030a1a00a401e92408053216c11480288027006c284800b01e2000c01e90368007006c284800b000603c4286804d00ca053403180050b0220ea001c51700960d3400180d90011002e284850d1db200b400586071052075c00d850d005e002c30380130a063b6401680890a1220a41e282cb148605fc03581fe805f3b64281850d00260224016800b0036006441d400b802600b4005809d0b0215d428685030a12006c41d817b03220294061813504020a9a016ced90a06143400980890a72142400d802d0072002c35b81f30d0a00bc021883b29be21442cb4043ab5e16ec2db957b0d8e542a017c85f1f3200bc07240399db2004c0168607007215d4281850d0a12013407285d304c23c0c74584e50086008466786d30571010e0e4805c805f14242868659005e36e201cc50d00b100b62c0850d00b2004e00d8017002500562868dd50a12006c1fc8d7b163600b2009c50d1baa14e4284801b002a00e40098337059a) (q (ReplayFast.packedGroup 2 0x1b6c0008b94800709fc002800b0012000c0034005801600248dc87450f3a3dec00286db200d002e2848030800f0174002c5030061000e026940280030c1c00180310a12140c286800d15c63fb400c800700020f14005800500260084926800f056e296a007c50d00063fb428483c515c6478c2f58503001a) (ReplayFast.packedGroup 1 0x36002c015800101b60022000c001003600aa000c001000a001c0018050800f1b5c002c003000a000402740058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39222 : (runProg 6 (evenMask 217) (s39222,get4 s39222 0) p39222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h23 h64 h76 h79 h84 h99 h108 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s39222 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,Z7077,(R u1 Z5 1)⟩,⟨(R u84 Z1018 84),(R Z5039 u120 120),Z7650,(R u84 Z1018 84)⟩,⟨(R u108 Z1861 108),Z5593,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u124 (R u84 Z2701 84) 124),Z6460,(R u124 (R u84 Z2701 84) 124),(R u124 (R u84 Z2701 84) 124)⟩⟩,⟨⟨Z288,Z4344,Z7193,Z288⟩,⟨(R u57 Z1242 57),(R Z5297 u127 127),(R Z7777 u99 99),(R u57 Z1242 57)⟩,⟨Z2044,(R Z5695 u120 120),Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6748,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z535,Z4540,Z7290,Z535⟩,⟨(R u124 Z1424 124),(R Z5405 u120 120),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u108 Z2273 108),Z5796,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3373,Z6840,Z3373,Z3373⟩⟩,⟨⟨Z800,Z4931,(R Z7473 u99 99),Z800⟩,⟨(R Z1657 u128 128),(R Z5493 u127 127),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u108 Z2498 108),Z6040,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3665,Z6924,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4102,Z7108,(R u65 Z29 65)⟩,⟨Z1076,(R Z5205 u120 120),Z7688,Z1076⟩,⟨Z1908,Z5627,Z1908,Z1908⟩,⟨Z2758,(R Z6544 u99 99),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z361 71),Z4396,(R Z7220 u99 99),(R u71 Z361 71)⟩,⟨Z1302,Z5321,Z7834,Z1302⟩,⟨(R Z2080 u120 120),Z5718,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3032 57),Z6769,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u12 Z570 12) u44 44),Z4594,Z7354,(R (R u12 Z570 12) u44 44)⟩,⟨Z1485,(R Z5428 u120 120),Z1485,Z1485⟩,⟨Z2339,Z5818,Z2339,Z2339⟩,⟨Z3454,Z6858,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z853 65),Z4953,Z7528,(R u65 Z853 65)⟩,⟨Z1729,Z5516,Z1729,Z1729⟩,⟨Z2576,Z6172,Z2576,Z2576⟩,⟨Z3716,Z6974,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4236,Z7134,(R u1 Z45 1)⟩,⟨Z1115,Z5235,(R Z7734 u99 99),Z1115⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5651 u120 120) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2826,Z6672,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z415 65),(R Z4458 u120 120),Z7245,(R u65 Z415 65)⟩,⟨Z1343,(R Z5351 u127 127),Z1343,Z1343⟩,⟨Z2136,(R Z5749 u127 127),Z2136,Z2136⟩,⟨(R u126 Z3198 126),Z6796,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z652,(R Z4648 u127 127),Z7421,Z652⟩,⟨(R u126 Z1545 126),Z5454,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2396,(R Z5842 u127 127),Z2396,Z2396⟩,⟨Z3566,Z6885,Z3566,Z3566⟩⟩,⟨⟨(R u84 Z904 84),Z4982,Z7591,(R u84 Z904 84)⟩,⟨Z1757,(R Z5541 u127 127),Z1757,Z1757⟩,⟨Z2613,Z6248,Z2613,Z2613⟩,⟨Z3763,(R Z7021 u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4294,Z7170,(R u12 Z156 12)⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5268,(R Z7753 u99 99),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z1971,Z5672,Z1971,Z1971⟩,⟨(R (R Z2877 u87 87) u127 127),Z6729,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z473,Z4494,Z7264,Z473⟩,⟨Z1386,Z5376,Z1386,Z1386⟩,⟨Z2200,(R Z5773 u127 127),Z2200,Z2200⟩,⟨Z3319,Z6820,Z3319,Z3319⟩⟩,⟨⟨Z692,(R Z4698 u120 120),Z7450,Z692⟩,⟨Z1612,Z5473,Z1612,Z1612⟩,⟨(R (R Z2451 u79 79) u127 127),Z5956,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3620,Z6903,Z3620,Z3620⟩⟩,⟨⟨(R u84 Z1001 84),Z5015,(R Z7616 u99 99),(R u84 Z1001 84)⟩,⟨Z1821,(R Z5569 u120 120),Z1821,Z1821⟩,⟨Z2661,Z6348,Z2661,Z2661⟩,⟨Z3805,Z7054,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4068,Z7084,(R u1 Z17 1)⟩,⟨(R u84 Z1022 84),(R Z5046 u127 127),Z7654,(R u84 Z1022 84)⟩,⟨(R Z1867 u99 99),Z5598,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u124 (R u84 Z2712 84) 124),Z6476,(R u124 (R u84 Z2712 84) 124),(R u124 (R u84 Z2712 84) 124)⟩⟩,⟨⟨Z293,Z4352,Z7197,Z293⟩,⟨(R u121 Z1265 121),Z5303,Z7795,(R u121 Z1265 121)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5701 u127 127),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u121 Z2957 121),Z6753,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4556,Z7295,(R (R Z544 u76 76) u79 79)⟩,⟨(R u84 Z1431 84),(R Z5411 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z5801 u127 127),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3410,Z6845,Z3410,Z3410⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4937,Z7488,(R (R Z807 u76 76) u79 79)⟩,⟨(R u1 Z1666 1),(R Z5498 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6056,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3677,Z6934,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4120 u127 127),Z7115,(R u65 Z33 65)⟩,⟨Z1088,Z5211,Z7694,Z1088⟩,⟨Z1919,Z5634,Z1919,Z1919⟩,⟨Z2767,Z6564,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z365 71),(R Z4412 u120 120),Z7225,(R u71 Z365 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5326 u127 127),Z7852,(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z5726,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6781,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z4602,(R Z7363 u99 99),(R (R Z620 u5 5) u15 15)⟩,⟨Z1496,Z5433,Z1496,Z1496⟩,⟨Z2346,Z5823,Z2346,Z2346⟩,⟨Z3472,(R Z6863 u99 99),Z3472,Z3472⟩⟩,⟨⟨Z864,Z4958,Z7569,Z864⟩,⟨Z1736,Z5525,Z1736,Z1736⟩,⟨(R (R Z2586 u54 54) u58 58),Z6188,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3722,Z6992,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4254,Z7144,(R u65 Z65 65)⟩,⟨Z1121,(R Z5244 u120 120),Z7739,Z1121⟩,⟨Z1954,Z5656,Z1954,Z1954⟩,⟨(R u23 Z2832 23),Z6714,(R u23 Z2832 23),(R u23 Z2832 23)⟩⟩,⟨⟨(R u65 Z424 65),Z4470,(R Z7250 u99 99),(R u65 Z424 65)⟩,⟨Z1358,(R Z5360 u120 120),Z1358,Z1358⟩,⟨(R (R Z2161 u46 46) u58 58),Z5756,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3209 126),Z6807,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z663,Z4658,Z7434,Z663⟩,⟨Z1554,Z5459,Z1554,Z1554⟩,⟨Z2407,(R Z5849 u127 127),Z2407,Z2407⟩,⟨Z3572,Z6889,Z3572,Z3572⟩⟩,⟨⟨Z910,(R Z4988 u120 120),Z7596,Z910⟩,⟨Z1761,Z5546,Z1761,Z1761⟩,⟨Z2626,(R Z6268 u99 99),Z2626,Z2626⟩,⟨Z3780,Z7041,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4312 u127 127),Z7176,(R Z189 u76 76)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R Z5276 u127 127),Z7758,(R u23 (R u7 Z1149 7) 23)⟩,⟨Z1975,(R Z5677 u120 120),Z1975,Z1975⟩,⟨(R u64 Z2886 64),Z6735,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z485,(R Z4504 u120 120),Z7269,Z485⟩,⟨Z1390,Z5382,Z1390,Z1390⟩,⟨(R Z2212 u44 44),Z5779,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3325,Z6824,Z3325,Z3325⟩⟩,⟨⟨Z700,(R Z4712 u120 120),Z7455,Z700⟩,⟨Z1634,Z5477,Z1634,Z1634⟩,⟨(R u64 Z2462 64),Z5972,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3641,Z6907,Z3641,Z3641⟩⟩,⟨⟨(R u84 Z1005 84),Z5021,Z7630,(R u84 Z1005 84)⟩,⟨Z1828,(R Z5576 u127 127),Z1828,Z1828⟩,⟨(R Z2665 u99 99),Z6364,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3830,Z7059,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4082,Z7092,(R u65 Z21 65)⟩,⟨Z1032,(R Z5051 u120 120),Z7662,Z1032⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5614 u120 120),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6500,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z297,(R Z4366 u127 127),Z7202,Z297⟩,⟨(R u121 Z1274 121),(R Z5309 u127 127),Z7809,(R u121 Z1274 121)⟩,⟨Z2061,Z5708,Z2061,Z2061⟩,⟨(R u121 Z2961 121),(R Z6757 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4568,(R Z7300 u99 99),(R u12 Z551 12)⟩,⟨Z1447,Z5419,Z1447,Z1447⟩,⟨Z2295,(R Z5806 u127 127),Z2295,Z2295⟩,⟨Z3433,(R Z6849 u99 99),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z825 1),Z4941,Z7502,(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),(R Z5503 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z6104,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3692,(R Z6939 u99 99),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4206,Z7123,(R u1 Z37 1)⟩,⟨Z1103,Z5217,(R Z7698 u99 99),Z1103⟩,⟨Z1923,Z5639,Z1923,Z1923⟩,⟨(R u126 Z2803 126),Z6584,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4430,Z7229,(R u71 Z369 71)⟩,⟨Z1328,Z5342,Z1328,Z1328⟩,⟨(R u121 Z2117 121),(R Z5737 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 (R u108 Z3105 108) 124),Z6785,(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨Z632,(R Z4612 u120 120),Z7410,Z632⟩,⟨(R u126 Z1530 126),Z5438,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2382 126),Z5828,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3495,(R Z6868 u99 99),Z3495,Z3495⟩⟩,⟨⟨(R Z888 u20 20),(R Z4963 u120 120),Z7575,(R Z888 u20 20)⟩,⟨Z1743,(R Z5531 u127 127),Z1743,Z1743⟩,⟨Z2599,(R Z6208 u99 99),Z2599,Z2599⟩,⟨Z3738,Z6996,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4266,Z7150,(R u65 Z69 65)⟩,⟨Z1126,(R Z5257 u127 127),Z7743,Z1126⟩,⟨Z1960,(R Z5662 u127 127),Z1960,Z1960⟩,⟨(R u23 Z2840 23),Z6718,(R u23 Z2840 23),(R u23 Z2840 23)⟩⟩,⟨⟨(R u65 Z431 65),Z4478,Z7255,(R u65 Z431 65)⟩,⟨Z1365,Z5365,Z1365,Z1365⟩,⟨(R u108 Z2166 108),Z5761,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3231,(R Z6811 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z680,(R Z4670 u127 127),Z7439,Z680⟩,⟨Z1580,Z5464,Z1580,Z1580⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z5856 u127 127),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3583,Z6893,Z3583,Z3583⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z4997,Z7602,(R (R Z941 u3 3) u20 20)⟩,⟨Z1767,Z5552,Z1767,Z1767⟩,⟨Z2634,Z6288,Z2634,Z2634⟩,⟨Z3786,Z7045,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4322,Z7180,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5284 u127 127),Z7766,(R (R Z1208 u8 8) u20 20)⟩,⟨(R u71 Z2013 71),Z5682,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u64 Z2896 64),Z6739,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R Z489 u76 76),Z4518,(R Z7275 u99 99),(R Z489 u76 76)⟩,⟨Z1394,(R Z5389 u127 127),Z1394,Z1394⟩,⟨(R u108 Z2221 108),(R Z5785 u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3337,Z6829,Z3337,Z3337⟩⟩,⟨⟨Z704,(R (R Z4728 u120 120) u127 127),(R Z7461 u99 99),Z704⟩,⟨Z1640,Z5482,Z1640,Z1640⟩,⟨(R (R Z2476 u44 44) u46 46),Z5992,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3647,Z6912,Z3647,Z3647⟩⟩,⟨⟨(R u84 Z1009 84),Z5025,(R Z7636 u99 99),(R u84 Z1009 84)⟩,⟨Z1837,(R Z5581 u120 120),Z1837,Z1837⟩,⟨Z2672,Z6416,Z2672,Z2672⟩,⟨Z3840,Z7069,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,Z7101,(R u65 Z25 65)⟩,⟨(R Z1072 u87 87),Z5198,Z7673,(R Z1072 u87 87)⟩,⟨Z1900,(R Z5622 u120 120),Z1900,Z1900⟩,⟨Z2749,Z6524,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z322 71),Z4376,Z7212,(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),Z5317,(R Z7824 u99 99),(R u121 Z1280 121)⟩,⟨Z2074,Z5712,Z2074,Z2074⟩,⟨Z3018,Z6762,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z558 12),(R Z4580 u120 120),Z7326,(R u12 Z558 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5424,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5811 u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3443,Z6854,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z845 65),Z4947,Z7522,(R u65 Z845 65)⟩,⟨Z1712,Z5510,Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z6124,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3710,Z6963,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4220,Z7129,(R u1 Z41 1)⟩,⟨Z1107,Z5222,(R Z7716 u99 99),Z1107⟩,⟨Z1931,(R Z5644 u120 120),Z1931,Z1931⟩,⟨(R u126 Z2816 126),(R Z6632 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4442,Z7238,(R u1 Z389 1)⟩,⟨(R Z1338 u122 122),Z5346,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2125 121),(R Z5742 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6791,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z647 u79 79),Z4624,(R Z7416 u99 99),(R Z647 u79 79)⟩,⟨(R u126 Z1539 126),Z5443,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2390 126),(R Z5834 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3534,Z6876,Z3534,Z3534⟩⟩,⟨⟨Z899,(R Z4976 u120 120),Z7585,Z899⟩,⟨Z1750,Z5536,Z1750,Z1750⟩,⟨(R Z2608 u122 122),Z6232,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3754,Z7001,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4278,(R Z7156 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u23 (R u7 Z1135 7) 23),Z5262,(R Z7748 u99 99),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z1965,Z5666,Z1965,Z1965⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z6722,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z453 12),Z4486,Z7259,(R u12 Z453 12)⟩,⟨Z1375,(R Z5370 u120 120),Z1375,Z1375⟩,⟨(R u108 Z2177 108),(R Z5767 u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6816,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z685,(R Z4684 u120 120),Z7445,Z685⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5468,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2432,(R Z5863 u120 120),Z2432,Z2432⟩,⟨Z3593,Z6898,Z3593,Z3593⟩⟩,⟨⟨(R u84 Z997 84),Z5006,Z7607,(R u84 Z997 84)⟩,⟨(R (R Z1790 u3 3) u39 39),Z5562,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2646,Z6316,Z2646,Z2646⟩,⟨Z3799,Z7050,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z4332,Z7189,(R (R Z269 u5 5) u8 8)⟩,⟨(R u84 Z1225 84),Z5292,Z7770,(R u84 Z1225 84)⟩,⟨(R Z2024 u99 99),Z5687,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z2941 57),Z6743,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,Z4528,Z7280,Z493⟩,⟨(R u12 Z1406 12),(R Z5396 u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R Z2241 u99 99),Z5791,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3355,Z6836,Z3355,Z3355⟩⟩,⟨⟨(R u12 Z777 12),Z4927,Z7467,(R u12 Z777 12)⟩,⟨Z1649,Z5488,Z1649,Z1649⟩,⟨Z2489,Z6012,Z2489,Z2489⟩,⟨Z3656,Z6919,Z3656,Z3656⟩⟩,⟨⟨(R u84 Z1013 84),Z5030,(R Z7645 u99 99),(R u84 Z1013 84)⟩,⟨Z1857,Z5588,Z1857,Z1857⟩,⟨(R (R Z2691 u20 20) u60 60),Z6440,(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩,⟨Z3866,Z7073,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4058,Z7079,(R u1 Z6 1)⟩,⟨(R u84 Z1019 84),(R Z5041 u127 127),Z7651,(R u84 Z1019 84)⟩,⟨(R u108 Z1862 108),Z5594,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u84 Z2702 84),Z6464,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z289,Z4346,Z7194,Z289⟩,⟨(R u57 Z1244 57),Z5299,(R Z7779 u99 99),(R u57 Z1244 57)⟩,⟨Z2047,(R Z5697 u127 127),Z2047,Z2047⟩,⟨(R u121 Z2954 121),Z6749,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4544 u120 120),Z7291,(R (R Z540 u76 76) u79 79)⟩,⟨(R u84 Z1425 84),(R Z5407 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5797,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3375,(R Z6841 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z804,Z4932,Z7481,Z804⟩,⟨(R Z1658 u128 128),Z5494,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2504 u128 128),Z6044,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3670,(R Z6925 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4104,Z7110,(R u65 Z30 65)⟩,⟨Z1077,(R Z5207 u127 127),Z7689,Z1077⟩,⟨Z1909,(R Z5629 u120 120),Z1909,Z1909⟩,⟨Z2761,Z6548,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z362 71),Z4404,Z7221,(R u71 Z362 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5322,Z7840,(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2081 u120 120),Z5719,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3033 57),Z6770,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u12 Z572 12) u44 44),Z4596,(R Z7355 u99 99),(R (R u12 Z572 12) u44 44)⟩,⟨Z1487,(R Z5430 u127 127),Z1487,Z1487⟩,⟨Z2342,Z5819,Z2342,Z2342⟩,⟨Z3458,Z6860,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z854 65),Z4954,Z7531,(R u65 Z854 65)⟩,⟨Z1730,Z5517,Z1730,Z1730⟩,⟨(R (R Z2581 u54 54) u58 58),Z6176,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3718,Z6976,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4240,Z7135,(R u65 Z62 65)⟩,⟨Z1116,Z5236,Z7735,Z1116⟩,⟨Z1951,Z5653,Z1951,Z1951⟩,⟨Z2827,Z6680,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z418 65),(R Z4460 u120 120),Z7247,(R u65 Z418 65)⟩,⟨Z1346,Z5352,Z1346,Z1346⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5751 u120 120) u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3199 126),(R Z6799 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z653,Z4650,Z7428,Z653⟩,⟨(R u126 Z1546 126),Z5456,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,(R Z5844 u120 120),Z2401,Z2401⟩,⟨Z3568,Z6886,Z3568,Z3568⟩⟩,⟨⟨(R u84 Z905 84),Z4984,Z7592,(R u84 Z905 84)⟩,⟨Z1758,Z5542,Z1758,Z1758⟩,⟨Z2619,Z6252,Z2619,Z2619⟩,⟨Z3775,Z7037,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4302 u120 120),Z7171,(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5269,Z7754,(R u23 (R u7 Z1145 7) 23)⟩,⟨Z1972,Z5673,Z1972,Z1972⟩,⟨(R u64 Z2883 64),Z6731,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z476,Z4496,(R Z7265 u99 99),Z476⟩,⟨Z1387,Z5377,Z1387,Z1387⟩,⟨Z2202,Z5775,Z2202,Z2202⟩,⟨Z3320,Z6821,Z3320,Z3320⟩⟩,⟨⟨Z693,(R Z4700 u120 120),Z7451,Z693⟩,⟨Z1614,Z5474,Z1614,Z1614⟩,⟨(R (R Z2452 u79 79) u127 127),Z5960,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3632,Z6904,Z3632,Z3632⟩⟩,⟨⟨(R u84 Z1002 84),Z5016,Z7618,(R u84 Z1002 84)⟩,⟨Z1822,(R Z5571 u127 127),Z1822,Z1822⟩,⟨(R Z2662 u99 99),Z6352,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3806,Z7055,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4072,Z7085,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1023,Z5047,Z7659,Z1023⟩,⟨Z1871,Z5602,Z1871,Z1871⟩,⟨Z2719,Z6484,Z2719,Z2719⟩⟩,⟨⟨Z294,Z4356,Z7199,Z294⟩,⟨(R u121 Z1268 121),(R Z5304 u120 120),(R Z7798 u99 99),(R u121 Z1268 121)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5702 u120 120),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u121 Z2958 121),Z6754,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4560,Z7297,(R u12 Z547 12)⟩,⟨(R u124 Z1433 124),(R Z5412 u120 120),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5802,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3422,Z6846,Z3422,Z3422⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4938,Z7491,(R (R Z809 u76 76) u79 79)⟩,⟨(R u1 Z1672 1),Z5499,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z6060,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3689,Z6936,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4196,Z7118,(R u65 Z34 65)⟩,⟨(R Z1097 u30 30),Z5212,Z7695,(R Z1097 u30 30)⟩,⟨Z1920,(R Z5635 u120 120),Z1920,Z1920⟩,⟨Z2769,Z6568,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z366 71),(R Z4420 u127 127),Z7226,(R u71 Z366 71)⟩,⟨Z1316,Z5336,Z1316,Z1316⟩,⟨(R u57 Z2089 57),(R Z5729 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z6782,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z4604,Z7398,(R (R Z621 u5 5) u15 15)⟩,⟨Z1497,Z5434,Z1497,Z1497⟩,⟨Z2347,Z5824,Z2347,Z2347⟩,⟨Z3475,(R Z6864 u99 99),Z3475,Z3475⟩⟩,⟨⟨Z882,Z4959,(R Z7571 u99 99),Z882⟩,⟨Z1738,Z5526,Z1738,Z1738⟩,⟨Z2589,Z6192,Z2589,Z2589⟩,⟨Z3733,Z6993,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4256,(R Z7145 u99 99),(R u65 Z66 65)⟩,⟨Z1123,(R Z5246 u127 127),Z7740,Z1123⟩,⟨Z1955,Z5658,Z1955,Z1955⟩,⟨(R u23 Z2834 23),Z6715,(R u23 Z2834 23),(R u23 Z2834 23)⟩⟩,⟨⟨(R u65 Z427 65),Z4472,Z7251,(R u65 Z427 65)⟩,⟨Z1362,(R Z5362 u127 127),Z1362,Z1362⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5757,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R u126 (R Z3210 u122 122) 126) u128 128),Z6808,(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4660,Z7435,(R (R Z675 u30 30) u46 46)⟩,⟨Z1557,Z5460,Z1557,Z1557⟩,⟨Z2413,(R (R Z5851 u120 120) u127 127),Z2413,Z2413⟩,⟨Z3574,Z6890,Z3574,Z3574⟩⟩,⟨⟨Z915,(R Z4990 u127 127),Z7597,Z915⟩,⟨Z1762,(R Z5548 u120 120),Z1762,Z1762⟩,⟨Z2629,Z6272,Z2629,Z2629⟩,⟨Z3782,Z7042,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4316,Z7177,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,Z5277,Z7760,Z1182⟩,⟨Z1976,(R Z5679 u127 127),Z1976,Z1976⟩,⟨(R u64 Z2887 64),Z6736,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z486,(R Z4510 u127 127),Z7270,Z486⟩,⟨Z1391,Z5383,Z1391,Z1391⟩,⟨(R Z2213 u44 44),(R Z5780 u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3326,Z6826,Z3326,Z3326⟩⟩,⟨⟨Z701,(R Z4718 u127 127),Z7456,Z701⟩,⟨Z1635,(R Z5478 u120 120),Z1635,Z1635⟩,⟨Z2463,Z5980,Z2463,Z2463⟩,⟨Z3642,Z6908,Z3642,Z3642⟩⟩,⟨⟨(R u84 Z1006 84),Z5022,Z7631,(R u84 Z1006 84)⟩,⟨Z1830,Z5577,Z1830,Z1830⟩,⟨Z2666,Z6404,Z2666,Z2666⟩,⟨Z3833,Z7060,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,Z7097,(R u65 Z22 65)⟩,⟨(R u23 Z1038 23),(R Z5053 u127 127),(R Z7667 u99 99),(R u23 Z1038 23)⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z5616 u127 127),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6508 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z298,(R Z4368 u127 127),Z7203,Z298⟩,⟨(R u121 Z1276 121),(R (R Z5311 u120 120) u127 127),Z7810,(R u121 Z1276 121)⟩,⟨Z2067,Z5709,Z2067,Z2067⟩,⟨(R u121 Z2962 121),Z6758,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z552 12),Z4570,Z7310,(R u12 Z552 12)⟩,⟨Z1461,Z5420,Z1461,Z1461⟩,⟨Z2310,Z5807,Z2310,Z2310⟩,⟨Z3437,Z6850,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z827 1),Z4943,Z7503,(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),(R Z5505 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z6108,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3696,Z6940,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4212,Z7125,(R u1 Z38 1)⟩,⟨Z1104,Z5218,(R Z7705 u99 99),Z1104⟩,⟨Z1924,(R Z5640 u120 120),Z1924,Z1924⟩,⟨(R u126 Z2806 126),Z6592,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4432,Z7232,(R u71 Z370 71)⟩,⟨Z1331,Z5343,Z1331,Z1331⟩,⟨(R u121 Z2119 121),Z5738,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 (R u108 Z3107 108) 124),(R Z6786 u99 99),(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨Z635,(R Z4618 u127 127),Z7411,Z635⟩,⟨(R u126 Z1533 126),Z5439,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2384 126),(R Z5829 u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3498,Z6869,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z891 84),(R Z4965 u127 127),Z7577,(R u84 Z891 84)⟩,⟨Z1744,Z5532,Z1744,Z1744⟩,⟨Z2602,Z6212,Z2602,Z2602⟩,⟨Z3739,Z6998,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4268,Z7151,(R u65 Z70 65)⟩,⟨Z1127,Z5258,Z7745,Z1127⟩,⟨Z1961,Z5663,Z1961,Z1961⟩,⟨(R u23 Z2843 23),Z6719,(R u23 Z2843 23),(R u23 Z2843 23)⟩⟩,⟨⟨Z436,Z4480,Z7256,Z436⟩,⟨Z1366,Z5366,Z1366,Z1366⟩,⟨Z2171,Z5762,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6812,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z682,(R Z4672 u127 127),Z7442,Z682⟩,⟨(R (R Z1600 u79 79) u87 87),Z5465,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R (R Z2427 u15 15) u39 39),(R Z5857 u120 120),(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3585,(R Z6894 u99 99),Z3585,Z3585⟩⟩,⟨⟨(R u84 Z945 84),(R Z4999 u120 120),Z7603,(R u84 Z945 84)⟩,⟨Z1773,(R Z5556 u120 120),Z1773,Z1773⟩,⟨Z2635,Z6292,Z2635,Z2635⟩,⟨Z3787,(R Z7046 u99 99),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z247,Z4324,Z7183,Z247⟩,⟨(R u84 Z1219 84),Z5285,Z7767,(R u84 Z1219 84)⟩,⟨(R u71 Z2018 71),Z5683,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2897,Z6740,Z2897,Z2897⟩⟩,⟨⟨(R Z490 u76 76),Z4520,(R Z7276 u99 99),(R Z490 u76 76)⟩,⟨Z1395,Z5390,Z1395,Z1395⟩,⟨(R u108 Z2222 108),(R (R Z5787 u120 120) u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3351,Z6831,Z3351,Z3351⟩⟩,⟨⟨Z758,Z4921,Z7463,Z758⟩,⟨Z1643,Z5483,Z1643,Z1643⟩,⟨(R u108 Z2481 108),Z5996,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3649,Z6914,Z3649,Z3649⟩⟩,⟨⟨(R u84 Z1010 84),(R Z5026 u120 120),Z7637,(R u84 Z1010 84)⟩,⟨(R Z1839 u44 44),(R Z5583 u127 127),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2678,(R Z6424 u99 99),Z2678,Z2678⟩,⟨Z3841,Z7070,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,Z7102,(R u65 Z26 65)⟩,⟨(R Z1073 u87 87),Z5202,Z7676,(R Z1073 u87 87)⟩,⟨Z1902,(R Z5624 u127 127),Z1902,Z1902⟩,⟨Z2751,Z6532,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z326 71),Z4384,Z7215,(R u71 Z326 71)⟩,⟨Z1282,Z5318,(R Z7825 u99 99),Z1282⟩,⟨(R Z2077 u120 120),Z5713,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3029 57),Z6763,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z560 12),(R Z4586 u127 127),Z7329,(R u12 Z560 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5425,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5813 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,Z6855,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z847 65),(R Z4949 u120 120),Z7523,(R u65 Z847 65)⟩,⟨Z1723,Z5511,Z1723,Z1723⟩,⟨(R u121 Z2551 121),Z6128,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3712,Z6968,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4224,(R Z7130 u99 99),(R u1 Z42 1)⟩,⟨Z1108,Z5231,(R Z7717 u99 99),Z1108⟩,⟨Z1937,(R Z5646 u127 127),Z1937,Z1937⟩,⟨(R u126 Z2818 126),(R Z6636 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4450,Z7239,(R u1 Z392 1)⟩,⟨(R Z1339 u122 122),Z5347,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2126 121),(R Z5744 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6792,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z649 u79 79),Z4628,Z7417,(R Z649 u79 79)⟩,⟨(R u126 Z1541 126),Z5450,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2391 126),(R (R Z5836 u120 120) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3550,Z6881,Z3550,Z3550⟩⟩,⟨⟨(R u84 Z901 84),(R Z4978 u127 127),Z7588,(R u84 Z901 84)⟩,⟨Z1753,Z5537,Z1753,Z1753⟩,⟨(R Z2610 u122 122),Z6236,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3756,Z7010,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4280,Z7164,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5263,(R Z7749 u99 99),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z1966,Z5668,Z1966,Z1966⟩,⟨(R (R Z2874 u87 87) u120 120),Z6723,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨(R u12 Z456 12),Z4488,Z7260,(R u12 Z456 12)⟩,⟨Z1378,(R Z5372 u127 127),Z1378,Z1378⟩,⟨Z2180,Z5768,Z2180,Z2180⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6817,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z689,(R Z4690 u127 127),(R Z7446 u99 99),Z689⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5469,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2438,(R Z5865 u127 127),Z2438,Z2438⟩,⟨Z3594,Z6899,Z3594,Z3594⟩⟩,⟨⟨(R u84 Z998 84),Z5007,(R Z7612 u99 99),(R u84 Z998 84)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5563 u120 120),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2652,(R Z6324 u99 99),Z2652,Z2652⟩,⟨Z3800,Z7051,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z4334,Z7190,(R (R Z270 u5 5) u8 8)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5293,Z7771,(R (R Z1232 u87 87) u120 120)⟩,⟨Z2030,(R Z5690 u120 120),Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z6745,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z497 12),Z4530,Z7284,(R u12 Z497 12)⟩,⟨(R (R Z1416 u20 20) u60 60),Z5399,(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨(R u108 Z2269 108),Z5792,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3357,Z6837,Z3357,Z3357⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),Z4928,(R Z7469 u99 99),(R (R Z782 u8 8) u15 15)⟩,⟨(R Z1654 u128 128),Z5489,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u108 Z2491 108),Z6020,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3658,Z6920,Z3658,Z3658⟩⟩,⟨⟨(R u84 Z1014 84),Z5031,Z7646,(R u84 Z1014 84)⟩,⟨(R u108 Z1858 108),Z5589,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u124 Z2694 124),Z6448,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3868,Z7074,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4060,Z7080,(R u1 Z7 1)⟩,⟨(R u84 Z1020 84),Z5042,Z7652,(R u84 Z1020 84)⟩,⟨Z1863,(R Z5595 u120 120),Z1863,Z1863⟩,⟨(R u124 Z2706 124),(R Z6468 u99 99),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z290,Z4348,(R Z7195 u99 99),Z290⟩,⟨(R u57 Z1248 57),(R Z5300 u120 120),(R Z7780 u99 99),(R u57 Z1248 57)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5698,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u121 Z2955 121),Z6751,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4552 u127 127),Z7293,(R (R Z541 u76 76) u79 79)⟩,⟨(R u124 Z1427 124),Z5408,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5798,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3376,Z6842,Z3376,Z3376⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4934 u120 120),Z7482,(R (R Z805 u76 76) u79 79)⟩,⟨Z1659,Z5495,Z1659,Z1659⟩,⟨Z2507,Z6048,Z2507,Z2507⟩,⟨Z3671,Z6932,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4108,Z7112,(R u65 Z31 65)⟩,⟨Z1079,Z5208,(R Z7690 u99 99),Z1079⟩,⟨Z1911,(R Z5631 u127 127),Z1911,Z1911⟩,⟨Z2764,Z6552,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z363 71),Z4406,Z7222,(R u71 Z363 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5323,Z7841,(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2082 u120 120),Z5720,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3034 57),(R Z6772 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,Z4598,Z7357,Z599⟩,⟨Z1490,Z5431,Z1490,Z1490⟩,⟨Z2344,(R Z5820 u120 120),Z2344,Z2344⟩,⟨Z3469,Z6861,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z856 65),Z4956,Z7560,(R u65 Z856 65)⟩,⟨Z1734,Z5521,Z1734,Z1734⟩,⟨(R (R Z2582 u54 54) u58 58),Z6180,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3719,Z6977,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4244 u120 120),Z7136,(R u65 Z63 65)⟩,⟨Z1118,Z5239,Z7736,Z1118⟩,⟨Z1952,Z5654,Z1952,Z1952⟩,⟨(R u23 Z2829 23),Z6708,(R u23 Z2829 23),(R u23 Z2829 23)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4466 u127 127),Z7248,(R u65 Z421 65)⟩,⟨Z1347,Z5355,Z1347,Z1347⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5753,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6803,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z654,Z4652,Z7429,Z654⟩,⟨Z1547,Z5457,Z1547,Z1547⟩,⟨Z2402,(R Z5846 u127 127),Z2402,Z2402⟩,⟨Z3569,Z6887,Z3569,Z3569⟩⟩,⟨⟨(R u84 Z906 84),Z4985,Z7594,(R u84 Z906 84)⟩,⟨Z1759,Z5543,Z1759,Z1759⟩,⟨Z2620,Z6256,Z2620,Z2620⟩,⟨Z3776,Z7038,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4304 u120 120),Z7173,(R u84 Z179 84)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z5270,Z7756,(R u23 (R u7 Z1146 7) 23)⟩,⟨Z1973,Z5675,Z1973,Z1973⟩,⟨Z2884,Z6732,Z2884,Z2884⟩⟩,⟨⟨Z483,Z4498,Z7266,Z483⟩,⟨Z1388,(R Z5379 u120 120),Z1388,Z1388⟩,⟨Z2207,(R Z5776 u120 120),Z2207,Z2207⟩,⟨Z3321,(R Z6822 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z695,(R Z4706 u127 127),Z7452,Z695⟩,⟨Z1623,Z5475,Z1623,Z1623⟩,⟨(R (R Z2453 u79 79) u127 127),Z5964,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3633,Z6905,Z3633,Z3633⟩⟩,⟨⟨(R u84 Z1003 84),(R Z5018 u120 120),Z7621,(R u84 Z1003 84)⟩,⟨Z1824,Z5573,Z1824,Z1824⟩,⟨(R Z2663 u99 99),Z6356,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3818,Z7056,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4074,Z7087,(R u65 Z19 65)⟩,⟨(R u23 Z1025 23),(R Z5048 u120 120),(R Z7660 u99 99),(R u23 Z1025 23)⟩,⟨Z1879,(R Z5607 u127 127),Z1879,Z1879⟩,⟨Z2735,Z6492,Z2735,Z2735⟩⟩,⟨⟨Z295,(R Z4358 u120 120),Z7200,Z295⟩,⟨(R u121 Z1270 121),(R Z5306 u127 127),(R Z7800 u99 99),(R u121 Z1270 121)⟩,⟨Z2057,(R Z5704 u127 127),Z2057,Z2057⟩,⟨(R u121 Z2959 121),Z6755,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4562,Z7298,(R u12 Z548 12)⟩,⟨(R u124 (R u84 Z1435 84) 124),(R Z5414 u127 127),(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5803,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3427,Z6847,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),Z4939,Z7495,(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5500 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6064,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3690,Z6937,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z35,Z4200,Z7120,Z35⟩,⟨(R (R Z1098 u30 30) u54 54),Z5215,Z7696,(R (R Z1098 u30 30) u54 54)⟩,⟨Z1921,(R Z5637 u127 127),Z1921,Z1921⟩,⟨Z2770,(R Z6576 u99 99),Z2770,Z2770⟩⟩,⟨⟨(R u71 Z367 71),Z4422,Z7227,(R u71 Z367 71)⟩,⟨Z1322,(R Z5337 u120 120),Z1322,Z1322⟩,⟨(R u57 Z2095 57),Z5734,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z6783,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z4608,Z7401,(R (R Z625 u5 5) u15 15)⟩,⟨Z1498,Z5435,Z1498,Z1498⟩,⟨(R u126 Z2377 126),(R Z5825 u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3489,(R Z6866 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R Z885 u20 20),Z4960,Z7572,(R Z885 u20 20)⟩,⟨Z1739,Z5528,Z1739,Z1739⟩,⟨Z2596,Z6196,Z2596,Z2596⟩,⟨Z3735,(R Z6994 u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4260,Z7147,(R u65 Z67 65)⟩,⟨Z1124,Z5247,(R Z7741 u99 99),Z1124⟩,⟨Z1956,Z5659,Z1956,Z1956⟩,⟨Z2836,Z6716,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z428 65),Z4474,Z7252,(R u65 Z428 65)⟩,⟨Z1363,Z5363,Z1363,Z1363⟩,⟨(R u108 Z2163 108),(R Z5758 u120 120),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u64 Z3219 64),Z6809,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4662 u120 120),Z7436,(R (R Z678 u30 30) u46 46)⟩,⟨Z1560,(R Z5461 u120 120),Z1560,Z1560⟩,⟨(R (R Z2423 u15 15) u39 39),Z5853,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3581,Z6891,Z3581,Z3581⟩⟩,⟨⟨Z917,Z4992,(R Z7598 u99 99),Z917⟩,⟨Z1763,(R Z5550 u127 127),Z1763,Z1763⟩,⟨Z2632,Z6276,Z2632,Z2632⟩,⟨Z3783,Z7043,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4318,Z7178,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u23 Z1184 23),Z5279,Z7761,(R u23 Z1184 23)⟩,⟨(R u71 Z2007 71),Z5680,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2888,Z6737,Z2888,Z2888⟩⟩,⟨⟨(R Z487 u76 76),(R Z4512 u127 127),Z7271,(R Z487 u76 76)⟩,⟨Z1392,Z5384,Z1392,Z1392⟩,⟨(R u108 Z2216 108),(R Z5782 u127 127),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3327,Z6827,Z3327,Z3327⟩⟩,⟨⟨Z702,(R Z4720 u127 127),Z7459,Z702⟩,⟨Z1637,(R Z5480 u127 127),Z1637,Z1637⟩,⟨(R u64 Z2464 64),Z5984,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3644,Z6909,Z3644,Z3644⟩⟩,⟨⟨(R u84 Z1007 84),Z5023,Z7633,(R u84 Z1007 84)⟩,⟨Z1831,(R Z5578 u120 120),Z1831,Z1831⟩,⟨Z2667,Z6408,Z2667,Z2667⟩,⟨Z3837,(R Z7061 u99 99),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4086,Z7099,(R u65 Z23 65)⟩,⟨Z1058,(R (R Z5055 u120 120) u127 127),(R Z7668 u99 99),Z1058⟩,⟨Z1898,Z5617,Z1898,Z1898⟩,⟨Z2746,Z6512,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z318 71),Z4372,Z7204,(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),Z5314,(R Z7821 u99 99),(R u121 Z1277 121)⟩,⟨Z2069,Z5710,Z2069,Z2069⟩,⟨(R u121 Z2963 121),Z6759,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z554 12),Z4576,Z7322,(R u12 Z554 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5421,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2313,(R Z5808 u120 120),Z2313,Z2313⟩,⟨Z3439,Z6851,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z840 65),Z4944,Z7506,(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),(R (R Z5507 u120 120) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z6112,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3707,Z6949,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4216,Z7127,(R u1 Z39 1)⟩,⟨Z1105,(R Z5219 u120 120),Z7707,Z1105⟩,⟨Z1925,(R Z5642 u127 127),Z1925,Z1925⟩,⟨(R u126 Z2807 126),Z6596,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z386,Z4434,Z7233,Z386⟩,⟨(R Z1336 u122 122),Z5344,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2121 121),Z5739,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R u108 Z3117 108) 124),Z6788,(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨Z644,(R Z4620 u127 127),Z7413,Z644⟩,⟨(R u126 Z1535 126),(R Z5440 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),(R Z5831 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3505,Z6872,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z892 84),Z4966,Z7578,(R u84 Z892 84)⟩,⟨Z1746,Z5533,Z1746,Z1746⟩,⟨Z2605,Z6216,Z2605,Z2605⟩,⟨Z3750,Z6999,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4274,(R Z7153 u99 99),(R u65 Z71 65)⟩,⟨Z1128,Z5259,Z7746,Z1128⟩,⟨Z1962,Z5664,Z1962,Z1962⟩,⟨(R Z2846 u39 39),Z6720,(R Z2846 u39 39),(R Z2846 u39 39)⟩⟩,⟨⟨Z440,Z4482,Z7257,Z440⟩,⟨Z1372,Z5367,Z1372,Z1372⟩,⟨(R u108 Z2173 108),Z5764,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6813,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z683,Z4676,Z7443,Z683⟩,⟨(R (R Z1602 u79 79) u127 127),Z5466,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2428,(R Z5859 u127 127),Z2428,Z2428⟩,⟨Z3589,Z6895,Z3589,Z3589⟩⟩,⟨⟨(R u84 Z952 84),(R Z5001 u127 127),(R Z7605 u99 99),(R u84 Z952 84)⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5558 u127 127),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2640,Z6300,Z2640,Z2640⟩,⟨Z3789,Z7047,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z267,Z4328,Z7185,Z267⟩,⟨(R u84 Z1220 84),(R Z5289 u120 120),Z7768,(R u84 Z1220 84)⟩,⟨(R u71 Z2019 71),(R Z5684 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z2898 64),(R Z6741 u99 99),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z491,Z4524,(R Z7277 u99 99),Z491⟩,⟨(R u12 Z1397 12),Z5391,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u108 Z2225 108),Z5789,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3352,(R Z6832 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z770 12),Z4922,Z7465,(R u12 Z770 12)⟩,⟨Z1644,(R Z5485 u120 120),Z1644,Z1644⟩,⟨(R u108 Z2485 108),(R Z6004 u99 99),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3651,Z6915,Z3651,Z3651⟩⟩,⟨⟨(R u84 Z1011 84),(R Z5028 u127 127),Z7643,(R u84 Z1011 84)⟩,⟨(R Z1844 u44 44),(R (R Z5585 u120 120) u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2689 u20 20),Z6428,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3854,Z7071,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4096,Z7104,(R u65 Z27 65)⟩,⟨Z1074,Z5203,Z7679,Z1074⟩,⟨Z1903,Z5625,Z1903,Z1903⟩,⟨Z2755,Z6536,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z329 71),Z4388,Z7217,(R u71 Z329 71)⟩,⟨Z1288,Z5319,(R Z7830 u99 99),Z1288⟩,⟨Z2078,(R Z5714 u120 120),Z2078,Z2078⟩,⟨(R u57 Z3030 57),Z6764,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z563 12),(R Z4588 u127 127),Z7333,(R u12 Z563 12)⟩,⟨Z1475,Z5426,Z1475,Z1475⟩,⟨Z2332,(R (R Z5815 u120 120) u127 127),Z2332,Z2332⟩,⟨Z3446,(R Z6856 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z849 65),(R Z4951 u127 127),(R Z7524 u99 99),(R u65 Z849 65)⟩,⟨Z1724,Z5512,Z1724,Z1724⟩,⟨Z2556,Z6132,Z2556,Z2556⟩,⟨Z3713,Z6972,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4228,Z7131,(R u1 Z43 1)⟩,⟨Z1112,(R Z5232 u120 120),Z7724,Z1112⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5647 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2821 u120 120),(R Z6644 u99 99),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4452,Z7240,(R u1 Z398 1)⟩,⟨(R Z1340 u122 122),Z5348,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2128 121),(R Z5746 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6794,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z650,Z4636,Z7418,Z650⟩,⟨(R u126 Z1542 126),(R Z5451 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2393 126),Z5838,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3563,Z6882,Z3563,Z3563⟩⟩,⟨⟨(R u84 Z902 84),Z4979,Z7589,(R u84 Z902 84)⟩,⟨Z1755,Z5538,Z1755,Z1755⟩,⟨(R Z2611 u122 122),Z6240,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3757,Z7011,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4286,Z7165,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R Z5265 u120 120),(R Z7751 u99 99),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z1968,(R Z5669 u120 120),Z1968,Z1968⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),Z6725,(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z459,Z4490,Z7262,Z459⟩,⟨Z1379,Z5373,Z1379,Z1379⟩,⟨(R Z2187 u122 122),Z5770,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6818,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z690,(R Z4692 u127 127),Z7447,Z690⟩,⟨Z1606,(R Z5470 u120 120),Z1606,Z1606⟩,⟨(R Z2449 u79 79),(R (R Z5867 u120 120) u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3595,Z6900,Z3595,Z3595⟩⟩,⟨⟨(R u84 Z999 84),(R Z5009 u120 120),(R Z7613 u99 99),(R u84 Z999 84)⟩,⟨Z1818,(R Z5565 u127 127),Z1818,Z1818⟩,⟨Z2657,Z6328,Z2657,Z2657⟩,⟨Z3801,Z7052,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),Z4340,Z7191,(R (R Z271 u5 5) u8 8)⟩,⟨Z1235,Z5294,Z7774,Z1235⟩,⟨Z2041,(R Z5692 u127 127),Z2041,Z2041⟩,⟨(R u57 Z2946 57),Z6746,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4532,Z7285,(R u12 Z503 12)⟩,⟨Z1421,(R Z5400 u120 120),Z1421,Z1421⟩,⟨(R u108 Z2270 108),(R Z5793 u120 120),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3359,Z6838,Z3359,Z3359⟩⟩,⟨⟨Z798,Z4929,(R Z7471 u99 99),Z798⟩,⟨(R Z1655 u128 128),Z5490,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u108 Z2493 108),Z6028,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3661,Z6922,Z3661,Z3661⟩⟩,⟨⟨(R u84 Z1015 84),(R Z5033 u120 120),Z7647,(R u84 Z1015 84)⟩,⟨(R u108 Z1859 108),Z5590,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u84 Z2696 84),Z6452,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3875,(R Z7075 u99 99),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4064,Z7083,(R u1 Z15 1)⟩,⟨(R u84 Z1021 84),(R Z5044 u120 120),(R Z7653 u99 99),(R u84 Z1021 84)⟩,⟨(R u108 Z1864 108),(R Z5597 u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u124 (R u84 Z2707 84) 124),Z6472,(R u124 (R u84 Z2707 84) 124),(R u124 (R u84 Z2707 84) 124)⟩⟩,⟨⟨Z291,Z4350,Z7196,Z291⟩,⟨(R u57 Z1251 57),(R Z5302 u127 127),Z7789,(R u57 Z1251 57)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5699 u120 120),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u121 Z2956 121),Z6752,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4554,Z7294,(R Z543 u76 76)⟩,⟨(R u124 (R u84 Z1429 84) 124),(R Z5409 u120 120),(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,⟨(R u108 Z2279 108),(R Z5799 u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3380,Z6843,Z3380,Z3380⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4936 u127 127),Z7486,(R (R Z806 u76 76) u79 79)⟩,⟨(R u1 Z1663 1),(R Z5496 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6052,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3675,Z6933,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4112 u120 120),Z7113,(R u65 Z32 65)⟩,⟨Z1082,Z5209,Z7692,Z1082⟩,⟨Z1914,Z5632,Z1914,Z1914⟩,⟨Z2766,Z6560,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z364 71),Z4408,Z7224,(R u71 Z364 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5324 u120 120),Z7842,(R (R Z1313 u30 30) u58 58)⟩,⟨Z2083,Z5725,Z2083,Z2083⟩,⟨(R u124 (R u121 Z3046 121) 124),Z6780,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z609,Z4600,Z7359,Z609⟩,⟨Z1495,Z5432,Z1495,Z1495⟩,⟨Z2345,(R Z5822 u127 127),Z2345,Z2345⟩,⟨Z3470,Z6862,Z3470,Z3470⟩⟩,⟨⟨Z859,Z4957,Z7568,Z859⟩,⟨Z1735,Z5522,Z1735,Z1735⟩,⟨(R (R Z2585 u54 54) u58 58),Z6184,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3721,Z6982,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4252 u127 127),Z7140,(R u65 Z64 65)⟩,⟨Z1119,Z5243,Z7738,Z1119⟩,⟨Z1953,Z5655,Z1953,Z1953⟩,⟨Z2830,Z6713,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z422 65),(R Z4468 u127 127),Z7249,(R u65 Z422 65)⟩,⟨Z1349,Z5357,Z1349,Z1349⟩,⟨(R (R Z2160 u44 44) u58 58),Z5755,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3208 126),Z6806,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z657,Z4654,Z7433,Z657⟩,⟨Z1553,Z5458,Z1553,Z1553⟩,⟨Z2404,(R Z5847 u120 120),Z2404,Z2404⟩,⟨Z3570,Z6888,Z3570,Z3570⟩⟩,⟨⟨Z908,Z4987,Z7595,Z908⟩,⟨Z1760,Z5544,Z1760,Z1760⟩,⟨Z2623,Z6260,Z2623,Z2623⟩,⟨Z3778,Z7040,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4310 u127 127),Z7174,(R u84 Z183 84)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5274 u120 120),Z7757,(R u23 (R u7 Z1148 7) 23)⟩,⟨Z1974,Z5676,Z1974,Z1974⟩,⟨Z2885,Z6733,Z2885,Z2885⟩⟩,⟨⟨Z484,(R Z4502 u120 120),Z7267,Z484⟩,⟨Z1389,(R Z5381 u127 127),Z1389,Z1389⟩,⟨(R Z2210 u44 44),(R Z5778 u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3323,Z6823,Z3323,Z3323⟩⟩,⟨⟨Z699,(R Z4708 u127 127),(R Z7454 u99 99),Z699⟩,⟨Z1633,Z5476,Z1633,Z1633⟩,⟨Z2454,Z5968,Z2454,Z2454⟩,⟨Z3635,Z6906,Z3635,Z3635⟩⟩,⟨⟨(R u84 Z1004 84),(R Z5020 u127 127),Z7622,(R u84 Z1004 84)⟩,⟨Z1825,(R Z5574 u120 120),Z1825,Z1825⟩,⟨(R Z2664 u99 99),Z6360,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3823,Z7058,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4076,Z7090,(R u65 Z20 65)⟩,⟨(R u23 Z1027 23),(R Z5050 u127 127),Z7661,(R u23 Z1027 23)⟩,⟨(R (R Z1893 u5 5) u39 39),Z5613,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6496,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z296,(R Z4360 u120 120),Z7201,Z296⟩,⟨(R u121 Z1271 121),(R Z5307 u120 120),(R Z7801 u99 99),(R u121 Z1271 121)⟩,⟨Z2058,(R (R Z5706 u120 120) u127 127),Z2058,Z2058⟩,⟨(R u121 Z2960 121),Z6756,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u12 Z549 12),Z4564,Z7299,(R u12 Z549 12)⟩,⟨(R u124 (R u84 Z1438 84) 124),(R (R Z5416 u120 120) u127 127),(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z5804 u120 120),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3430,Z6848,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z817 1),Z4940,Z7498,(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R Z5502 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),Z6068,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3691,Z6938,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4204,(R Z7121 u99 99),(R u1 Z36 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5216,Z7697,(R (R Z1102 u30 30) u54 54)⟩,⟨Z1922,Z5638,Z1922,Z1922⟩,⟨Z2771,Z6580,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z368 71),Z4424,Z7228,(R u71 Z368 71)⟩,⟨Z1326,Z5340,Z1326,Z1326⟩,⟨(R u121 Z2115 121),(R Z5735 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),Z6784,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z631,(R Z4610 u120 120),Z7408,Z631⟩,⟨Z1499,Z5437,Z1499,Z1499⟩,⟨(R u126 Z2380 126),(R Z5827 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3491,(R Z6867 u99 99),Z3491,Z3491⟩⟩,⟨⟨(R Z887 u20 20),Z4961,Z7573,(R Z887 u20 20)⟩,⟨Z1740,(R Z5529 u120 120),Z1740,Z1740⟩,⟨Z2598,Z6200,Z2598,Z2598⟩,⟨Z3737,Z6995,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4264,Z7149,(R u65 Z68 65)⟩,⟨Z1125,(R Z5255 u120 120),Z7742,Z1125⟩,⟨Z1957,(R Z5660 u120 120),Z1957,Z1957⟩,⟨(R u23 Z2838 23),Z6717,(R u23 Z2838 23),(R u23 Z2838 23)⟩⟩,⟨⟨(R u65 Z430 65),Z4476,Z7254,(R u65 Z430 65)⟩,⟨Z1364,Z5364,Z1364,Z1364⟩,⟨(R u108 Z2164 108),(R Z5760 u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u64 Z3221 64),Z6810,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z679,(R Z4664 u120 120),(R Z7437 u99 99),Z679⟩,⟨Z1566,(R Z5463 u127 127),Z1566,Z1566⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z5854 u120 120),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3582,Z6892,Z3582,Z3582⟩⟩,⟨⟨(R u23 Z935 23),Z4996,Z7599,(R u23 Z935 23)⟩,⟨Z1764,Z5551,Z1764,Z1764⟩,⟨Z2633,Z6284,Z2633,Z2633⟩,⟨Z3784,Z7044,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4320,Z7179,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,(R Z5282 u120 120),Z7762,Z1197⟩,⟨(R u71 Z2012 71),Z5681,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u64 Z2895 64),Z6738,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4516,(R Z7273 u99 99),(R Z488 u76 76)⟩,⟨Z1393,(R Z5387 u120 120),Z1393,Z1393⟩,⟨(R u108 Z2219 108),(R Z5783 u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3331,Z6828,Z3331,Z3331⟩⟩,⟨⟨Z703,(R (R Z4726 u120 120) u127 127),Z7460,Z703⟩,⟨Z1638,Z5481,Z1638,Z1638⟩,⟨(R u64 Z2474 64),Z5988,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3645,Z6911,Z3645,Z3645⟩⟩,⟨⟨(R u84 Z1008 84),Z5024,Z7634,(R u84 Z1008 84)⟩,⟨Z1834,(R Z5580 u127 127),Z1834,Z1834⟩,⟨Z2669,Z6412,Z2669,Z2669⟩,⟨Z3839,Z7068,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4088,(R Z7100 u99 99),(R u65 Z24 65)⟩,⟨(R Z1070 u87 87),Z5197,(R Z7672 u99 99),(R Z1070 u87 87)⟩,⟨Z1899,Z5618,Z1899,Z1899⟩,⟨Z2748,Z6516,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z319 71),Z4374,Z7205,(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),Z5315,(R Z7822 u99 99),(R u121 Z1279 121)⟩,⟨Z2071,Z5711,Z2071,Z2071⟩,⟨(R (R u121 Z2964 121) u122 122),Z6761,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4578 u120 120),Z7323,(R u12 Z557 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5422,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5810 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3441,Z6853,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z843 65),Z4946,Z7512,(R u65 Z843 65)⟩,⟨(R Z1706 u99 99),Z5509,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2547 121),Z6116,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,Z6961,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4218,Z7128,(R u1 Z40 1)⟩,⟨Z1106,(R Z5221 u127 127),(R Z7713 u99 99),Z1106⟩,⟨Z1928,Z5643,Z1928,Z1928⟩,⟨(R u126 Z2815 126),Z6600,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z387,Z4436,Z7235,Z387⟩,⟨(R Z1337 u122 122),Z5345,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2123 121),(R Z5740 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u124 (R Z3119 u122 122) 124) u128 128),Z6790,(R (R u124 (R Z3119 u122 122) 124) u128 128),(R (R u124 (R Z3119 u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z646 u79 79),Z4622,Z7415,(R Z646 u79 79)⟩,⟨(R u126 Z1536 126),(R Z5442 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2388 126),(R Z5832 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3527,Z6875,Z3527,Z3527⟩⟩,⟨⟨(R u84 Z894 84),Z4970,Z7582,(R u84 Z894 84)⟩,⟨Z1749,Z5535,Z1749,Z1749⟩,⟨(R Z2607 u122 122),Z6224,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3753,Z7000,Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z87,Z4276,(R Z7155 u99 99),Z87⟩,⟨(R u23 (R u7 Z1132 7) 23),Z5261,Z7747,(R u23 (R u7 Z1132 7) 23)⟩,⟨Z1963,Z5665,Z1963,Z1963⟩,⟨Z2863,Z6721,Z2863,Z2863⟩⟩,⟨⟨(R u12 Z452 12),Z4484,(R Z7258 u99 99),(R u12 Z452 12)⟩,⟨Z1373,Z5368,Z1373,Z1373⟩,⟨(R u108 Z2175 108),(R Z5765 u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6815,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z684,(R Z4682 u120 120),Z7444,Z684⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z5467,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2429,(R (R Z5861 u120 120) u127 127),Z2429,Z2429⟩,⟨Z3591,Z6896,Z3591,Z3591⟩⟩,⟨⟨(R Z969 u87 87),Z5005,Z7606,(R Z969 u87 87)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5559,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2644,Z6304,Z2644,Z2644⟩,⟨Z3793,Z7048,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4330,Z7187,(R (R Z268 u5 5) u8 8)⟩,⟨Z1222,(R Z5291 u127 127),(R Z7769 u99 99),Z1222⟩,⟨(R u71 Z2023 71),(R Z5686 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z6742,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4526,Z7278,(R Z492 u76 76)⟩,⟨(R u12 Z1400 12),(R Z5394 u120 120),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2234,Z5790,Z2234,Z2234⟩,⟨Z3353,Z6834,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z771 12),Z4926,Z7466,(R u12 Z771 12)⟩,⟨Z1646,(R Z5487 u127 127),Z1646,Z1646⟩,⟨(R u108 Z2487 108),Z6008,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3653,Z6918,Z3653,Z3653⟩⟩,⟨⟨(R u84 Z1012 84),Z5029,Z7644,(R u84 Z1012 84)⟩,⟨(R u108 Z1855 108),Z5587,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2690 u20 20) u60 60),Z6432,(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩,⟨Z3861,Z7072,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4100,Z7107,(R u65 Z28 65)⟩,⟨(R Z1075 u87 87),Z5204,Z7685,(R Z1075 u87 87)⟩,⟨Z1905,Z5626,Z1905,Z1905⟩,⟨Z2757,Z6540,Z2757,Z2757⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z4392,Z7219,(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1290,Z5320,(R Z7831 u99 99),Z1290⟩,⟨(R Z2079 u120 120),Z5717,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3031 57),Z6767,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u12 Z569 12) u44 44),Z4592,Z7337,(R (R u12 Z569 12) u44 44)⟩,⟨Z1484,Z5427,Z1484,Z1484⟩,⟨Z2336,Z5817,Z2336,Z2336⟩,⟨Z3449,Z6857,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z851 65),Z4952,Z7526,(R u65 Z851 65)⟩,⟨Z1726,Z5515,Z1726,Z1726⟩,⟨Z2560,Z6136,Z2560,Z2560⟩,⟨Z3715,Z6973,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4232,Z7132,(R u1 Z44 1)⟩,⟨Z1114,(R Z5234 u127 127),Z7733,Z1114⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5649 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2825,(R Z6652 u99 99),Z2825,Z2825⟩⟩,⟨⟨Z410,Z4456,Z7243,Z410⟩,⟨Z1341,(R Z5349 u120 120),Z1341,Z1341⟩,⟨Z2131,(R Z5747 u120 120),Z2131,Z2131⟩,⟨(R u126 Z3197 126),Z6795,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4640 u120 120),Z7420,(R Z651 u79 79)⟩,⟨(R u126 Z1544 126),(R Z5453 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2394 126),(R Z5840 u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3564,Z6884,Z3564,Z3564⟩⟩,⟨⟨(R u84 Z903 84),Z4981,(R Z7590 u99 99),(R u84 Z903 84)⟩,⟨Z1756,(R Z5539 u120 120),Z1756,Z1756⟩,⟨(R Z2612 u122 122),Z6244,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3759,Z7015,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,Z4290,Z7166,Z141⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5267 u127 127),(R Z7752 u99 99),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z1969,(R Z5671 u127 127),Z1969,Z1969⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6726,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z472,Z4492,Z7263,Z472⟩,⟨Z1384,Z5375,Z1384,Z1384⟩,⟨Z2189,(R Z5771 u120 120),Z2189,Z2189⟩,⟨Z3317,Z6819,Z3317,Z3317⟩⟩,⟨⟨Z691,Z4696,Z7448,Z691⟩,⟨Z1611,(R Z5472 u127 127),Z1611,Z1611⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z5870 u120 120) u127 127),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3613,Z6901,Z3613,Z3613⟩⟩,⟨⟨(R u84 Z1000 84),Z5013,(R Z7615 u99 99),(R u84 Z1000 84)⟩,⟨Z1819,Z5568,Z1819,Z1819⟩,⟨(R Z2660 u99 99),Z6340,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3803,Z7053,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z286,Z4342,Z7192,Z286⟩,⟨(R u57 Z1239 57),(R Z5295 u120 120),Z7775,(R u57 Z1239 57)⟩,⟨Z2042,Z5694,Z2042,Z2042⟩,⟨(R u57 Z2947 57),Z6747,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4534,Z7286,(R (R Z519 u3 3) u15 15)⟩,⟨(R u84 Z1422 84),(R Z5402 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z5795 u127 127),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3372,Z6839,Z3372,Z3372⟩⟩,⟨⟨Z799,Z4930,(R Z7472 u99 99),Z799⟩,⟨(R Z1656 u128 128),(R Z5491 u120 120),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2495,Z6032,Z2495,Z2495⟩,⟨Z3663,Z6923,Z3663,Z3663⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5035 u127 127),Z7649,(R u84 Z1017 84)⟩,⟨Z1860,Z5592,Z1860,Z1860⟩,⟨(R u124 Z2700 124),Z6456,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3881,Z7076,Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39222 ok39222)
