import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s38325 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326257) (lf 7453277321781414592534) (lf 90117)) (node (lf 3422871587) (lf 1008918475777507404) (lf 3422871587) (lf 3422871587)) (node (lf 106115221553312) (lf 9150422830154240180278) (lf 106115221553312) (lf 106115221553312)) (node (lf 105784551419033653416149022) (lf 5682272789415183171592) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 79174032212100) (lf 3514795) (lf 6272640670563140157472) (lf 79174032212100)) (node (lf 90068884532267570048622602) (lf 7527046286976412385308) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 40136939708425) (lf 8265060181606887161914) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 7453313342881852227592) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715085) (lf 981870490002604060) (lf 7453313359374526644262) (lf 10805715085)) (node (lf 106114751783085) (lf 837769590141796392) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695823) (lf 8634112159970596012096) (lf 1695823) (lf 1695823)) (node (lf 1958065) (lf 7010501415318493364236) (lf 1958065) (lf 1958065))) (node (node (lf 85232590831888008332066826) (lf 963870385144250422) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 1035953265466703912) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 9150566961834990714964) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 7674593213570546450452) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597573) (lf 3277119) (lf 891795195900248086) (lf 1597573)) (node (lf 55528357437477) (lf 1053958870366240852) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235375299) (lf 8633977046484216512566) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 6272586614173472079880) (lf 7181475939) (lf 7181475939))) (node (node (lf 24740957921293) (lf 3244399) (lf 7674728328156437577760) (lf 24740957921293)) (node (lf 26941055082509) (lf 8265006121918684200988) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490495625) (lf 8486511182484352008250) (lf 13490495625) (lf 13490495625)) (node (lf 1630363545429098538) (lf 8781559980984648679432) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10403094675) (lf 109955994943499) (lf 7453313361573549899818) (lf 10403094675)) (node (lf 1466515) (lf 1008908577555300392) (lf 1466515) (lf 1466515)) (node (lf 16040714439) (lf 8634031099575349706824) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 7453313345080875483148) (lf 2023603) (lf 2023603))) (node (node (lf 1279039888305635348) (lf 918836587893719098) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 136352328261814) (lf 8264979109117012951084) (lf 136352328261814) (lf 136352328261814)) (node (lf 14430036119) (lf 8634103164865969160278) (lf 14430036119) (lf 14430036119)) (node (lf 3162391) (lf 8781532965983954173972) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 6493992588950267789338) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 1053962168901124186) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 8486466144289054965814) (lf 117111747289221) (lf 117111747289221)) (node (lf 195719848542244) (lf 8781370829800298774536) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 7527046286980976582794) (lf 3449251) (lf 6789167521225479897124) (lf 7527046286980976582794)) (node (lf 1062944631225090188) (lf 8412634117704157593628) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 120410282221763) (lf 9150485886046581620800) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941739) (lf 666609716973174796) (lf 1941739) (lf 1941739))) (node (node (lf 10537312389) (lf 136348770959400) (lf 7674737344151785357360) (lf 10537312389)) (node (lf 34638441930791) (lf 981894675969933352) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027432137) (lf 8486529204579442917448) (lf 14027432137) (lf 14027432137)) (node (lf 2023639) (lf 6493929535256949604372) (lf 2023639) (lf 2023639))) (node (node (lf 990879889489035404) (lf 1008911878707740736) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564735) (lf 8633977040986658373676) (lf 1564735) (lf 1564735)) (node (lf 136354475983060) (lf 9150612004428334268512) (lf 136354475983060) (lf 136354475983060)) (node (lf 3440925) (lf 7231817313704694988822) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7453277323980437848090) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 1117019160485757030) (lf 26940786663433) (lf 26940786663433)) (node (lf 56630151012419) (lf 9150620988537844842550) (lf 56630151012419) (lf 56630151012419)) (node (lf 13208400242012121219110) (lf 7674593206973476683784) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433735) (lf 85770966990876) (lf 7674737337554715590692) (lf 1433735)) (node (lf 16040468655) (lf 8486529180390187106332) (lf 16040468655) (lf 16040468655)) (node (lf 121510062301387) (lf 8412679173491640680512) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958123) (lf 6493947545257412608012) (lf 1958123) (lf 1958123))) (node (node (lf 1543675913) (lf 1026915282100977708) (lf 7674755366246876266558) (lf 1543675913)) (node (lf 101717107859607) (lf 1035944469373550632) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698602707) (lf 8412724216084984234060) (lf 14698602707) (lf 14698602707)) (node (lf 16510730430) (lf 6125039689778361270292) (lf 16510730430) (lf 16510730430))) (node (node (lf 53330676293661) (lf 981894679258415176) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144299327662) (lf 8412724198492798189612) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101305051) (lf 7231754255613330292744) (lf 15101305051) (lf 15101305051)) (node (lf 3375401) (lf 6789140491931134230550) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 286727) (lf 3506487) (lf 7305739397988488773654) (lf 286727)) (node (lf 11208532131) (lf 1053954472319729740) (lf 11208532131) (lf 11208532131)) (node (lf 6644342851) (lf 7896071254737473241142) (lf 6644342851) (lf 6644342851)) (node (lf 1843297) (lf 6272568599774962565128) (lf 1843297) (lf 1843297))) (node (node (lf 109960827576454) (lf 3457381) (lf 7453250305681208459296) (lf 109960827576454)) (node (lf 102815948431523) (lf 7084369465202851627036) (lf 102815948431523) (lf 102815948431523)) (node (lf 1477224663142154248) (lf 8265096210403906191418) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 2040039) (lf 7453340364479616499720) (lf 2040039) (lf 2040039))) (node (node (lf 11879456905) (lf 1026906486276390940) (lf 7453367402570055188518) (lf 11879456905)) (node (lf 12953460909) (lf 954863182198259752) (lf 12953460909) (lf 12953460909)) (node (lf 7449747535) (lf 7896125307828606435400) (lf 7449747535) (lf 7449747535)) (node (lf 15906513073) (lf 6789149493632830849036) (lf 15906513073) (lf 15906513073))) (node (node (lf 120409073885339) (lf 1026920779659116598) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825655849) (lf 1117019159478976552) (lf 3825655849) (lf 3825655849)) (node (lf 121510330671253) (lf 9150593983432754987092) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 7231916391796985692180) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3547567) (lf 936831192174034966) (lf 1597575)) (node (lf 10773348921001831055364) (lf 981902375839809622) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 55530505183301) (lf 8412634131997808754742) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 7305604282303086018568) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217674757) (lf 3342703) (lf 7674755349754201849888) (lf 42334217674757)) (node (lf 1351106279510409228) (lf 9150449837458353291292) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027399305) (lf 8634103149472806371386) (lf 14027399305) (lf 14027399305)) (node (lf 131407546245323) (lf 5682263784414951669772) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 12013723795) (lf 116557292929064) (lf 7674728333653995716650) (lf 12013723795)) (node (lf 12550824099) (lf 900825483422728232) (lf 12550824099) (lf 12550824099)) (node (lf 53331750395977) (lf 8412679177889687191624) (lf 53331750395977) (lf 53331750395977)) (node (lf 135255098540210) (lf 7453367388276404027404) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 88521223397525) (lf 1026922978950807610) (lf 88521223397525) (lf 88521223397525)) (node (lf 32439015923739) (lf 7822284272944942678060) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101255893) (lf 9150639020528540401750) (lf 15101255893) (lf 15101255893)) (node (lf 3326231) (lf 8781541973183208931348) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 738675007592628250) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 1026943869671735392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 8412697182392592056374) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789605) (lf 6789140484234552836104) (lf 15369789605) (lf 15369789605))) (node (node (lf 385035) (lf 3219847) (lf 8781415881189735350308) (lf 385035)) (node (lf 3288719399) (lf 8265096193911231774748) (lf 3288719399) (lf 3288719399)) (node (lf 8043708269824413548682) (lf 8412634137495366893632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941733) (lf 6051207673089068548108) (lf 1941733) (lf 1941733))) (node (node (lf 1237015) (lf 900814492534374444) (lf 7305793459875714990136) (lf 1237015)) (node (lf 34638307581975) (lf 1053952271081603112) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101206729) (lf 9150639012831959007304) (lf 15101206729) (lf 15101206729)) (node (lf 16577650871) (lf 7453160227091591118868) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375612447) (lf 1035933476472012864) (lf 6375612447) (lf 6375612447)) (node (lf 34638576148511) (lf 8633995055385167888428) (lf 34638576148511) (lf 34638576148511)) (node (lf 1794139) (lf 9150621013826612281444) (lf 1794139) (lf 1794139)) (node (lf 3277089) (lf 693636812295585814) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3539285) (lf 828747000140202010) (lf 319495)) (node (lf 31338833158153) (lf 819740897712603164) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821735768226848774) (lf 8412580091001303466042) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007335) (lf 7010528434717234380808) (lf 15504007335) (lf 15504007335))) (node (node (lf 1187857) (lf 819740903416971292) (lf 6789167522324991524902) (lf 1187857)) (node (lf 12819226791) (lf 9150620974244193681436) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301381) (lf 8265123235300205346880) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 7305604284502109274124) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825393673) (lf 1053936880133685292) (lf 7674737355146901635140) (lf 3825393673)) (node (lf 105015642841239) (lf 1008923970718318632) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 8486529206778466173004) (lf 14698569875) (lf 14698569875)) (node (lf 211114286383168) (lf 7231844334202947633172) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 106113677893777) (lf 1026930675532202056) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356162593) (lf 9150611975841031946284) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305045) (lf 5534689829625983565832) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 7674584207470803320854) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 7305766419586253045782) (lf 286739)) (node (lf 11476983971) (lf 963886877818667092) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 8633941017687197483062) (lf 13356277955) (lf 13356277955)) (node (lf 6510223393) (lf 7305586267904576503816) (lf 6510223393) (lf 6510223393))) (node (node (lf 221195) (lf 3408231) (lf 7010591498306157215776) (lf 221195)) (node (lf 8633859947400709554314) (lf 8412535038512355262492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 8043744288718243676218) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876169) (lf 882780300064096264) (lf 1876169) (lf 1876169))) (node (node (lf 14027202705) (lf 1116978478823964700) (lf 7674737338654227218470) (lf 14027202705)) (node (lf 1466419) (lf 1026920777309929512) (lf 1466419) (lf 1466419)) (node (lf 6375989319) (lf 8486421118188385828936) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 6789167508031340363788) (lf 974931) (lf 974931))) (node (node (lf 981886983818403978) (lf 1053942377423388726) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 66524816023593) (lf 7822239236948668891180) (lf 66524816023593) (lf 66524816023593)) (node (lf 65427317907527) (lf 8634112170965712289876) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293453) (lf 7231952420594004721684) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3342661) (lf 6493974574551758274586) (lf 1335443)) (node (lf 15369347237) (lf 1035945571099918422) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943859833552900) (lf 8043735279319965663286) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772475619) (lf 6125039683181291503624) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 6272640672762163413028) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 8043681221830785957916) (lf 130303739125901) (lf 130303739125901)) (node (lf 50032947060803) (lf 7527172407557188288576) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411962027) (lf 6272559594774731063308) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7748434236364146507923) (lf 119856096297000) (lf 909820589526040618) (lf 7748434236364146507923)) (node (lf 12013838485) (lf 981890277923356712) (lf 12013838485) (lf 12013838485)) (node (lf 12396576851988690042896) (lf 8412697192288196706376) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147447) (lf 7674755338759085572108) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223348365) (lf 1116994971498381370) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276715) (lf 9150449846254446313516) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711950551) (lf 9150593986731289870426) (lf 16711950551) (lf 16711950551)) (node (lf 3162395) (lf 936830092662407188) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 747682206847385626) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1117015861950873696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172896167501956) (lf 8412724203990356328502) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369543845) (lf 7453223270889304653832) (lf 15369543845) (lf 15369543845))) (node (node (lf 647215) (lf 9328459783) (lf 7453277329477995986980) (lf 647215)) (node (lf 4228243499) (lf 8412679153700431380508) (lf 4228243499) (lf 4228243499)) (node (lf 8634058124478159274122) (lf 8043735284817523802176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676909) (lf 7231799293808627335180) (lf 15906676909) (lf 15906676909))) (node (node (lf 5838921751) (lf 954857688062918700) (lf 7453376419664914595896) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 1008918473160097832) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 8634031101774372962380) (lf 1728595) (lf 1728595)) (node (lf 2039993) (lf 6125012668180596998164) (lf 2039993) (lf 2039993))) (node (node (lf 4228112407) (lf 1116998270033264704) (lf 4228112407) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 8265096202707324796972) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558295504352788506) (lf 5534653800828964536328) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260709) (lf 6789122477532624715798) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1368199) (lf 3359067) (lf 7453376403172240179226) (lf 1368199)) (node (lf 10920724719606218145800) (lf 918820090991149084) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 127008023044291) (lf 7822320309438543102010) (lf 127008023044291) (lf 127008023044291)) (node (lf 16577781959) (lf 6789194527430081380360) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957261) (lf 900805696441352220) (lf 7674611237864660615206) (lf 5435957261)) (node (lf 26941189365801) (lf 900814488306286632) (lf 26941189365801) (lf 26941189365801)) (node (lf 121509793800333) (lf 9150566950839874437184) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 6272613637970259607564) (lf 16040943823) (lf 16040943823))) (node (node (lf 3825475593) (lf 864791193073483830) (lf 936856480941473860) (lf 3825475593)) (node (lf 135802505322647) (lf 1008926169741606952) (lf 135802505322647) (lf 135802505322647)) (node (lf 186922681647124) (lf 9150639015030982262860) (lf 186922681647124) (lf 186922681647124)) (node (lf 3227907) (lf 720657310548230164) (lf 3227907) (lf 3227907))) (node (node (lf 105563922071696) (lf 1117002667811340360) (lf 105563922071696) (lf 105563922071696)) (node (lf 11806208975238511067168) (lf 7084387493895012302902) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 14832803997) (lf 6493920521460625080328) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 7305658333195195957270) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 7674728322658879438870) (lf 1106053)) (node (lf 15235113123) (lf 1008922874092453972) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 7896107283534492270646) (lf 13624729795) (lf 13624729795)) (node (lf 15101206689) (lf 8781325793804024987656) (lf 15101206689) (lf 15101206689))) (node (node (lf 1269899) (lf 3391851) (lf 7674674284960909033504) (lf 1269899)) (node (lf 1417261) (lf 8412553052910864777244) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 8265123232001670463546) (lf 13490512009) (lf 13490512009)) (node (lf 61030076801099) (lf 891787499318853640) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1812111379) (lf 100064886702120) (lf 936839988267057190) (lf 1812111379)) (node (lf 3959840787) (lf 900822184887795752) (lf 3959840787) (lf 3959840787)) (node (lf 14027448519) (lf 8043735289215570313288) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 7010555458514021908492) (lf 679987) (lf 679987))) (node (node (lf 18143888236565) (lf 1116992772475125814) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526455) (lf 9150404810258172526636) (lf 12953526455) (lf 12953526455)) (node (lf 12618104419007622332438) (lf 9150566962934502342742) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260687) (lf 7453340371076686266388) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3260743) (lf 7305631313796454940698) (lf 1089541)) (node (lf 1368103) (lf 1026940570868416602) (lf 1368103) (lf 1368103)) (node (lf 125908377182403) (lf 9150539923744552026166) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 7231844327605877866504) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552966797) (lf 3252619) (lf 7231871364596804927524) (lf 112711552966797)) (node (lf 130303739076749) (lf 8633977032190565351452) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291179273090748661770) (lf 8265042170506912530496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458690218) (lf 7231790286609372577804) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5704491029) (lf 125353654517800) (lf 7305793455477668479024) (lf 5704491029)) (node (lf 101167016476820) (lf 1116998268757737512) (lf 101167016476820) (lf 101167016476820)) (node (lf 14027448525) (lf 8412724213885960978504) (lf 14027448525) (lf 14027448525)) (node (lf 2040055) (lf 5903633724897170210836) (lf 2040055) (lf 2040055))) (node (node (lf 720662262378037388) (lf 954868683179196480) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104466155454618) (lf 8043681230626878980140) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711852233) (lf 9150621008329054142554) (lf 16711852233) (lf 16711852233)) (node (lf 3293467) (lf 6272586621870053474326) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 7453250302382673575962) (lf 13221601413)) (node (lf 26940786663461) (lf 1053967666459263076) (lf 26940786663461) (lf 26940786663461)) (node (lf 56629748359235) (lf 8486529194683838267446) (lf 56629748359235) (lf 56629748359235)) (node (lf 65428391780391) (lf 6789149491433807593480) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1433745) (lf 109960223064075) (lf 7453340379872779288612) (lf 1433745)) (node (lf 7449600047) (lf 8412724189696705167388) (lf 7449600047) (lf 7449600047)) (node (lf 42336231399437) (lf 8634031095177303195712) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648378493627121710) (lf 5903651734897633214476) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 117657878806662) (lf 981879285827190828) (lf 909828286107435064) (lf 117657878806662)) (node (lf 101717107957911) (lf 963886874261880872) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430150867) (lf 9150548943038434689100) (lf 14430150867) (lf 14430150867)) (node (lf 2015470) (lf 7231817312605183361044) (lf 2015470) (lf 2015470))) (node (node (lf 2214846493) (lf 954873081494143048) (lf 2214846493) (lf 2214846493)) (node (lf 12953575599) (lf 8265105209906579554348) (lf 12953575599) (lf 12953575599)) (node (lf 120960977617050) (lf 6124949611188743929864) (lf 120960977617050) (lf 120960977617050)) (node (lf 3227943) (lf 7674566193072293806102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2751602697) (lf 3490139) (lf 6125057710773940551712) (lf 2751602697)) (node (lf 32438613270563) (lf 1026906483658653724) (lf 32438613270563) (lf 32438613270563)) (node (lf 8486466157489772093574) (lf 8412616119798322495546) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143526567) (lf 7674638242969750470664) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288604689) (lf 954848892238331932) (lf 7305703377987562766374) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 1008900880973791272) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8707800064226900869260) (lf 9150593972437638709312) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958125) (lf 7305631306099873546252) (lf 1958125) (lf 1958125))) (node (node (lf 32437539397651) (lf 918834388870463542) (lf 8781587036667273412678) (lf 32437539397651)) (node (lf 9076653869361651925142) (lf 1026943867054456872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916741) (lf 8634040113371674230868) (lf 14295916741) (lf 14295916741)) (node (lf 3326211) (lf 6789149498030877360148) (lf 3326211) (lf 3326211))) (node (node (lf 1335331) (lf 963882479503720524) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 7896044233139708969014) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690034767) (lf 7453151213295266594824) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178801) (lf 6789167513528898502678) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 7674638250666331865110) (lf 155653)) (node (lf 6644097059) (lf 1008918476045942860) (lf 6644097059) (lf 6644097059)) (node (lf 1597507) (lf 7379562420672666271798) (lf 1597507) (lf 1597507)) (node (lf 12913153249393756454942) (lf 5903633718300100444168) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 900799099506311300) (lf 3375461) (lf 6494001599448057430048) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 7822194192156302082076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120453641) (lf 8412634134196832010298) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805189808295) (lf 7674674271766769500168) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 1008892087498440732) (lf 7674674288259443916838) (lf 11879456909)) (node (lf 11879702701) (lf 864791188308672552) (lf 11879702701) (lf 11879702701)) (node (lf 5436465227) (lf 9150620994035402981440) (lf 5436465227) (lf 5436465227)) (node (lf 16040730801) (lf 7231862344203410636812) (lf 16040730801) (lf 16040730801))) (node (node (lf 85232590957989897410068490) (lf 981884783653765174) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35737953558569) (lf 1053967664244621352) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832804037) (lf 8412724220483030745172) (lf 14832804037) (lf 14832804037)) (node (lf 3211529) (lf 6494019607249497178132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138823) (lf 3309887) (lf 7674755344256643710998) (lf 1138823)) (node (lf 55528357404677) (lf 1117009264881107028) (lf 55528357404677) (lf 55528357404677)) (node (lf 8338874188302428700867) (lf 9150485880549023481910) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 6789095448238279049224) (lf 7181492323) (lf 7181492323))) (node (node (lf 42334217707533) (lf 3260783) (lf 882793494203629600) (lf 42334217707533)) (node (lf 1351106279510458404) (lf 8412580074508629049372) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13490495625) (lf 8634085135074296856634) (lf 13490495625) (lf 13490495625)) (node (lf 1630363545428901930) (lf 936823495592640520) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013707411) (lf 109960491499560) (lf 7453340383171314171946) (lf 12013707411)) (node (lf 12550856883) (lf 1026922976333217832) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 9150539933640156676168) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 7674674273965792755724) (lf 1859795) (lf 1859795))) (node (node (lf 1279039888305635340) (lf 954865384912748602) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1531963) (lf 9150422824656682041388) (lf 1531963) (lf 1531963)) (node (lf 16577650839) (lf 9150611998930776129622) (lf 16577650839) (lf 16577650839)) (node (lf 3227927) (lf 7453376399873705295892) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409392645) (lf 3490121) (lf 6789140494130157486106) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 1117012563415990362) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311429) (lf 8634040096878999814198) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603336999258325028) (lf 6125057697579801018376) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046286980775231620) (lf 3473785) (lf 7010528450110397169700) (lf 7527046286980775231620)) (node (lf 1062946280693858444) (lf 8486421093999130017820) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 129207314784459) (lf 7822338327135587500096) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726117) (lf 8781316788803793485836) (lf 15906726117) (lf 15906726117))) (node (node (lf 14295474325) (lf 819749699509993516) (lf 7674755358550294872112) (lf 14295474325)) (node (lf 34638441930775) (lf 1008916274136809512) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101206733) (lf 8634103157169387765832) (lf 15101206733) (lf 15101206733)) (node (lf 2023607) (lf 6789077440436839301140) (lf 2023607) (lf 2023607))) (node (node (lf 2214846491) (lf 1008911878976176192) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244535) (lf 9150485875051465343020) (lf 35738356244535) (lf 35738356244535)) (node (lf 136353804878024) (lf 8634112177562782056544) (lf 136353804878024) (lf 136353804878024)) (node (lf 3490077) (lf 7305604289999667413014) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3424597) (lf 7231952423892539605018) (lf 1105927)) (node (lf 31338833174537) (lf 1117019160754192486) (lf 31338833174537) (lf 31338833174537)) (node (lf 98530627489893313900199942) (lf 9150639002936354357302) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400238163494748198) (lf 747672311242735624) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695879) (lf 85771235426332) (lf 7674755351953225105444) (lf 1695879)) (node (lf 11745452199) (lf 8634103132980131954716) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849541) (lf 8486466149786613104704) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 6789095450437302304780) (lf 16040943823) (lf 16040943823))) (node (node (lf 3825393685) (lf 1026915282369413164) (lf 909831584642318398) (lf 3825393685)) (node (lf 135802102669479) (lf 1053958868151468072) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134467) (lf 8486511192379956658252) (lf 14430134467) (lf 14430134467)) (node (lf 991329) (lf 6272613642368306118676) (lf 991329) (lf 991329))) (node (node (lf 6509830161) (lf 1008916276754251848) (lf 6509830161) (lf 6509830161)) (node (lf 1581121) (lf 8486511174787770613804) (lf 1581121) (lf 1581121)) (node (lf 14832853205) (lf 7305541231908302716936) (lf 14832853205) (lf 14832853205)) (node (lf 3408169) (lf 7231862349700968775702) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 7453313350578433622038) (lf 155659)) (node (lf 11476967587) (lf 1117004866834595916) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 8265006136212335362102) (lf 5033746499) (lf 5033746499)) (node (lf 6510338129) (lf 6493929528659879837704) (lf 6510338129) (lf 6510338129))) (node (node (lf 109960827576452) (lf 3506533) (lf 7674611234566125731872) (lf 109960827576452)) (node (lf 129205167038635) (lf 7379517370382741323804) (lf 129205167038635) (lf 129205167038635)) (node (lf 1477224663142137864) (lf 8412670162993851039802) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1892553) (lf 7305793433487435923464) (lf 1892553) (lf 1892553))) (node (node (lf 14026940553) (lf 1035913685531148316) (lf 7674728331454972461094) (lf 14026940553)) (node (lf 11879686289) (lf 963870381587218472) (lf 11879686289) (lf 11879686289)) (node (lf 5302214727) (lf 8043699260418551283784) (lf 5302214727) (lf 5302214727)) (node (lf 1712305) (lf 7231871351402665394188) (lf 1712305) (lf 1712305))) (node (node (lf 120409073868947) (lf 1026920779927552054) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136297) (lf 1117021358502264872) (lf 66524279136297) (lf 66524279136297)) (node (lf 990909030104334484) (lf 8486529211176512684116) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3178765) (lf 7305703368091958116372) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3178821) (lf 6051252716781923729434) (lf 1204363)) (node (lf 11611185315) (lf 1008923973335646294) (lf 11611185315) (lf 11611185315)) (node (lf 55531042054213) (lf 8633995060882726027318) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772459235) (lf 7453178234893030866952) (lf 15772459235) (lf 15772459235))) (node (node (lf 42334217805837) (lf 3482023) (lf 909815091967901728) (lf 42334217805837)) (node (lf 97318390292645) (lf 7527172387765978988572) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646729) (lf 9150611983537613340730) (lf 1646729) (lf 1646729)) (node (lf 131407546245291) (lf 5903624713299868942348) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14161207443) (lf 116557561364520) (lf 7453376411968333201450) (lf 14161207443)) (node (lf 12550824083) (lf 918839882200645672) (lf 12550824083) (lf 12550824083)) (node (lf 44535388905489) (lf 8486466154184659615816) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023543) (lf 7674728317161321299980) (lf 2023543) (lf 2023543))) (node (node (lf 88521223397517) (lf 1035930178205564986) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414164371814629418) (lf 8043645201829859950636) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14430150857) (lf 8412724223781565628506) (lf 14430150857) (lf 14430150857)) (node (lf 3408153) (lf 7674755343157132083220) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3260747) (lf 6272640667264605274138) (lf 4630683653)) (node (lf 127005338427555) (lf 1035951068658057312) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412634141899923931268) (lf 8486484158687564480566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 7010501413119470108680) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385031) (lf 3416479) (lf 6789194542823244169252) (lf 385031)) (node (lf 4228259887) (lf 8412670146501176623132) (lf 4228259887) (lf 4228259887)) (node (lf 8634004080183119200394) (lf 8633995066380284166208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941709) (lf 6272568601973985820684) (lf 1941709) (lf 1941709))) (node (node (lf 3691175955) (lf 900814492802809900) (lf 7453367412465659838520) (lf 3691175955)) (node (lf 65424633159703) (lf 954875276826345512) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027399313) (lf 8043735291414593568844) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 7674521155976508391444) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 1053947874981527616) (lf 2080595991) (lf 2080595991)) (node (lf 96111964126363120197550110) (lf 9150503889449974857772) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909840411) (lf 9150639028225121796196) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359011) (lf 6051252714582900473878) (lf 3359011) (lf 3359011)))) (node (node (node (lf 581639) (lf 3359063) (lf 7453340374375221149722) (lf 581639)) (node (lf 31339370061833) (lf 837755296490520604) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821735768159698950) (lf 8633941019886220738618) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577847527) (lf 7231889363602151653384) (lf 16577847527) (lf 16577847527))) (node (node (lf 1140957193) (lf 837755301926486044) (lf 7010528451209908797478) (lf 1140957193)) (node (lf 16040452263) (lf 9150638988642703196188) (lf 16040452263) (lf 16040452263)) (node (lf 114912724033677) (lf 8412697187890150195264) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958095) (lf 7453178237092054122508) (lf 1958095) (lf 1958095))) (node (node (lf 2214764553) (lf 1116987274648551468) (lf 891820484667686980) (lf 2214764553)) (node (lf 100617327796375) (lf 1026938369496236072) (lf 100617327796375) (lf 100617327796375)) (node (lf 8043744303020015894674) (lf 9150611993433217990732) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162371) (lf 7305631310497920057364) (lf 3162371) (lf 3162371))) (node (node (lf 123705863938193) (lf 1035937874518523976) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592305) (lf 8634112148975479734316) (lf 4362592305) (lf 4362592305)) (node (lf 15101305037) (lf 5682263782215928414216) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 6272640665065582018582) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548883) (lf 3440955) (lf 7453340372176197894166) (lf 548883)) (node (lf 12013854883) (lf 981901276059746388) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 9150449851752004452406) (lf 13624713411) (lf 13624713411)) (node (lf 15101305041) (lf 7453160220494521352200) (lf 15101305041) (lf 15101305041))) (node (node (lf 352267) (lf 3457383) (lf 7231952427191074488352) (lf 352267)) (node (lf 8633913991695816810634) (lf 8633895967397272535068) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027399367) (lf 8265105217603160948794) (lf 14027399367) (lf 14027399367)) (node (lf 2040009) (lf 8781532959386884407304) (lf 2040009) (lf 2040009))) (node (node (lf 7674638256168252833928) (lf 94567328481320) (lf 7674755353052736733222) (lf 7674638256168252833928)) (node (lf 3959873587) (lf 1035927976698888232) (lf 3959873587) (lf 3959873587)) (node (lf 7449731143) (lf 8633995070778330677320) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 7231889365801174908940) (lf 974899) (lf 974899))) (node (node (lf 8043618171440365453450) (lf 1053942375476805643) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120705081) (lf 8043600165833586163756) (lf 8120705081) (lf 8120705081)) (node (lf 52232641372183) (lf 9150621005030519259220) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 7305739396888977145876) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3162439) (lf 6789122479731647971354) (lf 1597587)) (node (lf 125905692565637) (lf 1117010364392734806) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853827) (lf 8265096208204882935862) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 6272613635771236352008) (lf 15504007363) (lf 15504007363))) (node (node (lf 95117487743109) (lf 3473779) (lf 6494001601647080685604) (lf 95117487743109)) (node (lf 97318390243469) (lf 8265042150715703230492) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829979623499) (lf 7822320312737077985344) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411765419) (lf 6493920523659648335884) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1220629) (lf 123154362794024) (lf 8781559999676346351658) (lf 1220629)) (node (lf 12416491669) (lf 1008911876090232872) (lf 12416491669) (lf 12416491669)) (node (lf 12396644407632502292496) (lf 8486484168583169130568) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798679) (lf 909804096851623948) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506840682645) (lf 900825487650652224) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015911276699) (lf 7527172396562072010796) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711868617) (lf 8486529214475047567450) (lf 16711868617) (lf 16711868617)) (node (lf 3195163) (lf 5903651740395191353366) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 6494019610548032061466) (lf 13221568645)) (node (lf 1035927981061849222) (lf 1117015862219309152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 8486511180285328752694) (lf 1630279) (lf 1630279)) (node (lf 1062975421309026468) (lf 7674584199774221926408) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 81605370723245044590002182) (lf 9060024331) (lf 7231952429390097743908) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 9150548916650155622428) (lf 7449468971) (lf 7449468971)) (node (lf 1679437) (lf 8265096213702441074752) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 7305586270103599759372) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546408279781031942) (lf 954857688331354156) (lf 7674737348549831868472) (lf 84023517546408279781031942)) (node (lf 93696104703966975552176150) (lf 1026932871938015272) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839167571) (lf 9150539935839179931724) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 6272586620770541846548) (lf 1941725) (lf 1941725))) (node (node (lf 6375596055) (lf 918844284206678088) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405495) (lf 8412670155297269645356) (lf 106115691405495) (lf 106115691405495)) (node (lf 121510733373595) (lf 5682227753418909384712) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326245) (lf 7231844335302459260950) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1630343) (lf 3391835) (lf 7674755346455666966554) (lf 1630343)) (node (lf 10920724719606218129416) (lf 954848888546983964) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7896134315035445444742) (lf 7896107285733515526202) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781927) (lf 7231916385199915925512) (lf 16577781927) (lf 16577781927))) (node (node (lf 2214731785) (lf 900805696709787676) (lf 8781415882289246978086) (lf 2214731785)) (node (lf 35737416605737) (lf 918828887084204072) (lf 35737416605737) (lf 35737416605737)) (node (lf 130305886822541) (lf 8412724209487914467392) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 6789122472035066576908) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261038684136980500) (lf 900819990092513334) (lf 7674755370644922777670) (lf 1261038684136980500)) (node (lf 135801968320663) (lf 1026940568519524392) (lf 135801968320663) (lf 135801968320663)) (node (lf 1531270608053633044) (lf 8265105231896812109908) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3252619) (lf 7305649324896429572116) (lf 3252619) (lf 3252619))) (node (node (lf 123156108116112) (lf 1117002668079775816) (lf 123156108116112) (lf 123156108116112)) (node (lf 106115691389105) (lf 7379535399074901999670) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832738461) (lf 6789068426640514777096) (lf 14832738461) (lf 14832738461)) (node (lf 3326251) (lf 7453232285785140805654) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3162431) (lf 882787996645490710) (lf 1138821)) (node (lf 1351717) (lf 1026937272333533268) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 8043681236124437119030) (lf 14161600707) (lf 14161600707)) (node (lf 123709823778976) (lf 5903651732698609958920) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 1400971) (lf 3441003) (lf 7453340377673756033056) (lf 1400971)) (node (lf 26941055131685) (lf 9150422815860589019164) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512009) (lf 8412697184591615311930) (lf 13490512009) (lf 13490512009)) (node (lf 61030076604459) (lf 8781541966586139164680) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812127763) (lf 102263909990440) (lf 7231916403891613597738) (lf 1812127763)) (node (lf 1499315) (lf 918836583665713192) (lf 1499315) (lf 1499315)) (node (lf 16040730831) (lf 8265096218100487585864) (lf 16040730831) (lf 16040730831)) (node (lf 1666396739890462770) (lf 7453277316283856453644) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143888236557) (lf 864793392365174842) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 7379535393577343860780) (lf 16711622839) (lf 16711622839)) (node (lf 14430134471) (lf 8412724221582542372950) (lf 14430134471) (lf 14430134471)) (node (lf 3293455) (lf 7305793440084505690132) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3293511) (lf 7453205266386399789082) (lf 872488965)) (node (lf 30239724216359) (lf 1026940568519524363) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 8043744286519220420662) (lf 125908377215173) (lf 125908377215173)) (node (lf 8634112179769926238370) (lf 7305631303900850290696) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 6346382602072256233604) (lf 3375481) (lf 7305658340891777351716) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 9150485866255372320796) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99740291233317385855918090) (lf 8412616123096857378880) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071986469458493610) (lf 7305577262904345001996) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10182981046450943836164) (lf 126453166161960) (lf 7453367408067613327408) (lf 10182981046450943836164)) (node (lf 11946721428) (lf 918844280247222312) (lf 11946721428) (lf 11946721428)) (node (lf 14027448521) (lf 8486511190180933402696) (lf 14027448521) (lf 14027448521)) (node (lf 16712130775) (lf 6051207677487115059220) (lf 16712130775) (lf 16712130775))) (node (node (lf 990879889489084564) (lf 963875882433953856) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 104466155389082) (lf 8265042159511796252716) (lf 104466155389082) (lf 104466155389082)) (node (lf 16711950537) (lf 9150639022727563657306) (lf 16711950537) (lf 16711950537)) (node (lf 3326235) (lf 6493947550754970746902) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074183301) (lf 3293521) (lf 7674611231267590848538) (lf 11074183301)) (node (lf 31338833174565) (lf 1117018060974129252) (lf 31338833174565) (lf 31338833174565)) (node (lf 47834058006599) (lf 8634103147273783115830) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808136231) (lf 7231871349203642138632) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 117656804573195) (lf 7453367401470543560740) (lf 1695889)) (node (lf 11879702699) (lf 8486511165991677591580) (lf 11879702699) (lf 11879702699)) (node (lf 44535388872717) (lf 9150539929242110165056) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493358686254) (lf 6051225687487578062860) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 963870385950048390) (lf 981879286095626284) (lf 7305793463174249873470) (lf 963870385950048390)) (node (lf 105015777091751) (lf 981901273039798312) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698586323) (lf 8265123241897275113548) (lf 14698586323) (lf 14698586323)) (node (lf 16510730430) (lf 7305604288900155785236) (lf 16510730430) (lf 16510730430))) (node (node (lf 4362346525) (lf 963880280480464968) (lf 4362346525) (lf 4362346525)) (node (lf 12819325111) (lf 9150548925446248644652) (lf 12819325111) (lf 12819325111)) (node (lf 120960977551514) (lf 6272523563778688778248) (lf 120960977551514) (lf 120960977551514)) (node (lf 3260711) (lf 720658410059857942) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4899086345) (lf 3277151) (lf 6272631663363885400096) (lf 4899086345)) (node (lf 58827831877675) (lf 1053928081825529884) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486466157489704943750) (lf 8486403096093294919738) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127008828350631) (lf 7010591485112017682440) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436088337) (lf 963856091224653852) (lf 7453277330577507614758) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 1035922479140667432) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8707854109071898132620) (lf 8486529200181396406336) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960209) (lf 7453205258689818394636) (lf 16040960209) (lf 16040960209))) (node (node (lf 50031738724379) (lf 954863185621057590) (lf 936859779476357194) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 1035951066443415592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916693) (lf 9150548947436481200212) (lf 14295916693) (lf 14295916693)) (node (lf 3350935) (lf 7231871355800711905300) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 963882479772155980) (lf 2617548835) (lf 2617548835)) (node (lf 106115624272048) (lf 8264979114614571089974) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690001999) (lf 7674512142180183867400) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211569) (lf 7305676347593705472022) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 7010591492808599076886) (lf 286725)) (node (lf 6644129827) (lf 1026932874287022156) (lf 6644129827) (lf 6644129827)) (node (lf 4765294659) (lf 7527136373262611120182) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393488019486) (lf 6051207670890045292552) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 900799099506311300) (lf 3391845) (lf 6789149504627947126816) (lf 900799099506311300)) (node (lf 102816082665643) (lf 8412490002516081475612) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120437257) (lf 8633995063081749282874) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 8781478916191355863048) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940557) (lf 1008892087766876188) (lf 7453340380972290916390) (lf 14026940557)) (node (lf 12953460911) (lf 900819985864507432) (lf 12953460911) (lf 12953460911)) (node (lf 5436465223) (lf 9150639008433912496192) (lf 5436465223) (lf 5436465223)) (node (lf 1941713) (lf 7453223273088327909388) (lf 1941713) (lf 1941713))) (node (node (lf 102814874558611) (lf 1008906381149601846) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543159) (lf 1117018059967332392) (lf 4362543159) (lf 4362543159)) (node (lf 14832803989) (lf 8486511196778003169364) (lf 14832803989) (lf 14832803989)) (node (lf 3227913) (lf 7231889370199221420052) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3350935) (lf 909809594409762838) (lf 1204359)) (node (lf 10773096719422698307588) (lf 1117009265149542484) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1613893) (lf 7822338321638029361206) (lf 1613893) (lf 1613893)) (node (lf 6913024067) (lf 7010456377123196321800) (lf 6913024067) (lf 6913024067))) (node (node (lf 24740957888517) (lf 3285391) (lf 7453376406470775062560) (lf 24740957888517)) (node (lf 1351106279510458380) (lf 8486367050803601473564) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1712329) (lf 9150593969139103825978) (lf 1712329) (lf 1712329)) (node (lf 1630361895557480490) (lf 8781587002582412951560) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161191059) (lf 112159246352424) (lf 7305793452179133595690) (lf 14161191059)) (node (lf 12282388643) (lf 1053944574500093992) (lf 12282388643) (lf 12282388643)) (node (lf 44535523156041) (lf 8043744296414825070664) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859763) (lf 7453340366678639755276) (lf 1859763) (lf 1859763))) (node (node (lf 1279038238836817932) (lf 981886982677020730) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576115755) (lf 7379562415175108132908) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804116066455) (lf 8634112172065223917654) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277079) (lf 7674737328758622568468) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 7010501423015074758682) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 1117012563684425818) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182341) (lf 9150548930943806783542) (lf 125908377182341) (lf 125908377182341)) (node (lf 195719848296484) (lf 6272631650169745866760) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 253969) (lf 3506553) (lf 7231889378995314442276) (lf 253969)) (node (lf 1433647) (lf 8633995046589074866204) (lf 1433647) (lf 1433647)) (node (lf 129207314800843) (lf 8043699256020504772672) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726093) (lf 5682272791614206427148) (lf 15906726093) (lf 15906726093))) (node (node (lf 14295408773) (lf 837764098019508268) (lf 909823888060923952) (lf 14295408773)) (node (lf 31339772698647) (lf 1026930672914726952) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556881) (lf 9150611991234194735176) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781975) (lf 7231799298206673846292) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846487) (lf 1026926277217255488) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211743) (lf 8043699245025388494892) (lf 35738356211743) (lf 35738356211743)) (node (lf 136354475983048) (lf 9150621011627589025888) (lf 136354475983048) (lf 136354475983048)) (node (lf 3522845) (lf 7453178242589612261398) (lf 3522845) (lf 3522845)))) (node (node (node (lf 73735) (lf 3473749) (lf 7453313352777456877594) (lf 73735)) (node (lf 31339370061861) (lf 1117021359509012586) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217785703672605851654) (lf 7379562422871689527354) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911075) (lf 8781397851398063046664) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695919) (lf 774704906874748956) (lf 8781559996377811468324) (lf 1695919)) (node (lf 12819226795) (lf 9150611967044938924060) (lf 12819226795) (lf 12819226795)) (node (lf 130305886871749) (lf 8634040102376557953088) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 7010456379322219577356) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214780937) (lf 1035922481355735084) (lf 8781560010671462629438) (lf 2214780937)) (node (lf 135802102669463) (lf 1117009263874179112) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134419) (lf 8634085144969901506636) (lf 14430134419) (lf 14430134419)) (node (lf 991297) (lf 6789122476433113088020) (lf 991297) (lf 991297))) (node (node (lf 6510092321) (lf 1008916277022687304) (lf 6510092321) (lf 6510092321)) (node (lf 35738356228145) (lf 8634085127377715462188) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832853197) (lf 7453115184498247565320) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 7305649325995941199894) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 286731) (lf 3277113) (lf 7674674279463350894614) (lf 286731)) (node (lf 12013838499) (lf 1117004867103031372) (lf 12013838499) (lf 12013838499)) (node (lf 5570617411) (lf 8412580088802280210486) (lf 5570617411) (lf 5570617411)) (node (lf 53332689952801) (lf 6789077433839769534472) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1138699) (lf 3539301) (lf 6789194540624220913696) (lf 1138699)) (node (lf 129205167022243) (lf 7822239228152575868956) (lf 129205167022243) (lf 129205167022243)) (node (lf 13490512069) (lf 8634031091878768312378) (lf 13490512069) (lf 13490512069)) (node (lf 16711999689) (lf 7453367386077380771848) (lf 16711999689) (lf 16711999689))) (node (node (lf 11879587985) (lf 1053928084040663068) (lf 882796792738512934) (lf 11879587985)) (node (lf 12953460881) (lf 981884780365135912) (lf 12953460881) (lf 12953460881)) (node (lf 6375989323) (lf 8265060189303468556360) (lf 6375989323) (lf 6375989323)) (node (lf 130857723101360) (lf 7453232280287582666764) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 837755303000948874) (lf 1035927978913873974) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8120639543) (lf 7084369473998944649260) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 8634103163766457532500) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 7453277320681902964756) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3195205) (lf 6125039693076896153626) (lf 1335435)) (node (lf 15369281699) (lf 1008923973604081750) (lf 15369281699) (lf 15369281699)) (node (lf 55531042086981) (lf 9150503894947532996662) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 7674539163777948139528) (lf 15369789635) (lf 15369789635))) (node (node (lf 80999653353768227677749252) (lf 3359091) (lf 8781559994178788212768) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 7822320292945868685340) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 9150620990736868098106) (lf 1663051) (lf 1663051)) (node (lf 130307900137643) (lf 6051198665889813790732) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12013756563) (lf 117656804573224) (lf 7674737340853250474026) (lf 12013756563)) (node (lf 12416606373) (lf 954868679756480552) (lf 12416606373) (lf 12416606373)) (node (lf 53331750363153) (lf 9150548940839411433544) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147495) (lf 7453376395475658784780) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506840682651) (lf 1053944576715079738) (lf 121506840682651) (lf 121506840682651)) (node (lf 1414164371814629402) (lf 8265006130714777223212) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16711868629) (lf 8486511200076538052698) (lf 16711868629) (lf 16711868629)) (node (lf 3490073) (lf 909808494898135060) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 6789149501329412243482) (lf 9463472261)) (node (lf 127005875364007) (lf 1053965467167572064) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 8634058111277509328950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 7231862342004387381256) (lf 15906676933) (lf 15906676933))) (node (node (lf 385055) (lf 3383707) (lf 7010555471708161441828) (lf 385055)) (node (lf 7449485359) (lf 8634031075386093895708) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478226456714) (lf 9150503900445091135552) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1941677) (lf 6493929530858903093260) (lf 1941677) (lf 1941677))) (node (node (lf 3691241495) (lf 918828891043889196) (lf 7674728341350577111096) (lf 3691241495)) (node (lf 93694038668630720082395158) (lf 963882476215304232) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206673) (lf 8265096220299510841420) (lf 15101206673) (lf 15101206673)) (node (lf 206716307161144) (lf 675621314274443284) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 4228112411) (lf 1053947875249963072) (lf 4228112411) (lf 4228112411)) (node (lf 11732417495893935505438) (lf 7896161321232462676012) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1558297154224275530) (lf 9150639029324633423974) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178789) (lf 6125039690877872898070) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122439) (lf 3424599) (lf 7305793443383040573466) (lf 1122439)) (node (lf 10920724719606218145828) (lf 864776894657396764) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 127007486189767) (lf 9150449853951027707962) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 7305676339897124077576) (lf 16040911047) (lf 16040911047))) (node (node (lf 2214731789) (lf 864776899422322716) (lf 7231889380094826070054) (lf 2214731789)) (node (lf 16040583343) (lf 819749693805658152) (lf 16040583343) (lf 16040583343)) (node (lf 121510062301325) (lf 8486484164185122619456) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958063) (lf 693631314737446924) (lf 1958063) (lf 1958063))) (node (node (lf 3825475605) (lf 1116987274916986924) (lf 8781541999571487998020) (lf 3825475605)) (node (lf 105015642742935) (lf 1053959967663112232) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 8634112166567665778764) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 7453205263087864905748) (lf 3187075) (lf 3187075))) (node (node (lf 123708011454621) (lf 1053952273028038728) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592289) (lf 9150620983040286703660) (lf 4362592289) (lf 4362592289)) (node (lf 15101304989) (lf 5903624711100845686792) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 6789149499130388987926) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548899) (lf 3473723) (lf 7305793441184017317910) (lf 548899)) (node (lf 15235080355) (lf 981901276328181844) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 7527172402059630149686) (lf 14161584323) (lf 14161584323)) (node (lf 15101304993) (lf 7674521149379438624776) (lf 15101304993) (lf 15101304993))) (node (node (lf 614411) (lf 3539303) (lf 7305739403486046912544) (lf 614411)) (node (lf 8633913990596238000266) (lf 9150404801462079504412) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027399367) (lf 8412679170193105797178) (lf 14027399367) (lf 14027399367)) (node (lf 136354878750920) (lf 7453376393276635529224) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1204243) (lf 100064618266664) (lf 909818390502785062) (lf 1204243)) (node (lf 3691405331) (lf 1053942375476805672) (lf 3691405331) (lf 3691405331)) (node (lf 7449862223) (lf 9150503904843137646664) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 7453250294686092181516) (lf 811091) (lf 811091))) (node (node (lf 981886983751221386) (lf 1053942377691824182) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8120639529) (lf 8264961094718503436332) (lf 8120639529) (lf 8120639529)) (node (lf 65426780905495) (lf 9150639019429028773972) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211535) (lf 7453313349478921994260) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3211591) (lf 7010483408616565243930) (lf 1597603)) (node (lf 15369281669) (lf 1117010364661170262) (lf 15369281669) (lf 15369281669)) (node (lf 117111747289283) (lf 8412670160794827784246) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 6493974564656153624584) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479126669) (lf 3506547) (lf 6789149506826970382372) (lf 112710479126669)) (node (lf 130304007577765) (lf 8412616103305648078876) (lf 130304007577765) (lf 130304007577765)) (node (lf 58829979607107) (lf 7896107289032050409536) (lf 58829979607107) (lf 58829979607107)) (node (lf 129207851638955) (lf 6789068428839538032652) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1946329107) (lf 123154631229480) (lf 7453313364872084783152) (lf 1946329107)) (node (lf 12349489316) (lf 1026926274868150312) (lf 12349489316) (lf 12349489316)) (node (lf 12396644407632502259728) (lf 8634058121173113978952) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798647) (lf 8781559983183671934988) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506840682637) (lf 918839886160166976) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911211163) (lf 7822320301741961707564) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101239497) (lf 9150612001129799385178) (lf 15101239497) (lf 15101239497)) (node (lf 3244315) (lf 6051225692985136201750) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 6789167515727921758234) (lf 10000375941)) (node (lf 1035927981531652230) (lf 1035953267681312868) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 43435608825923) (lf 8634085132875273601078) (lf 43435608825923) (lf 43435608825923)) (node (lf 1892455) (lf 6272640657369000624136) (lf 1892455) (lf 1892455))) (node (node (lf 1187979) (lf 100064618266635) (lf 7453313358275015016484) (lf 1187979)) (node (lf 4228243495) (lf 8412697168098940895260) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921925) (lf 8412670166292385923136) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 7453160222693544607756) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 963864887317676076) (lf 8781541992974418231352) (lf 118209782145171)) (node (lf 93696104730989123407757334) (lf 1053954470104891432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6107603027) (lf 8043744298613848326220) (lf 6107603027) (lf 6107603027)) (node (lf 1933532) (lf 6789095454835348815892) (lf 1933532) (lf 1933532))) (node (node (lf 6375858207) (lf 918844284475113544) (lf 6375858207) (lf 6375858207)) (node (lf 12953575611) (lf 8634031084182186917932) (lf 12953575611) (lf 12953575611)) (node (lf 120410684874907) (lf 5903588682303826657288) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 7305631311597431685142) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2751537157) (lf 3440987) (lf 909811793433018394) (lf 2751537157)) (node (lf 1400875) (lf 963856087935942684) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 8043681238323460374586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 7305703361494888349704) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473609) (lf 918820094950866972) (lf 6789194543922755797030) (lf 3288473609)) (node (lf 26941055115281) (lf 954857684640038952) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854109071898132676) (lf 8486511185782886891584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 7010483400919983849484) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 900819990360948790) (lf 909835982688829510) (lf 1269787)) (node (lf 7010591510958326464662) (lf 1053962166686400552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 186922681532436) (lf 8412679184486756958292) (lf 186922681532436) (lf 186922681532436)) (node (lf 3293443) (lf 7453223277486374420500) (lf 3293443) (lf 3293443))) (node (node (lf 123158188531868) (lf 954875280248963148) (lf 123158188531868) (lf 123158188531868)) (node (lf 106115691389089) (lf 7527109351664846848054) (lf 106115691389089) (lf 106115691389089)) (node (lf 8265136760400524181660) (lf 7231790284410349322248) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3391789) (lf 7674593214670058078230) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3211583) (lf 7453376400973216923670) (lf 1204357)) (node (lf 55528357404707) (lf 1026937272601968724) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235342531) (lf 8265042165009354391606) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 6051225685288554807304) (lf 1859683) (lf 1859683))) (node (node (lf 1663115) (lf 3457387) (lf 7305793446681575456800) (lf 1663115)) (node (lf 26941055131661) (lf 7379562406379015110684) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 9150566947541339553850) (lf 114912455598217) (lf 114912455598217)) (node (lf 58830516477995) (lf 7674755336560062316552) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5570224147) (lf 105562176487464) (lf 7453277332776530870314) (lf 5570224147)) (node (lf 1532083) (lf 954865381221548072) (lf 1532083) (lf 1532083)) (node (lf 13893198023) (lf 8412670170690432434248) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 7674638245168773726220) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 900822189115768890) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184567) (lf 7527109346167288709164) (lf 136902151184567) (lf 136902151184567)) (node (lf 14430134423) (lf 9150593984532266614870) (lf 14430134423) (lf 14430134423)) (node (lf 3326223) (lf 7453367392674450538516) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 6125057707475405668378) (lf 1409359877)) (node (lf 56628540153895) (lf 1026940571136852058) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111478853765) (lf 8265105215404137693238) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 7453205256490795139080) (lf 1876069) (lf 1876069))) (node (node (lf 7526974222789667537028) (lf 3408249) (lf 7453232293481722200100) (lf 7526974222789667537028)) (node (lf 1062946280693907620) (lf 8043699236229295472668) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99740291233317385788735498) (lf 8486403099391829803072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1062978719843958954) (lf 7453151215494289850380) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10537312403) (lf 128652189450280) (lf 7674728336952530599984) (lf 10537312403)) (node (lf 12349374612) (lf 954873077803057192) (lf 12349374612) (lf 12349374612)) (node (lf 15101206735) (lf 8634085142770878251080) (lf 15101206735) (lf 15101206735)) (node (lf 16712130743) (lf 6124994653782087483412) (lf 16712130743) (lf 16712130743))) (node (node (lf 990879889489084556) (lf 981890280943468608) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 102816283967642) (lf 8412616112101741101100) (lf 102816283967642) (lf 102816283967642)) (node (lf 1117015867253227720) (lf 8486529217773582450784) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3375389) (lf 6789095455934860443670) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 765696605356900378) (lf 13221666949)) (node (lf 22542605918217) (lf 1117018061242564708) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630151028807) (lf 9150611981338590085174) (lf 56630151028807) (lf 56630151028807)) (node (lf 65427854647335) (lf 7305658325498614562824) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1433739) (lf 119856096296967) (lf 7674728330355460833316) (lf 1433739)) (node (lf 11879702695) (lf 8634085118581622439964) (lf 11879702695) (lf 11879702695)) (node (lf 1495239061920104516) (lf 8043744292016778559552) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13503516619794991923246) (lf 6125012663782550487052) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117659959222406) (lf 1008900883591462956) (lf 7453367415764194721854) (lf 117659959222406)) (node (lf 105015777091735) (lf 1008922871206674472) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916739) (lf 8412697194487219961932) (lf 14295916739) (lf 14295916739)) (node (lf 2015422) (lf 7453178241490100633620) (lf 2015422) (lf 2015422))) (node (node (lf 6509830173) (lf 963880280748900424) (lf 6509830173) (lf 6509830173)) (node (lf 12819325103) (lf 8265123224305089069100) (lf 12819325103) (lf 12819325103)) (node (lf 990912328639266970) (lf 6493884492663606050824) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309863) (lf 6272631657866327261206) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4899282953) (lf 3318163) (lf 6493992592248802672672) (lf 4899282953)) (node (lf 90067113590792198824411146) (lf 1116978477548240924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 8633977048683239768122) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 7231952413996934955016) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5436219409) (lf 963856091493089308) (lf 7231952430489609371686) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 1053936877918584872) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707854107422429315212) (lf 8634103152771341254720) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960177) (lf 6272631652368769122316) (lf 16040960177) (lf 16040960177))) (node (node (lf 50031738740763) (lf 954863185889493046) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651826838) (lf 1053965465221333032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330785989) (lf 8412697198885266473044) (lf 121510330785989) (lf 121510330785989)) (node (lf 3514795) (lf 7305658332095684329492) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 981896878013235276) (lf 2885984291) (lf 2885984291)) (node (lf 106115624272032) (lf 8412553067204515938358) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332690001951) (lf 666607517949919240) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244337) (lf 7453250300183650320406) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 7231952421693516349462) (lf 548869)) (node (lf 87650737709102135901454371) (lf 1026932874555457612) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5033730115) (lf 7822284278442500816950) (lf 5033730115) (lf 5033730115)) (node (lf 12913148743045081579550) (lf 6124994647185017716744) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 109960357789828) (lf 3424613) (lf 7453232291282698944544) (lf 109960357789828)) (node (lf 129204361732267) (lf 9150359765465805717532) (lf 129204361732267) (lf 129204361732267)) (node (lf 1477220814650114056) (lf 9150503897146556252218) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1892581) (lf 7305766411889671651336) (lf 1892581) (lf 1892581))) (node (node (lf 10805715081) (lf 1026906486007955484) (lf 7305793449980110340134) (lf 10805715081)) (node (lf 106114751766673) (lf 918834384642424872) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376005711) (lf 7822338331533634011208) (lf 6376005711) (lf 6376005711)) (node (lf 1941681) (lf 6272640659568023879692) (lf 1941681) (lf 1941681))) (node (node (lf 120407060603027) (lf 1008906381418037302) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524816023607) (lf 1053968763756265512) (lf 66524816023607) (lf 66524816023607)) (node (lf 14295802005) (lf 8634085149367948017748) (lf 14295802005) (lf 14295802005)) (node (lf 3293449) (lf 7453250299084138692628) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3522881) (lf 8781559988681230073878) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 981902375571374166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 8265060179407863906358) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024035) (lf 7231817306008113594376) (lf 6913024035) (lf 6913024035))) (node (node (lf 42333143932933) (lf 3309935) (lf 7674737335355692335136) (lf 42333143932933)) (node (lf 1351104630041640972) (lf 8633941003393546321948) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027399305) (lf 8486529196882861523002) (lf 14027399305) (lf 14027399305)) (node (lf 131407546245347) (lf 5534689831825006821388) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 10403111059) (lf 112159514787880) (lf 7453367404769078444074) (lf 10403111059)) (node (lf 12282388627) (lf 1116994970222805032) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 8265105225299742343240) (lf 53331750412361) (lf 53331750412361)) (node (lf 1728691) (lf 7305793435686459179020) (lf 1728691) (lf 1728691))) (node (node (lf 1279039888305586188) (lf 1008908580441292858) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 34638576050203) (lf 7527136367765052981292) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108003719927611542) (lf 9150621006130030886998) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293463) (lf 891794096388620308) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 7453223280784909303834) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 1026943869403299936) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172896167502018) (lf 8265123229802647207990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789637) (lf 6493992579054663139336) (lf 15369789637) (lf 15369789637))) (node (node (lf 647185) (lf 3187075) (lf 7453250307880231714852) (lf 647185)) (node (lf 3288719403) (lf 9150503880653881835548) (lf 3288719403) (lf 3288719403)) (node (lf 129207314768067) (lf 8265060184905422045248) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726061) (lf 5903633720499123699724) (lf 15906726061) (lf 15906726061))) (node (node (lf 954848892909928580) (lf 864785695783780396) (lf 7453340390867895566392) (lf 954848892909928580)) (node (lf 30239992635415) (lf 1035937872303685672) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432081) (lf 8634112164368642523208) (lf 14027432081) (lf 14027432081)) (node (lf 16577781943) (lf 7305586274501646270484) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228128799) (lf 1026926277485690944) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148527) (lf 8265060173910305767468) (lf 34638576148527) (lf 34638576148527)) (node (lf 136354475966664) (lf 9150639026026098540640) (lf 136354475966664) (lf 136354475966664)) (node (lf 3178785) (lf 7674539171474529533974) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3490133) (lf 7674674281662374150170) (lf 188423)) (node (lf 26940786647049) (lf 1117021359777448042) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821732469624815622) (lf 8265006138411358617658) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504007367) (lf 6494019600652427411464) (lf 15504007367) (lf 15504007367))) (node (node (lf 927837190414745734) (lf 774704907143184412) (lf 6494019617145101828134) (lf 927837190414745734)) (node (lf 16040452267) (lf 8634112140179386712092) (lf 16040452267) (lf 16040452267)) (node (lf 112713566560397) (lf 9150548936441364922432) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 7231817308207136849932) (lf 1958119) (lf 1958119))) (node (node (lf 3825475607) (lf 1035922481624170540) (lf 7453376426261984362564) (lf 3825475607)) (node (lf 105015642841255) (lf 981902372551442472) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569923) (lf 9150593979034708475980) (lf 14698569923) (lf 14698569923)) (node (lf 794689) (lf 7010483405318030360596) (lf 794689) (lf 794689))) (node (node (lf 87046201075363972919820304) (lf 1026930675263766600) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356228129) (lf 9150593961442522431532) (lf 35738356228129) (lf 35738356228129)) (node (lf 14832853149) (lf 7674476113383164837896) (lf 14832853149) (lf 14832853149)) (node (lf 3522857) (lf 7453223278585886048278) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 828744801116946454) (lf 548875)) (node (lf 15235063971) (lf 963886877550231636) (lf 15235063971) (lf 15235063971)) (node (lf 6644359235) (lf 8486367065097252634678) (lf 6644359235) (lf 6644359235)) (node (lf 6510338081) (lf 7231799291609604079624) (lf 6510338081) (lf 6510338081))) (node (node (lf 106507) (lf 3359079) (lf 7453277327278972731424) (lf 106507)) (node (lf 6862972516324592599178) (lf 8264961085922410414108) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512069) (lf 9150539925943575281722) (lf 13490512069) (lf 13490512069)) (node (lf 2040037) (lf 7674728314962298044424) (lf 2040037) (lf 2040037))) (node (node (lf 14027071633) (lf 1116978478555529244) (lf 7453376409769309945894) (lf 14027071633)) (node (lf 864788446912544912) (lf 1008906378532012072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731147) (lf 8412634141893413404744) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 6494019602851450667020) (lf 974947) (lf 974947))) (node (node (lf 981870491076804746) (lf 1053942375476805639) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362543145) (lf 7379517379178834346028) (lf 4362543145) (lf 4362543145)) (node (lf 52232641470535) (lf 9150611997831264501844) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244301) (lf 7674638249566820237332) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3293509) (lf 6272613645666841002010) (lf 1597579)) (node (lf 11611185285) (lf 1026938371845161046) (lf 11611185285) (lf 11611185285)) (node (lf 97926681079912863791333380) (lf 7896161326730020814902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 6051252706886319079432) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000833945388945089052676) (lf 3391859) (lf 936836689732173856) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 7896107269240841109532) (lf 130303739125925) (lf 130303739125925)) (node (lf 50033081294923) (lf 9150639005135377612858) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411962059) (lf 6124985642184786214924) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161240211) (lf 119855827861544) (lf 7674755355251759988778) (lf 14161240211)) (node (lf 12416606357) (lf 963875879145439272) (lf 12416606357) (lf 12416606357)) (node (lf 101553310987325458780586000) (lf 8265123239698251857992) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147479) (lf 7674737324360576057356) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572230805) (lf 1116994971229945914) (lf 121506572230805) (lf 121506572230805)) (node (lf 1414162721943142426) (lf 8412580083304722071596) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101255881) (lf 8634085152666482901082) (lf 15101255881) (lf 15101255881)) (node (lf 3522841) (lf 8781559987581718446100) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 7453232287984164061210) (lf 10000343173)) (node (lf 819750800901554310) (lf 1053965467436007520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670172895966150788) (lf 9150566945342316298294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 7305649318299359805448) (lf 15906676901) (lf 15906676901))) (node (node (lf 647199) (lf 3178881) (lf 7305703376888051138596) (lf 647199)) (node (lf 3154468903) (lf 9150539909450900865052) (lf 3154468903) (lf 3154468903)) (node (lf 8634058123378647646346) (lf 7896161332227578953792) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906676941) (lf 6789077436038792790028) (lf 15906676941) (lf 15906676941))) (node (node (lf 5838725143) (lf 918828891312324652) (lf 8781532985775163473976) (lf 5838725143)) (node (lf 93696104730989123407855654) (lf 981896874993221672) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8265082710607389065360) (lf 8412670172889455689804) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040055) (lf 5903651739295679725588) (lf 2040055) (lf 2040055))) (node (node (lf 6375596059) (lf 1116998269764829248) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893667069982) (lf 8043735273822407524396) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1558297154224275482) (lf 5460866824533992112136) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227941) (lf 6272613643467817746454) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3490135) (lf 7674728324857902694426) (lf 1237127)) (node (lf 10920724715757726105608) (lf 900805692213231644) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 127008023060679) (lf 7527172404258653405242) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 7453250292487068925960) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473613) (lf 864776899690758172) (lf 7453250308979743342630) (lf 3288473613)) (node (lf 1450033) (lf 837764092583575592) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 8634058116775067467840) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943847) (lf 6125039685380314759180) (lf 16040943847) (lf 16040943847))) (node (node (lf 3825377289) (lf 837769595577647158) (lf 7674755369545411149892) (lf 3825377289)) (node (lf 135802505322663) (lf 1117010363385823272) (lf 135802505322663) (lf 135802505322663)) (node (lf 186922681647172) (lf 9150621000632472748108) (lf 186922681647172) (lf 186922681647172)) (node (lf 3195139) (lf 7674566191972782178324) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454609) (lf 1053952273296474184) (lf 123708011454609) (lf 123708011454609)) (node (lf 35737953509409) (lf 9150638997438796218412) (lf 35737953509409) (lf 35737953509409)) (node (lf 14832804045) (lf 6124985639985762959368) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 7231871356900223533078) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 7453367393773962166294) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 1008922873824018516) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 7822320307239519846454) (lf 15235326147) (lf 15235326147)) (node (lf 123709890896033) (lf 675614717204676616) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1155211) (lf 3359083) (lf 7453313356075991760928) (lf 1155211)) (node (lf 8633913991695749628042) (lf 8264979100320919928860) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1646791) (lf 9150548933142830039098) (lf 1646791) (lf 1646791)) (node (lf 1925227) (lf 7674737322161552801800) (lf 1925227) (lf 1925227))) (node (node (lf 1543675923) (lf 100059182333963) (lf 8781559997477323096102) (lf 1543675923)) (node (lf 3959840803) (lf 1116992771199516712) (lf 3959840803) (lf 3959840803)) (node (lf 14027448523) (lf 7896161336625625464904) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 6789194529629104635916) (lf 811059) (lf 811059))) (node (node (lf 1286173) (lf 1116992772206690358) (lf 1286173) (lf 1286173)) (node (lf 11511308769138242404392) (lf 8633895976193365557292) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 12618104422856248672278) (lf 8412697199984778100822) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244303) (lf 7674674278363839266836) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7231844337501482516506) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 1008926172627337306) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311491) (lf 8634031089679745056822) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 6789122469836043321352) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552868493) (lf 3539315) (lf 7010510435711887654948) (lf 112711552868493)) (node (lf 130304007577741) (lf 8486403079600620503068) (lf 130304007577741) (lf 130304007577741)) (node (lf 99739700883462732043010058) (lf 8043681241621995257920) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458690250) (lf 7010429357724455305228) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 46731190509587) (lf 125353386082344) (lf 7453340386469849055280) (lf 46731190509587)) (node (lf 12349489300) (lf 1053947873035026472) (lf 12349489300) (lf 12349489300)) (node (lf 123709085573325) (lf 9150566955237920948296) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986667575) (lf 5682272796012252938260) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572181645) (lf 918839886428602432) (lf 121506572181645) (lf 121506572181645)) (node (lf 104466155454634) (lf 7896107278036934131756) (lf 104466155454634) (lf 104466155454634)) (node (lf 16711950549) (lf 8634112174264247173210) (lf 16711950549) (lf 16711950549)) (node (lf 3277083) (lf 6125012669280108625942) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 7010528444612839030810) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 1035953267949748324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47833655337027) (lf 9150593966940080570422) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029808365607) (lf 6494001586253917896712) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187975) (lf 102263909990407) (lf 8781478931584518651940) (lf 1187975)) (node (lf 7449468967) (lf 9150566931048665137180) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921869) (lf 8486457142587358347328) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503516619794991923246) (lf 7674521151578461880332) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 100065692762246) (lf 963864887586111532) (lf 7674755362948341383224) (lf 100065692762246)) (node (lf 101717107957927) (lf 1117004865827602472) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107619411) (lf 8486466156383682871372) (lf 6107619411) (lf 6107619411)) (node (lf 16577847487) (lf 7010456383720266088468) (lf 16577847487) (lf 16577847487))) (node (node (lf 1318945) (lf 954873081225707592) (lf 1318945) (lf 1318945)) (node (lf 12953575607) (lf 9150539918246993887276) (lf 12953575607) (lf 12953575607)) (node (lf 120960977617098) (lf 6051162634893771505672) (lf 120960977617098) (lf 120960977617098)) (node (lf 3211559) (lf 7453205264187376533526) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4899020805) (lf 3473755) (lf 8781559990880253329434) (lf 4899020805)) (node (lf 32438747504683) (lf 1008892084880736284) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486466154191170060422) (lf 8265042167208377647162) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143526599) (lf 7453277314084833198088) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957257) (lf 918820095219302428) (lf 7231916401692590342182) (lf 5435957257)) (node (lf 35737416572945) (lf 963864884028997672) (lf 35737416572945) (lf 35737416572945)) (node (lf 8117504253868195217548) (lf 8634085138372831739968) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 7231844329804901122060) (lf 16040911023) (lf 16040911023))) (node (node (lf 32437673631771) (lf 918834388602028086) (lf 936857580453101638) (lf 32437673631771)) (node (lf 9076653869361651925158) (lf 1117012562409111592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804051) (lf 8486466160781729382484) (lf 14832804051) (lf 14832804051)) (node (lf 3318163) (lf 7674584206371291693076) (lf 3318163) (lf 3318163))) (node (node (lf 123158188531856) (lf 954875280517398604) (lf 123158188531856) (lf 123158188531856)) (node (lf 106115691323553) (lf 7822257256844736544822) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034775) (lf 7305577260705321746440) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 6494019608349008805910) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3244351) (lf 7674737329858134196246) (lf 1335429)) (node (lf 24741763391493) (lf 1035944471588290644) (lf 24741763391493) (lf 24741763391493)) (node (lf 14161633475) (lf 8412616117599299239990) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 6125012661583527231496) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 3162479) (lf 7453367399271520305184) (lf 1155085)) (node (lf 24741897609229) (lf 7896071240443822080028) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646789) (lf 8412724206189379584058) (lf 1646789) (lf 1646789)) (node (lf 1630363545429098570) (lf 909801897828368392) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10134659219) (lf 109960223064104) (lf 7231952432688632627242) (lf 10134659219)) (node (lf 1466531) (lf 963872580610506792) (lf 1466531) (lf 1466531)) (node (lf 16040714443) (lf 8486457146985404858440) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 7231952416195958210572) (lf 2023635) (lf 2023635))) (node (node (lf 18143888187405) (lf 900822189384204346) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 7822257251347178405932) (lf 16711688377) (lf 16711688377)) (node (lf 16577650887) (lf 8486529212276024311894) (lf 16577650887) (lf 16577650887)) (node (lf 3277077) (lf 7674728321559367811092) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3408201) (lf 6272631660065350516762) (lf 2483101701)) (node (lf 56628540137507) (lf 1035947770123173978) (lf 56628540137507) (lf 56628540137507)) (node (lf 125908377247941) (lf 8412679167994082541622) (lf 125908377247941) (lf 125908377247941)) (node (lf 195719848542276) (lf 7674566185375712411656) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 6494019616045590200356) (lf 7527046280383705464964)) (node (lf 1062946280693907596) (lf 8265060165114212745244) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 120410416455883) (lf 8633977051981774651456) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071985919098699946) (lf 7674512144379207122956) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14295408787) (lf 136348502523944) (lf 7453376415266868084784) (lf 14295408787)) (node (lf 1499191) (lf 963880277192015912) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 9150593976835685220424) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023655) (lf 6272568606372032331796) (lf 2023655) (lf 2023655))) (node (node (lf 990878240020267148) (lf 981890281211904064) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 855786745484361882) (lf 8486403088396713525292) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123159665344712) (lf 8634103170363527299168) (lf 123159665344712) (lf 123159665344712)) (node (lf 3391773) (lf 7010456384819777716246) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 8781415875692177211418) (lf 13221798021)) (node (lf 31339370061863) (lf 1053968765970890854) (lf 31339370061863) (lf 31339370061863)) (node (lf 56630687899719) (lf 8634112154473037873206) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219142) (lf 7453232278088559411208) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695883) (lf 123154631229447) (lf 7453376408669798318116) (lf 1695883)) (node (lf 12819243183) (lf 9150593952646429409308) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082885) (lf 8265105220901695832128) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943847) (lf 6272586616372495335436) (lf 16040943847) (lf 16040943847))) (node (node (lf 2214780949) (lf 1008900883859898412) (lf 7453376422963449479230) (lf 2214780949)) (node (lf 135802505339063) (lf 1026937269984591912) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916691) (lf 9150566957436944203852) (lf 14295916691) (lf 14295916691)) (node (lf 1949886) (lf 7674539170375017906196) (lf 1949886) (lf 1949886))) (node (node (lf 53328528777233) (lf 981894678989979720) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819292335) (lf 9150566939844758159404) (lf 12819292335) (lf 12819292335)) (node (lf 120410617757850) (lf 6789032397843495747592) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326247) (lf 6493992586751244533782) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605864921497911300) (lf 3342687) (lf 7453223284083444187168) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 7379472334386467536924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 9150485882748046737466) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 7305739390291907379208) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9731940489) (lf 981870489734168604) (lf 7305739406784581795878) (lf 9731940489)) (node (lf 11215908654132681310224) (lf 1116987273641295912) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8707854109071898083468) (lf 9150611986836148224064) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958097) (lf 6789140486433576091660) (lf 1958097) (lf 1958097))) (node (node (lf 85231410240267290920763402) (lf 963870384875814966) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 1117015860944044072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330785941) (lf 8634058127770183745620) (lf 121510330785941) (lf 121510330785941)) (node (lf 3547567) (lf 7453232284685629177876) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 981896878281670732) (lf 2886000675) (lf 2886000675)) (node (lf 106115624206496) (lf 8633913996089433210934) (lf 106115624206496) (lf 106115624206496)) (node (lf 52232909938767) (lf 8781316786604770230280) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309873) (lf 7305703369191469744150) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p38325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42491b528ba5160a0a8c6c09b23194c6e036805101094c663458084a62f03f428380d28f331e640695315809a46aa989c04d00da490a988c0512355475e02891d6a61f01348eb530d89ae03c43ea530b82221464073477b8ef602c2984c49b01094c1e0ab801d2431022e029808a8f3f22943cf53058cde0942981c3e303ed4c0641987808eef019404a877725ad4bfe9268834a5fb065c0f852d580e2125496a52fb915e224297cc8550c1614d297bc40b25a1495e92b80d2a5eb0b3c91652f382224bc2423c8c9108d4bc604d82db01cd133604e84cca5df01940698793118e1e0403f800524654bb618580e6a5d7182c30152e987f207c2268c09d09a14b9e03882dd01cd4b96242852ea5c3073404892e0a5c70fac17c52e182360d2492c52df8cb64b76069879b25b721f445386daa5af140c032840b25ad4b6603292d7890611923cbc79701a548ee91d80d28f2f1e5c93f807ea5ab19d423c479d8f3a034a969c5870b8d4b4634d84bca33718348cd477380ca1dca967c79301a54b362418534a5970a6417d5233a466090a960d2c101a547268e482fe915f232c457871aa5930c241ff52c7874e0f2a962c3e905fd4b0e3068534a4af495c12352c18f3220864528820a57f034c3c988c70ff20bfa95ec299061d491600b80d3248a1dba95dc87d0fe1492e04d924aa573071c959c60d25654ade08f9234907b209441e477b8ef6034a95ac79501a5491e1d380d3248e05fa959c5072337034c29a919b0f25494e1049252a563047c957c06f02ad09f61d3827ca55b155c2fb85cea44301c491052ab812609f2408c8cb10214aa645287eea54f01b4952c04f2431471e03691c6a54709fc05692a18fe221f43c8529f82060acc187529d812e040c1599276a5370b7412747e591561f92913d22703cd488616e922090e7232c43948bf918222fa94cc79b01a521864658860a38f042492f47e98fd2471c17c527383fe49cc916529783da0ffa94ac4012527040491252918a36039a91ac06f24694a3e1fa91b2a51b09fc945c0d3248a1faa944c8c70fd14a1e02891d2a50b01b408584a901114a0e0ff865b04914a0645c87d8a4ff22e43c251d180da013c8e8527d87c60bfa92cc06701a649640a9480f919a203a93dc10f24f318640fb52618fd6498417d478d91921e32914d22905f548f638d923d110549de02b80baa4eb024c03481ff24d649ce13f87d724e323243f55257a4ae1f6292ac1ed08011f76034926a8fab070c0cd80d3015e1dee3c988c70f151dde41e80d30ef61e723b6c7d50fba1db43bb87811076495241bc79701a51dce06987930f2e1db43b98781106e495692a807ea4df22e441b526d8fba21f441d526b83fe090a934c1b103e1499e205859308d5499602891a0a4c702b417c878d24c323243fd525f809e0202041c04f0105497604e851701cd496e45c87a2a4b31e8c92bc8b90f2d1ffe3bb87fea4ab001c2325225812e06c491247a1918e1e82929c2e900e20d6c1275251914a1eda91fd23f0fa9493e46387d4a49b23243d9524b84160a5a419c8c71065492606992478f6649164648794a47748ec3cd522781a6489c3e3419181320642921c0ff0101490608f81568f4b1e9445287daa47f231c3c0523d919a22b2918c09b246148ee12092398eee1f7291bc04d010122664658898a46b0d740ab52338fba034c3bb879aa4630b94149522f8942487a916c1ff048148ae17c922981a61fe4913c8c70f25489602a80baa44701c417492218412093a90fc06d010d487603882e90412094290dc053093948660838080832b02640ca480b8dce1d6a3bfc77f1015485e10982150e5147a62f991e8a42b05ec0d0521386360cda908d1b9006d200e4668802a41f15542b8520d8bca1d52905c15106a122c6458871aa413151c38647c18f82218e4608862a40f1ce43ad5205825a1ca23d6c70107f51df63be87aca407173c900c3ad10f321e44408816a3ff217c438c8cd10e147f6086830ea3f7173c8fcc71b10ea230445851f790be21ae466886aa3eb0ee41dd8329052147ce8f68728a3e30c3418280e6a3df1be43aa51ed806200cc31d40b58be602d40f581bca3d708641738290a3d307a405a81bca3cf1cdc0a88596a3cb0b9414751e385c60a428f0c5530add477e00e803308910836106820b077947761dc83bd23b7026c10582e5052147661ea83b8a3af01b40848080a3ab17a40f951d380da47462558086a39f17ac0f95199883246628e6c09d0a3a106426851cb85f647263ea91c7918e1fe240dc8c71035471606d81f2a38701cc23a874508e5020e03681070105470641c91bf914a1e928dec4750ce3199c3388728a3770c7419a51b9841a083c39451b780e6147423951b58ea2171a8d9c10703e146c6092856aa35f17ac27d51ad820e07ca8d5c107235301b404051a7820e46728d2c11f028d468e2f584fea34301b42548084a33f1b4c3aa519d80da128c042519b918e21528ccc09d0a3a13228cbc6170ea9465604e841323291276036810b093a020a8cac4df0a2e13228c9c5630aca1c9c19a9191846a08b401b518f8be61d528c6c2e70525462e108828e8d4712cc3514885919622128c4c6d3230f17ac3aa5185896617428c1c12f031d46062ae855f006d45fe18983c3075545f62fb85570b9909b611e838304d9) (ReplayFast.packedGroup 6 0x5fc3db88a50fde0a0414c80bf268308dc36787548f67045400e83a7039a03d404982cb267a065c0bf87b311921fec17f533d8202025c983c0bd017646240f940878bf201bc043906121f6447404881cd074e0b540ff82830fe221f43dc881f1e36055c921c091022a047c0bf819d1f19021e2fc82cb24864c1c82c80910bfe422407c83e9103e3c540cd8087266300e402890c704b20a84931408780de4904040cf15211203e482c809100d23e1c0218081010e042c24d84a3225e44ac893850509b61f52983c069059601bc04981ff0bfe207c9988eeb207603bc14e81c704fe1fac46487950ff6034c9838259208e014404080872677042c24d90730a0a41c299bc0ef053a066c0015331859607fc9578115023e49d498bd3170336066475e53179df606747b6400381260e9c14187f110fa1e4493a800301594c1e16580f907d20be2963c27f0fd61fc4464887d0ff61e4417c80ad07c64bf2952c29d05363c1293ac093039a0e9c99d817ea4870b2c877904f012607341d385ff210e03e440f8f0d053a066c14087f110fa1e443dc92a4903f013403792428bff01bc98345f98bf217fc882913720d6448c8098069059202440e581ff103e426c07c93131e4a0a740cd827f0fd61fc4464887d0f2a1e4406980ad0072011c24ed15d00da021c24e849122c214148af481f83fe046c0e58091059201a498a8f2501de0a7413f87eb11921e54069881f24334c4486c481f859202440ff829d04fe1fc443e87910fda22e43b880ef00d209640229275015a005c0ce84611f32457c24d80828f47013490c45ff8bfe418487d911d200202440e683a705aa07fc1a4881e8bff0b2c98985ff00d21e8c82c8ffd1e2a0d2407791cb218e0144988908924e702440368081010e042c2508499225e449c89584db008e14143ea51cb81de01a40fd82590542472c12047a38596024c0ff87a31f8a3b540e683a701de0a7414187ed0fe222e443e87cf0f221ee49398fd703364a96056800302fd49ce14e81ff26223f9c12c804504491e8e0ff809305961e8c9398eeb207603bc14e83e904fe1fac46487fb05f949ce1a481d103fe024c03482cb074e046c14187ed0fd61fc445c88c910fa1f6440e87b9245a4b1c0bf825f04b20fa483f8efb212e06741998f6c8f470d240ff809300d20b2c3d18eeb053a09fc3f688b90fb248b412c91ab00a2411a3d1c34903a207fc04982cb074e207a2ffc2cb00da43bc8278ff31e1a024c0e683a702360a7414087f110fa1ee40bf819b033a421c9528f7e8bf317e42ff9105226e41ac8918e89202601a41648261012207fc07a81cb02ca058484d8f9902021e8a912c8550a651e8e0d892250532458c13f87eb11921e543fd931705f249cc8b0479b81224cf22ffc5f90f3643ec8778e5f209e3fcc1658093074e073408d85ff26461e8c0bf9331210e0fa40cc8f7f266e4cfe3f588c9103a0f3299bc09305960a0c0fe9333866642f2998c19701260b2c0809277222a1fac464881d0f2a4cc293bc093012e0a0c14081fd053249dc85e47a3874e024c16587a28bff046c0e680f500ca0e9c04982cb2666060c88a85ff02a61e9c960d32f07a117fe2ff92c107a14cce04987a38f6e22943f7828102ca058414c908725263dfa3cdc5f905aa1e6c1a48fc52002384c7fe809104c203d41d381ff05061fac3f888c910fa1fec40e87b90f464b147eb47a3839a04043d183e303e2208e0488197036205fc08c8f488f470b541e6479b85aa01a43cd8e2b20c241647e28261012607fc0b2922d20761f640b088b91eba1fb4949829904fd1e6e16a8091039a208c04b911d1ffa39bc0b280f5211204040b08f870362015494980bd0da61e8c3cd81f5264f18543aa47a3a64e1d74626871d0d7917e699b85f90f4643ec8778e5f209e3c341658093074e03d40e6803b053a0a043f587f1119221f43ca881d0f2202b40cb819b210e4454998c06505964c5c88983cd24e70f8c30c81f48f470d249988fc48bf34cdc9399337266602440e685f921f643bc78682cb074e0a743e682808bf30734048806905aa17e473b911d20023c6c1d381ff023603ac01d82830fda1fac45c88c90ee21e8c3ec8795002e054c12480d3080611842c686550a0244fc23dc07308f517e616a81cd012217e4411c3a703fe207e14187cd8fd6232440e83d08bf33ff47378f15039a0b5407a826102c23e1c0b4912102ca422401d8069012244c42fc8619225e4c5c3c98333118e431c3e681fb054208922fcd13105aa208c97085f9103d208e2fb881fa66a31523cdc3e32262046c16a8069039a02441e7881f104622e443e87a30f36054c2ff80d2a66f441489b906b22463a2479282c9012207fc13080f5053a498413f5273a09e38ac8308eeb20b201a416a8261011e0a749395333a6664cda99ec18326774aa4141533988fa16343a885c4a66f4c9c62693358dc21d7a999d333209e0d247e253338122073499890fb21de3fcc78682cb074e046c14e818305024aa695487b6a663024416a83492002384c7fe8ed504c203d41d381ff053a4984141532f90fa208a995c25f26554cb688e83e522414cae1318e76a65344d41308e80a64f177c992c71f0eb94c8e9908ff306864402990c3490682402a427c825109d4c7e3c587b1918e1ec2982c07126094c761048236a46f)) (q (ReplayFast.packedGroup 6 0x1ac3b651cf85a249d213ec09304f9233e07b92e4919b141c96148cb85964b12464c09525a1231e04a92f691830b5497048b980d64a0a45bc50d24cd22d62f991ce916717c48ea48b180da4c62455c073261122a6039930a914f141496c407f80ca01fa0bfc09102fd090603482408163023c058427f812609fa0c0c0910301060e048818288cf01ac233446580d61192056c08f015912e604a84b888c701ac231446b80d611aa234c06b08d109160348244849301a4124424380d2090a123c069048d054e0338152896f025425b44bb812a12ea057c08f015d0a0e0498282897b025425e428181260a02452c06f24bd227e46088b090db230443648079182201a443c8c1110d1fd646587f48f7f232c3df477191721dc23e7c8b90f9d220646392ce8ed7231c3b54845918e227a414c8c71089209e4148826903320a440c47f790521fda3f3c8290fcd1f1641487c48f5f20a43d7486f910221ba433c88110cd214e44088529087220442147c391021f0a44ec8ab1139224e455889290a322ac428484191562102444c8ab11111de64668778840f23341034897919a225a447c8cd111d209641288a890ff209443f485d904a2172418c825106121f643e88a690f7229443d480d914a20323e4c8a50f911dbe464876e905b23244164769919e1da238dc8b70e3522b645a871a8f9722cc38d4779915a1c6a103c7cb040d005e3bc80168eeb1dd400b47718ee2005a3b7c76f002d1dae3b58016a3d70e9c0e682d10795479617286e107aa0a5a8f1c06925e946de28c92d4a34f01c494d518b813647aa8c1c09b23c5207e04d91e48993027426440c3812e030a05fc097017d093e038824e8997027426544cf813a133a12bc07104ad094e038825284a301c4128425580e2095214bc09b052d0a3e04d828e8523026c148429381360a4a3f8c09b23150a5604d829488eb01cc23a415d80de0572044c06d011102f604b80bc8177025c05d40c1812e03020adc06f02b505660378158810b01b404247eb8132460a0c7c099031d063604c818c832702640c9447780e611da23cc07308f111ce03984728fd310648db4795821649922fcc053234d12760d8933c826b13bc3aa40d385da4a42043c5f9010e441489b906b224601a4164809103fe04d484d81c301f21fa4792829d033609fc3f587f1119221f43ca879101a602b401c803b008e127474447e9826a426c40f8e8902d64ac47cc47d98fd209fa3d1c29b21b205c41999146826b448c0ff906b012244dc16492b11f3204d479280ef053a010c0ce92a2826b4ac47cc906b026a3a2489b912300de05743d187b3839e458a3d1c03d04c203d408c81ff01220b2403485a122be0f148b1413580de1e8a043c5f9010e1ecc09a906121f6447478d8091039a0b541d381ff05061fc443e87b924864aba3c9c29f0f0b0ccc86844618b423cb20abc2cb1c7a4cdc6f24135826a41648778e6f04c203d403481cd01224ac47c382cb00de055c0ae8031003a04ac094846103f6431c0b791210b42168c89587292262144406987510c921e4c1d08237118e0f8c14c87f905f1118613080f500d20734048803d02320b2c2d0912b22620f1628880d324661e4c3ca88c711921e043b7807f08b2005a09ad2b1059601bc04984611eba413c7158eeb007a01a40ff80f504c20a7413f87ed0fd61fc445c88c910fa1f643fd8791245a0be40568135078a055c019930688c34ac4165806f039a0e9c9a681570596024c1d381ff05061fac46487950fda22e43ec87850ee201a40e68033022a49d49a780f504c2034c93585010caa4d440ce803d002e01fc230847d08ea3cb29a8c6550a023af401d801700fe118423e84751f454d3e6fc819d1bc94d360498f0d1efe0a7408c819d05024aa40bf47b38bf21ecc83090fb223a02440e683a705aa07fc14187f110fa1ee49a0908f269a4ac47c6534d812204640cc817ea68301bc0ab801d022a1eda3d9c0870bf21ecc82c8e6f268242240b592b11f0d18de31b8036a6970ccc86353498d8a1d529a0c10121de01bc0ae934107c64cb49a3c1f70b620e829a0c06f02ae047c7c3803d003a0574080826100d2073404882cb01ea025c2d0912b22621444069922b0f260a6446380bf0f0201fc2418481225e13ac89352418f0a22e43fe82fe8f67021c2fc87b300de4d049a38e2b207605ac9208f5ca68f01bc9a49241268d4d26165809303fe0e9c14187eb11921e543f688b90fb21e143b881cd00d2046493a81991c7a03d4130803d01a649ac00b807f0a021954201845908fa11d485253478596024c0ff83a705061fac46487fb1bf23db407a826125894d060378e5f210e05ac9208f7e8f67021c2fc87b303fe0b2c0378157006200740198115023e1edc7ae9341268b075483a5341a67a06d4715803d04c203d40ff810101260b2c04b806f260e09fc14c829b017e4d04823534389de465a983c1ff00d2024c3f687eb117223243b887850fb21e5400b807f24d6034c22c847d0caa140423a90708f6f040404b9275032e4c1a3d9c0870bf2397c82783a7039a0404165806f02ae057408a811f1efe1ecc01e80f500ca024c1f181f103ee065c0bf87b50f6e22e445287850fde0a04179807f0b421864887848322251ece08a801d00620e9c0e6810101260b2c04b87b304ce42f499e8197036a) (q (ReplayFast.packedGroup 6 0xa0636382be82ef024c14d81fd0fb10026163800325063c3414e80ef001205dc72f826704d642f4880833307ea3c3401d8f7f033a02b43c5928905020e8c17c83e101b248ce0f887fb83ee17b40df42f986ba05847f94177820e4a9c7bf819d008602b43c5928904fe07f490c90bc80133c34077829d058e024c95190bd02ee3dfc0ce8043015a1e2c944827f00124c4472f816f02c244047f9835d02ba168488a910f039e144444041779e1a4b0c88092a71cbe00ec95190bd00b603bc14e817707c61fec087911302d23fcc08f81592466065c056878f24fe0be403f523380b607d42d491a48ff700ec0f881f7032e02b43c7927f00fe05a47f98619023e056488982f98b42120c887417780760194077829d058e024c17c92330ffa1fec3fc819724fe1e34938807f01620a040b481771fe6220408f91a502b214942d49113258b043c0f952c39e1a4ccc951c0ef053a0b1c0fe9261a4c209fa941d2a32506099c98a8e5e882b105c20a8728a583015c15c92bf89e602fa951c49d1efe128c9415265836a49943aa529b839e141c41b526580ae4992941d0bd00ae040499e81b50eaa499615c92438d9602fa89bc4f30ea91f6e91a815d02520ef41f082ed0f671d043ac47a38f9e0892251c2c705360124043c1fd04fe08943e787ec8007021c19f924300061eca22ac2d1074e07343d142f7809e46a2040c19d06f9000e22a924305ee000c89190890102448425181711cdd128e78a908907d241640cd82fd07d74a1c86340819e2a42241f4905903360bf486380811cde05ac94140819e2a42241f4905903360bf486380ef01220b2403693310666020217ec2c904b203bc02282a12465000e17b9243059211540ff83eb24e21fec001906b20763bac1f480ed053a0bf20abc49b2635000e9218087067e07fc164845507d61fb4940824104c2097c12c92bb0f221fbc41082f702ae000c84b87db228d055e0ab8e88800744dc077829d0006426c86c819b00a202b490f804709464572001c0ef053a47ac00183e9262e4726199907ea26f3bec79287db87d247aa1f5c27f226e0a7477542f7a4860bdc1f5825904c2431c9888e6e87d7021c92182f720b2115478a87db01de448c164833f236639bc1f5932d23924992935c10f0a9d49968918f150fb639bc1f5912105920cfc12081fb218e05bc7c3811f06624906932815887d700ec07781cd01220b2403483eb0fae48e43c68787253201fc92090c7253602bc292912f2262145437f9132a48303bc92787f905920a8497143eb85920cfc12383eb01de073404882c900d24afc01d80ef05924904935807ea5370674941c3331f0d46ce08391b3218e486602891a8a36703bc164804503f60a8412087d7249e1e343fc80ad05f2065c1f191b28fb7448c19f83751ffa48647378261067e03bc16481cd0122046c90c8e6f02c23e1c01d92750eeb01a412087db247246fc3c3929902a614042c6807f0eea11f422d840308e644aa90cc2c92622472c86342f7a4860b2422a8087067e07fc17b8eeb053a09fc3f69281048209641309047262238aa17bc1ff059244dc3f687ef25022084120825904c20bdc90c8e8885ef098412f825903fe47ac1f182f305ee4a0c6f28e512652000c199934ea50746cc8d5819700a2000c7825277a502478a89bc28304fe0e9c14e8f2488ab490c0438455067e1ece89b9061039a44741d382d10f4707fc3e64455a626490c04387a320b2448c73781cd08aa42240b58f87067e448c13082c902e244843d9824124eb07ec9a547b387d21f6c41083ce88ab0b2413087b3224607340488069067e12747c3811908aa07ec863816f2242015c08080f524ea4a643ce87ff10ba48a417f829907c602fc0fb84d326861824299912ea4eb49b41cc81f6a4db18648988507225d49ae280865508fa117489585a108f1115624e8f87007a03d413082c900d209043eb92390f0e4a64280807f0ede11f4201845524ce44aa3d9cffd02c23e1c24ec05509391e8e92182c92626021c19f81ff0f6649ac744909b04c205ac8f18f990fae49c43d1827ea4d707fc164833f24d6098471e8e2b07d20e9c8f5881d850649c440e526b83fe0b2419f91e30fae1f6c938882105060e9c81d83e9038e0f3a932c74906ed1ece0ff8093059201a419f92651d1241ac13080f523c61f5c91c928124e21e1c13f829925263e6408c803d0ede01fc0b0901324d61ecc41b526b88fa100c280845522be499e2d08472a4cb07fc164833f24ca09641308e511c56015c99e81b10f6e04646fc5265820207fc04982c900d2478c3eb924f250249c43fc828304fe0e9c14c829b1c56411c07a8057017e49949a28836a4cb040417f83e303ee4d0c839850720e91f363e6828286fb04648e7437586ea1c841be5263a4da1192921c087067e413c88290ef21f60e9c16881cd24863c3414e87cd0501490e8279105039a43bc16883a721f6021c19f93131cbe490c84383e9079605ac40e8f7f24e20a0c0fe90bd0666497e0b89100a487413c0e683a724be490c0d88f7ea487413c1d381cd2486497e08082d103e249dc1f192578fde20841e55243a09e04640e682d1074e065c0bf92c10f711f6616387d880070b440015233811e498a3bdc08f0ef548b60349232a3ab01a492b47d581da1f528dec07323791dde28587768edb) (ReplayFast.packedGroup 6 0x2ee97181ff00d20b1c0499313012e000c983825904c239447158e9d00ae11840e180fd1d42220494c87c7257609fc14c82f30176065c0f3860d1d3d4d368dc8236a60f4c4c00192f5260e4d0e715816b1eba4adc0b28fc4a60f4bd49718003214a03e40ff930726634adc0b29331266f0ccc7f3532981f24d3a984c7510b854c1e0e180f900d20b1c049809702d605947d58f4900de0d740ae92270b1a1684440879d1f461e0441e848325ef01fc0038462a51b0a6494652f5a626000c15c8e2b20760fd424e8f5d0fb605847e252e38012413a970c59302a5206640c871aa14b11840048003214a036407f81051d3a03e40e181ff00d20b1c04992a5253248e495d87ff04820a0c19f83a324fa0f82852c0030012118485292e101f24b8a09ac299017602fc0db8134a5c74cdc961c3331ca13a8628085050a123a54750807325854b8602a91a8a54b141c74f52278a023eac28492c31f5d429607c81c303fe01a41638093214a036407f81051bf23a740cc811921be0e8c0af8e1306ba05741f085a107c63a5474f85110c1a489a852c1d703fe0b1c952827f05320a6c85252d9a6860f82952c09701f2070c03482c7012649c495d92b5262637e40af8e1300de4d4c74f85151d4142969898e5100ae4b6405d4461801207fc16380030572096412f8461214a3bec83f9097053a03bc13f92bb0f220ccc97250a584c2097c12c81ff214a4a9c728833326514996208847aa14b0b1c8528f211f2a0a74077819d00860be2852c2c724ca09fc95d8791254a03f407790a51bca1e5478252a5a5ee46ac988928f00724b8c7825265853a4a949888de4a14b3a7498890e288c30984970846104be4c54994446184c209641fa8101262607c49328e50857300240ff92f501ea0ae498482b925ea002400190a501b2043c07a81ff058e11849a69357260e01a40498f2102d23b54958833f23c63ccc94dd28125354d3623080f503fe0b1c1fa92b7260e07fc03480931e623b540e5935b07460f8419f91e324724d3494c535b81260a0c93892b5269b141c799446183fe11849a691c888c303d40ff82c707ea4a243c0934d1d7a3cc401e816100fe3b54241835d08c205729a6c0f5260d4a260ff924f25124cf61208283067e4b561d183e0a14b0ae497a80090006429407a81ff00d20b1c04992c7267a3c840b48ed52562047c19f815923c61684799923925aa3cb299ec1ff00d2024c1fa92b703ee3b5430481cb0c323cc4799850725321e6491c887b0482054430250a5801207fc97a8003258e0ae485291c8a58f03d41638093053a00ec96352e3832e02b28e4cebd02de3c82852c3f524650ae697a80f500120b1c00182b9078a472484b43c5812607fc1e28f6d00d205a47eb811f255e056419f85a12156478c85281cf255348e496851c98572000c04982c7001207fc97a80f5078a3db407a934f053647221e2c069023200f40b0816f1fae425c1ae815d0b42429485581cf0789437e0bf92a9050513be2f7875485734bd407a800903fe024c001810121be4b8c15c816102de402c9678369066d0ae608080f500d20b1c0498f9502ee05a47ba8f4900ae4cf40da84ef03ee182430c8fab1f5a1d540e7850705724b0444080bf1f3a215426988ce89df015c99e81b5020203d40ff809307c61f643aa8299258202fc7ce84ef00823eac9678485067e01fc91f91e2a1bf040407a8069058e024c1fa81f703e217b40d890df0fb64d6c02b934ca6b7040401e81610c32408c8128755039e141c9609017106e12149acd27f00fd4d360808f490c323eac3aa934d09a618240e58fad0eaa141c27988811f3a215446750df82020fd40f881b103fe0b1c86f8781249e4a24120827f05060cfc14d83a31eea0f840b082ed1fce05742d18758a1bf04041fa81f1036207dc30c80f526b200f40b0807f26b64d3c241829b1fce437c1ae85a102b94d6e99b90e2a6b303d40ff93311ee94c0e2f68754a5eb00240ff930325ea3bec14e80ef24c14bd697a80fd01de379479887951e0a128c9538ebca5eb07fc97a93071bc94d5e0ff82c701263cc48ab829d04fe4d5c3ec5303a6064b820bbc1ff058e0a6c0bb827f26af0e1493bd2770fd94c0e080930301fa4c4c74e849d1bf2128c7288057267a06d498cd3190ea94d0e1768758a6070404001809700124c4c24e8df9266e394402b933d036a4d3c14c80bf26863a040b18e13026a01bc2698069058e024c74e92cf067e478c3ef9239249e21743fc93531d42142417f93030a654d5630481f6a6a70bb4073850125324d460e78e9ea59f4b3c957534389a604041fa81f726863a749a88e130fb70d743ed53518c1201a4163809303963a7c2839225910248929a7c1ff24c14d3615c80bea66f07fc998c29b24c14c0e3049302a65b1014232531985724c2e27780bea6133bec983c29d24c14b9677d931725ca3db297bcde5269e4b946fc52f5820e48640ff92a524c14b9602180aca5c74a4c0d882990fb20f8c0f852e1a62638f2930c2c724c14b6605f85f303754b560e792d18a224a62967c129066d4b0e17680e6a5431944226486f90de22b292fc4ed0ea90026004908700064a8472f925f02d63dfc95b81651fe54a8e3bf871aa543002484393131e1a066c163908701f23c3414e9283250e42f2941c04503fa0be605692a104fd)))) (q (q (ReplayFast.packedGroup 6 0x4ac49914f1b9e360c3a8e5c10323674a7402b82b3036a02ec05f5145874e07340bf514387ee07c289fcf7f223b4a4c02a928d1e3543463859112a11f0c3c36682c09f1b1b2c8c74f1b856e1d5273bc14702460cd2043c043010d0fae37180e682ef16340ac40bb8d961d52001c0bb000643ec830911d226a01a4167809102ee39dc995817102d205bc84790011f1a1274958811f1e360cfc0ac80eb23c645142d09239039e4b4489f4177a26a43ec0bb825b21a105de87d817701d24474167931307d505de87d911d059e4c4c78d8177211e066c3c290d1a50e43420bbd0fb059e05da799c11f02b53cb63ee87d98fbe1e8e41286d681a701bc06943eb9e3603c48a1921b2276011c254808500a24344043c29f010d05de8d5804f00a23e348688009833a1e12001c0bb0006002403482c902ee4164890809104be0fac73780f502e205a40b790891ffa3e1c24e92b1023e3c5419f837106d2056401d859d0b4244c4394912b039e144494c888124721e04120807f03f611f424090c7224e016c32487938b0e128e20a844c87d7448412f905901220b2403484a3211203e40e1816d02ce3e1c7fe811f02b24abc2d0833f226244ac2889299247209040fd83ea89474c4c78a912104be41642518ffd23660cfc1c292b11f0e067417e9311218d128e164834523960faa250d3131e2911861b883690e51116631586bc85731b0435e417780120b2405d809303fe05dc14e80ef04fe1fb494082b920ca097c3ec838523c50ae600481ff059205dc14e827f257603bc0498069017611840e1819b26864a649308039008e0ae412f83ef0fb10ae6740914b2436455c28291510922487a0bbc00901761164775906504be128c15c80f902e205dc25044a384be12747ae816f094612867159287208d11660498009059201a405d846101f2070c22c8f2104be059c0b68ed51d7a047c9578159067e168479991e325523cb222cc461038603e40498009059201a405d931308b209840b5817102ca3e54805811f255e056419f85a122b2478c954915088b3070c07c8093059201a4740825f02ce05b47098df9023e4abc0ac833f0b423a7c8f192a91d2902ee00180bb0f4643ec88e8459211e128498c8e7689433c6c87d82cf20c2423c0cd80ed0f0a43441998f1b21f60b3c830908f033603b43c290d100a202440348f8d008646a490f810b094212648a1913b227e136c28287d48f0b0a7c9414459a23a07fc8308091059e3c6c1fa91d11cee03ac01d92731f1a4adc80081cb02361e1422c81970f26498222cc1ff059e01a40fa81f10c32036406d9143228a4a242838781106e48b403f87710caa11f422c840308ea44fa3c2c25d0f0949ce07583f503fe02441678069023206740b0900106ba05742c685a1228a44fc0e7851121be1e641d1887b07c203649aa8604a4c300ec07582f8a3a30fd4083928f03ee17b495381be8f4702ec001800900d20b243d180f923a24164775809303fe0a7413f927124c23d7495b8fc5038a4ad493981651c5549ce16490591dd607fc9308f5d009e46a499d921ea4c303e40cf804324c147468e8927302d605947c392b71ff949ce16481ff24e600ec9a1527382d63af495b81651da9474607c82c900d2474478a8e6f26b63ff491a801d24e54d6e0af8f87009e49ca9abc4db015d47468e8803926b6474c9ab535ba3a203e4164815f26b637946fc829d03364a0c961535b8072474a8e8c1ff0386024407c82c900d24d0c6f291d11daa0d7491a815d003a04542d08f331e5a144441b8771080a48bc79451d1859207fc9a1815f23a23af29abcde51c26010c95b8df8a68703e40cd9261853a0be23d1c009059202ec00187a320b23bac81d81ff053a03bc9a18e2b04c249829a1d311251e411c0cb92828f47002416480690176000c2308f15211203bc1fa87a31cde09849718ffd06ba4cc63a883a0a5c70fd404881cb02c23e1c93d8f15007644bc97188810f0201fc23e84850906449c895805d0822161c8da8449260f113436791ae8f4703bc988928f218e065c0fd82a104b2011405687a30f1d0026827800921dd02ee0019313017639dc9839319211d4ca628c8472a63305ac0b28f8d256e4002983c135093a40040b08f8ca5eb14642a750a58e0a1d5205dd313000602ec73790a51f0e4adc7fe849d02ca4222852d0a502d64222971c5072261429609a81611ff904d61fa87da81774c4c00192e300d207fc05d8105026a09641308e511c56015c23090a526324a3608281b709da02f2852c0f91c56070c7288057058e024c6fc815f1c260d7491a815d006204ac09485a30b421ca474f8e950c9214449468236826b02ec08292e326264bd48528e2b02d63d7402a8134a14b02ec97a92e3000642949838055020a04d609a9328a60f070c07c810503fe0b1c049809702d605947a4806f06ba05742d08fad1f461444916865b01a63eba05dd2e32626000c05d8101260e09641308e511c7a4cc41998df8a663057c709835d246a05740188033025604a43a087290eb2199432486e10c754c1e05d81012626000c15c93430176040415c92e30006429407481ff26624c1a9a9c03508954c1e0e180e900d20b1c049930702d605947a4835d02ba16842c68fa30a0a120c97bc8810f3a1e0441e92f6a69f192411b42b9857240ea983c16b1f55) (ReplayFast.packedGroup 6 0x25c0f880e700de208a3e3c16106923dd412e91e28f23043404982e103e207dc0da86090f2245848b285090eaa458c15b81cf017e220426984f310aa233c8ae4791839a4a2c3db81191f5614247d74009856a0b3c0ff800300121e447158e3d21a238ac38587c69d3f17c43aa47c783860b3c0ff806901263a747508e8102ce384c08f92af02b23a7c19f858d0a0e183495a929911021e6493892390f8e21ec14191e30c020e3c0bd81e69d433a748878e89059e3a8408191129d430b3c0e18ea1222737940cd878525853a861f982df059e07fc0348093012e3a84995510f838607fc03492a52515434671e81c31bf24e440b6815f22864e6a3c8c0030f2241fe08493a48f23000c08482b505ee1e423fdc2cf03fe4e523c8c2cf0f22475c81d8f5d208e4c3c775819f0f091e468eb82cf03fe01a43c89313262e1fec3c28f7520fe05b486a47fb9d7a3c840b68efa8f23475c084806d012648dc8d49317003600e4868910505be0fcc9b0830f267a0a6413f927125764ad43c8922725ca02b40af8ed480130ad416781ff000604343fd8009254e38ac889927303ed002608681ff001238ac8878197273646b61fb9278a2873a049b48e12a21f04349c391432229002616791d70012411c88781970f0a4c54775510f8c3246b2004d1d7059e07fc0048197221d472e3a18758a21f043498a908f221d002608691cb03e2475c1fb93130011472e08683f903ea39462a480888ff7000c08682b5059e07fc3fd92a71c56444c0f88197036206cc6f287851ca20ccc88a82df2511445674082cf03fe3a249cb83a7039a0d041c79256a2270fdc744881d874e20748e847fb8006043415a81ff00d23dfc88991151c5637e474081631c2601bc919819727360fdc8e587faa46704340f88e9f07ee073c283928b1d11445600182b522260b3c8eb91151eba4194043d04704b6021c9898eeaa22b000c8eb82b52226043488a931300120fdc3fd5115a3ae0434989914300130b3c9ce9399222a3c9400490d8a22b07fc9b7825b26e1444e16791131c56475c98a9387208e3bac0cb8784a2270fe47bf810d059e07fc0348093222607c40cb939b05be4d9470981cb1d3e141c9955113821a475c98a908f270e065c887d0d1220b3c943c290d8a1a3473c9b881190f0a3af27bfc1ff1d3a41cc7d5810d262a423c798808122c10ad6001904f2466397c03282b5210e05c4079816b02ca44047bf8ff3023e4adc882911521a2140428385112226443c2d0849302b611cc1b2c35906ca44fe20e841b0e51434684381c3251600440fe9247217a065c94e9372856b48cc72f8003056a03dc07591131e1a44fc086816f22021a9e1fc9278856b000c9198e5f275e3dfc15a910102d23fcc08f81590b42443c353848321a11a9e9198e5f056a44040b48ff300064ebc7bf811f222a05642d0910f0a22413c0e7859d25621d242c6810d00ca4bf488283f706d207dc0f887290bda16bc2d887550eb21a9c6a48393197d4bf604982d125161e7400a9117907a118a15ad2331cbe000c9d78f7f27663c341fc810d25fa0b7c0fb81f10bda065c3aa9117217a0ad418751178f0a0b4c37e9116a5fb4ecc78683f9021a441499982d125fa1e129d9c3f92763043493453af821a0194827811902de05848808ff307f24ba40fb81970c32444c88a81cf0a0e491c3ed9104a48f024c1689246a517024c16883a7251548ce001810905ee48ca27ac5eb09e948ce00191d7217a07f4084904f1efe0464919908702da057c0cc91011fe6473c9b09104a467000c8eb90bd1efe413c0fe810926263c34040910507ee48ca91fd23f04854e4e9b7826327254eb68cb81f4a7571054224534183fe3e649ca8f94a4ef07fc1d3934105060cfc93b53a98a3211d29d3ceeb01e241cc9d2c4a901114c2e9468755056e4c2a9d1c1b122854e869d080ed01f63cc29d0cefb01e242a29cfc89f10ea17329ced3931f323c9404390d8a72707fc1d3939326dd4e6e744837d1bf14e667ba825b1f294e5e0ff8e891d024e561d39393868249dc14153919bf2066471e538f8dd61d62112c1fb04494e3618e83bca7170fe491951b3820646ca9c4c197033642249c3c10d25d14e1691f8240a7071c0435d5381833a066c7c392a721114dfe18d8334a6fb1c2c897537b914a3e1a9b3c48f08e94a7e38590a89e6b1c2c3808f310a123cd2872c02b255d438e12e8103059e07fc0498069253e0c3c14c870b0e0209fc871936721c94de63a0875ca6e74dcc98b537783664dd63838754a6e74dcc1998f210336425a9b9cf05033641fa991d32325614dbe9b78f20a6e33c140408f74a3674a741598057017e17cc8d9833303754dbe0408f94a6db1b148c7536b8de21d629b4d2b726b637e41d1811921bd4d9e938850925694d463608754a3970fdc16f80972396039c728850104b64d4499d536587e61f6a995d32b25694d8e11b84598d8211629b0d23526bf00748d4535d803646a2847c3f705be4c44847535b85be0fcc1ae83e0a6ab1b049a1c6e10d754cf60e181cb1fad4cee16781ff012601a441b929925024aec99e532b861e49c414c827ea6470cfc1e8531985c20c3a968c06f01cd4aa60e681c32135495e92b8282a51f1c243aa5289861e0ad43aa5283821a153c939c709232d486e2e48182a3a30f8c1fc91eb067e)) (q (ReplayFast.packedGroup 6 0xb3c00180c51c563d7483291d7010d0316040800901d20ad400180c50c320d7c1fb81f686bf4e9488a40c5801203a415a80031efe03c406282df07ee07c40fb85ed06be3c6c6f2435f81d20fdc0f881f70bda4c4c0df40c58012000c15a8f7f01e20204167911523ae031422a8f0504b64e72062c2b501024c4c88a40818012031415a82cf03fe000c1b2835f01024ac495b91c7067e3a241d387cc86cb03a47159315274d020600183f9001203a415a81ff06be4ba40fb819726ca0204728939a86bf06d43858002836b002400181b503ae03ec9d0930f1d3906d600481b51c7a4c4c9d041b5836a002406280e9056a0b3c0ff800306fa0f1416f83f703e2065c0d881b31f5e18da0dac009000606d400480c501d20ad416781ff00063dfc078835f06ca0b7c1fb86391c264c4c76a463983e2065c08d90df07460f843a1837b0eb21c9c3928325064e195c0b18df90c723af232bce811e4218e603685f9012e013407380370a42108a1b2d11523ae0d94809900b1fce096c3fd4365a6263af40b1845486bf3dfc078836502320fe406280e9059e07fc04081f103ee0b7c0cb85ed21be0e8c1f0835f228d18de81180f11da911568ab80f11e410f16953911486fb03a48e383f91d3a03c49348de486cb37e498a8ebc836b38f498793a0810303a40ff8f7f01e20fe40f8819727364c5475e837d1e49002615a82cf00d2024c0018009036a020481d817102d605948328f5d1f8a047c95b906b20ea071c1e2907306ca41c4288929910fa1c0c83b865b0db90d962d0849302b60d9499443c582e241940b58f5d02ca3f1495b906b038e047c83a82cf00d2024c283860d253222043cc923910aa21ec22a91e3067e056c2c68604810306d400182b500121c2c04043418c7218da040c341078a020416780690126195c08f92b702b2456484b91570392141c2d0888122a2215424188cc8caf0f1416f82cf00d2024c99e865702ca408c8058ea1204a0fcc440933b10aa01f4466465785be0b3c0ff80690126195c84b929907e64aec14183a307c21c048e543c5859e098c0b883c486830d04040445580fa14d21f6c3ed0a0e14448b943eda2f614148ba43718cee19f43944341a5520b3c03480930682047c9578159067e11548b0909b22c6141c30688810b422154966915e86830dc4954834107da07fc16783a705061fbc41090e31fad0dc684d816520250d0616781ff074e4cfc14140818e1601a40ff865906824d94954837101024a2a32bd0a90a0e42aa040c501068201bc32b816b010242a477d8509012e040c856878585c2039a32cc65902de05ac84b46599eda05c47ca46578f8e3eaa1b8cf9902d6426a1a0c3411fae05ac7a4434182c205947b641b580120ad4001810d036a195c7ae837120e649e4167806901260fdc1fc906b20ca098c0b483411f8a478c08f923902b241d49a285a12532144483843718cae3d7408682cf103a196483581f10f0a06cc83281690eaa3f1495883711e69196640e82cf00d2024c32c8785821a07c40cb81b106663bac3c29046903b0b3c034809307ee0fe48358659a0ca098c1a091e3247241d49a285072531195e086816f02c241947e283f903ee182430c907320ea195c3ed906a8caf141c16781ff00d2024c0ea92990f324aec43e887b050609fc1d282990cae4c6483b465783aa1b7432d86570cb2180c302855710de16620dac0030e16000c15a8009036a043416781ff103a0b7c1fb81f10366233c86c910f25620dc48a3d1130eb1450e31d8728a2271bf43aa510fa016098c7509025039e4cea86cc10d07ee07c40cb82df03963ebe08d90df0eaa0e8c1f087431e6b1bf43ac48cf836a04341fb81f10362065c16f82cf03fe01a404992b721b2072c99583f705be04340f881b50362065c16781ff1e69207640e8faf059e01a404988cf03fe01a40e6928b220a455c2839158a20b098c3fd50e386920f427d7c10d059e07c40cb81b11f5e0ccc8824faf821a0b3c0ff8069074e073494591cf0506046c3f788211f5e0b8479ac30f0532498479a50d99daa1e1499b4faf859e4c8c8118509204d207616781ff00d2024c1fc881d119f45848a3826302d2404c958833f22c64a6c8f1479187f2043494981b100aa0adc15980bd09de39da0dac10d036a3ebc3c883f703e207dc30b88ce8f233ebc0da88230f221ede0ff82cf074e0a0c3f78821039a0f8c3db83cb06824dba7d7c1b507f21e427d6c097037d1e460869278836b04340da879107ee07c40fb85ed119f233c0df4f759f5605bc8ab48cf8fda0b7c04b92d10a02233c0e7915902de3eb2467c2df21c64cea3f6c7ed201605bc7a44791836a0b3c0ff8823272606d441187b703fe0b3c1d382830fde49440e68069251614043f6810d03e2233c0cb8791239e015c08c939926811ede0ff82cf074e0a0c3f78821039a0f8c1e5833f06824c847ca92af023200743db4823a28e05bc7cc47ed82d205847ca41b5821a0fe40f881f70bda06fc08683f9036a07dc16f81f10bda3c6a3e3c5071f5906d6086938b07f204340da801d0072015c02c87c722c23e6486c915d02c20974242901300fe4abc3c0833f249e478a3e3c2cf03fe0e9c0e682830fda1fbc0f8928124a2065c3e3817f1046046493b825d1ee906d608692e9036a1d5415b92429d43408c2839024919f) (q (ReplayFast.packedGroup 6 0x26493cc5610bbd021e04e895b010e257a934c09d01364d0a8a8c763149d3bd63b1895e9dcb025c04c8ef51dc93d9e21391509deb49a47b3819d1de949de40888049dcb3b9481a4f55812e02648198ee3033e3d5293ac38b126949ce1c588e293871d8c4e1526d813a02642b085dc93a327443b38a529eaf1b8438649a78ec6269a772cf57033e3b92934c19903363ada930c2e30422094292bd24704121a1c11b524785ba47a291dc059017d48de5af8b4b08522cf210bc21704321ca2919c72904320ef2913c093058e4a628f4c20904a147462089366a39f04341fc830ea393143c205865b08d5471e32d8468a383132c26891b38bca41aa8d6c0950a1a22028cec2d503aa20da112c25d04490da61b492aea2f70ed40c644e58bd613943aa5175821a039a8b7c52108f1459616d82ab22c7082c14751618ac23a028afc6210c85457602f84a2940b441407380990779279e4f389d3085628124f3c42d084e279a8acc4d709aa3ae28a8c4b322dd451e431889aa267187c3118c5aa2631afc36284c8a25f14843ac4455821e040475f43558a0a120c22a8468869b0d343898354a25710743ac867708e944761fa833f0e420c7496c4eeb89663baa340c68104ad445616f83e0a21f1a6c36c510581360b9407350e38d9a02fa3b7c76f0f05437e02f8036a1b30c1c36980b7057d07f616381fd053609fa868c12702b5404e28e9012a15b0ed4854c2e507c1426e1da881e856f0adc847c103017d42261fe81b30ea90f4e1e98323076d41de30f8640a0eb154c2b85073911e220a838c5e90ea941ae2b085d8a07704840c6502587360de2809c41908e9402e31f8451910e226a223c447004211427e2c7250ca53ebe43088850c7e1c542b74f998ab6162a7cac23106753e1e18e833a9eff10fc2c54f758e92169a7aec74906f13cd6431856e9e630c6c19c4f25887e194a78ec28b07793c6e43188129df718ac35b4ea183da0ff2744c5e71d0306242ec4e6f8c5e18b401b4e518ab6175a715c30325d9233e37686eb01ce07ac2a6861a914b1bb407341eb83d6039a437c1430675208e40787bc903b0a2c35c47fb86121c323f7c6e10eb11fb617387cd84160a420d1c1e103451f1e2a680e68f6f188435247918d9a1d523c2c5550ba11dd6034883b24de48e441b800d04851c0e04a850f11011a9e04b810101cd19662f991e901ce025c0de46578bca177231cc411091a11ca31bd2fb0cc114963c68834894f03dc07580f51e3912862328455a60201fa1f6c0670b2622dc8e0815287970b2c1f483ca878b18c435b437d8bda07021b2c127255d0d7e2b085d685f3049c0c642b58e821d6a0dac109026b014c8ce40c58ca2127c22540878ac217842eb4083846e0c7c19b4081859e07fc17c4009831a064409785d68007000c00490ef010239bc041908902e205ac0b291211f0e3ff409a92b722460b5407990590386024403480c51e2a00ec9be91310a0e021c3cb40c5a56e448c16a905903860244034937d00aa040c89880f30a0e18343ce888110ba1e04043807f0a5e00fc26990c7056602fa043c47d0906121489591270b42161c9844083810239bc82c809101064484131816902de3ff47c3811f256205642c687490b421674898912b039e14440438f15007606d407580c4836b120c9be40c580d201fc3c088331102118c16a8403080a448c893836900ba161c24f87290c8e1132043c10d0f2249a2041c0811cde0fe404380c5010604d612e934a818b03dc075912f018a3c52041c087010239bc82c93b31e2a00ec09a8ffd256e4ac49c49123067e0b5419990c703f6090404187d7247214043c68787015e01fc269847d0a4a4a0c8974135810239bc82c808727663c5401d83f9021a024403481cb023649d409a912325c607c416b81b3222644ca09ac2d506921dd2043c10d010239bc7c381611ffa021c12e90c723664e2a043d059021a0fe40fb9131039e186489792e90bda49b47c3803d037e03dc0869059012201a409a91230eaa0b5415b88810f0201fc242912700b24afa040d0590212020484480872242059c0b6937b1ff9021e8eb90c7021201b40488069238e48dc7c391a901123c540af8049003a014c7fe9235224e129c24c912307da44bc16a84db0fa9020683f912f010203c42504081a0b202048974083812201a416a81cd24750206084806d012201a498a91ab1e2a423c00d803900a64e04891912705aa073426d80af0f16220428085090f0a44ca004c003056a0024074808100f203cc07b80eb253e020c35380871dd6419488e816f1eb9021e3538087223a3c8488291ad1e49031694981b1056e4eb2043c6a70fda472404388230f6e49e2043c09705be0fdc968853d03ed020e8398f3101063dd49d180c481070fe4041902302c24ec47d54083a0e60b3c09a927722c1020600480030102020c715903b00da03b491b8eea8107020400482b50006020c04380e9238e38f40768de500aa4c2a043c2cf03fe434407493a48107020400482b5000606d4041835f010e38f21afc0e9114903168ab87fb22c1021e07d8e9c81074e8416781ff26264342040c08701024a9c7154081810e020400480e9056a000c1e283f703e206cc947800901d2000c15a808701020f141fb81f703e206c40da811f02b216bc0418de501e23a72043c081056a) (ReplayFast.packedGroup 6 0x3b9252fc19f1f65288613d82f721ca0e7c70e8e4b01ba00b41278299013a006c04d8a211e323b848208237066611644ca893d121a4b0c11e868714bd3c66725827b0ea649a4780d0b70bc24542510c27b0ea60a6406a809707ea28841d38f191e020ccc98590b70bc207ca510c7530532035404b80991dc24104199930b121a07cc2f485eb1442282409c80ab1d510bde872839f1c3a0a6400d82f707f20fd48d58f8320a63b849449040a0a70374016824f013602647dc904b20a6415c710834921993e0e00d91ab07ea0fe472580dd005a093c04d92fb1f064bf498793091caa099c873530f813a0264471817b0bb624c2984c25d04b2399a97ec0dd005a093c04d90b1217e4bb472290cd84c224627c1c755003600b414c90cc9e1f025c04d8f0f033a3e0a97dc3f507f20a6404b83a71e324a247804f19853e0a6c78c52898eaa006c01690cd8d9208da83dd2ed102e23a2778c097013608844718935124e07740558ef09ec723dc0bd89fe9dc3025c04c829f05363b82780cf01053a43327a9c09d012e150c27d42f7a1ca0e7c70e8e4b0532006c016875505ee3d4c2e48f631db609ec36086c90d9608dc52c92fb14113d8e06e802d049e23a47b186c112193d8e18988e304f63d8c1e083ab1026221c3648909208b088494f4f63813a026c89186cb11ed3d4e872839f1c3a392c3aa82f726a24a4c77ec901148209ec76dc09b1ea63b6c0cd819d1ec53b6e7a9809701363ac40cc8ef0902f025c04d8efd033641ea17bd1271c4a035417b802d0666037412780970132205c4748919130605ec36589790156411476d4817a24e389406a82f706661b2c40b87070d82027404d80992512238c4988927127a3ed60bd8fb4a5f7025c04c890d127a42dc05582211db5205e19980d505ee449c71286cb0266027404d881707e61b243608a07147a448c52c48178d960ffc1e086c1012e026440b827b121a24f450490b701564104822cedd04ba374a40bc3130756205c3e186c9121228f404d809902f606948229040a513026c1109041216e09ec85f8e4504c242c285bd2891219392e04b80991c9640f62f681ed0379392e06a801b23520374016824f01be008c04c92fb216e17cc32c903d07f20fd43aa86cf0ec6261c49a8a490442392a97dc0dd005a093c14c809701324bf43a985f10bce4bec98481b907ea4c2c3b1809d0136261c51b9123149d4c2e04e801b013600b422c86bd046e1c9419d5309870204cc3b18987146e1cc42aa85712603219c462874ca5fb035400d91a901ba00b41278097013206f481e83f907ea1d543b18987126a392c11086c914914bee3b18a18a16f1d8c5014e4b8136410497683a7216e392c13090cca5db430c7ee834921614ba625985cc9c4b027404c85e31c49482e79b8ea703363ce2818c49508e93dbe39b920a9c3b439406a809d012e26c470e9031122205ec52292e90bc2178c2f28a53144a449c50681f30272077498b8eab09ae171c2528f6ea5d326c48728e1d206224440bd8a452527027404c85daa3ef1cdc0a881390b2e47dc2b851278056006c0a35031933203740169031049e40f4893929312d9449e2f38a450be6283404e80970036026c016809905320ccc11b81b908b20fd4533912384f612cc9749122a063266406e802d206225b412791270ea617c42f985e7144a2834522855525da483c099833b0ade1c94212842d0ca62972976c313013a026c42f880f24d2299c13d84b307564ba67fe834921dd449e818896d013a025c017801b013602640de81bf03da050c3aa8a250b8249b452286c90d961b0452e844f141a299c216827b0966449a972c6c90d961b0452e8a0d14ce4b8e310827b09661a92822c2a120a5410604b809b01323b6c81f829d208138962ad85dc9c3b3894488899901ba00b41278e1d12da40c4949903d812e026419981bea063025c04d809905760b041fc8fb78ea606f270ec94101aa006c70e91a925c538767db8099207a38727dbc299013a025c00d809b005a02641998237037e11642f985e714ce28345228fb584f612cc82c4e1d8532027404b801b013600b404c8e1d066608dc0dc845907ea299c13d90569c4b027400d809b005a026471282991f6e3ed4199823708b2299c13d905707ea3d4a7dacfb71c4a0374016824f1c3b250406a80970036026c04c91a925c63b6c8228fb5207e387414e83f307ea059481852e3813a026c04c822114ba1164533827b1f77388412e904a9f6f38944cc80dd01aa027400d809b005a02647dd824f128240f41108a5d08b246a4533903504f6412a712c999062625b47db8e24a59b155c8c2503da07a0d247da4fb792da266406e80d5012e006c04d802d01323eec15d83f92352093c4a09035205a387c0b28fb6a06b0d24700825d1f693eee06e802d049e0f044cc809701320ccc7dd83f91f7f4b0c1a48f371f66067c7624fbb9282035400d91a901324de451a81511f6e38041308fba9c4b035404b801b013602641d68813110e389415f82bb0da21b1c10d8a5d253e299a712c3f307f23efc8d4903502ca3892332c6650e514b0e04b8099205a3d440cf8edca57f1b3415f52a9913a2052953c8890c7d4a9611090769ea7025c04d80991dbe40bc0cf8f52a53f1884320529b87824de2949c753012e026c18482bea51305ec5205283813a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c04c89310b76051c04281391bd605a479b42b9810e0ae43b1881711a223a44c38a491c3b1a644c14a4982f6025c04d80991dc2265413d8edf01561a8c4bc4931812e026c04c90551dc609ec0558995269225e2468d0e5010e0ae43b188d1102e24c448285e91c3924c6712881712621d542f78e689263389436086cb1261242e9348a0891a3439404382b90ec6205c4688ef11e02242c7708a4f04f61d5404b802f0036026c36486cb1492113c501842d01563c4a485c08721ca4a4c4858e699dc224c67348ef5216e09ec4984e69813602647b18e69141209ec82a4ef581ba025c016809901563bd2780c0dd012e00b404c8a1912164a4c4fb8a15015605ec77ac24f1c9523ae04e809b08b2025c017801b11d53bc60438e1d120923ae36288ea9dcb1b543af4e1d92164a4c47b89011c3a2434770c6c124d1387604e809b04f63b92468c08705721d8c40b809d013638742f085eb11a209ec770890111ee3b96259927322413b8613d809b013224c47b190551cd30e2c4934931813a025c04d80ab1e2a3c44259838b1261234615c8763010e205c70e85eb0bc21d4c4684e4b9dc63b141a28edc9c4310b477348d191a249a485b48d1810e49a450488d1071624f270ec753010e241470e85e5146e05ec7109269149d388604d809904f649d482a4e1d810e49d44828a030156286404e8097005e006c04d80991e223b8c13d8f0108b22924227842d1e3d205e45f84b51432261c1898731013a026c1c688170ea617cc2f38a03146e155452b8a4f04f612cc8904a57813a026c22c86bd14921874510c42d115b22b44d3c8670add205e25a898706261cc43a58097013206fc09989351492205c50c86210b8249b451b8555134b15c44d1c867115924d63648754917f025c04c85f1028606fa40bc7550d82293a15cc943010e0ae440b838b1225205e45f88e70ec6205c3b1895f129e23440bd869912b5234604e8097005e006c04c8ee320ca136426b906320ce1524224481792be1a8e2f5890a8573250c04390e51c4a256c04c838d117e239c0bd8fbd02a2255c2d4821d91ce035404c895f03e607748194087a1ca0e7c70e821d0d460bdc4a180dd005a093c40b88bf11ce2344489809d003600b404c876312be021c4a98e250eaa256c0bd890b0d821b244a78969046e12cc827904704b24182043c95f06261cc404e809b1216253c49a89a302f6021c42f88710ef2461430e82b912d1268e949895a926b027404c85510aaa17744ad490b8d963d4a475c4fd09f614fc22648d18e6223ac468895291d7239c1c09301010f04e42b890750aaa255c3b18086902f0bdc06e91cf07e600b41278943117e239c40b91270e0e1d54468c7630bd2257a45fc4b51de9205e76d8ee5074e3b82351c21d128a0bde04b809b06124afa10ec39f1c3a087417b89a7096b025c04c903c85ef269c47584b5224e268c17b89a50d33178494942f785320bdc3aa85eb134202ac04e8097261626b409c84b31d7912d671285e9134a1d5417bc91b0532027404b801b005a1b0436486cb135a26a411b89a1044202ac2598f048447143c96e421f90fa4a6210ec39f1c3a439404b809b0132392c17b8a21043a087c47182231db6449c71285ef1262249c0bd80ab1dbd088e471801b07f20fd48d5905302f63bc4498421f813a026c22c80dd005a093c1c080d5012e087c199869904460fe41fa81f320a617842f58f011ec612d40558f0f1bb6098478344b5813a026c47491231201088e04d8edb11d2088c94d88fd02a23cfc704816b1f9d088e18987310756204c45f874c843f087c06e802d049e0a6406a801b013642c425a90bf04c2088c72244b58132026c81f80dd005a093c1f991cf20f5087e06e802d049e0a6404e8097011a026c10f84b50d321a8c7f58e5521de3c1c033826721ce1c041f991cf0e1643cc875908121e2143c16c930c8d47037404b809b04ba4c247048ddb07e6473c7348e330692066c474469981aa4d7225ac0d50036026c04c904b04ba3884111c6910109087651082f721ca0e7c70e8e4b01ba00b4127829901aa006c04d8099046e1a8c10e89391212262c40b91a91de228f40bd8fba843b026c04e87530d760a64016801b046e03741278097011a026434c88e31232234449e881704460874778893102f63b7c7dc904b20b202840a6814b096a1dc482f82d70a1e20da40bc09b013240fc40b83f525d91a6604d809d0ea61aec06e802d049e035400d8099044240fc86390b121923c0434c8641111a1fdc15182ef04c239148d0870c8d47288417b90e5073e387472586d50d4624d414c802d003608dc06e824f0702026c04c8a57044240fc86190b107ea205c47486e7047a242a52bc98b0e620c4c1d58813100e0d3c11e86e714ad24d614c802d003608dc06e824f01aa026c04c83c1126a0884484898b23523bc451e817b206a412a778c0d50bc6178489381f31db524d606e802d049e006c04d8099207e4bb44748701102e46ac97e46a3853200b400d823701ba093c06a809b11c6246449c83130d460eac1d783c102f64bb449885e10bca07cc77846a38ea6205444e8763126a17842f592691262249c351893c94430bdc3a990e5073e387472580dd005a093c14c809d013609ec51083f3239e4e0c4ca890d1e023b8489385e922a13b8604b80991f7e) (ReplayFast.packedGroup 6 0x28345128a5301be037406a802f003600b44f984490a9e093c3b44023902e021c87280df01aa025c017801b11d202a405088bf0a564a0c2d980a30a9e11240118a1913ca28dc5018555084e15bc10e885f10e2173426b80a504f2442a3b4c529084e442c80c8279868a4532011c52b0b66028445f802f0036028c22480df01aa153c016802312a627644fb85290d1e287411b892b08522372011c0870a5616cc872881711d2028445f802f0036028c224802304f223dc4ea868f0ed210b44f448f78d1e1da4213842b140d1da604b821d0036026c016868f046e1964150829f22364ddc19e4659a1a63f8c1a290b884f3035400d8085005e252c3478963089a244c215838900fa39f2011c0870a5616cc94190e5102e028445f831301be037401180d5013a025c017801b013602640dc81bd0cb20ff409987530892153c1e082790ed2256c4b4894b129e14a47b342798e7609e435e47698ed215542b8886510be222440783ab04f6242c4f7868f084e296449e88e3844219123b4c09b13c227fc5208529084e09ec894452b814222fc4bc445b826615c2050c0a90142021c474881721ca14ac71285ad08b623f2295c0a1010e0354295890511fa16cc0f987690e1610023b4c76911e623e4473802f003600b43478909089a08dc471842b11bb088486e476991e6027404b802f003614a447b868f0d96113427c452b8142021c474881721ca0354015801b0a5607cc0a3894302f63b8446e445b8132116c514452b810e23a48728097005e006c941895714221a4c4ee852b13f602ac2138449043914ae2f2852a843b3b4478f83451e1502a605080df01aa027404b802f0036026410e8e252506176c0548957145a23f450885e50d2611242a789fb13ba02ac21385291e5508760508817010e439406a809d005e00ac00d809b0ed208744918a37120228a452085ad0b66116450a81f3028e27842268a3d03ba04e42158f68924723a404e80990136000c06a802b0036172c49181f3028e250c486845901060cf24a1c099012e392c9618f55068a297c79b492381aa006c04c85ad0b7228b447e81f3010a07744919033068a40b210ec73901aa026c04c869711ba08742d68957145a23f40f9827b02f60774817421d91d20354015801b0132250c473895702f616cc0f98147010a087449183452585250e13d80d50056006c04d81f3028e3b6c48287590dfe182c307908a91bb0354015801b12b628a42d681f3028e3bf23b4ca49010e1ce400d802d0d1e08dc3ac8701080206cc19e45fb8e6a08f431b42798e4616cc89585a684ef26043aa4179812e026405289ff13aa172c7008fc7090a3f02054c09d0132179c2ed40a5814a3b5c26a8ed0814b135c26c90188143028439c8759014a17c48f740a58b1a25e2051c5f30a55028639c858d01be02a440b808721ca0354017801b0132028c2dc8473010a07cc3b481511246028448285f7120102860e7809d012e023404d817b02f2256c46e8a370bf607747e78ec71fae3f5413b827901420294493c40b2489248e7de8fb302e238023b4c151201e3f6c0b88e168147021c47480a9102e439404c80a311f2286450a85f708b705ec22bd0691f920d1482840a3a1ca021c40b80a90ed21a4c18982b907c6027404b85530146241451b817b08ae1d743ac845b07821bfc3a983ad09f2204c2128f3481471d6437f809d012e00bc00d868f0df2113427c80a292331c043ac48e981ba237e016824e8ed30c4c04c895f11ce254c4ad817b0aaa17dc83485cf1f920d0c90040a9813a026405485da8a57027404b845b094a127c27b445b813a025c017801b0d1e113427b870509f9115e4f288df01be035404e8097011a00bc00d809b0132280c2a784490156109c7738f2b1e263b4479481cb0a0614ac13b88810ed102a671288170e6e0c4c04b802f0036026c3a985e50d26112405489e512be241450c8a03084e02ac2a98a571e2609ec52740a98bca3894017801b0d26112406f80d50a9e1d4c40b90e5012e246405188f913ee2764055868f0a5228742148f2a814700bc00d8449013600b405189d50d1e242c5038237124e09ec47440a38b1a037c06a8097011a00bc00d809b005a0264239854f0892028c47980ab0d1e27a411b8923085a088478140a3884e14a48379019225245a479581cb0236019c13b827908ae116c05480a3248924662c680df01ba00bc00d802d12a6253c34786890d26258c227824f1226259c23d894b085a08f422f910691a304cc19b48178572021c8728999102e23444c18e2512fa250c017801b013600b477089950d1e1a4c13d898b12ea113448c8931846e23a621582212189234646888e9126217c4524c755130f1ce44c0c6f90eb124c646888e9128624c44bcc6930b7d24c64be898701be0354017801b0b6625d404289310be625e42a784490a52109c80c914d02d23a3a498c097013206fc3aa8133241e219444e868f0d821b2c4c5899525c625e2468c98701aa00ac00d8099032e05ec46885ad12fa07cc0a381dd02723d3a468c9871286027404b801b013600b404c89810bee4174776827b053e26549b19048902f0ae44cc808721ca38742db84b511d205ec4a1809d012e00bc00d809b013225f440b85eb12f202ac76f827b132a11644c5844f1c41205e4be84b511d205ec4a180d50056)) (q (ReplayFast.packedGroup 6 0x11c26d84630a4a02ba725c029003219342264e2192e60e2448f4e1d8e7a0e6c4d04d69a6ea39d2531c07300e201b472e90bb04ce43e252ac989047a295252fca1f047a25ea52bca3112fe08f44964a4f9482293c52b8df314b3059c6f44a5780de01b40b68a5382be3832527c06f148201b47018ded02c638da520ca4102e205940b58f42948329047b281691e7129060b0816f1fa128f612487a502a528de07180d70a9e17948524a2d82de05848064a298b0a1d52512c0d701c6153c45a90a4943b05840b28f7093071d444c14a198be607ca50ac4e90ea92846155830e9413179c3aa49ff80e201bc1ed898b86460dfa4c1c69301c6035c4c589ff1306281e06b8029003207cc2f881430eaa0cf419b864f0e4e020c2c586d30895280e369823693ff153c4fdc70509dd27de039806f00da402473f8165212926a649681511229262e4c589a893e701c40368e5921ea099c85a49dd84c2097486549a98e72038c07080d70052009400c89a10d121a3c22689f30a9e1bfc3858705240e27744d449f380e601c4036915322063a0c8a68481123e25cc11e89ea93171a3c4c549e58da208c44d5cfc50669262e39c80e301ae262c2a786ff0e161c1490389ab13bb1d5445a8400935703840128019134226a61f0831d214a0cdc2f98146934301c403789a093171ce4038806f1316268618d837a9317262c0148019089a01c4037806d1c2a3984747834512e625ec2158988931701bc0b49028930701bc0368983201a3a0c0b29098930701bc03689831c2a059c71f498382e205a47ec497d80e225f41358269216525f6038806d1cae0994721497593c61d9c4d9496f80e201bc1eb837492d312ac04443cb838e0f2a4b3c2c92459258e3b6824292bf16840ac494181e2073c0ce85cb26ae4c7c4a0495b83f6255e16b824281ff4d6442c404d809a03fa4a9c053245d253e2908474929719d48f4494581b607da4a1c4e7082613224a0c119033a0602498c7430eb524ae16680ef106d248e90b824e909b12e436b887d1099246e2e5818287a3075416c83d08237072c08d81529227019c0e99298921b158c485c4210e5124261678248920f07440a947d98bca12fc1af40ff81fe021217ac06b0cb6025434d81ff05ea1f6412142f585ea1e8e13f87a30fe50bd617a821f843e1b5a482c1ef0a8a186a480c51f0d5e108426548fd83d6202a47cc89d10ed23de0ac837e91e7286c09c890691d701c4128802d01cd23a6189817b23f5239e31086231ad1237637388d78e7e1d62458c55910c71d243944853809e487a40bc42b102b188431f480b8bda186a3b4c7430cb30f5c3ae452b8ac2175c27dd0130b4d12d6214863e88af187c31f84dd10a6222a15cc62120161a7a111c321027e0cea10ec6211106225c34f4179a29e3a1424091548143025c04d86d104620b02046c2f70005008e91f807e8007021c0018023136225144b790e501ba035404b801b005a093c48d838b014208ec11e89ab11621a1c4d482370442392477f80eb1fc20264821809d21aa26ac46b808d03961b9c11190d68143251404e80970036026c01690e91e12440414e829f21ea42d4383870b046e194427c910321fa13544d04023800625144b78087003600b4474868913561a3c4d482371236088411e83892169000e8728817004612d405085b10006255c473809d012e00ac00d80990b6e051c4a98553027205448fb8f371e92482c2e586150bb6256a001c0870b6212d4872800311fa05e4486827b01aa00ac00d809b0b6e16ec0a3808502a23cfc7fc816f1c1105e62d888fd01aa0274017802b0036026c22c89090b6e16ec47c814711e60214226815108563d14707816f200d000e04388e90b6212d4872821d0b9205ec04c80971c9602ac015801b013616dc2dd81471286185430c8457000605e450489fb04f605447dc4179813a025c017801b260e13da001c0d50036021404e802f0136026434b845911d6000c22689fb02a205e210ec8e90b6212d404e809b01320ae410e827b000613ec2db85bb013a026c22c90e5012e00bc00d844d0a5617ac2f08613145227fc0a880a48a5723ac87280970056006c0a39293145228544ff80ab0272054475344fb813a026452083438bc2176a10ec02b003608742f48615028e3b6a15cc3c104f31ce43ae421d8b620c4c1d5881310c64a4c51485b7142a02a609c90748143008c25a88170572021c4b689110d46439406e809d012e026c0168099141a02ac050827b14ce1a64522817b1c96095c31886ef0d7d028604b809b01323b7c0bd86991489008e40b83130572021c872809d012e026c011896d0142389452280a3141a3b84533827b09663ff478a9121068602ac1d58911102a17c43aa889d25c9028e2f780ba81430ae40118a25014202a4529896d102e021c872809d012e1b2c05184fb0bca17cc522891102f608747708a66843b0c4c04d809904f6416c82a8fb90c160d0c90140a38d96150405140df8e7e202a054c09d013215442aa86571489028e4b680dd013a026c016870b0dfe1aec533827b049e035400d809b12820214051868714c608f487490e704d63952051c94113e628944b6802f0036026c0168a5d089a24c2050d0e5010e0ae440b8023014223a43488941141a28944b6802f003600b452e844f046e10b411086588143) (q (ReplayFast.packedGroup 6 0x5947b5440d881a12044fd847d143a213423e8481090637f47cf4f4d80fa24ca6fec0290032009c6fe8f771dfa194411b8583233e112a6fec0711f0209744994a1d881a120c0378fb11e9a186450e440f9c961d52206c06d1bf9080e03680711bde0b5c1648dff0e0237c2100c20304021de21a5c83724de11ac009840f081a49641a58a038e9a1de445d49fb80da18242938a030a4a27ec6fd847d01c6035c2a7870509de171a4fdc60913f53ba623e852500da171c2c290a523de3a924fdc0e301ae11f45018ee90e0a153c4fd8f4f804a00648c781469dd301b42938ea282970b2403192992472052c1204a038a4e11f4292806f1e9e280c96985c70b0a3ba47a984811eca42940b290189ecb14942e3858525a642947b1c0d700e242848858f5503e60fe40d883e3032e44f417e8f2a9ea701cc8bb85251e8b171c77cc58521493ba6501847d1e9e149c7748481066614942e3858500e642948704ee9940611f429285c70b0a4b4c2938ee914060ccc7a74ee9a14a437251bcf530a9d280e2938525140601c40398f7d1f4a1c2c7c582611dd1280e293847d005200640138481109a3e7c7a28583146e112c77c8a031eed3be60388f8104ba3be27aac0d703ed28de0388f810a4a194451b4f4588fa12044268f9f00e23e042928efd146f3ddc12e8ee8909b038c06b854f0e161bfc0388f531ef63e847c480f504c221347aa8f9c909b01c47bd865b05ae144c0378f4501c6035c2a784d30e0a03840318025004e0254205884d0d2e1a6c7c28291053248a43aa8a37039617cc0c78f589eab13848524f4f8a4e11f407180d700e63d3c7cb8f930a9e12047c88f5389d242927a7cf4f0a4e11f429280730b8e161c5128f369e9f11f4292806f13ee12042e385871e93401c79fc16521253cde8a98f0f8902453277ec02900324a8277cc5251dd31d8c49f452788fa1494039806d1dfa149c73f8a2b1dd24b4c7c94ee99dfa01b403985271cfe01bc308c161201114b62969039033a3be2296c19f03323ba2293c52708fa14942e245278c22121477e85270a5a11f4292807300de16347878f3725a640540b2909c9e6f035c039807100de00a400c81f303ee06a40d983f5126a1d54365844b202a441c78cd15b118241b2787c611090a3bf423e852501ae01cc0378f191e2607cc79b8161202a171c2bc8f0e9e6f3bf479ac0731f4d3c3e78785f11e5319343aa4f1982d605947a64f1380e601bc7ea81611ed53c3e06b8029003207cc2f8858b1e171d54365844a9e1315642f78f7e9e0b130c35b461180e63bf403680711cba01bc70885270a5a11f429280d70b8a16343088e3b03e607dc1fa8e8703a20d2416a88c11c5206ac0d48de31bee023c08b925881731b4c05c84fe9dfb11fc241806d1dfa3a42781c5f10286162a780c0e3005225d277fc47d0b8d3bf623e85251dda171a77ac025231e063a778c5e30ea93bb623e8ee29bd71d8c3b389ce9ba7374c6f68dcf033637aa6e9cdd31baa067470d4dd3833e06646e94ee38b063a163aa8e2180520064365864d0895260e06b81f70b7125d636586c10995149606b806d130614943a889751c423a140fb8ee3090611fc73e85870b713b8e3a889f69db7160c3aa4e8588fa01cc036802900323b6c73f8e8514553b6e23e806d00520064241847f1d0a39f2768ca2b1cfd38862928e211c3a25c4734c38f122938862928385071224724bac5250d2625d270bc389047a3fb252fc015000a128252bc61f0c7d29561848400949f121480a4a2b890612148a44a0394061d52292c75112de1492503c06f00da39f40b18e0e92ef01cc4bb8483090a3e6a4bbc07300da37dc23f8df48b7301bc0368a4e8a4b1d444c1807300de14944bb85b909061214503816f02d23d1c2c39014940f01cc0379009229205842c38f928b7325dc29285b90b5a1d444b989db02a238845158143140d28ae4f180d700de07cc47881dd1fa1281e0378a07148125de292875101ae01c4037806d12ee3964703816302ce37bc718814303e525de29285b90b5a25dc4b98a5513b525de29285ad0ea2260c515852914ae2954051897694ab054452a4a578d12295a52ac06f00da385a515c98514563b4449945258ea201bc0368029003214943478e690d26113452a898513c6285c52f8a4694ab1a4c014801913061a3c226875114aa247c037806d122a24a449b8a5f885639f41a28e0e94ab1a3c344802900321134039806d14be295476d8389047a39f473f847f13d53b6e06b806f00da25cc294842b12ee39f470786cb02ce463c0f98e389da301bc036815107123832734ce6912f1297e52f89289cd3260c292868f0ea200a400c85b3089a39a44b9891f047a1a244f5414b829a052c9224e6980e6120c24291491cd205a4039806f202a120c7104e698052006474245258ea2260c038806f0052009400c89790b1a16cc2928e691da205bc0b48f3d1fde051c2248e4b231d3b460388029003243f4742c68f089939a607b80d700e601c40378485008225cc7348fed21fe05940b08505080a42147bc846303e606c441a81971e121e349ab4e698082121407b807300e201bc0b483891fe201fc28284050f0220cc231452580e201b4039806f004a006472e8e591c0e14140b181671bde38c40a381b1032e06cc6ec875501e2392c72d847f080a) (ReplayFast.packedGroup 6 0x52c23e8073144a4252426c4a708fa052c0eb89f700e601bc27581651e8d129e11f80eb090a052c03984a71f491dee01280190b0a051c2f685c6894f01bc039901f02ca429c3aa86151ee108fe0758485029601cc253877b047e07ec382833321c11dee03987051f49129e0758485016201cc3828f36847f03ac242814b08fa01cc3a887070e0a45042538261047d129e3a9807300de186c101c5c70406171211fc0e101ae01cc00c80270e0a1b0436586cd0df23c0414880bf22e645e4896877b1e5d03ae0a580b1081a01cc8a48f9b01d608fc253909d0c2a1d540398071220e1c1c89c826100e601c488380e101ae006401387070d821b2c36686f91e0244e414880bf22da459c8928f2703fe1dee34d92c6894f01cc0378165202908fe03991690ea2141c07b806f202a11f42e2858d047e059477f423f80e601c4883806f202a035c0fb81f307ea06a478c40eb80e602c40a591491f3611f4275847d0a8603aa0a5c4a700fa120c240840d016201bc11f90191f3e164c0a5892c847f129c2a1823e894f120c24080b108fa01bc3bd84a7109a05942759018909b13ac7b1833321b91dee23e807300de3cdc8038a251e7d13ae3a88f44894f21347cf423f88fa02c42408483094e08fc27587510b861614037877b214a40623bdc07d047e3d9c20644eb89061204058847d01c6035c039806f1e6e401c2a781650c32424a11fc483090202c423e823f094f3e7c774884c847f120c24080b108fa01cc03780eb229a1d440a585c7040715ec3a085a6829710342418481016201bc80c81d300e2442c8a6851100c6009400c85a9028e0ccc86e825d0bda186c3aa81a903621c1c8378f2b094e44f404882a1059248a2075c0e301ae3ba42a740b188fa006401480b1018b112c3268edb089102c623e8a01040608fc03680b10a8637ea058c40d018a080c11f80b10b26074c2f5851100e24dd4075877b09d6139c7c08f8f1f560254205814a8ef73afc30c853382ca3aaa075c51109a617ac05881d326ea150c50a8f8e8163134c288806f1e9613ac30c8ea71e720724058870b1e8102c6037806d1bd203ac01d80711e7a018c00c802704c20b24058877b12563cea11fc20300da031423e8425081a01bc11f85931bd221347a5423f8406103406285111ef211f4212806f0a6621347a581d3143a3afc278913682970b2413080f500c620dc03b926f029611ac008823f24b1287623e8425109a134c50a8f8f0e0e1d542c191b4942b03ac01d80711f02018c00c802704c20b24058877b1eee24ae14c8651046d14ce036851100de37ec6f48a1509be13ac0e98df91b9e01b40388def00c61bfc3858dff1be24724937892a8407103406285111ef211f42418533087e080c30491b4840701b450a820300de37a40e984d300c648940788dcf09e224d250ac08f012a373c2738df88a6711f401480191dc61132062cf7908fa10340398029003228546fe8fa5018a18248da8583126a3c2a062c07300da37dc7c5806f1e8e074c28380f700e23df423e8063005200640628f89106e1e743e7885d143a112c2698532943b18f43288f73007e09740fd8228818b01cc0368df700de3d1c50e85c900e601b46fb8f8b0ea201bc7a381d30a0e03dc23e80631f2220dc3ce928110fe18042c685c30b8a17a42bc85d709ca01cc0368df700de3d1c0388f7d00520064062807d02a23dcc0fd82409f23035c0398019011e02540488ebb1f463d6c0d584e701793e2e03880731efa0b2416b8f8b0e023ea27c4c0e300e6023c04a8ebb12863e8a6fec47d1bf93e1613d917e9f0701cc03787230e3a169a50ac47d1f0628526fec5871bf93e0e3098e84942b11f407180d70a9e388450a4f7988fa3de47424f7f8c3228927bdc87f0c093de623e80730b063dec7bc8dfd1f253dee03685831bfa37ca7bcc75308fa00a400c85830892179477a84e309d21034039806f090640348ab90670b26172c77e8335144e1c9c39085a69ee3035c0d981f29ecf164c4964f6583fe48b23eec2cf0fb93cd6177826114c51e3e2f5844881630b240fd82a10ef602c422e878f1df34a0412149fb84b2259a206c9fb1dd21032500c5871ec91036500840d08fa01b401480191e6a3a8c23f8ef91d213d967b28f4e9cd714140368f671cd60b3c37c8f010e0e3a4c74682f51ce53d9e07080270d9a1b041484f658b0e392a7a6ce9d09b2379a79ac06d140201cc74c49ff8e8627fa500c9fb140212042428ee900e645da500c40d140227ea77fd09d0906428277cc5871dfd3ba630990a49bfb00a400c8efe940311f40148025003228042c3844d0892051c50bc6cf231d2806039806f1402120c8b54a01a2e2186480d8165214527ee4fd8f4d13f614945008a4b1bfa103423e807100da4b4c2e38585142e11fc77490a51cc13ba623f865b1dd1285e0368e9094031494206847d25a627ec2068dfd1e9a01b45008e7d08fe3a0c3438a4708563be450b4a0193f610347a6852508fa171c2c28a0100da1a1c523893306663934110879112b92806292840d13f611f42e385850d0e280277fc44d08921b3c7a74dfd9bfa149477f4dfd9bfa3cd27a9c76514a1262e3a4898a9e6b10342c28f3513f601cc0368e8b1ea628065238429017628027a9c58512693cd6206852508fa4b4a6fec9fb1e9910362068f34943b)))) (q (q (ReplayFast.packedGroup 6 0x644fc84c91d1a135c2e586131c4e06ac05e440f81c601b401480251d463a3c2c98a27017627e42648e9d0b96136471686130356063a113c619094d053e3a8847d0b8a04cc23e80e301ae1d442e385590b1617c42f781f30a9e2872024c0b102be237403d875108fa089c0248ee30b8d01260248425016205842458841118601c423e807b1efe01b47308751007a3a8c2c9814f0b5228c4519865d0e99053e23e814f081d089e03d8049044e02c2272c5550add089e3a8847d00da058471f8e211256171c2c190a4809302c40af8048844b07ec4fd413b84361912024c03d090611f4058811700f601b427282250c2237543a880f126ea171c71a856d226e01b40388e3101ae00a400c844b017e02f431e86510532065c717804903f6096411387d10f3e04ea308c0d7005200640f980c50be63a120a9c47d02a5139603d8eed013e11f4014801908921844272847d2369184623e8e4b005200642248523235e46d2293d2ab2576489a278c33f2159139e752847f1d250ac6038806d13ee396a112c47d056101ee05881330b7201b401e847d00de089470684810906401c03d8a2c844b02c40b0822500da02c409985b9007a11f4503847f1efe3a0a158c14f1d090896058822502660cf203dc0e301ae01ea112c01908fa00a446d4153829e1d52078c029003213c429340ad89c61d5203dc619146d00f6058807300de03c4308847d0f1e02c407886ab0dfa00f4039813300de3dfc481815302c201ec80f8fff1fca02b480882251da61ab415881ab02323f0a112c06f00e601c40b08ff1007a018c04782a1044a40843e7850723390ac6037807300e23fc4164847d1efe407c06b806300321ab40d582b11f861ee49288091039a1ffc3cc850305f6407414c84e7017d1ab606b801903e602f430a9136856301bc03980711fe20b2407180e100c6009c0cb81ab1f8602440e69145030205fc7fd85c90746250c147901d05320ac4281922b07c61ab2056c06f00e601c47f889031fca07ec16480d7005200641fa88c103e20cfc0cb82410fae1e340568ed30d5a1934279c4f3089502b615080ac920700a400c88db9dfa194446ac5831e15230607087a787ea3e1c1f0478f8d5603c4058878f02c201cc0378a4f203d1e3e382878e8ef71c143bd478f88fa038c06b877b8eaa465c50c854e8dfb0fe47aa861526e91ab69938f548d5702c435581331e2603c2355c0b102d603c2076c60901d9149e2c1844889db03b4481440d9ea627021e8c0e301ae11f4382925f0a9d080e27690a482a73cd40398a6304ba433a0a5c5ed214903c6036807300de38440588e7f029603c410140ed8c1a149a057c19f01da02ba078c07300da01bc708811701e23d541f1806d00e601bc70883f51d0e07440388e5d07f239d4164834902a61e9c99783ce81e301b4039806f1c22045c1e886090bda186474b8e9901e2236c6b4806d00e601bc70881d30a0e01c472e8063059203f47bd879c81e301cc036861900de384474c81d31d2e141c08b83d103da17b406b85a901e238a4048840d26ea39d407e9259067e4d1a206c06d00e601c472e82c905ae39d43808e9a81e301b40398e97032e01c472e847d00c606ac6f18755011e010c0788e4b1d164d5c383878b1cea0b2444043d180e201cc0368e5d00de384406b802503e207cc74c83f907ea18640e98e751d0e3a5c16480fd0692141c46092591c52235446d898b0319053e01480190bd21e3a0a5c06d00e6103474b814b016201bc70881171cfe05440af814f1c76185474c87510eaa1b34283807100e601b472e894107a20b2416b8e750dfa3a6a1e8ca2500e201cc0368e5d01c2018c0138799106e494441092810ef639b4147829107461ab43558e951d36246c1e88e29076a3a1a512c0e100e601b40138093012a39b474a86ad0521250606b807300da006407892431bc51dee0ff82cf08fa092432a86c90d2913ae0258940881b02c4036807300de38440a586190407057c71d414b80da01cc99c8e7e81d71c8c2c540b18162052c10180eb08fa038c06b854f0ea213ac0bcc5c70b8a17bc2ac858a81d7080c07580b1081a01cc038806f00da018c00c8df31cfe39647068e7d0a22074c2c984050dfe1c2c0bc8e710cb611ac41e8a151bbe4a34852420381d602c4039806d040639fc73e847f1d05080e05880eb0ef6052c23e807300de1d441014a1d80e601b4500ce391c7e11fc71d49f788fe3982309cde708fe378224ece7308fe39e20a5c0eb01621034039806f00da018c304814b1402184c4fb8e8b1c7638446fb86190eaa074c74b849d0a0e378c04780f109b61c1c73a82c9244927de309806f00da27dc7078e3903a618643aa8e6b1d1d27de50e861913ed2876202847f0a22184c03680630ef625dc71f81d30b261d5424e8de70e0e39e450a883d08d6196c37c8ea4942b023c16480ef0f3928060eb80b101d627de30984a7894e1d5211fc2c9047d184e01280190c2617a42f681470ef525de037806d1c1e213623f8e148ef701b44bb8dfa894f1d4c382861a847f0b3c733414b81d602c4039807100da397472d847f1dd23982075c47d00e601c40a580eb090a08fc87f8f7d22221d443bd90a4847f08fc253884d1257184c3aa484d894e08fc0a5847d109a24ac03989f709d63daa4fbc0e301ae153c8c781f29257) (q (ReplayFast.packedGroup 6 0xeea7f2c5591d0d3f8e0c28f9a9f433f040c281591f410ca6194832b006d3eb604c8fac837b07dc0de4fd787760ee404d87211fad3f868e68f669d473a8c7e74fdb87aa0ff27ecc1bb037e04040fb4fd787aa47d41dd82e70eb53e8619183db0e863e841bf4fd5864637f41ed8743076e24ac3944fcf87aa1d727e4c41309953f1e2f889349f8707a41ff4fc186460f6c1dc4fbf86460f6c1db423f8e7e08fa7dec87510da479a7ddc86d10e93ece179908c9d8f05447634fb196723ea63b38b7e9f4f36c47d2c76719e13e8e31a87289f43054c1db4f9b877a0ee417282909f271d9c56f4f918e8a1ca27c7c5e30ab6017c02d858a9f17360c5e892a516b9110e2218290979b155c5e647fb8d9a1fea4d3c7671b11205e2158817134e222a7c0c5ed1f013e262aa8f838aa636627c0c18f07793dfe6e0876719fd3df63b1876519e53dee2168a809ef310b42158d12888718bc2214f7780be11327b9c5551e553dc62168fae9e5710b4481cf2b10ca15ba46dc0db01ca0c3a3f1c7530fc6240c28f88da9ecf4abc2d34f6384ea1eda7aac5530ef13bee77d888a9ea710b431f4f478e6a1de24ebc03d13ad3d162ea87289e7f37e43204f3b813e069a79cc17503413cde2a1861a9e6b1ce43ac4f2b91122052793c05701853c66084830e9217107c4854f1381560a9a785c6530d221122780c7630eca2a8277ec10501793bee43385749deb108431d4eed9cd628763b18a1c9dc72b7c3b38aa89daf33343b38d669da717843aa4a638a2e298a752c5690316176222bc52908ad3a8e39091d89d3b0f6c74dc7430eb93a5e21691e09d2b106428e84ca9d2715542a98d969d0f1d043944e8583ba2a8a740c879075d39fe5a18767165139b650c8a249cd734143b38dc69c5b042c0424e29913a1eda713c563006d381621084d09bfb0f6c4984df990ce222a6f4c379024e063a6ead1470ae1243648684d09ba346c43944d69806e0cac542c5650e512a0e39c938e950315543c291ff0add298e28f870c949f0b9c3af4a378c462062516c89f11361a92221c20b0ca508ce22182330ca528966c4876519a528763b28cf694331d9c3b18cda942b0844171829685eb0b1c17a4a078b3e44aa4fdc1cd2515115e214845693e703f417f435581ee0d521f6c1d307d91dde07b8776815f1b1c057497d92fa27ca4eec26313b927de0348a149237073c48d498b8a26471a4bbc2df22e909f6168827c919b03ec46648cb81f2232a464c50f1191231e28588c691730b4c45c48b780d622da414c5e710511ab610986ac868f017c1a341ab8a0606aa05cc5f301711a06175868092c7179c8b0495782124d824a1c31d076d25063618efa811f19a4047492b8d62462a3f8c2e30fe1242626684cb0ab6104c2c54903899a132c01a841f1d020a5246dc7530eb21d7c38f83b50bb1230632d84e6905306242ed47e38ea606242ec872707791f5606c80db052200d426547cf83da202a3d8c209049d1e7e19183768f1f0f5c498478d85ba09523c5c22104de41dc37ec8850fc51ab61ab82528d570824129465d9102003c2314613a2621ae2308c72706f513ce1fa934689db0c741dc44e9820a0302273ca5f12c512de0ff8908894f10b48af449d877a0aac8ee440f885a10ac59d43d19b2610b46b7434b95022a142168a82868f0aac32882fd841608da158c55b0bb108fe3948415044f18d401b41ab880e135425b417f8cda253a0a9c2112305053e08389688233472c1f040f1824e48d2076c6cd061d031608681f103ee0c3c058c5ed0f2102be14582bc811f1c74391921700f70b741284049821225a2021c65b12ad00f6037806d009201ec01e847d01ae01c4014801902a6010c0478e071c063dfc7aa81f3029e0f8c1fc81971c1646d448185831c0a1d5417e864d09e63742047c47d01c6035c0148019011e153c062814e811f11f424084830162429423e8481090602c404780ae8163035c03785f3016207cc7ec40b180de3dfc2748fd2815f429423e848300de035c038814f1fea3f6476b89031eaa07cc9ba8fe907c6065c17e9002808702c40b58042811f44dc0a7404383ae054c024803d016204cc23e80e301ae01bc0368029003203b46e8819f0086153c0a78e15089213b42c181c0808702c4024806f00da03b46e8819f0086023c0388e0703ae054c01e813301c2018c01384d3015e1e2c3d8882901e213b470a87050eaa13a42f284e11c1e3bd470984051c02142c25c811903861f540bf86970e1608fc1d1829681e317cc0e040ed80da01240378153007a11f41e8814f1c2a03c407693751c1644dc036806f00e2381c23e80290032112c3288e0504b224ca0a9cee9009200f423e814f1c4200f40248153029f01bc4bb848109064062077c5ef0b1501260588161009202c403d815f029e3ba4036803d009203bc748811788fe3a8a077c0b1007a01ec024822702be053c50e8615026606ac3a8847d0eaa03bc39087450676193c34a40ef807a0124158806d0e0e1274164840f0c26023c07786f9007a012415881d30162045c288813300f6057c0a781ab0b1a49641a38f8300da1d44039807100c6139c342865b06962982207c0d70032438a113c15f029e287430a80ba83571d4423e806d0b8617a42c5855b044e2874207847f1d22164c05d8a2708fe038c06b806d0052) (ReplayFast.packedGroup 6 0x154c66e487587b64de47d04599863a1662436c42d1fb116662cc832b105317b43aa86f90f65201e82a82a88b330cac2f6859903da1f1e1ea83ff251e1f3a2cccfbd0e723e347ea85450e7e201c2cc8bef1ae23734216856f10ca22249528b8a8b331cfc3a187390e563d8c6ac8c2d1ade166439c8a0b06563fe4414886d0a7a1f1a436c7430e720cac2f690010c3516668ee83b914320cd419d83c1070204cc2b8885f02a2200c4358598900f1ce42a287431fc6056c39f8d7b17ae365466d8d531872364c2598385100e05d48c28875110e4a945b24599a0061662403c73f0e72364c3a18c391b2a1cac05a83b91f360ef41e08757006a09d426787b711360544403886d0b32409c801c65b06993f5639c8fd4a00306a48214fd9885634527eac0b51b7636045ef8d991abe18842a9842d0ade2194444864304422dda7dec32b0bda09da5e6c3dd0dda1d6a4d9c5ed119e1d62414c3dd149e0eda3f1c555179915162aa85571af514de01e89b2897f151429b80e6816b0cac7fc85ed03120ee47cd88290eaa0f7401387e3016a12fc0734fbb91f246127bcc5a708de171a7aad1f108010cae18e832a9e331d1439482278c66089a6eac38d161d36be2ac858b0b56361e02f844b088700d411b432b8656110c0a1833b066e361c512ca250741361e81e8d4d87aa082c1db4a259f4215647ea45299eaa220a26ec42d1df6129a221c44309ba14a45128d83088636fc18e8d871fae0f540ba8189128636ac81e855504160cec099857110be21c48018d4c9b0f110c7be4d4d9f1a3582512c7630a53137419584431b1e110c1958dc10a523f5c1ea81750312250c6da903d0aaa082c8dd839918ba3ef44288da28a53110c1958f7e89bb14a442884dc94330c748ee83bd067609d40998dd4902f1d9c5d84527858e149a294c32b0b811376195831d09ba14a47768f8d2082289440b87651ec636c240bd06519ed1c564428861253e417c2b8452989ba0c741958a190ec61d9c7c68cf11a0a3d8c66644dd863a0cac0c491dd1f82122e1d091ba86573fd419585ad091613742218cf306561a4c69c8f8d1ac2360c21384471b7e258c6d584b31fe22f847bc8b7905e601f489d8f191d190cae24584dd088633cc4bc86931a72366c7c68d611d3a31445f08dbf1ef23f641958b7903120544179807d1b563fc425990011e32384a26ec48b08861d9c7c6852912c616b43498ceb09ba3352294c48b08861d9c74e8c0d19c21cdc0a889790ada3f6429481751f751bf6216904e8917205c2d6896320963e3424584431d3a1bf45f28d871aca36bc8288b7c8dfb0c74349844720da3fc438a86fd188d1c566a687151ec62d7238ac4b304420bcc8318d1b085a129c86d888323ba05d438a5063885201f486d913b23ae3a326a6cd4d2102343237ecb7120d234bc1c2822105e6457c03e86fc902f0c7440b8978a09f10ac686504b863a3e342458cf7198e412c4b185ad19d23d8c669504b89163e3467b904b1fb20624827504b8916337c7c68cc719ee334c5d5c5531e552cc62ab90628917122c18e881782861d4419b448ba0962eac7c68767102e1a4c24548178ece18843498b310aaa205a598cb311989412e7c6873903122eac3b3831d20ae1544349848b102f1d9c40b8f2b19612eae3b38f8d198633645d58cd109661a4c344904a97573e343b38cd90c4217243498baaa1171094481506187364182139c07d04e542062aa8816a0f7218483a4fe380623f8a836cbdd178e3d8c5e850699ab610a4697506791064a7a827cce9209e331a832cce91ec6331a7ecc5f102863f62195d0d102b600c41958f9aa0c747e48be506182860cda82fc13304360cea82ec05b26392cc65988cb69bab375482dc6210d41415e9198f9aa0ab1fdc44646fd8dfa09ca330c23d0cc112fe25f85da9f77155c2fb92ad1f76165a485c51f12161342829c8f90d3d3de61ee920705ce250a41fc5731bf2205200bc87f002d13766648cbb09ba33f2294ccd520a633aa245cf79197e332c59b852900fa3ebc41f848a97572eac661905319892eae82a8b310312179c4b18fd9028616fa598c52908522eac598864300fa222c421848aa0ab32cc65b90538bc6050c0c48fd8a0a30884322504f8c420c742f8814306763f6410d81750c821c544414f63896610b42728a8110ca05d444e8f630779412e659845719ad412620a844aa08f187c5f5503f986a05446ba4fc78aae3ef25d5cbab04422cc27dec5f71f7a4ab250bc87111051c5643888970e29191621684e51bf21912221c31d08863f5c1ea903e88871a3c18e8a171f8e24d422181af1d3a410e1d08336a0833b5c3b28cc6a07f40f44a1820b067606bc49a503d87aa250c527829088871b2434884428ac7158c8c850398ac63a1a81ac5630e5140be8058059037d40a62ab85f723cd1c5625991850e2a408634f901d8daa3cd24f6c03d13d93f5e1ea8fd6a037179c49a4443877a0ee4172844290571b543ac476b8ed620ac21750118e421d6a428c7411f9d13762aa84b3084e14a42b784dd10a22192807c5550b9d402e0dd81bf020202fa801c5552309110e2218291003e00d42244fff996e109c6624437886e194a7fecdb10aaa36227fdc329076d3fe604c802d1f353fd639c8fce9fe313347f7c51f1e690eee1dc83bb01360ca27f4c0990136))) (q (ReplayFast.packedGroup 6 0xac24f1c0f500fd270638f8e88932b05ec95649938f220caa4c8c23d127d263e3488a5a92bb1d8c25849338e8201cc03785610b4d202e83986628edf076c7e644f98ede01fa258c9330962294427c803d0d26278a27cc80b0962387452844b189f21d2c258831690870c4c1e1834e8963257436a884306121b342588a4b007a278c3488a470e5a1b845268fbd130b221444c9077118b231482d495d908600f44f184a50ff5231610d82750579210e2588a4b007a278c3488a470e5a25749528889103b230c3a644b189620e041c589850e8e2682405c389130916ee1cc896e89f30e041c8838b138225bc4c244f78d8e2072258c03d0d16278a257c2cd13e5103636090cc8633179c6a643179bd61032119c6d304650c063678f2483d7178483541878bce061a0ecc11f02b1069e27c875309ed029e183830101cd005e0f591270f0a31340d38c63002e029c2f485ed186e2a4c2aa81390ae2219c4628765182221447ed8c4307021cbc3a640a783d6449c30d401783d6449c00b8c370bd2186a00bcbff03d6449c3c28c4d0c12264c4c785550b76310c9bc83c10c36202c2f58a930b5e30ac09c87c103b205ec6108571084e217c4348a8110e2203c3e284af0962173c1d681a50c0a0c6418b80a7002d1e162f0861a8b772ffc2a981a718c61cbc89381eb132a264430d880b0bd644b45498c2b182204e40bd857110d2219c3e288c5034a02ac5cb87fb0dd6210a0d3d12703d61ce42dd85b70b62308461b8c430aa6069c608861b10163f3c13c85e10bd63ce45498bff07823134615885f10d204e40bd8191084e21c440787c50f0a06941d684d706223d7c837805d2755069e89381eb0c3616c462185b7186e154c2dd8c21224e07ac2f085ed0bd63ce46268a9318563fc4434813903b6109c3e281a1034e42ac2e58f6d213e42be02e91df028d42ae85784d7215544b62f485ed186e2a4c895c1db0f8144a639c875905da09e2893c6ff0a7a26544c8854d1e6a318c3af911b21fd449619083369e7317ac2b784271855210e7aa83810e99121e087929083d7210c61b84870c2a075c4ca89910eb21d749c782ed0782317c0f58c1115263ce41c78b149e7304e43b28c630b621e446218b9720ea21a441383f105e62c52421c487132a26443ae938f18be30442db884298bf07bc88d44878e72318c87f848703de26544c8875f114b1bac45248438eca318a243c1ed1526075c1ea8bff224a1c7c395873f0e821ce462f8c4318c6121c61b81390f8241d462688690bc217643e28f38890f17a43aa84870b6a3082243c45f0d9624d43668c2b18b644cc5cb84290c7e02ac44588890f86210c46181a7090e05bc3a65125932226540f7938f22351f062aa81390ae21f0490a5123a2361d6c1fe83fb05c245d288dc3d901cd440e0f783fea1ff1d9460841bd8132025c0de50f9812e027427e50f582aa0dea542c325150943ce38f8721026143c60b5815f1c1543be3b287c6a1d71c9438e83788cff19fc394437d83da0df2834c44520d1432631790c8a1d3035c071854ea06b1d2481a50db85820b0c18182969ce308d47384e378dca436c38642a384f60a8a529ca411c6e294c6f950e7899a236c53150e38d924c0a870c4390aba162a866c6df0d71432636490c89e171b24329805d1e1506f606a81bca19702748664f0b8d92432c785503d81aa03741874187830e40f286ec2db0525218e2b08862a1b70b6c17086b8a1af0b6c14750d580a6487a869c20b0529433e18e8336944b36645128da8a19b104c01b50cb8826194a864c01f006a3c2a863cb5d047a3612862c3090585430e1728296a17f1a6c13f441f883e132285dc15906f542de39186528ac742dc5428562a1730ba412850b1863642c285bc31b10c542d613d82a6a16349041ba4e799cf244f424091409f0715147c18d8094c7298c2664e71a322423409e83369c9339c472489dd2169428e0958728950b1d2454250a18d7a1b94147509d827a00da84ac3a10669423618f8321006d41a621c9068864b0c94846435986b21ca282fc5a30b3a1ca2820c561208139c682f8e70a11b0c9c01b5081807a247a836c2eb04a141a60a19062a0cb0cf419d831b0741418e111833b063e00da82fc26704b23962827c1430679412e3a48565064e1ca2738d0f513ba39c2224c05d08920c6c20a5043a0860e141c78b16a087304c1c48b389923154c64841238246049439450418bce175a4fdc1ff13f540f62b485d8a04f08f488150198dc21ae2801c7570e5140062b384ca9f43221c7d04ff9a032383c24190149fc732d40a88c029fb330440a88ce49f43109440a44b58c4212d27b1c03d129135360c485dc940b14f42a68a04937b188434f40b5816a0cac2f6831d02860cec4de81ed0382015c6a68236998b0f541db49bd937a02d2512c4b31ab126f618e8143066e0cac2db8a248f8f00f44f840b58f8e02d243ac55316cd1f1e195859983da17b43e340b5863a16643b2832b1f1a21d405a8fa1137a33bc6658c11085a1cc42728867118a33124dec32b1f1a21d405a8ff9137a15547b18c050e621c5445e8cc5871a1d324decf8d137a3314216890314323f563a089b29f433e346688cd91986301c398838d1f423ef645e874c9f4312cc310888510e6226425a87b7196609d42d783bd199e05d49664a198aaa) (q (ReplayFast.packedGroup 6 0x141428185091d763af4761866d1ed9473e134825d1d6a0d8475751af84d6023c75950df882a437a8cdc3e503a23ad41b08ea69857014c0248c2b1d6545b60e48ec0a19b05647534c2b8a0603ec03580950a5e3b040e4919a8a5f0b1416382c9059a3ac475790cd1d85014e23f8eb900a646ba09ac2c90a0a01ac07e80db0a3e3b0475e8095029e3aac0e4860d11022154297847f026a3ae2297c5050a5e04d48ac45ff8bfe3a9a2fec5f900d63acc07e8267007e01fc3c08833249e17f475782c903f646ac1208ec3067e147c7608ebd235a0a4c0e981cf0b1a3a9c8688ea88bfb17e475980fd04ce00fc03f878910ba1e1c3ff8781106614042fe8655239a3b0c28f8ec11d7a0254149858d0b263a9c8b68fcd06da3aa475b81cd18554736759826701fa0b3493082fb05363ac22fec50101fa4b5c75e851f1d8614d62fe8534a397041c22a8dcf0bf2099c01f88a0a393056c753506185be03127fdc0491d65228607b807e8bf3120c23f8dcf0bf23ae2422c2e70a3e1acc26584cd006a174c3c8829090030a6c12c82fa8fe746c4757820901fa211442a882510022284937887d0a2601ac24185350bfa195493091e91d620ba49138eb703a23a9c3f9825306c23ad23f9c26b07ca41822fec4830a26229c2348ffb0bfa3b023d1c69b03fa1fcc4128e0289230b4c3d1408b8816101c75d8eb90922022a7b2c0931ec9471e8568ea8a36b09641308ead1b9e1e568d887951d7d46c68d592871b9d46be23e921ea35703f416b82612343120c4604fc989be3f228cec2c900d248b494c922903f207fc43e82991d621b5c84d881f0d2e0ec47cd518b8dae134c34b84caa30b07547604023800200340114ffb801e0b3407e850500d61e7442e85350c163b02797d2af139b049c4abcea91173073c76045ff86ca3aa20dac9cd08fa06d475c849b09523aec797865b080a498c0da8eb90212024c16b80690cb622e42898405067e17fc75583891d6a255c75b808908fa12a42328ffb1d7d19ae32d84050a2611aa332c66b0cc9460e247817e9fbf4e3c0734ecd866a484c6aec05b028d320e5608d5d1a9e33248958c829d933df47bf4817902e2f9a14fc59f0b361ca214ec29d053e0a6c766429d9d920a747ef4fd38b4a1ca27a4cf4902e205a47e94f9fa2b23e7a7d5d1831f56136475f518389b6135475e4c2b85961e5a07fc0f701fe30aa8bfc6850d290f461e88dc8a2fb008423a51798ec62de287cc05f089d215e20384d518561a6c42b88470971424619f88b898571354615505399763e463b28d449e2b498492382c09c070b4c88740138026118a30bc61724d537b66f681e503ba29b26f6cb3303b629da529c12d031929069528b2882db2904529816d1bda058c70149cd821202224e1c1e12429251e2ac8f9091df23bc4a3443f8d9e10fa4dfc555136f04e42b8499b8eca270a477c8ef139a26fc4db899b1dbf09ec04e8097013602640558f151dbe12cc0bd89ac887f17bc21f90f8a00b0e641eb83788b9b12cc82985cc9eb71b4c8c74eef812e026c95f4ddda122059480249278a16249a6edc19d1ddd14b62968f5a9baf376c8bc8dd7053637728bcc29d053e391a732c0dd00060f8272ace550d363992896c58708993fee41e912c9ccf026c04c938c9c8b22dc97f891a9bb7376c72282a11ccd03ae2f7843f01d60c027d1c73f1f45195e0198567031a195a1ddc3bb05123fea1ddc03703160eea22cc09b013a1162057c28b015e45de1608103017945d63b18c0aa0ab1d9c62b42a985524154321424583f6097412248958efe22528b9d23d0c7d45c61058878a2db4abc0188256a2d71d9c6e2516998ae459e3b38c12a2b70a2c14682368cc31cd433043678d0a456c1b38728a2c30ba4911824f04260cd28adc2e9124545561ea83faa2a3085c148514f803e4d4a8a4c0550185451618f8334950b2a1401b51418ac2107a89ec23d06260d3a89dc44f0b6a112a89cc1cb0386380a89bc5e10bda063a7a2c753057d3b762ab92e88dbf3d141de440d8c62103227ac5f10b150f162a184f4833f1b7c1e24199833e066476e513185d2093a460c513118144b60e380fb0f3940de173829690871cd411e884288f3146423c4ef7a2361d72773cee7033a066477b4ee79dce067c81b4f5b9eb63aea7a8cf511d5d3d6e7b5819b1eb53d467a8819b1ec127be34d89ee91bf237c073512784aa09441b19216a1e3085c14750cd84224c12865c217103d427e33487289f93145c7e44a59803a427a1d6c313075905b60b68a5882d705ac8788df094b3075c5208a5914a53cbe28485131e5d42ae6ac81511859427e019844aa0df057c0b38eb4a0c30b1c17f4fdb84220b8c1274fcd824e05627b6c51d083211ea7afd31d1e830c6c1cc805b066d3ce60078015245927ce36189f29e4b145436e4e8980ce01a41a94deb8d9a0af26a6c5e10bb1313617582549887178c8354c2b8a0614c2608c7230bb12ffe18d90608dc71b8c35c479380ba1e4a244c45f09112e5e26385d695270e6490948c587324dfa3dec62111122274462864083470c4c0d183c30f7a203c1d6487980be432a2e7c8790b9d2a068c381f294a303f4298479780ca1e5a526d21704a5292e33a91d08527142c205846284330a4c14782190d6d291e0e992e082d705ac0b28f4093e718ac35c42b18bc6) (ReplayFast.packedGroup 6 0x1a5c36b40ad822a00cc018829705220e8c0c185c9099e1b4c05641cd8a02036c23288a70399077e0938ea90122032428080cb1d5e01a43cc92510f3a213c068811500623af40c082970746246c76041cd9b9e11f404241819d7a140404880c900d21e744278697128206042e58ec083031404019801d097a12ec205840709a63aec75c848f0895034628081150062148428f8ebb1d823af42e5891b081619e2063c0cb1d5e01a40938ea9012204a4064811500620f040e680c70356077c92880d10a02148428f879d1d763b0475e884f0b96246c20583a7030212f2068c0c7025604a433280c70356049c7548091019207340658eaf00d200cc094812b060e1e7442781df24a20f0408a80311d820dcc75e85cb12360e9c75880d10d621a5c39484bd08163aec2d2927486e73aa41b983e789a2132c2f285d886e701a434b86b313f63ac2183cec10a22143475d8ebd05b349d414f8fd283bf031c0d581271d5207340658eaf00d202440958129019200cc3cc8ec10a0e144475d837123f2253a0d5c025005603a407b80e70a363afa063c1271d5207341e080cb1d5e04a40648115004a00ac0188ec3035603a407b80e71d7e146428b8ebb1d823af432d85cb018e228c4258f25118e060634b80d11d61031e07b8ebf1d82145c75e85cb018e494443d81810c06065c30481df238a3aaa0d5cec3024e3aa40e680cb1d5e01a404880c905b24aac41b926f035616342d08ebb0cb619ac4c5846b1d7211f400a922d21aa01f46e741ab824e3aa404880c9039a032c757806925561e74427929910fa48e40198ec1060e196c75d8f6d08ee49b475e848f1d7e172c0d58eb8860f0f040658eaf0252049c06480311e4a1a5c0688eb1096e0cfc0ae42d985b21d143a3815c85b30f043b040d187720a5a065c1271d520244095812901920c1c19f837306da0d843948eb71d6a07343418ebb00d60b6406586311d86034450a85131d620e9c3b89299265e47ac1f183e507ce3acc0628eaa8ee32854758801d004a00ac07480f701ce46a475f85171b9e3af48d7869b16491a0e183812902560dcc39480310cf6094233fc67b0d061ca233cc4bd0c030e8c8fb40cd82ba1d1484f40c98192033476142d980620942064c0c9058a00c412782d91d6e03241b6835b1d4e3ad40b492631b9d0c1e018824e80a7120c0298dce81a30c9c093836d0771033606482c500624c12065c6790cfd03261628025005600c475782c9059e3acc75880c9019638ac14840cb9d823abc1678eb105ae3b0c3598ebd0d2e0b5475b80cb076a3aa41d182c91d6600ac064802512ee3aac8ef8ebf01a2033408a860d0b96246c3dd884f10fe12f425d8601081645642c686391d75032e75782c91d6600ac16280c923ea373c16a8eb7004a25dc75580e7059e3ac416b8ec300620a5c40f830707c20c9c985812b2585032675782d71d86147c75e85211d76102c760802523be3afc1678eb105923acc16a8eb701a2033406580c9058a045401886f105220a5c15583a3076a3ab475481fb0b96246c3da87bb0ee221fc01f86031b9e183497f51df85ae3b0c28d91dea6171d5c3588728a6131d6438e86b6a56721ec30351c19e6a0e8214fc51f0d5e470210ac1d51e5e0d7475b4213a566084c10a829ea56700d4950c49708ed49b624a932882370b5c2c9865b0235473e28485130a1e3afc75d8ebd013a22a28dfceaf0cde4982848c50905b220da830d1851d6d278e13089e28ee716342e48600895303dc034814f1d5612ac4a98eb908fe3b0449092b282130bb40a78eab00da042425486eb01cd004e00981d503923adc755930720c1004e24180f70a2601ac16980930f3222043ce91bf0f0220f493687730cb63abc923878d1d5a0cfc01f807f239e3a9c2c98013148d1dce04982d30a2649b403580f7253248e43ce883d09061dcc95084691d4e16348e78eaf21220572936c06b01ee4a6491c879d107a120c32a88a7254211a400a8ea70b1a057419f824924da3aba983c3f707e63aac0b88eb4a17f0b4c85f53018b423a9a07dc7011d8503de07b80fb25c14bfe0a78eaaa5fb474475c52fb80823ae2979c6ff1d8503d607a92ed8e163aca974c217052d486e14b84d10746486a972c0f901ea4b86755814f1b9d4b1e33a8250a587059475352bf9d623ab475982bb05362bba956c5e90b154aae28a8ec0a543164c2345293801e3ac4235865524c14a467ed80931d614a3619f824ea51711542995289a352373a941c5931d8149d6290847aa4e71c2c75f526d86c2484a8e7c2dd248e09548e78eaca4d304349685267803e0942931c14f02ce3aaa237c65505c63ac416e8eb305d63b0c03382c524d103f6761850901fa195416280e50b1a11bc9318ea700ce07449338eaf05c63ac4934d2db244d499e0e88067069228f441b9259250200441244a3d8016003451e526388e2499a92fc09303fe08944b38ead04c24c6c6e7411b84921e9408d524385760a6c1338af0a4833a9c91fc36d1d6d428e09490a2a4670424917cdcf24170434299520382ca48069578ea6a3ff16342c991c88bff074c0e785fea3f73a9c0b48eb4a3f3125475f51f78d2e0a5a254c01b013a035475e808509523afc24d8c2b1d7547d6036810901cd479e75483a303190b4604982d1106d477e16482cf1d664bcc75851d788aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45401981570a02147428c8ec11d7a3afc0e9809501ee49642c692a102ae3b040348ea70a02074c28c8ebf01ee0454064851d1d7a025492c858d00ce4a6491c80db003a195423680851b9e05a40b28eb51d5619d43a88eaf0b8a170c25b8247048a18542af8eb104c23ab42c583471d65055e00e849702ae3afc0c08e2d1b9d06060ab8ebf092e01a475381651d5611543bd41579d8203dc019849708ea195423985650b1a01a475380c9022a074c2839259012228f47548eaf025a19fa094c12900fd04ae13089e30253001412041278f4a12da07cc0e723ea48ba069c5331b9d033616e80312519031e19f825281171ee499792bb0f6a4a040ff834904fa090417991ea80d3032408a8033024e04a40958ea90122022c4e680c71d860b8417682e705d63acc75b8eb11d5e4b941d3806901a6033475d8ec105b23af448d850d2491033604580c71d860bac75782e71d6203241708eb300d2049c75482ed1d6e0e9c97289cd01220454066818324a21e6407ac5111d81033600e808b01b2031c76182eb1d5e0b8475980f505ce3ac406681ff0192090c8d48dcf00d24b944e681271d5202442e480f90f064ad4285850508ba3af475f89e3232a4bea07cc5c90116031c76182e105da04a409382e7077e3aa475b8eb1074e007406c8eb305d63abc07a92bf03fe03248d48dcf01ca00cc0189271105a09f414182990d2e08dc268863d0ca23af475c840b09661204020842e81eb098494440cd8116031c76182eb1d5e01a40938ea905da3adc1738eb1074e07fc1708eb325ca273407280910192045401987d7250249c492688370506060c28586970199034e0638ec3025604a433240c7939a022c0938ea9012204ac09480c9018e3acc16e80d301ea03e43388eba81f33abc0348513256a03dc93940f581a61f5c04580c71d660b747578069024e3aa416d8eb103fe273404880c925564ad407a8ebb008606d403c8dce81eb022c0638eb305ba3abc03489cd024e3aa404880c901a64aac95a80f71d7e0394019903081a7049c754808b018e3acc16f8eb705b63ac41d382dd1d5e07fc4e680e5019204540199271249a0a0c0c186970d3603362e484d11d79031e04580e5025604a40198031018e3abc0668ebb0cfe11ec0aa8252819b049c754808b018e3abc1748eb705c63ac41d389cd25ca024406480d31b9e019428987991042033475a83e507990336094812b00620d84066825281a7022c06c935e818f022c06c801d018e09848da8dcf11563aea063d2e5139a022c07281271d5202440198ec10a2a031c6e780cb1d76034c32a849b08e9034e0658ebb25ca036411281571d59032e972865b044a1e5475640c7939a01a40938ea90122032441b926f253248e40638ebb0cb6010c8ea8015067e11ac2c6815c818f27340938ea90122032404580e5025604a401980c708fa46f2063d2ef0f2e195402092fc815b11f4977408b824e3aa445c802b004a022c07380f51d5611540568ec324d23acc28480d301d2031c75b80cb1d5e049c754809101f2467207ac0ad1d864aac0938ea9038603e407a8ebd015a3b0c069802b004a022c07380e901963abc03480910192045401980310f324a64928887d1eca1b747588697243503e607c8ebb01ea3af432a85a11ed903e607a8ebd015a3b0c069802b004a022c07380e901963abc03481271d52024409580c90066196c28980f91d56070c94c887d06e60f9a07ac0ad1d86034c01580250116039c07480cb1d5e01a40938ea90122032408a80310a1e03d475d865b01f23aac0e1879925323d94928887d1d823ac448d86010db903e6074814f08aa17e44608dce81eb022c0958129006603d4338847a81eb02b4761850f0056009404580e701d2032c7578069024e3aa404880c90b1a3b040e785cb25661e62069c08b025604a401980d31d76125c8de40d38056009404580e701d2031c75b80cb1d5e01a40938ea90122032408a8033015a3b0c32d91b50a263acc8fa89770222373c7558ebf04c6070c75a879925321ddc9ad925110fa3af41d181830b921b7434b84d0815b00cc09381290256022c015802501ce032c7578665060e03a40638eb700d23aa404880c90eae1ca476081cf0f3221ec0568ebd0d5e0f9a056c1cf0b961bfc301860b1d7d022e0638eb701963abc03481271d5204a4064802b01b6140406880ad01ea022c75d80f91d86034c28f8ebf1d823af40e78053235a4be207cceb1236a3acc0da8dcf04c63ad41de935a811703d40658eaf01a202b475881ff0a02036c0638eb700d2049c75480910192045428e85211d823af476181cf0b961a6c3ce879b109e0e8c464808b1b9e098c1308eb526b63aca07ac0cb1d5e03440568eb1024e3aa409580f51d7614742908ec10bbe3af476181cf0b961a6c0c08b7481eb03e475f80cb1d5e03440568eb10a0201a40938ea90122032407a8ec30a3e3b0475e81cf0b961e6443d92ea81eb14040938ea9019203d207cc0d1015a3ac428080db018e3adc0658eaf024e3aa4064802b0a32034c75d8ec301eb3b0432d81cf1ec9034607b8ebf01a203d46e740d181ee3afc0a78eab01f241fc75940ad824e3aa445c850101963abc03481271d520244064801d0f324a6441b879d24a221f4937884f01a23b0c0ef851d0a2e3aec75f865b039a101475c80ad06e7) (ReplayFast.packedGroup 6 0xb1c14d812f253220dc29392bb24de07f423184650d3a47fc2c8858f0b2618dc75383a5247d04be2ff812d83a60754920412784264b1a08dc0f705d20b8c1758eb71d623b0c0e8809321210456034810d02173aac901810982e23ad407cc3612585034619f92ae819b18ac32940c982b24abc2ce85a306b1031e2089182815b0bac33788ea810b05dc034c0851d7603d40348ec080f71b6c76140698062031c75780cd05d24a340638eaf019a0ba40348ea703a6021475d859300f63aa4097812d019204540188a470f5220f40569259012602540078eb11d7a11ac1da8655142a095c35a836f0e5102b601880ac819b031c7578031019a03449728eb305ba02b6056865504a1034675b80d1010a3aec08a80691d4e033452387a9107a496c0638eaf03a6164c03d8ea9025a019c064803124b20b440078eb108d60b8c32a82570e860de2068c0851d7604540348ea7019a291c3d4883d24b6031c75781d30b26019c06480d124b20b4494940d180f63aa409792e51d660b748938655015903360638eaf019a3acc972833f00d23a9c0e9803104a611bc12740c780d23a9c063834902123ada063c0c71d66021475d80d11d86196c07c80691d4e074c2c980c9022a02b451e92588213031c75980d100d23a9c19f83451d6a0fcc8e040f9810a3aec0348ea7022a0b6c16f8eb11d6e0d240938a4681a3031c75980691d4e074c0428ebb0b2601ec75480c9022a0b840d580d124b203e419f83491d563adc1fb810d07c206140f840d180f63aa401980310126025475880d11d7903e60638eb305c206ac0348ea703a6021475d85930192045492c81650692373c0848eb6818f007406391d31b9d034e32d91b50115031e97280691d4e074c0428ebb0b2601ec75480c9006600c4130808b0cb63b0c0638093012a3ac475e82e701a3147c359829703161342063c0691d4e03240e981691d6a021475d8593022a49640b2833f06923aac75b83f52661022e3ba8f3908d501ee03d80c71d8601a4753802500560b840d580f9018e3b0c0348ea7039602440428ebb00ce0324280851f0a361e7475e8ec11d7e20f4045407b818e3b0c0348ea7039602440428ebb00ce032475992e501a61e7441e807b0a3e146c75e8ec11d7e022e205859300a6118a03dceb325ca01a475381cb0192024403380d30f3a21fc95a927100f63abc06883451d6a0d2475b833f01163b040858eb100f63abc0ff80851d7601a47538593018e3b0c0e580c90066181c30285c90b963af426884c90d2e1aa414183a307c20fd475587550c1a138475f410b810a3aec0348ea7018e3b0c7598ec10b264b940e580c90122019c069879d10fe00cc30385c90b963af435984d081a7021407a8eba81a33acc04580851d7601a475380250056034475992e503690346280850501ce032e75f810b08aa034a045d2e5018e3b0c03d8eaf00d23a9c0e580851d76032408a803301ca0bb41738eb71d620d241d3808b036a060c28585c91d7a1bcc26840c780f63abc0348ea7039602440428ebb0192196c28980c702363acc97280cb01a2373c1a481cf1d6d046e06380851d7601ec75780691d4e0b6c16f8eb11d6e07fc1a4811b1d81031e0428ebb00f63abc32d80691d4e0454012802b018e055c07480f725ca02b40738ebf1d660d241a285171d6e3ad47608ebd07e64b54722415780d23a9c03d8eaf010a3aec28981cb0192024403392de81a302140ab8eba818f021475d851300f63abc32d806902ea43cc75381cb0122019c0648115067e0c9c1bd81310702154405692990f3a49648ea9239107a16548da8249002a07ec10084650fc209ca056c0851d7601a47538115004a00ac07480f701ce3afc28b8ec107da3af203dc031015a031c972807b1d65031e05680d10062031c0da40d1810a3aec0348ea7004a00ac28085130a0a3b0c75f82eb090e039c08580d2815b00c405682e9049e0d6c75a80691d4e05a483792e0815b034432a8eb70cd219bc05680851d763b0c0abc51302ad06d60428ebb02af01a4753809103960454064928324b102b60428ebb1d86144c0348ea70396024403380c9022a00cc018833f019a3acc972824f1fb64ad494c80e51d62493443e83a70306172430984d11d7a1a6c36e408582ae01a4753814d00d23a9c0ab81cd1d5e0d1475a83491d6e070c6e781b5010a195419f8067019200cc00e80250056073c0568eb311520fcc75f83e101ee1cfc19486670cda1ca4761812f1d52024496e40ad80d23a9c0ab83451d6a0d2475b81c31b9e02b41fa8532815b02140ef86770cfa148406492e5036a19540e18dcf04c23d9475880691d4e055c1a48eb7039e0cfc019801d004a00ac01883e1215a35a47548473012202b20efc0c925ca06d404286550386373c1308f651d6201a4753815706923adc19f8ec3233a077c04883e3238d077e972919d05fe003477c87fc839f0b7c1728eb31d624b941308f64839b19d404241c38936007490f41b5803a06d46e78499243d06d6280808502ae0cfc0348ea700660074012802b006205a40b292ab1d6a3aac76186810cfa19dc75783491d6e0bb41fa80e707c235a48eb41819d6e441475840858066021424b8474810b055c19f80691d4e00cc00e803101ca036c12b8eaf06920d1475b8eb5092e11dc04284f301a5055e0348ea70192)) (q (ReplayFast.packedGroup 6 0x10c28485031d863af4170809d01cd010e75980fb1d6603140428eb1059e4bb475f80f70092373c0328043012620dc94084b7067e03b4009807300d2023c75e809d01ce0b7c07fceb701f30d24900408f9d6603140428eb1059e4bb475f80f70092373c032808f008703b40428eb103fe01246e7804304c63ad4759801300e60314067906105be0fcc0738701061e027476182991d7a1a6c24840ed810a3ac416780491b9e010c1318eb525da3afc07b8eb30026031403285010a3a14847608ebd1d86023c10a81d31d4d023e34d8093043d02160248dcf0086098c75a825d1d5a4bb475f80f71d66004c039806525e203e41a3851d0a420fe41f98eb91d823af47618eab1d6e121404a82d72571010e9768ebf01ee3acc0098073018a010c75a808f25e20214280851d0a423ab47608ebd1d8607ec04a895b05ae48e407f922c811f010c75a92ed1d7e03dc759801300e603140248dcf00ca3ac404982cf0fba4a0491c80ed011e039c28092991d8203fe10a89131d4d023e758809d1276023c75e40ed9d62024c07b80491b9e019417082df1d863adc8309090811f199c33686bf1d861a6c49e4085a5da3afc759801300e601246e792f1068e147475c8ebd0082121407f40439d66004c0248dcf00d205a407640138e16010c75d80c50092373c75f80f7090614140098ebd25ae49bc42c808f1d62026c9738eaf0e0214c4761915905ae02141a3825d1d59023e75d80c50092373c75f80131d7a4b5c41d9239039e023c75782cf096e060c3bb80ad867e3cbc753408f839e09d475d80c50092373c75f80131d7a4b5c41a8847008601c404782dd11be02b497386bf07a63b0c04c82d30d36231c754877702fa26b20e7c27500263af475d80491b9e3afc2418043039e3abc04782dd11d602b497386bf0d1627bc76141cf818a01246e792d7106a49c40ff82cf0eee1c047619061217e0b7c95e41cd867e0d248e441838a0a01246e7848301ee019416784e704c63ad41f98eb720c20d241689281096d004e021809d25ce3abc75f8ebb018a01246e787011d860b5c042825d04c63ab475a8013061247c41f98027003201bc75b82371d4e0d2434383991319004e3808ec31d7e01246e782d7010a0974756801301f30b6c50840439d764dd43a980430e021c2c7618ebf01f23abc46b8f1481f301246e782d7010a097475682ab00273ac40098ec0810b01246e780f72341010e06285010092373c38088db1d861c2c75f80f7090603e43b68a5f00863abc0c18ead007e0d540428ec081f301246e7870b1d7e236c03481cd1d5e060c75682691d6a0fe475580f9240507360248dcf0906140416b82631d6a0fe47558ec1119a4b6c42d4183a48e48843438f5e810b164c0428ea6826b120c45040ed92be3a9a062d27303061c0476181351d5e196c75d8655092e404c75e850f012a01cc16b80491b9e019403480f7039a0b6c97880ed061e0aac7608ead0eaa09740fd81cf106e4a0412080c5067e07569018eaa839f072475586151289073607b81830e023b0c09a8eaf0cb63aec32a849720263af4287809505ae01246e78eb103fe065c75c841123a211dc46d8ec1053242fc95d89132601065e287848510ad060e09a8eaf0caa1c04385830506123b0c75f82d70cb63aec24b80f7239e0f8c0248dcf00ca404c75e8ec1012a4c1c75b81d50f321e744108825079a1b6470183a30d2e437475841358caa0b744758707026a3c5446d4135a48e23143c64129a42e0942033c29b05f501260948ec300923aec24d817f0042487a024c1291d860124759852f250a3afc07b814f1d56065c75381c500ce141425590d5250e3ae4756847f030620dc93781351d5e09642544183812624847588259237d04a60248eb3039a3aec9428ebf03063abc8da8128839b1b5424d81cd012a3af446b9012839b3b049428ebf01ee14240cb8ea700ce0124759852f029e3aac0e2879d10fe126c306922509a6073475e87e90ee646620e6d2851d7e43548ac4197832e4a1475f4197829e3aac8b681971ff5070e0348158832f065c75d81b580d2257a0cbc19712a63ae20cbc50500d614bc0a78eab01ee01a423f840509564a1c0ac8ead1d8216343068463032e49bc75a883704ca24820cbc06b029e3aac0348159255e48d42c6833f1d6e118c1f4883924de1f24410883703ce0f2c048819723cd0146028921e8357141423f932c830712ac0a78eab18563af428280490112254c90f81351d66036406d8eb9003e008441d926f059a11fc128887d10b2294432a918a82533aec166814f1d56141407b81291d5e46c432d8ead12b61f7c94088250ffa1b5c17d88cb10021a5c14c8eb71d6248c41d8833a825312ac09487fd24de04d6282808912a6487c06c8eb9003e11fc20282510caa1192094c14f1d5612bc46583e307de3adc75a835b2661014e75d80db1d5e014c75681351d8646ac4b48dce80a70b2403580f70a02036c03491b11d86147c75e8ec1012a102c02981832532220441b92390f0249bc23191ff067e04a490c8dce830701a40e481d31d563a9c0a780851b9e0a4c41d883d24721e240688128826b0b24177851f1d7a3b04029809501ee140407281351b9e00fc2fe879702af0724755412f9d86147c75e8ec100a6102c04a81f900d603dc2808069047208241088ead1d62) (q (ReplayFast.packedGroup 6 0x4c01c8eaf059201246e7826125ca01940498f65244e20dc32a887d24fe031475c84110192404c4a78ebd221e3b0a064c0491b9e004c01c8eaf04c2023c75f927f018a3ae4021848d1d75031602084851141023e37f80431d76146403980491b9e004c01c8eaf04c2031483091051d62023c424928100f6478a047c0c900863aec28c80d30caa11d4201808f1d7a3b0c03980c520c24414758869b00a612e426992f50e0a3b040e491971d55034e0478ebd1d86010c75d851900e6031483091051d621a6c01c8eaf00a6004c16480491b9e098479640c5811e3af404a80431d7614640298073002600e475782c90092373c13092e5018a3d940678180818b004c01c8eaf05924b940478ebd0092373c0328ec30e061fe40218ebb04c2032432a84790b423a9c0b280c51d55033e029801300723abc16480491b9e0984972806923aa0cfc07c40c9808603da047c0431d7612540218ebb011e106428c91c30ec1023e0218ebb083214640298073002600e475792e5220a3ac424a926d2026195492f85a1010b0214753405380863aec03992ab1d863b04283850d1d7e3af4249925d0dd2404a021c0690086033c029404380d2010c19f9201010a023a03dc33f00d20534900404380723abc0218ebf015a01246e7801304c20b2412387df104a1bfc03d408f80d2014e0298177011d02b632d92f2811f03d40218ebf002600e475782c925ca034c979405380863afc979801300723abc75382c925ca144c94180d28087114c00980391d5e0b240248dcf04c24b948d580530906141476180431d62026c17380e700de3a9c04288d300cf019441b879725ee4a0400281510481010e01c8eaf0092373c009826123563b0c229805300863adc1768067010a3a9c968809912ad02160e98ec080cf00e475781ff012614140248dcf0906004c164826125ca0194034883725ee4a042c6824102a24332021c0391d5e07fc04985050092373c241801305920984972806500d2010c41b92f7250216340e68240808714140248dcf0906004c01c8eaf0592098403481d11d4e010c12087df249e1e044f1800702b2163488b404383a202b201cc01325ca01246e78067058a0bac1718ec31d6203b475f8509010a3aec24180431d5a1fcc01c86550db500e60248dcf00264b9403382c505d63b0c1718eb105d23adc0768ebf010a3aec24180431d5a0bbc01c8093025e1aac75c8041011e09ac75a87510d2a1b24386408f8092373c241850925ca0322042c03901da3afc03382e31d620bac76180e500264b940248dcf149619d475c9013032e3af201cc06705d63b0c00980ed1d7e0b8c758809305d23adc16292e50092373c23e80431d5a021401c84971d7500e623e850925ca01246e780390caa1aac04780c9826a1e5c3c3919b0ffe12ba047c0491b9e010424f8eb88073023c01c40858092373c00992e500ce0b8c758847d00863ab410480dd00e201a41358eb5092e3aec064810b0ce60212064ceb90092373c009826b1d6a4b9403382eb05c63ac4174847d00863ab40768ebf080a032435583630eb503260248dcf00ca01a432a8669114e0324937811b1d4d03b625280ec81ef125475d4043807e099c03f87870ffe010a076c06705c63ac41758ec3002601246e780ed1d7619d48db93a92026107475e86bf0d3603dc35590350d5a0dac8fd40f79d620bbc0248dcf1d5a0aec13380fa81db019c1718eb101260ba475b82eb1d860b1400992e50092373c032851301ee03b475e8fc90826137c34b89f30896461402f92991d5a4aec0fe40ed80ce0b8c75882eb1d8603dc0768513002604bc3d18eac825f19443558695024f0c6c1cd8336821701c40248dcf00d2099c1358ead1d6a08243558363010903de0248dcf1d721204076806705c63ac400982ef01ee1aac9218eac81ef01246e78eb90902010403382eb1d86144c1718eb101260ba475b82c501ca004c0848eab01ee09ac75a87510c3205e42a740f7a5ca01246e7879723361e3c59440ed80ce0bac761851305c63ac404982e91d6e0b1406e807100264b940248dcf0caa19cc334824d049603dc75e810b1d720104202848101da1282085c40d1f9103de76185131d62024c17780491b9e12b434d840b0d7e03b458a8b4909023ae407b8ead057603ee14d8afc81ef4b940248dcf00ca01a402f865121be021411b831d1d6a0a6459283e5079248aa076c6550a264b940248dcf00ca01a4133826b1d5a3ad40428eb90902119493780c9106e07447534085865a437a033c07100264b940248dcf00ca019c75f925d1d7a02540768ebb010a142c133826b0dfe3ab475a8ec323d2494c3d88361059a195475b8ea703a220dc93788b71d8103b60338ebf00e21464073802f0cea12549d440859d82019c75f801300d21bfc7618085059a4b940248dcf00ca1c0c3fc806902160316166927d24f5021609681d32401019e00980491b9e021475d850500ce19543378ec3059a023c01c82671d5a1fcc36d4039a5ca01246e781350072001c020803f114e3ae4756883b0ca208243ff92cb046d023e28280491b9e120c97287810f1220cc42e853480cf021475d801305de01246e791e91d5a00fc13381350f0e1ffc8e68251025e23aa021c2c700cd004e759801300863abc16e80858cea049a021d2ed1d7e3acc009807301da) (ReplayFast.packedGroup 6 0x12622080ee80873d04462403f86360cd47ae822f02aa00da00ac0150e5e1cc439587b30eb630ec1eb876519b90056373801480730c6c462839915260fec1bb805b24ad008e1178f86802b1cb43988c4b0ed21d94676401380263d2c806816f1c29004e0098dfb02d23e5a009c16302c23a0a008c30907f5003e21c84450b12418a006c6d10ca5002e212813a800f05147c78f86800b08bc0a2833a8003001c75380491b9e14cc0008013021a14bc7594001800200540214001800a3abc00080071d4e004c06c80491b9e05a40b28eb51d560d6c92987a6800b001c75380051d5a07ec005800f0f02493c12083451d6a000400980e90092373c032816500f63aac44083f50019003e0028ead03f601246e7803f001600040038ea7002603a406d807f02d2059423e8eb51d56115408680c5026a3acc75c8ebb001e18e420891d10b1a166c32a91bd12ce447451e40058016001c753801301ae01246e7806902ca3aac22a80110f02031475c80052472008c04980951d6245c475e40238026001c75380e912263b02002c00b0026001c75380491b9e0594755845500221e040628eb900be001400081691d6a0fd4120833f266100160248dcf018a3ae400980d701aa01a40fc8005006e04d42088eba802300040248dcf000e3a9c0b48eb502ca3aac1fa800b002603a40328069249e0034440807b039609048f18ea903f23ac48bd909b035a0abc3aa400d812602440068eb11d5213c4120400f800e0212005c0071d4e004c0248dcf04c2014a000c0071d4e004c0248dcf00a600040248dcf0016099c13080231d5a0824757400b802603a40248dcf00ca001c7538eb703a2002c41b928124b622043c0800101b6003c75c80391d5e0d248ea812b00ce010c32a8077002204d44838ebb0b1a499201cc001000e3a9c75b81d10092373c032801301d2002c4408781001e3ae406c806924063aac3d880391d59002e0008eb7000e3a9c00980d901ae01a40498095001a3ac475e800b1d5a082c43c8eb90046003c3c0924f00ce1ec4757406786920902011c01301b201246e78261049e3aba007c0130092373c03480c508aa0752005c001000e3a9c75b80491b9e099c0058eaf0692245a005d2910003001c7538eb7002601246e780011d5e003c0118eb9251601a40498eb10422025475e801301ae21e4756800b067e001c75380db0092148c0338eb3022600e43c087a1120e163431c8ebb148e3b0201cc01301b600e2033c0071d4e48cc0094023800e3a9c00980491b9e008c029d20b1d65008e00780911d52025475e80931d62001c75380130092373c94580231066084400980d924c24b1c02940238092373c242801301b61e0442a80c504d6498475a86690e8e0d5c3948a510baa134c20f400f800e3a9c0e8801301d203640248dcf00ca220441b878124de010c00780231d663ae406282671d5a252c8f480539d7619540d54043800e3a9c06580128047001c75381d10092373c032801301d222043c080db01ae03540348523001e3acc08981691d6a0d5c1b180231d5a00e68e58a4b1d75008e10490de801f004c02481151b9d000619f80071d4e3adc0e8801301d2036c0248dcf02ca3aac22a810d1d66098400780231d7218e475d848300ce0004006938513c5008e02080c5090a1e5c3c0800d249e0902007c00704721d2418d837e800f004c07480491b9e019403481c30b1a001c088810d1d7e3aac00788330046480c0b881091d6a3abc1ae85a11d6e3aec0e382d509061972011c013000e044475f80158a0e3b02007c8550026001c0868eab02223afc0e180491b9e168475d8ec109062332003c1c300463acc01c8eaf059201246e782610386163400387811066493c0078043015a090c00a84668087070c2c680070f0220cc0078eb300723abc16480491b9e098492780691d7e1414231801501a20902007c0070f023acc01c8eaf0592070c2c680491b9e120c75f80ad001e3b02003c069255e3acc01c8eaf0386163419f8ec1059201246e782610026144402181c91d5611542fc81350256001c88b87de8087004c07480491b9e019404580ad1d7e120c02140399d66070c2c6801301d201246e7806500d24abc1b683611d6e3ad4165826b036a3aec01c878102123b047558511025a11542fc8043a5ee000409a40399d66206c03492af06c23ad41b68eb707ca0b2c19f8ec1025a0f3a007c5111066004c07480491b9e0194234846b0906003c22a81571101004e00980850386004c04280430047168475d4013811e3afc02980431d7601cc00980391d5e0b240248dcf04c24b9403480d31d62008c75c8041090a03143cb8781012a00349278ebd0482147419f910501fd008e0698eb10136023c75f805300863aec039801300723abc16480491b9e098497280650822032441b80951d7a147488280e71d6e0b9c067865501fa008c23e87e8819f010c75d80951d7a14748e840c981a63ac404d808f1d7e010c75d8073002603240678475220a039c2398eb705ce03f2067c0c900a6010c75d80491b9e004c01c8eaf04c24b94290851d1d863af404a80ed08ee1954067919d1d6d03b600980391d5e0b2497280491b9e019402980431d76147475e80950f3a209413085211d8648a414c80e501a63ac436c86970b36167c8a840d3811e3afc02980431d76)))) (q (q (ReplayFast.packedGroup 6 0x60e34786930652035c01483e9096207dc4c181e503063cd437c83e50b5a3d3c1f583851cd10fae4eb89e721250fa606b85b71e6a1be41f385b9260607c21f3c02500324c0c0a343e58e721a4c2df80fd1452433a1e9c25f1c8d0f3e037806d079b3d2470783cb82ce38e2194c3cd06521a2c4e443758e862682194c3cb06ea0ca407091bb26fe0cd41f090108797006401383cd0d2208dc366821b07961d541e789b500d225721e7c3cd0d2227141e590771116219c1e789b90bd225721e7c3cd0d2227141e587631d2e12c42d789ba86eb0f3c4b8832900de01c41ba875713410f3e37089cb0c461b541e683290032009c48e823d0cc21a4438086f912fa22444e28985046d0f361e58537079a0f3c19489a0879f1d0c1e58537079b25c41c5891c87970f3c29b89cf123a0e2470e897086530e0429b868b13920f344dd873307a612c419485b5139e26e43a688bd10c20f2c05488ec87a70e0429b8763079f1a4c4e743cd870214dc34985af12ba273a108c62504210f2e1c085370b6a26e42f68069126a26d474b89c486531a4c29b428d83120a3478e832906310a363938355051a0ef21e2c7371a590efe02f808285cf1adc35e82e721e10ece17282c4874f036c05f43a5a55e13ea1d1c8a522360ad21c8cdbf04f6327a1c3c09901cd0dce3fb82a2837306e4195819486df12cc7bd436da302162a1b5d03515090d8e1b1836b19ce0e2c597436b870e0e0c5b74363961631141c88c0886c341b449843598aae33421abc72906ab15a42b3803686930d2462e8b11072230321a4c349170a0e0c67f434987160e1c59a4115814a045476a84db20450ca62638328868f153438641c5a272386c0e28e0085030a2c140424d849a186a191c3b314a50c1e57c876315fd004e19b832124264abc19e83072622004a183cf97201a057c84c407f85e6088403f42ff885a3bec7a942fb8aae0be60bd808085eb036c0f8411b82361a12175c17b242a183c80742e383ba1f02170c6e11e690b7e169927705350b763b38ca485b71d9c69742d98eca319a04fc09f09f90b5e311866085ab0f0c16a41318e4a1c8c0aa813085ab05ec2aa85cf07590b4e1e183ac85a3294c8f9818c859f1d0407e42cd94b2162a11cc23919ee076c56e42cb9202175a164c52b05f241aa163c6e10f650b16390872725d10b060c685dc85771c843ac4213a6da084a14fc421053d0a862608656853b1d0c802429b8706210a05ac63d01690a4e369920c85071b2c1e2427d861237aa139c6c1203109c636690c484cf17ac48241b18bc63942065c1b1019509863a0938e84bb17b446742598d82428212bc6cd21b503c607887da849f0f64527424d8bc23e02125c51305e909263608e36848f104420d858a848b016c90842438e3e1842120ced122a5074630f81d0847307740f28aa6844b179c4c9421f8d9a3a7a10ac3850786079a109cf5b0655084630f86270ed507fe39a913c83a307448f041fd847a09c20fcc311115d079e1898f6e83c71d0c7e0832307b637a20efc61f0cc1075630f842d03a23a5a0e9c5eb1e6d07469538864839f187c32f41cd8ab63e3c9a641cb9bba39ea0e3c0e70de2071c3a99308838f176c2eb80090e3e1c8c7e78dfd0ec242b435f41c38e8642ea0dac73b22821ca20d6c5c10a92170a0d5c23120c9065e30c926a830701748964047808e0a747654179847a05c60a8835282af06247cd404582f20112094c37906f60ba409440458ea20112096c12d04aa0ba49034045866a2e3c5788157176e0e24429873b0d1e2ef42d88bbb0d121c9c5268e490e0e1d54022817082af2e3c8dd8b9b0626055c5da81330aa61cdc3478689177a2efc30f89a4830342147f681651cb105f63bf812e82f30e6c9bf415782ae2e941cf88c5066a16b45c78f330af61c845db8151171e1a245788bbf149a385a0abc5b702ad05de0bd81db0786485441183ac82e31d9c5d2416f8afe1d520b1cba502af1d9c5dd414d83ea05b2040c4b31f761a7a022c39f0b5a2ed40228bb90bce179453f8bb3027210b42ba886511123d4c30f814c808b2ed42aa863d0ea6055c53f85f31766111c2168f2b0c8a3ebc272821b100a219419e88c5066a46ec4449089036e06cc5c7872706223d4c1e090cb1e3e424c387834f223e01140f1808082af1d8c5e1873b0b5a07745da87c11f9e2e6a01cc3d7007105363448bbe82770c6c2b140cd8d86033209ac313115d04be30f87330e3504360868a80825b19bc626412b8e7e1bd43ac41259d1e135c7464115814a405a085c10b022a2d4a023c09f053a3f741508ff6807700ec02280471c99046e89f84728063007c0188146822b48dc08584271689044602e84a28217103c91b41098202030207fc4ff0bca13440d340fda5b21d7207dc517099103e624a92f481ef016c02b81be812b025449340f5824a389a076d13d112a1982074c6a125520eaa069c6cd1de1034673782310019033e090818e8197040402a80bc819308f478340c58462003e3a9800f1f8a0cea056c6c51e09024e39f87390d2902462619354811f1b2c37084c32611022e045808f1c6a0974841408f84ce0964718408ba0fa38bc1309078810b00c400e823680ff201c320407b8d8e0a2c1604077a26e1d52034c6cb230d008e0a0802280cf1b843ad40658dca0faa029d08d0675) (ReplayFast.packedGroup 6 0x1d620ebc5e102d5072e00c8340839337e474b4183898a071a03bcfcf0e3e0f543af89431d46062c2f085d700ee1b2c422416b8b861d0483583650a55049639c80fc81e71bbc46b40e38d96468a070c0190282427206bd0a302b1022e0928de080e7120488540718d9e461a037c553026901b6207833a80c7050c437872709e901069a8832a807b0c4c11d83c7069d00a609c82fe804b04e479e4019803200f41c0808b12de1a4c012893f071a2452012c03d0702022c00c869312de00941c48996804b0e5401e4019804a00f4031807109621494305860f00820e0406b807300da00a400c85bf0d1e028c874844b07f207cc71f8eff004f12048534025811600f4038838100e601bc0128019004e16b439d85a70e4e1a3c19b8335028e08dc05cc79103662952038c06309621d8c045803d070225bc038899680c7010401e80b900c60e3407040638b6201a43478389124a00a400c844b126e10a403140e1817201c401e4063867e0e244d480628173010401e8381011603844b789970b6225fc344868f0b6e02e2070c03d0702022c4b78395122902e61c2898c80e30e2449f4063870201cc037806d079e18647fc4041807a0e04045804112de25cc1c5891e808300f44f8891f071238744b9403d8082060c3b184b100c601c401e806913a60c3c4b989db01c6038406b806f0052006401381510b8617a483889350f224d4471089751ec608dc05f8291022a4a3c023407180c601040c187630962152434580710b6a1e14079872f0d221d3445e888510c202e40b58a1b1252287c83b821b03924a944a841c98116009c13e87fb23ca4b220b5c08b241e074c3e788f31d2e05aa05cc861110a28fc509892f147247847b880a9254a10944fe88ff01722562079c5b50a92283c5188a270e5a1a4424f874d145e24b445e888510c23dc495289bf13f2255405c88fa80e301040c1876300e212c4012808b03da00640a380270d2218543c88755046e1be415d833a80e301040c187630b6a12c2031c04103061d8c25885af0082060c3b184b1007a022c46e893310a24de43d985a913d6277c4ce83c107ae1b5437089d70e5a15544b989ed0626188c07487790e3609ec42f877f129226fc89e80b111c1010601e8071053a01042d885b30962149430581d711ba018c79a40418d260102031c6ff12e627ac81390808083072c4eb803d13b6154c46c829d011601cc038806f00da018c01280191c3a25cc0a887371fda402470685bf058204cc0a383e720ea07b47508e4b10be3f441e09007100621ac10080f3080a01047b78597062a14440e484f904764912160c03d011601bc2dc8f4303da04e4478429d873e022a0e5c693007a16dc2d689db096214942fb89df0bc61d54071802912ea06c20c1c08b01c603840148025004e1f1c0e58a61065216d42d58a330e660f940c1829d126a1d543c893510aa21c642ab8a5b12ea25ac1488a651486101c2ee82c1135e05d40a1827b075e162c7d0881287cb187c4c7429d8f8e0ca42da81cb14c216ac519873301160384038806f004e060c3c8935112d60a445328407135e09ec1f2829d132e05444c88fea87cb060c3aa86cb14164d44532802901c625d439081b107c9101e18e8cc486531f1c194898e87cb28cc2588a430eb217dc36a85cc86530f941948a23039629842168a0b0d9624fc7a784b10116035c038918f1526243c0f989970272077411e8f6087cb0ca451187c70d22296c216806914150ca60e58a610f8e0ca443288890d22295c52d4329944647842728a331266290a187c5bb0115060e51984b1011600942f885e3121e063c5218ea30ed217dc2ab89af11d2265a045c32903060e043a8808b0eca072e34587c68117060c3a8832901160c3c0ed81e5096202c40e5430f8116060c3a884070d2a0e8419487650ece1e4425885b5016217844ff8a23121e290c3e089ae82d727d44fc80a911e905962f18f988117009c203818307ca1d44038806d003208dc06b80e1061e059404581f103ee18549a883a1063641940d487550df23e6c08c893082cb035c07083e5061e060c3a884070d2a0ca4037806d004a00640ed81e5096216d40b288e5028e0bcc0b541658652079425881830ea2101c34a85b50032009c11b80d701c20c3c2f6935120ca01a41488133017e05944b08951129a0bfc30f896482cb01bc036804702ca375a203c1830ea20e0401e83290d22101a209d2a306a5103e393858a880f1d944f843e587ca24fc3498183070242021f4c61f05f50dd6252870c83971d94487418386521d940e5818306520dd41f443eb90ca187c95341cb86521d940e54317863a03f20ebc07300e201bc1218f748397060c18b8183080e288c0eb85b902660fac2d78a3320ea219444480250032051c2f681cb043601a49a88935141629942538a5a8397075c0c1832901c201bc036937f2376265c1f089af0786072a0ebc3eb0306035c0fb83e503ae16bc51941d78306101c1f28a23081e04cc0eb815106ea265a0ebc1d702e641ec3d5440fa19e484c206c33708171c8407e440787d6060c2da831687f3050c27a83ef8e4e0cda1f5c32903060fac87743ed9e9239f21f5c37506521d940c1832907d3265c1c1893e87cb1d9419441839c3a060a1c2c45f12e62624039806f00da00a400c844d12f610ac74581692029)) (q (ReplayFast.packedGroup 6 0x2eec20f8d3d1686118c3448d3a838f006439c86991365020604086cb241a00e2072c8dd0591024600c86cb0dc23b84261809101ca02b41438e2b2412071a056c6cb0dc2130c04880ad04321c74074c2e500cd020601c80e91a460f1c040840481d3171c07480810071067e0cf86310fd21a1223dc5e70f21107e2f39350830700642f386990f9e1d54384854d0a7a446c94b40e981d2114a072c01901ca036c0c144198dc24cd43ac871f0e3a1d0c2ec90ad04e503a607480390bc223742e182c98e820b22074c4530832041c01c869911ba414c058841f01d2110600c87431365107e00c86991fa903a620f80e9196232d40ea8cbc81d31d946968c231a92154c1e180e8883f2e943b28bc2883300e422982018dc21d6410093350e3e1d0c13990ad1a990fc62b087691e6a1ce42f3818720821d5495786a91d2a169a004c0090bb50e767958cbe81d3188413d80e886870a4c5dd433f9ee23ef2083c039020e0b062f280ba820f041c39c82c1271e31c463c844718de10b400c87391632267c1cf87690eba448c3448bf3061a31ec11e8f5522c243dc0a790fd04d6396a160cc79020e00e41608c6f18ca31c423680190e724e3c2a19129011e074c2d88c7d18e61a9c2a9908b01c50b066328c7108da3cd437085b118fa2eac63942678032179439c912904ce3bdc25f8fef06861f3c004410780720cfc63f82c10103178446e876902d500e604083e50e720fc47c680ed0d12041c01c8d191a3a2cf45568c171a3e05ec11e84950aa229341c48191073e413201cc10701020f9401c83f0820f041c63840ed873a0f5c3d6878e80731ce4365839f231e01a420c80ed07ae004401c40ed80321a2439c86cb011a1d741e0841f18362d0469983130e6a187c22085531a4a09841d191f10a8e0e2438686d501d9110630f86cb231e2ac43bc885f136d107e34480690d96463c20f8d3b05c62ada20fc55500d21b2c8c7861f088211ec0bd841f05c63072249c995142e4a9223dc61f0d96463c5458735026a20141c4913c888329bc582817b083f0c4c39a841e820f0f941f8808118f231d43448c7b0c3e155439c8b19073e1da43ae8bf322c21cd40838b9b254a220c445877910ce0c44468920e820f00644cf875d07b21da45f98309070a29547ef810721b20e249258e4887e30f94040844118e234746598427167a3e3455686891a3e1ce42f58791176a076c1c782f3254a118c4468d21104e019c1e083f088cf187c249444188ce11041f2846f08f60b6c1f384a719720b8c54e44a7893215541cd83c5024e4dfc43288690266086c44487c5253e270c250c2e11a79126e3b38b4289331d9c559447b8d120b6c2aa83e708f632f46018b29092b187c1898735047a407431b447b88f6123e3b38d3a88f7155430f848f02f611ec249c3130e6a124640c82d2891f29bc54583130e6a4a8c14d448d82f60b7a16dc2db196d121e601847b8ece3072237cc6508db1d9c63b445b88b61c32235c20b04e511a63908725063e019c40f827288cf3e34040438580320bdc18486cb0dc21c343aa85470a72138488d83850d6d119631189a288b71b9c34a4455852e40dc172875a88a7114c66087671a7d114e3b2876319711106034808088531c3437093350eb21d0c88a433f867e31fa20fc89f10260eb220dc17b137e3c6c1d644199a622ad41718d3886e70dcc94f43e7884232ea1e2c45b024d03a618983ab01d2204c36a889f0f660f121a7c743007102061f2873901020b841f38d131a1631bc6838d0f069e196460a434f8aaa0d3c20d862104ba1cd420c86d5240e0f0420f43e787ca02041708ff107ce34646388d210ed200642598739167a276460b84290aa2155c68b8261074603641c4892308aa08f41cf9100885312cc12e845487cf0f9404082e11fe21ce422384530cb2006421484411a6a188439c8b4113c210b460d86891a660f9c11e8a570aa2154c4418a4d1a4a223c88482610746198406c869b25d243b2220c42d06522d242208c21073a0f5c008864504422f02220c55507ce1102229cd3118f2350c2aa84b311ba1da46a08c1f04bb188c229408187ca02046858c6f1a0e09746584463a54a0884179837386e622321a7c6891a2109761a780191e6a275412e912b15550d3e3b38d0c81030f941a78d191a3a0b846908c71196602042ab8d1708bb1d9c2d88d1a88ab1a2468f4081803218844ec8f350daa02040bd8767155a097468d445386261cd444f889b2041109e3b38d1a869f0f9421382e1069e32dc69a8f2b0aa634943b385b11a5d0d3e2168329069e11063448d46885331d41948c7c884f1a2463c8cbb1a6215546a082e11a86188c79a801913d21b54040817b156a1d9c12e8d3888431d9c69c441f8c42227c40984190d360eaa20ec381066d106e18987691829106644f87791136220c82d929f04ea09ec10d827d1765103e3b18d0c880b1d8c68d43e78c3e0c4c39a917287cb237434a43cf8c4212cc2aa842d06de3a5c4568865075238a215cc4b305710f1e691876519650e1638e8066869f295c445886709c90d063a08314867f1d94632430f861e1ca2194c42d0966407415c4315896610b441582b8834b02ac0d2430f8e3e4dac20f42c18ec631da15dc7330c3e206214ecd2310da351211dc01906aa2e5c01b42018bc21c8c38e85d70d5e) (q (ReplayFast.packedGroup 6 0x13d408d81c100b20adc0da411b89ea17c47d681e9039206fc39c8f3509563fbc37886f5023647b490241c983d21d54960827907ea0cf20c2c195037d046e0d8819481af17c482087b30a3e2422060c0d706fd00e639187270235008e01c80231fea03020b1c03106750526186807e818300e406080228207063c06780851f0d03061ea80df0d2902d613083a281030f547f48fc300ff129c3af4023804632cc21380810046347403f8038813f040c060407f816a2ab439c938f179a32cc4ec8069167a039c68382e11a42188403f8bb50f22178468c81e30966027c60b407f815601fa04fc739271e276436682a90d120d1c68f86d5029102061e38023804632ec04f836d0072020454e813902c602ec34485e5197a32dc9078865111241dc10d87512375058e011836d0072027c65d8b2901022a7409c8cb102c62e94110818509ba32fa0c2ccb1085a0b1c65a81c911c5058e0118cb10072027c65d836d0102114c65a81d7080902061098163010228220b1ccb1196e0ca41708cbe81031b04112402380720db439c8bcd013e399c01180bb0d121794040826101ce06140b187671a722d0c69d8d2f04420bcc95285551116223443387e7078a09b460e41858a8e1b2c733831d055202dc38682c30502242c11784a3034d0206011836d007202ec2f28689013e0c7413c83c107b610843b38b431a7634bc6938c1d0aaa12841c1823d0e2a20140a8834c80470db401c809f0ece34e45a18d0d0dfa08640118453058e2acc0b18d3d015608840c240239a1a2d0c4b180811a5e008c828816288a70984733831d0e721b343c882a90d1217d416385610f6609e474e8e8723da240493c83b5057a08ac31d913f1ecd02060408d0c86db027c229401980320db21c3c019070d0d5e00c835686ab00641aa436b80320daa122c0190489031600c80c480a7006402940d18032034201fc019007d03d600c80f48977006447e42278032089a25cc0191e31003e00c800e80cb006403243a380320e8a25bc01921bd12c600c8fde877700641dd44af803239ba255c0191ded029e00c80a68953006462f44a78032229222ec0191ce104ee00c813a875300644d9439d803242321b4c01920d10d0e00c8a04864b0064831430f80320c92172c0191ea908fe00c823e8553006471542a780321a9a14fc01923e10a7600c9190851b00648c940e78032039a01bc019006d09d600c918084871b541e082b483af1b8427b81c78e3a1d62072c5d326a9027e07285b1013e32d42a98cbb01ca00e405a8a9d027215c44328889038e17ac8cf8689174a290465e41c7813e00e465d80e5016a2a7409c8cb50aa615c44328889196210b452b86891979027e04f803901ca071c2d880690d12075c6958aaf1a12187c09c81db085a18fc44587c310ce06842b981750aa215546a68d2483af1a24034824303ad078e1cd81e28487154c18e8f351d3a1b5437082431676344460a8d130c3e1c54133c8910cc1090e216813903b647844328869111222743e281a102ea0ef413a905b14ae351a0ebcaab03aa2ada04fc03901ca071c55a8b45071e04e40ed809f0b6234a20a4c6610d3e2264448409fa0ea21a43d781730292054404f8c1e838f02d400c89e90e7226ca072c03901ca32ec05a8a9d00d232c421681390aea219444488dd14ae32f20c2c2f30c420aa20c1c3db26f103967c8803900d202d43b28d15053a2aec09c85c30f66237474e86d50dc2075c6a48d37096615544de91470ae502d62f680b126a202d204fc31d0e720f6c81240819a7a0ca469740238032008c733831d0e721b1c1458f1d051a06140e5830f0d7900e601c80810306027c0728739271e158416388dd0ed212a416485df0bca041e74a84cb0b4e00cc95740e5820e03920dac39f080103960c180390102027c2df86991e6a1b8407241078bc216fa072c739271e099c46e84a907e1027e040809f1966117404f8cb3007203942f0842681cb027c6598183010200e40728243084d03966598201084d027e0c1803901021ce49c7809f0bca03942b082c70f6609e446e84a90bbe0a7c74a84cb036a169c019836881cb00e404f85e1038e041c04082e106860ea401c81070102071c04f85e10bca0b841ce8342813f060c01c80e5038e041c0c1803901020b941218343094e1a241d485530d961d9c65f8b29197a1884481842505262e9413d8221254a220c44688970fee1a9415384ad013d129e01c81070102060c0e382e50486129c1a1439d8aa61d9c1ce8cb0868732e469e82190d1234ec5a184630685086634482188487006439c938f225223742548d4d07e2159c2b486cb0a86074c09281590d4e1d4427f824324ce1132254c18d0ad20b421f8cd4d2002176a172c1c7030600e4040820101221a2410c82e507531d9c65a42e58f22058c3b38cb1165232f474b8df9254908666938d0d0dfa34ec0e48a56838f041c0c18081007232ec2108ab519763cd410085b111ba1b546a18d291a82154c311873303b604e42b8886510be21a444e87790f8a06841d486a0830700e40408219030632cc0e38426843300e4040821903073e341f881830b7d08660408039020e071c1f382e51f1a071c10c85e70e72129c2b087b3208209e446e81251202118429544a78ece32c465a8405975632fa172c41f007108662f387911972) (ReplayFast.packedGroup 6 0x1ecc98182ed0df612ea068c301087e121c075400d8446034400687250009142e28581db1d0a33ca27cc3b1140d01263938048897b1a6427c44278d96109a1b4c36904e90ece39084bc84eb22fc13a40e38a86038a1d8c741225d02561d883b280d701ac04a450d86363b32057c6c7015d031605080c481a3028406843bb9fd20eea22ec45d09c1142e55181e515b1142602e8e768a0f3ccc892815a86d322fc1b442b1a0760ac225ec727097a3532227c05d089d089639f82248a0b00148244433887a10cc11184e7064a160411f400b80160fe2113c5530626280a112c2270449140e733831d219e04fc14045018aae04d2024c31f021201241ce44ff82a235e21acc359199d13f69078d9689f708b40b142758286018c27a823504e913e609588d70dee12ea159c2b3211d13de01984ca85871cc43968c5880df188c03740b3845e02cc16143a38c462b82172c391074507a613080b503d20b92279c0ab02f63baa0cccf510332376c81644f18c4612cc1e244ef8416058a276c75d271e12a625482e4898b1cb42624323864640ec19b44e7887a10cc1ce41878ac2061c7b344e1866a0cf40a0839c89af038419d44d58742433a268c335066e02146ae4163863e058a263c76522e90f1618983c4898b1cbc3988c4089871d8c6e144c18ec62b6a040c30901010b2e2f0871d059509d61168274897f1b4c27744bd86461d7225cc439063e0422255cbaf19fa09ec63444a38ec6314214ec5650539128600c849b8bd21712210c64b08410b2e39182cb0eb112663b284958ec62eb2249c6f10991049e3a183db1f7e498409341238246051a053c0a72205070602b805b03810d7e1af89010f650f7e1ef86ed1261123e09091dc890f18b4317810888db188c17d44678ec629da210c5790e510fde14e862d02750f9e8f6812287270e541c98b3485c300d4010823685b7367c83a8d8a853f15642d34279918a010c11b425d823e0dea112c2750e5106ee0f481ba84331d8c59041738a76152c073416f80aa095a0a7c5670ad2132c0c685da824f0c6c1bf8fcd09d9047e18d835d02b2047c19b4109828a042208dc1210325042609f803681db047c1bd40a58242051a011c3e5014a03b41f280a51fea008a081c313008b09ec1d14023824e0294046810307ca1ce4011839f0b5a1d74051815d22c205bc918811b271e073414f82e5067a053c08480451bae011c0b98219044a392411089dd04d642ca112c151167d086658281691c9105ce5a28c1f0712392208dc12707ca008c05280a3073e05bc08185b70e721d748b086890b5a05747f883f7044a261c3aa85850b060cdc18882790236097410c833d0106014402b8172859b17dc474417387820e240ee816d1166471430b8173037e342210ccc6f18e631f463a821909661cdc3108557273d097612e8c768237307408d8b8e84f32c645a18b0516820d1c59f422598f2307c6988d39068e34a20b7c46926a2161419b4127814a040c1f280230d9a41c4051879106120e7c52a85851166471430b833d02021fec11582bf0dc240da081c0a5004617c410f935102060b341954103804602941f28f8d0205046e5f98c1b18323054610822525c623e476e4103873e050c1fc8579023502961f28127014a0f6c13c40a58046049c1f280a50b6e0db42f187911c4a156c39c8bcd063a001c0e689230e520cec0fa82230b5a3ccc022822707ce040c5948cb91fc62a7411081dd1f95040e2108498814b0f9401185ad08da049c1f2873900460c74051815d05b60db408183bd07ce3f6c1708ff123ba3e6c82b8f87003e453c0b7804501861a2438283f708ce2ca47f18cb1044202947f3446d87ca008c2d6846c88df44fc8de446d87ca1ce40938bcd00461a2412a87910bde1fbc7f885e9043e05741fb8467196e32f45948c03197e3f8c658823d09663fca233c1f508431d9c69d8b431a4e307411e81510edd0fde1fb8ab0824f008c1f2873908ce10842ad8127039a0e6c18d85ad1e621a2409f8159025110861f2802308ce0b6c210812717fe16b434482e108da319465a8cb7197a2ca465c8ba509262a72236c46d09361d9c5dd8d3b08c634f2233c12507c9108665d842105b70f942db802284bb343469d8d2f183a349c69e84b30aae0972093c02307ca12840698453043e1e442f7846f05b6161409342db8d120b8416d8ff109461ce40bd848f08ce156452681f5090e39fc16f823d196232fc65c84b303ba421a233c17b08ce1254243448f891e32f224ac17b05be12542ab8cb488cf2ca45828b3f168e155c23344a389322a72250ccbb0842008c229c5e90f21109e1869208880b17dc2ab88e8859b028c1ea8fe90bd201dc9a88fd702924a5c3f5818f019e0b321fbcaab156e2a2c55c8aaf14de0f1e2598151047a3fca1e2c27b14590d360bd855706990e8e259855702f63a042e8436d843e17c4020434d9f764b8a0b9c15106263dbc7e8880510120404408877d1d9e0eb40ce8172868f05ec7e34329871a0e5458242b79106225c82d42818ab212e2136c73f044e1ca2112cc190bee306a10ccc730bee31d2109c58b00da157c2ae822f045600da0f1c73f0dde1d820ebc3f70eb906fe08a808b02d206fc0e4c1c909ae135478f41c9a296136c790408b81163d3426a84db1bc906fe791915709b2453208dc5f10eaa))))) (q (q (q (ReplayFast.packedGroup 6 0x1132295d22124460fea293c0330042051a292c0d903e509ae283831b0911097618d874706ee0c6c3a3825c84c709ac1348263216514867278e5308fe393228ec51d1cc1147e1c0848302163d2210ec21d253d147672d847f1cb9120e131807380e61214241910680e701cc888451b9bc2379c23f8de28a33395472f416982d2145c7fc43cb87963fe228bc4850902407a24ac05d00be0cf2043c3991cce021a21ac5e91e51090612084951e1e3a0a024c587086a0122192c399064a3e1c043451590a6014419e4511a44245148d3450f8e4a18cc31a850982120cda27dd16f1e6913a60a88b6e8997054462e44b99af6054461c44b596ae12cc5bb44ab84f62f5a24aca2b08fe39f2232d0750aa61cdc189846489130cd419b805b2349117633d837a88730f047728660886f30dc5b1823d1b210efe4f28231075b142419e43ab8cd242e21b8c61f05fd00263a185e11d3a1d64004851f09960fc4019818c86b31cb43978ce286a3331c2168cd28617258c16742ef8ec62fea119d0771b85014e11886d30676014c392843680a708c4050833b00a61c9411941f98e9a22f431081f90e290bb61c5833e854b41d46cd42a38fda1d7a11cd0e100da111419241eb94320d620d0c62122e5031606280a1046200347ca90e1088a0e7207fc0cf07790126024833681c710b415c406f846210ec006400b80de43fc3b2800b00de0e34398874d117a21844088aa701c631ac07f8cd9015226fc6728cef143a07ac0ba929b075903fe03780e318d60c4c59b838d0e621d3445d880301fe16a47ec835306a208f41e080df1a0103fe0378a1c81c701bc1c6800b01fe1cc43a688bd0f7e1d2c1d0831d2376433c8ee813302ea0a8c0718aa704720682151c06f071a002c07f87310e9a22f43a583a1219e46ec02d831d23ba04840a3821b1176200c4428cfd05fa1d8c320894319ee1c5c1e085a91fb20d4207fc76500160e34398874d117a21843df806f0e960e8455382a3054a336409c80a9137e15d46728cef084a279467e8f710856332c65f86cd00d21f64150854104723cec07f41fd83fa2792152c74b08a63bb2151c06f071a1cc43a688bd00162a9c430874b074246ec8678231045e33f41518cd9028e02a44df8f710242339467791b319950a8e3a583a1219e074e3668a2880171d941c6873100de1d2c1d0874b0016438c776400b801633f20b7c10d03a5002e3a688bd110a002c66c8f711f1a332a005c00b209d01be3b2806f02de0bb45448b03072a2e343b18c0b0e960e841858c0d01c61b245f8827b0d0e303c39686230e9a22f446187f510c2226442086a10daa1ecc60480a9180e0a8c177870d0d22148c601807d09110a8e13d82a3054a086c05580d118090c2e110929f1112230c3a6872d11ba303a176c76502de01bc3a583a116060e542638f8d0bda24d460281d3181a301c19f87111e5505be3b2806f05da2a243a583a10d9a05bc6068621061641c46038029230e3012185c06f22e90bb603780b1098d09be1b885a683fb12e419a410d87f222fc21c845c80df1d9403740e38d9241c40d5406f861601bc176874b074205bc0868731071a1d34461889303fa09bc45e886107561a1c3d98c4d04c201c449a85e1099a038c09c89bf1ffe15d21d5c74b021a170c185c74b074201bc176810d02de0c2c0fe426f953a29b41378687154909be311823d0cc2198c36a845f0f662a7a0d5c4fb063a46ec86781ab1f3507f63a585c7071a1d2c1d08f010e621d341d586c91186224c3f284950ec632e403e826f198e02ac3438cf50c4619840fe86d505de1c3427492851bbd09be068821b0d0e09bc11e8cf487571d8c59941ab846a02920b7c0a1046206ac4f291bb066a12e40b7434988720e72185c6c920e10bb603786c90e96043449a93030be2171a162c6910b8d06961898178821b1a4403740e3965a335c17680bd847a4402037c7310e960e8405e83490e9a22f4408806f021a038c0d28765154631a4255831307560ebc1e0817502f633ac9928d4c834b1cc43a688bd0f7e0c748dd90cf00d2477409981750eca2a8c5d781a51991043603780bd0eca04320b7d06502c605bc73b4257a4463f6c4a1410d8d9a1cc43a583490e9a22f44308aa31efa41c466a89bf19d603ae2f0879080df1d94398874b017a0d243a688bd10c220441d0810d03a6335412b8c6909560c4c1d583c101d6037c670806f19f5095e0e98cd509160c7486791dd026606249078cea83a7413c0a183bf07f10436366930301c73df405ec765017a1444398838d0e9a22f44428899253e2054212876304ae038c28a86cb0a860a0c25689bd0daa1c3408681d281c71cc41c6874d117a221494f874b07421d8c12b8815084a16a42da8023058a038c2a1828326261fa4120847f09023a0a162c0230a1e12d41108ba684af2eb41108b32817b1444398874b07420e343a688bd110a4a7c10d9065066a46ec18f825700aa39dc16284bf01790b1636680d906160b1415e45118eca1cc43a583a1071a1d3428888bd110a4a7c10d904f1f1a145628a822117520cfc5d34515965a0cfc59545118e961cc43a688bd110a4a7c10d909520ca122c18f8257036e1e42287cb2b096a2ca2243cb91241e2e4a21fd1ed1d0d0f9e1f38146860332a419f8c8485db330c2598cd081d709844e38f7d26f2) (ReplayFast.packedGroup 6 0x7600780010c920cb47f2803a80030e7c2e3803b073e1a543a2800f065a021c0008a59229e12da000c03b0ab20e64007839f07fe488c34a80f906660cb42c681650b161d4c53189470cca199c063801d00ae08bc91a818f23b6008c00080d900fa119c53e40d9838a03640828e5b1cbe376428c844c820b04140af8e351c7638f4720824b1c6504167088e0b1c2638641258e08818f15642c587530d2a1994386874523720ffc11b8203057e0f5486140018a5a374c2408ee70002031c0cd8f5881f30b1c01d40df9f563e7c7ce40d99be200046f78dff1bea37dc289866b107a27da063cf6909023daa007c00f00c201c4030800f00761b2406c833b0e4e1c8439283211dd224d4329870d0c2a031c1ff92350b4d036636485a9215e194c391871d0c5a3ba449a870d0c2a05fc1ff92b70b4d01861cf83e4801f0e7c2e380a3010e0e7c06f833b0e4e1c842e3800f00c247140cb80d90b0609da06cc58b0ea6116a030c39f01be021c2e38061001f003c11c406180c2037c1cf85c70676160c06c875480c30e7c2e380df06761c9c2c5875307320ffc1909235063e1c94390803b0d2a045c03080f90e1a19b414f40f9872e041407c411786760c8491a83250e4211c414f40df810e0e7c01d832f0b8e4b4c0a2811704460a0434a40598d92194a024c695126a162408b403b80760164347803b003e01640248f8d088d0126026839f117e413c02487911b0d016600f85c30b8a17c40a1837d126a0164051844b082217c449a80df0162361a06fc5f1126a050c1be80590896105c54981ed229e09f4437872104ba41c2026c5f10be6111a01dc01f0076013406f839f0d120fe423c87cf0b7d037e3f4801f0b86171445f814300c6091c0f6828304260df40e083a708e5013601d801f009a0e7c1fc85bf26ea4952026c01f0b86171449a88bf0286018c27a81ed04261c7c39181c10eaa4c7412e403b803e17c42f685be807317cc2f88753219226ac32980870e4a18b426b401f8076021c1cf804d003e0ccc01c822d0ca208d425040398076007c1968087073e013401c80df0f22013400f80390146361a06fc05f0d2a17bc2be8a59047d00e6026803b003e0ccc1cf86950652162c38f87550df2037c9c7925300710ca601d804d073e126a08bc39d022d007e00f804d00760e7c2e285870af210d419d87210e4a0ca41b3938f0c710d9e37c869506ce037a1cbc6ff0d0a14e413e401f872e00d4026803b003e0c941cf831f073a1a542bd8fa2879713a458b439d8d9218bc329439780760e7c2e2803b073e013404381170d2a088c2f4806d028a0cbc11241178d92194c392862d022d011e0a8804686533b6c026411782120cea01dc5150076013408b833d05cf16149a84117809a00ec36090710b8a013401d81170d1e0ca417086c11de2028c9a8874f0aee161486783370e4a092417390f10dc61322194c6e10ff5097637c917e8127069c0df8c2c8077013401d80930bd21d5419a80d98e42260204ac115158e321c5e58d5f04f605ec7dc4093812a013401d85e9012624d41ce40938076025402685e901b20cc409f825d04f215ec2f48935012613620ebc3451ff2145c0eb425d809a00ec2f4893504b90226044911884bb013401d85b7012a3d7c12e869484f3399c001422986520e246114083a53a4a5201dc04d01060cf42c380832376025419a831f052a013419e8145066a028c061831f118a46ec001826b08061c9439385070ada0f8c2e285850e961a243478755214a094c38384fb0846008c2568241083600ec0b48dd715e62be422b8afa83f72f7c5cc8ba317ce2f6c1a38a8682cf28040b383ca807701cc0b485210a36096c0fd803b04521f443e9880d10620e5c1a28ff91c2a136c218416782ce075e4268e108107020c2e241178e0a1c2c29b840081071a2404a868f05c211dc04a868f07de0134011868f0e9e045c00f91b90af6020a08bc68f0e9e0734170839d0146133c1208689046e09e40a280570a0e1aac0b4808b03ae106c08b41d783ae05b21f7c04d0e1606d48e280a324d5045e1f78116883701cc12f84831cea39e423f8e72873b017c2c38082812b0e7404a43ef96a22d342fb8b4e873b0134229822b021f0c243668a55002214948e281f3054e043c15f91e50e1909ae1ce850881b30fbc2c540899cc61214886404d84d6106c026805110a602240b1827106763e1c06c8725051e09ca20dc51104d614bc0b185310d822954200833523761c0486b841a8a2309ac360853288371c9435c41179d22045c74c43fd8d721aec04e81ca833308f40cc426b84d614c428a426b8a6a09aa182c30507e60a441db427da34e44c41ff405d80ba048a113c22715fa188c57d422795fe2bdc5778aed15ea1314113426b8a6214ec462826b08020ff48dd833d075a1c1c38585111cee26ac3aa802100aa0f042e185bf0d1213ec2f585e1099e09f40df841a84fb0904039851f0a42096c08583ca812b09f40088095066914ee028852e8053188401445398e0a14de8cb92c48a5f14bc29ac5c30e9e2604299441b955630546378d070836342a299d3270b7d080e1018efc8a5f14bc298c39f0b8514be297826b02d914be199833114aa134434785c28a3b188417d44d980b646e439482450c5a08da226c4d91589110e328844280e701cc28e44438886)) (q (ReplayFast.packedGroup 6 0xa746e58f890e6a0c4c51b42bb857633fa18fcae91b4e36e44ca8dc485ef2b3c83a8ad2854f3e242b9424b9a0a2bac6578dbb22563652074c1db01d2019a0f5c7b326f2098437686fb1cca12ea0eec1dd0f09035e0f5824b1f1215c4432885f1112203c14e82a701ad0a7e14f8cac859332b45748da71b7231846b7810317d9019e1f08066857b369c6c98e971add0aee65583c318b903e607c8dca854f10b411f429d853a3172150cd6b1b9632ac5728c5d1b6a2fa40818da2853f2ba46d38db91ade01145f6429d9b9632ac7c28be88093364c3118048818735ac6558ae518ba37046da8be90156030a140c15906f109f65338911136225b45068edf1489084e0f98213015d061e74a8186822f00c408b427999fe304c6818ccd19b631b4678825f885a187c39a83130aaa22b212ec565087d09662f389c103120ef4608828906ad07760d481dd01f909366008c5d1732313c9718c62849730e46c08d7b1b26363c647824b0a8a0c4c15d41eb9762304c6818ccd18da07ac6788d050e6a13c2125cc391b2a2f5c7c28c8e848f3b5c2168e6c847f190c8af861f1b9908ee30f8553144108e61db8343049908a60fa8bb11552304c6668ce700fa02ac763421380b207d47c9814b01563b647d3876702f63292100cd67185a35647e38d5e829f08040a781ad0f09053e2f082f5029e0fc42eb84f70319080e38e827283e72ec45548c13199a339c6368cf1020634120f6c4cb1b4507968b58d0283bb1c7c6a641dba31a48c43ad41d782ca127c2e241d19b8236d46d18fc718b902be5d88ba317322a1c0bb8bde80f702bc02a807a80431b1c05d86bd0d72008424941c98e9639b477689031d91071e3a587630eca3bb47368ec9198e188417f41c58e961d8c3b28e6d1d92337c1a881d119e90056397872d002a35dc6ab86451b3d070631d8dd080a31b0437080510fde1c3438e90d704e503ee37080fb038e09ca07dc81f266901463f780fb00a106d683a84fc834704643af419d854218ec431419b9892065e4ca8c3e82d3178c2d582c882cf33b466b89bf1549058630f81228173178405c823a82bf1b148c3414b83ca076c56f41238aaa280a08bc0cf1f3501f603e8aa8804f280477f8485004d022e06f808b02c20452087cd8f1b6a32ac572912b19fd0416222834881f332ac13d8be881af321c6668c2d17963e146b840c79b2a12ac64740738482075c03940c382f6068a05dd1770579014638e805081731784752407d83ba076c67c4059958e321c6168d5f02ee3332028c6c104b21ada026cacf191e2f5c6a98d81097202ac0bd8ec480932b3c6c08c8f1aa60bec6bd403b89660872007c4970b4d0006000800f073e014486a885306761c9402c83e4801f1454000c03b1526003c00080b9069d00ee00780010076012417b81e8809309e4007800103d200ea021cbeb17aa0dc45e4400f801e000401d804d1526010c3a4831b0b52143424485650b4e0124094404d801e000401d804d00fa10040f780b480c309040b48166801f000401d80610e7616b40078a9300860c6c044c0310246122487583ab06f5003e030800f000202ec0448a55002222d4080842721b209c410591e4811300ec05d85ad018600ec39d868f0b5a134419087270d1201340da88b5074a0222061c49508860eb2049cb0d14d22c3c58482e3160102262a38101034d01f67338eef000501862e380a3001d012618d81230912117201cc41b0481003e000803b00721cec2d68689001e0c6c28684890aca04a2007c03b001e0c241868048801f000401d80390e761a3c34481b5238a003c030833d066e1c9c18f85a708ea043c1704061800200e4344803b0e7606d48e2868f0b5a01f4392806122fa048a03ec031021e1342030c001001e00ec39385a6807300ec01c830900c2231402185c70e920c6c2ac88b123724d3a030c039009b0c3401d8309009309e405a40398002100401d81f301aa171c2ac8039118a2a4c021831b0e9222c48dc813f0b0a143c25781cb0c761e4417040398b8e000401d80390b06018449a87911b5e0cf201cc00107f6458401d800107f6013419185c7080214946218741001e15640f980d5238a49ac153829f233213e446e8e8700920cc4061807d0452004c0e4803880fb01f404580c70112035c04980d98ec6309a044c0891cc237bc70f8e5f1bb213ac72d40d7868a08f46ef8e231be6067456140c79c1a382c12f8e06818706fc5ab876316a10126000804906790136000803b0b8e433c8dd805b0b0a140c49a86948073103c68a400fa5624b3a000c00f1f1a0002007c001009a003c01c864d260500e6007804d0ca20134000839f06d2171a007c001009a021c01d893500720cb4007404d8002030c026844714b200ec2d4814306da1e449a8902f01ae0652061c001073e00ec06185c70f9e0e7c000803b0186052c2e340c38ab23c0a019cfe10066133a030c587215d000600083f300761c0415a401d896a2e2a007c6491d0e40e414e4001873e000403480a30b8d0006000803b07ea4de2000c03b010e003c03082350462030c000801d0a9a02d200ec11301690006007839f0002471493585c7065a00ec2ac801d0c923a1a00ec03b0ab20ccc196839f0d2a1d1400e8daf0a0a162a00ec7530cca1c32000c00f065a00ec0008649003a24d42fa85611d0d) (q (ReplayFast.packedGroup 6 0x30cc26e8c5083cf1d8c3a688bd110a218415282a7253e2f920c9cb5116fa2d7426e8b788187010c02683350002025402d869100b20e6411b820f04e60ac4061810303a2064c0fd836707120b24616824d08a24a92061c04d00b2010c19a809500021a441588193015f1d8c056c3951ba9013602c804d015e079c0f881f3018602b420783fa818702bc0f380950086016402681f1018607ce67f8b390822336a061cfa90706030a0f8c00b015a07120f3c0af00b2105a0bbc00b1826340c6738c6d19b6119468240af80b2010c04a80af2086028c06140e9a08607d46f683cb1fa1030e40b81f51e66452476b82291f26052c0558ef2815f01342f184190015013602c8177015e013406140af82ee016404a8133015e03a40058fa71cda483c42f886910e21f1416a8cf915520bac63640fb8016318c68283e115d503a631580e901f6033413984df049200c414740af80b202bc04a417780b2025405180af823604cc8a483e50016084a02cc0590086134404fc5b50d2901661cb805880e307c4567405980e2010c04a81332292079c3648ed30016410c02c81f3020602bc873817705e60c1c3c690dd05b609ec04f8a9a85b73c4416d9120860f44d478b82db896610ca0f3c62b07c5010e04a839d0086079c15885c0854b0b6c3b182a51f150ba615382e78ec606965f18bd9172a06945d042a78e9a22f44428221254a4a7c26141e783ce0a7e05185c083a307446da8cab02f62b920f3c5c10702079c173823383f60a8408182210465079e26283a1070216143aa935104661d3445e88bb10e6200c043825504420e0438386f9075a0ffc1e0876317b22e540f38ba084ab1d8c1b640878e9a22f444c830722f21d8c5be8b5116424b8c5b8407f8f1a09541748202809b0fbc20d4043873a0254799838102660e84043800100d201fc2a49149023610d42938031089e01440e084cf0e56010c08182a1009a0a7c4328889022a2e8c5ed8bef17960f3c5ef429fa0ea0a9c2168d58822b0884211823e80871d3445e888510c2226414f8115073e010c243862108521f8c9078135173d10a65e2833f179d0e7e11088e3254a4a7c1cf842d1ad904560da8114853f089c214907516be2d2c14f843b963a4b8c5ad4435874216d4000443395ae02ac6af443188a24b8a214cb6714ea2db45a684f3163d108e95283d0881f002c20788168837002c73683fb1d920b54208c4111761105e34885bc87070e0c82a410382062bfa208cc131a06339c63683130e6a187c29492a487e31d9c1f88be6881f1d9c65283f187e2371a201c76308032de45a8833f16b903a637086c126aa1adc38e80e885bf315c6e282df19490fee0058fb087eb200c0ff43f38c3e0b3216ac00b05a90fc66e284631b810fbe36586e10d2a150421440c387ca002c0f980c30ece0d321f2c7ef0e3a0f8e13990a926690b5616a8f9305ba1d9c6d88c57091a371216acb7716fe2dbc2fb82d482072ddc5c58a7d16de2c5c593810316ad0a0e36486531c0a0a0a1f0c3e1195d0b565bb8b6514fa2c5c16a8b26874f2b5c5638ad315362ba454a8aeb0a8a12cc39983a687c336ec2468dcc813f32b46008c9d190e32bc11e84b3015643ec04f8f0c83e3360461c8d9316ca12346474095812a0cda06fc6910b85025606f8095074200040f8807f0b810eb61fa875e87571d8c56c43a5874a2b3203fc5e10a92186c0f783f500fd0e668b1916507b2080e29283fe83e30e84000849f02c9037e00d80d521ca02340f891a9074205b204ac33706760e84000820301be0e7404a85c086cf0e646e3419385c2086c1b38232812b02140c9815b05c21aac10d80690a923c9c1b390f921a6133c0128545009a0a841d580951e5642aa1d5c04d004a0a843228d70809301246ca40df874200041c0839d010a0b840ad80df0b810d2e3b18d8281bf086c03485491e4e0d9c26790f9098a1d3445e888510c2037c1cf89bf0aaa1d3445e886109ca22141a583a5253e2a645608ae109e22a421d3c62307890e96571833f15890e7e14f929f022b40fc08a8d4e853f005c6a884ff0229037e3a688bd10c222141cf829f027215d421280de853f2b5419f8abc81bf037c14f439f9afe4a7c6be439d87420e5e3488000853f352c83a8d5482a31c4c14f87330e6a3112012cd8116ee313c6dc8d9915ae08f40a8802484070cdc1d080010676086c1c085b50406028c3488232869b0d345f34233846607ec150834d072e0e648338803073a313c6dc8c9d1b320c4c39a8178873b225c435839d25c630b48148d58873b30048148c96873332bc6d48c6315d60d1c6dd434d9b3a32946d88dc715be0d346b34233898a1d3445e8763110a21cc1b6929f04650db66b08d9b1b7e36ac64f836d15b10e5e5bb8b6f162e29f41a38b2686db05ec966420386760cdc1d0836d04061fba1becb7f18ae37140cc8ade86db093c8b140fb845a03ea00cc22d046a006421d85c486cf1fbc028871d08d509be39f826f0f650d3e259909682ef32bc00b8aeb02ee36ea10accaf002e08546d4432598ae36746528cf90e6e0c921a4cc13199a339c6368cf11a0a336c39b83ce868b38940b284330b890cf66748aa119a633cc79f89be8653142c6758aa318d21f0466a4325842a154c18992a28647269c66d41c18a4e00c40e0429d99fe32ac6e48d8f18ba) (ReplayFast.packedGroup 6 0xa65918b1d164a29ac0148b1a819b188c21c81fe818710dc27f835280e3155443a4053803e0084012807100a6002c8b44053804a008400f80710016030c14981a100a607440c9831302f9014e0128021003e01c400580c30526068402981330ece05da061c00b009a02840f283c30576336c6668ce717563412050cc97195e32ac6478bab190d01c60058095231203ac0388f83018603ec02680a1019a300454a8c2d189e05ec1b740cd9e56321c5638d6f199a12346af40c380162e2c5c48b17164e29f459c8b770c460c4c0bd8490809b0e841df401f8042009400f804d0f221b3405190710bc6030c046830900de074436a80cd03e207f46228c61152a318c6168c4f22660bea0fec1f106ce03143de8877063d07c66568c01018a32ba066cb7f03e22c9a061c0250f22178c3669071009a007c10980a1844e32aa048c2530d564512026c025003e008400584c5011a12fc229807f0d9a034c1848a6302ba01bc36a804d012202840618763188e315461e8a8f0a3a309a061c7630716030c40e40c58c42261413340c391261ef40ef8dc2814313140508c5b189230a45488c5908da30fa050c38b0e9a22f443982548123030c3b18b7116fa29dc5a8851d16d1013610c82ef0ec60132037c2050ebd013664c8ca31942324c1e38c80803f0284062806f0462007c1d081fc80430094363804d00423b4c77086e10122033499a83c1040a08440c9916903cb3b2404a831304fe0c8c76b82471ee220140f283130c3e07fc456855306c509fe5c48b6f16ca08ec5ab4211804a3b8437086c700424cd4102804d0122033476981c4840b041400041e78ec62c3a0dac76316a22da40ea8b7a83371d8c5ae413796420bb464041358ec63222066c6e1046218ac4a086911e16007c0f38f94809702547c18d931b122b3c61c8d7b07e6360201ec4c50e9a45e445e88bb10c221cc4018067036a0eac4308e930ade012c4398137007a066c628403d862600f4744831310c220442b78135081210bc41792bb019a05ec1d7820504fd03366d98a3b0421019e6c18d7d159626546ba40218042013401286c70f221b842fa838503ce033434a85410e1a0c0c033871d04e60aac84a40cd8462250427180cc84d71554648424d8ec6327a097c0951b2635ec5b284b9025e08f41c4877f06a5092604a8d8f170a2b946e48da318ba08f418980a9071207b442f880306a501c60388cda8043009409c802084672b840bc8ad083cf1c943908067050e09ca010c021004a1a5437086c70a921c3418181a2804300940af82310c560334010828703ce127c00041e783ce1c8403341e7846242520bec1f11f4e05f404a81e683e3025458b81f116ed089e6da8b8515ca372462e848d19fd06860d08ca4809b00943638ef1009905460028335045609aa026c025009a1b1c838815103a204e4109c1930342459c0d0809506263e9c0f8821302fb2aa45698ae90aae05f414d4213812a06847d381e78ece340c0f38ce683f7078403e41f197122dbc53e81e78c3e10120d0ccf91b622dfc56f817b05bd064e16e8c6c82a300940a881390d8e41c426381930ec613141c5874d117a22ec408880305b206840f38cf519be187c28041e785a60a6c0bd8ada834333a414d8dac83271d8c3b28b3282a3009402686c720e23b2409cc001011a4cd4370810587b205cc3fd4103993640a464a40c396e629e45918b6b16220d1c5bc404d80de08c400f83a1009a0cd204ac095188a1ccc63040958e6a1cdc6d3406d98ae1cd46e240439ffa371491e92a4804b009414f80250086170202ccbd717962e645f68bdb17de10b439a80458aa60682021c043008a030c0368058810f04145ef4045808a009404a80c300860c44150834d02060d9c119862102a20e246168c45189e12cc5984045804a010c0618059008a025403680af098a100c3a688bd11762214430880305d20a943b18d8302722b62036c00300021c840e685e309ce0ac40364045812a00940618045072a030c0128095008a010c18884c5010e064c3a688bb10060b9a0c9c4c501b302bc15340878ec635846cd8ad917c236ac64f82e51b7d011626280af010d009603480590006010c39084ed00860ecc02280950206030c150805900021c9c2da8721149a0c84197815b004a0364082cbd717960c545f740d9854204541d382211116223443387f7137e031a022c0430766016400180c30e4202549c7804509521d72022c4c5000216d4188838101b21d3445e88bb110a2184022810508521f8c3bc8621208d041611092a5253e2b9c6db89bf1b21011607c804517a503e60da80f90aaa1de44df83a315c503e609c8ad4808b35f46a78acb1aea322c0228d8c81b313143a68227117a218444c80c901b20cfc5a789bf14e103665b1843b169503265af8b73137e29e2061c39700b10256234804280b3102c021404d88b20414066404380860134000805901461a44268408396fe2e2458b8b2716de2d9453e8b8b16ee188c2a982cc80b301340218095066a020c02d821b0a56016409980c3072e0bf411b820f04e603640c980c903ce4a7c445888d10ce1fdc17b80c709ba15c42a98d58818f2f5c0638f131aa5032607c8d6b15ca372462e8be9015603220f3cd951b9a0dc46b8419396ae2e145b284dd1715036626287630326079c1c580d918aa)))) (q (q (ReplayFast.packedGroup 6 0x2f60ff824303bd02ae398813719110246619833f184d021e043833f1ac605846ad40879ae6431c0b8407f9b3605e46de40718206327a036c0470022050c2f88e9f0d9a019c0c28195201640bc031c05700c5019e042822280a7004400f804b800215243e74047872e007a00cc00102860da42f885ab003100f60508c87191e32746558341195d00961b4810d04ea0cb4210401f91ba007c008800b1f1a00f401283a10052410c0488279008e09842668fa91dda3b5c7d387670966315c05e8dc4808f09e41918e6b1efe18843b3832480870fc4050402580220e8401480b1260607ac01280338d16170a012c011016200f400f800b004a010c016809b0036025c8728a35133240f44b68237008d009600f801100160e840148f8d007a0094058829d003a0244821803505c20a5484a83110e4201649c781150442133444190c10066200c13d82148087007c008800b074200a47c6803d0162138410d840d0266035a01ec011074200a43649303058900a610f816e804b0d2467f401f858e004400f93510bda170200fc3a102de0fe43638eda802300441308741003e158416388dd03420004160869105a2041c93c401f91ba068404681a10002007c0088741016a0084348830d0a9606d40cd802921b2109c36a805300fe0094025861f00e2019c021806d254a220c44781df007901b65eb82e317bd010e62b806d17ce0c4c021407f974632b45938c01195605dc0ef4053810e014c3b180ad012602ac629807f172902ae05680930e620c4c0558be317ba05845e840ab8e620362049c2c31b0636f46d58c511b7e188c189812280a7021c04980530e620c4c0ea8763015a2d740918b70810f1d8c10c8ca1193e2e8403fc72d01b100a60d08011016a0c34000854b036a007c348802100fe09843a084cd0bea1e4405580c3003a0094025861f010e04541108883111a225c3fb80c900522b1c9718aea8053031c014855506263d1a064cdbb086642d2061c1a100220004348801f0042030c3b180ad15922afc56d8ad90e5a0cfa061c76300220684010807f000202d4348830d0a9606d413084cd0e82007c0cd85f50f2202ac0c880ad026a03240be8731054e10a45e38be5062a2f42055c0ab0ec6030c54b41b58d823d5a0d0c2cf0021066e27784548067321c6568b2718023274657823d0966440200fc011003e23740b4401f91ba004400f8032832f1cd411e880b254902ae6438cad164e300454d8c9d195e32ac0558ba282fb309c6238c551f6a2e520bbd073254904d66b08dab17c236fc259817b07224162064cb5116e22df47da8af8818732845908c811932327c5fd8ba1194602ae05584b3047a08847868f27217900ce05180110b5207d41d085590e820644163800b0066410c0d080c30191038e10b8454819331b46438a9b193a32bc0f0834e81873b8c0fa81fb206605ec7d2406780ce2d92041c38d072a2c02038cad714fa2a545678555062617ea014c02918ad019e5bf82e316ed014e5b18a7b16ea0b8c5be404b95ca37046da82e31b1d00f662b8c3900530b8c62740259b72364c57482e31b8900862d78000803b2e2458b8b2717162d945bb801d15fe1cd431185550789007e2d58000802f3e0c6dd8d811e56357a008c8dd004a008400f8053011a1b34184839700de1b540088017005200f4124806705820d9c02587bd03fa21940384067812a019c61c8c4518c62eac61640678626019c3de80c510ca0af2033cd951b5237342a98066805302545c28083162e2c9c149831304fd005e00880950042007c0128053072e0234184806f0daa1b348c480eb1f0600a401e82490092005c3de862110ca1f2c1898071988a02a454a4017802e37341898067847a187c31b403d83e232aa014cb5716ee2e145c580e316c90046029808d004a0c2403786d5072e1b34000847d003e00842628011005201c405788bd118621cc06482c1007a04d43de8c4918a2065c548403d8192134c26280af1176200c4618893117a21cc4308299062600f43de80f900cd00f61c58313098a030c01e81df098202a46d240c9898a02bc46180c9026a1ef425140af815e1d3209ac76318a90326262831307161d3445e88c311762184449880301921ef4119834b05ae02a46cf40c9898a0e2c3a688bb1006230c44988bd10c20e9406181d101523682038c4c5011a0c2403786d5072e1b34038813501920b04126826b072a07e2064c17705dd01c63b18ca28053004401084c5004a014c1cb83090d9a000400f802903aa08640cd817d0582150403887fb0daa0324189809282fb06d48bc40298ec62df2008c021098a009402983090d9a0234000801f231203ac03786910daa00a40be81e5040a084410987bd11861d341c084ed0eae0042109ce9318522a4462c8c490c460be2108cc3518623094617851d15190816189838b0e9a22f446188bb040a21843de80f8840b230c45d88930f7a200c0668d8a83cb131400b831307161d3445e88c3117621844498803018603e40e8c1df067e35b20bec4c502fa074403881d501920c4c5838a6916160bec58641d58c42188c5c040c98ef21f2c42f87bd019107465b08b5914e62d2c2368b5a82fb2d8c5c18b55170e07545b64029898a00a40bb801717f22fdc5fe8bab17e905de1c5874d1186224c07d87bd05ae329a07dc3011919) (q (ReplayFast.packedGroup 6 0x462425f85c080330f5418e8cc501460b0499a824f022e1f347c340118006001c1ea8e67002201bc37584a7014e17040018e67000e004400c8231063a331415782ab22aa0f541ff931100de129c37580a70a6e476442286d506661d54156828b21a205d40698fcf0e56160c00f80af1186022c3b18d610f7a359200cc0110006001c1ea8f872592032c13840118006001c00883d51cce0522008c00300220c740038cc504160f541ff80190a4a4cd4148401f8116080200cc1ef07aa399c00f80650ebd0046001800707aa0c7466291bb1f0e004499a801902c60c1410182908033000c00383d51f0e00642f1803d22261d7a01ec0031f0e001c00c83d5063a004499a91d9198a0ffc8e28525070e1f540d84019863a033c8ec4011a3b201dc067400780060c747338011000e42540c485e713820ef410680f706ae0d5418c86b504b2055a003c06700c6001c34585bc800f001c36680030742433c0338043045e006401e8011063a149c05283e7077612743ab80590d29019e00380d30021018e00380eb0021001e01e8003063a001c005401f8546250a003c0a3007a001c001831d00170e8426840078006004401e8043010a056c79382e104ae0064005831d000e07341d082fd0e7e0edc82183dd1de206c44ba80db11b60bd48d4823901d20604114814b1f66007a02cce670e1a05cc1ee875e80971bfc08984a6803300f40088003063a006478e86c70316023c02c822f0095016603d8f868033004404786c10006004401e8043010a3c9c12b831d1cce3b4c778804b00b64d4499a83dd00b2014c8fe81c51f62006407283bc80330ed400c837c80b31b8439f868b033d014e370870d02e61a52025c003063a399c8ad81cb076e1af41fe87570dbd00f636480030022010c118803d1de20e840d5403d8006399c0088043046a08b43618ef101721702008c011007a012c10f85c0809700f40258003063a004484a82e10656399c7c686c10dc24cd446e83dd0d2a05cc38688db09924c2201ec04b00060c7400890950bda02c49a891dd007a05040d482fd076e0f741a1861a8097004449a85ed0be2105a008c01100d20a7a023ce6d1dda20fc76440198ece0062008c8dd0021001618e8e67000a04fc1124045856e4a7a021c48b000500f626a8002803f2fb411e8b98803b1b243868649200500665548d030332304a008c003063a0e8486780ff00220a2c8dd82310f2200642c281c0803346ec1188695063a433c07f82af05561e4402d80190b0a17d200cd0710a920294386875707710046001831d074246ec86780ff00b60bf436486910b8a41c42e1400380223e340014017a372450a001c011002e11ec00b801100060064079803c8033000c00b8011003e00642e0873f260612f437d87588033005c008816f086a1cfc0a181cd0689000e00880170032011c021800300a600f402580a1003a30b461c8c5d18c62eac622401d812a0c4c00e8dcd1b920f446d380451b2500761c48313012a08f400e862300c60164311823d07120c4c13d81150f1608840cb888300f201d41b982071006225c3bc82f103fe0d4c3db811d079201aa031cd8f1b4607b42a98412803b35c46e58da904763652001c043008e007400880170bce000c0008b17164e2bfc5c48b8506261cd4029803d171609fc13d814302ca109481784e702ea21bc1d7821b1026221c11f40538022107c00b40478022005c00c8043083e00f4029806300ce0e5426280af1176200c45e88850ec6011a033c4c5015e22f4442808301f609348228815173a10b45cf4063898a02b2029c011002e107c01e80190097050c0eb4047898a069402392a50185011e03f8c5080870e5c00e403d8e82061c820401d8032004400b85e7074205bc00e801f26a20c2c7d8804303e5007e008901b002d007600880170bce4d4400540198022012c0088017059e0e84205816f066e06b40ee401780223e3400f80010d16004400f806d0032014c1cb8001043e023400e803d0d9a0c2402380171ade30b46b58d71018a1b54082875e802f005c2aa8063085a240c2b783eb1b99018e62e8dc91b960c4c39a83890c4622bc40288910199011e18486cd1872363c6c98d950626031402386d5020a0ad2029c01f02720062023cc391f0604ba00ecb17164e2d5c5b28b77170a097c5c4401980da014c00f8011000600640318047003a2f2c5eb8bdf17de3dcc5f4401d808e018c008801f00a6000c00c806d00021a2c00e803d00ce021c6b78c2d1abe354c6b588e7254a1cd418985552479021e033827b002e12cc0438c5d1b92363c18986230e6a155451640878862045200bcdb5189e36e46c08389002e3dc440288910179019e6b88d951b9641446dd40638022007c029800300320b1c2e04019828617c400c8067030a018c0ca81ba80c702fc91d806280db00447c6801f00021a2c036407180ae0aca036c053008e007c008808d00da01c40f48381010e128c3b180c6810f1d8c008801f011a01c405a830d1f860f040f483810e821fbc02380c900da014c0438731015e02ac06183f51175021e0498c9e80e3011c064806d00a60e5426280710ec602446284071898a02bc45d886b10061d8c03880ab0626021a038c07100ff0c4c03f40c9808e014c03681e70e6202b63b180ad0801031e629872d0121030e6c2833f1ac5) (ReplayFast.packedGroup 6 0xa0a00cc00d0022002c00183df00620a5c46280050f664de49bf80f10d92149c348817f215e42dc7ba40118016003400280030e8615640a280e300221b3425f80ba802300140198003118a00142d4800b02d200340a2813f063622c40688020801b0014001831b001a00447ca833b045e08ac00c8791058e097400e8863033a012a00ec5c7058e09841ef87430bea24342a0801d005e105400f81a6803b1d0c0048037003a0daa00cc01100060c6c7ca804d00090046001801104360014549800d0e860c6c01e82e1009a012400b85610eb21b54028810f0496064c0228fa704f600645d840518eca0ca43b18eed0c420cf2024c2c7000900f600682c50d923b4c00880050f661b840018a9300921a8c01e404d8b5e1a5200ccba300322f5a025c7b31202063493c404987ee007409d400d800a000c18d800d1f2a00ce2d58694803b0644098400d800a15640b48003063622c43a181910262004400682e1058e005a006c2610b521564001831b15263c242d583f71d36035481e854f003900160018743000a0c6c09383db1f823f341bf866f1bf9001600280030e860c6c006805b0666022419983df0e860c6c09f90bb11ba47a2006c00d00661702021c64700b900ce00680330006231400680050e860c6c034814f00861fbc0e04043801a037a00cd12b150d003605188dd000a000c18d874307be003412892170afe00641ad833480831c040254019a3de24c2006c0030e86001418d8041027e42ec026804900860e04158811b118a003400c4049828a1e4436680bb0afe085c861401980323b24024834c809b1d0c47b404983ea1d9c0c98bb115522ce403e8cf1044205ec815400d80060c6c3a180410562051409f88c5126a15fc2c48729001a008601084ae808741c4364809e8083051409f8ee10d82072c3aa857f0e5100f6477876504f9001e016802f0c75001600180051f7e001a00fc0b709610056015802f0ad5002648c8eee800f237400380090b8215dc3c88007001217042af855b0b8a00440018a9306361a4400a80a30e860f7c00f91e9070242ea00ac005000e1c8c13940098092004410d80070e461544002800315261d0c02180092426462407582730d9a0e043ac86d50e020054020810e802b00f400a87170e9a22f445d88610eca059c30f80f919a9002600880070e460014001804300920b84042856b04e601a400440498022037c021c5b50d2a193c838401f8e860064764834d0eb21b5400f403b979635bc6b88b57199a118c643401f83261d9c6738aa91a06333468283e919e1006624c87630eca3df41ac82a71665001e01d8007000600642e085c3003e0c6c3a18729231214fc02186311f4604ac19d8085046e063402b8d4d1c0a069a021d18900061d0c18d833b02be0b8400b403b803200cc0018743002246e410d80190b820c6c39482cb003e1874549803b24260e041ef86cd00861d6436a8701007a043c7c18041849601243de821d1e56219451280a9158d00f600a874d117a22143208c830eca33f45518c6919d60bec670403b85c2014431d4007800e006601e80030636004402081650b1603bc3a980190cca235a00cc0030e8646e410d85c51526007c18d87290c3a4a1c25283df00863bd474d811f00761b5400c8071009a022c76b404d8ec61d940458cc6807701347768ed71f4e00ec764404d8ec61d947768f0118ce337c66382fb19d1010e37081a28083000c3a18011237200f42e2801f0b0610f43c88236807b007c001874306364ab420a80112372017c11b84bf227500864cd827c803f000c18d87430e52192419d400580063a74001831b0676082c3a1845511ba0014143800306360cec15782ab1f2a026c029401986ea1a52002c0030e860c6c002812707b63f047e6837f03c6054a002c00500061d0c0ed40058fe2000c3a1831b000a1c8c008820b103e0302008c00315264192005c0030e861fba003c49f0b8500163a190cb21e21bcc49840038006001418e800b000e0ef40d787910006001418e800700160ef40d780410006001c0058005027a0c741db83dd077a06a411c400780060c7400592b1000a050400387411cce004414480e101ea44fc2d3400b800e000c00f90ce800b001c3a08003063a00142b08fcf00160ef40c5831d1cce0e841b291bb219e169c89f82448017000c0038741000a3f3c2b0802100160a24145831d1cce0e848dd90cf04624ac42d3913f02123de400b400580060c7400284070031001601e800300420a14144828b0016001c3a0831d1cce09843c886cd019e0aa407391d901660e848dd823100861a2c00285c6808716141f3403d8042000c867831d1f2a0a2c00383a123b20f540c787eb056a199412e4021800e1d04001831d1cce004420383bd074246ec867805b01fe0484052855b09b1004600387410006004400fc8510741004618e8e672376433c02d820b01ea0bf439484d90c56123a005c00b000e000c73380210b520c741d08489009a46ec867822b045e03d4052814704de3c7412e400b8022001c00180210b521d0418e85e10ac216bc394800b0c5205aa008c003000e008418e8011003303fc26a40118006001c18e8e67004216a43d9892b1d0e0e84146800a800f000c00380110102000c003801107aa006499a832a8033000c00385990023000c00380110032))) (q (ReplayFast.packedGroup 6 0x47a400490cf001a004c2918693001e000412080271e6601cc00580030b6e008a016c0130a46000c0078739000200b4120800501f9009e00185b10b5a009a016c0030d121a4c39c8001000e0ec42d084750b6216b4016400d80061a243498739000215b400680070762168423a85b1005b149c0a6400d80061a4c2b6873900021a3c006801f004b000c0128124801b00b400186890026148c0078241000a04b42b6868f004e16c40ae8073071e000c39c8b1116260034585402d80061a240098523001e0904002812d0ada1a3c00080270482001439c85b102ba01cc6068c0f001a3022013c0030d12004c291800f048200140968693000207d42df80271bda00e438087b28027004c00186ff1e69006600c83ec801716fc00581f500c1004e01680030d121a4c0078a830062001418d8013002a214c120403180063cd437c8a83005a1a24349800f000200c418e90cf0eaa0054958851500c206cc30a81f4802b000c39c8015000d00c6001802f8e72000407e402d80061a3c34987390002007c07e800506361e4c009401f863a46ec24a8415003d00ae344801d87360072007c693001d002e10f800b02dd00961cd873d063604448ae833880470014603838f161100860028c05071e2c1a00fc8d51eed00063498000802f1d440014015892e167c2cd846e80230054724400f8d1e008a005c0012661001e8b78758800b00143478002800b0014003800f0016271a007c38f1271002e0038005005a0e0449c8021072a2972002c0050d0e001400387690d12007a002c3810016005c9bf921300b608b4002813a8017005c003838100221da400f85b10d2616b40058033002e0e043a4831b06f61674007802505c20912005c0170702001c0088769003e16b4930802b0d9a1e44005937f036e491c15f402ba0ba009200bc8dd002e000a012c38126fd005e01283810e7a0c6c9098017045a4dfa012c769000e0e0400e801f87262e141c78cfe803b0c6c39e801d242604fc012937e803742e48369206800b1c8c3168749061e001401b400f8e92003a008c31b0839001e001801f01ba00ac016873d0c7a0e0418d8e67004200c400385b102b242ec00e83790cde0462003c0310056006c016937f046e484c0a380210636035404e80970136026439e81f7037a3edc7a28689005e1c0492386bb21620dec0038010806316b4017c02d06360374015873d21764c1479a402180622a4a00fc73d0c7a0e0400f85b10b6e1a2400ec31b003a484c00b822b26fd007e1c08021003e1cf4909937f04560c6c01740218702007c01080338a2a4dfc115822f24260c6c2df80f506d600cc0058791036606dc0208f3480671cf4136866921e900c618d873d000200be2d9868d002d008600f83810636484c0a8803506361cf42d68689002d007e349801e803b0c6c010801d06720214012d0bb243a0a02010c31b26fe484c0a0813d263a42ea00fc381003e0c6c31e85bf09a20c6c39e937f24260b840a080e1263a083c82f837a803f0e0431e85ad0d120c6c1ef937f010a47a40e1401d8062005e00b90b901da42ea00bc1d906f1005600a801680330e041e6401784c60f4c721401584ca096c1348e5680231674230400f864e43d2006c42b08be1ccc8f08865112600343ac40098e860022006c6d5039d002e3a4831b066a08ac9098527091200fc90e837a80130f6c3cf400582aa04a2001c8dd000600640028f8d0016005400180050e860024006822b0f2211540db89191e89003600480050286000c3a1831b001e00541ef91e906660ddc1eb81410266002c00f934d0aa2071c006400f802a00241998005027a000c3a1831b002a0f7c8f490bb06f6192482f4009800600140108015002208ac11785f1003a484c00f86950b821d0c18d8e9b06ba003c391800906d5004600280210be2179c00e800315260054005801f0e860c6c17080170aa21d6436a8011004a00ec6b540259dda3e9c764824705710086001874304ed00760018015003a0084324904a804300140018743004a005400f85c0803b001449a85e7002a08c40018a930016007c00e8003002a00143a180250d220fdc2e1401f8e8617b40588935003e050411b802d0881007e2f68fad0751007604b80d503ee06e200cc183024d0056002800306360cec099886f118a00540058f8d003a006400f80210bce0d7c2e04021801a39b42aa8fa6803f000c18d87430e52154400a801d003200144378f8d00160cec09988c5001900660028f8d00060c6c19d8141027a21bc462874300322744257401d800600147c6801506360cec099886f118a007400f861d0ec63df4736876505fe331a00fc00306361d0c3948551000a3e34005801d002a0cec099886f118a1d8c7be876506a2011a00ec0030e8600147c6801506360cec0a0813d10de231400c899b095d006636486910892194a00ac00500060c6c43787430bda00649a8801d0d32001c394882900290076002844100050066871800480231d8c7be81c90eca0d42006cec9048e011a002c0031d3a237400180050022082490e8360800b0014001874306360034008833306f6122445881d3041e016c9a74011801a00440058003118a1d0c00c83e70036013c02a801d03ea1d0c0208758803b00140268019801a00440058003000a09843a186c900321a4490685c70086) (q (ReplayFast.packedGroup 3 0x8249bf4001800e3e3400186930d1e00a422380130a461a2400787390002001418d837b0482168400e40018006000400580090e023cd2005c003024a4ac48674009800e3e34001800100160c2c0098523036a3fc413080090d261a3c01484470d12003c0068061002a0064008833102d90066223810b00310036001873903ee04040068317002900361208073037e0082005c007005200244bc80028013001c00185ed1491001e001868f001200ac00187390d261a3c003801f005d002600187390d261a3c003801f000216b4012400780061a243498739005a0c74004800707620052004c02d00061ce45e686892376) (ReplayFast.packedGroup 0 0x2e000c349851500061a24000801b025a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38325 : (runProg 6 (evenMask 217) (s38325,get4 s38325 0) p38325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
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
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h79 h84 h90 h94 h108 h111 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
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
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38325 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,Z7242,(R u1 Z4 1)⟩,⟨(R u1 Z825 1),Z4526,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5429,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2423,Z6748,Z2423,Z2423⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3763,Z7411,(R (R Z188 u76 76) u84 84)⟩,⟨Z1047,Z4926,Z1047,Z1047⟩,⟨Z1822,Z5535,Z1822,Z1822⟩,⟨Z2658,Z6842,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z362 71),Z4092,Z7591,(R u71 Z362 71)⟩,⟨Z1210,(R Z5088 u84 84),Z1210,Z1210⟩,⟨Z1977,Z5643,Z1977,Z1977⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6950,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z621,Z4336,Z621,Z621⟩,⟨Z1394,(R Z5178 u84 84),Z1394,Z1394⟩,⟨Z2171,Z5766,Z2171,Z2171⟩,⟨Z3351,Z7102,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3610,(R Z7275 u111 111),(R u65 Z23 65)⟩,⟨Z877,Z4576,Z877,Z877⟩,⟨(R u65 Z1704 65),Z5450,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z6767,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z261,Z3821,Z7463,Z261⟩,⟨Z1088,Z4984,Z1088,Z1088⟩,⟨(R u108 Z1859 108),Z5567,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6873,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4143 u84 84),Z7646,(R u65 Z418 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5108 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u71 Z2022 71),Z5668,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6995,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4380,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5228,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 Z2224 108),Z5803,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3422,Z7151,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,Z7309,(R u1 Z39 1)⟩,⟨Z938,Z4636,Z938,Z938⟩,⟨Z1756,Z5476,Z1756,Z1756⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6792,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z297,Z3861,Z7502,Z297⟩,⟨(R Z1127 u94 94),Z5006,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1902,Z5596,Z1902,Z1902⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6898 u111 111),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4184 u84 84),Z7713,(R u90 Z483 90)⟩,⟨Z1346,(R Z5130 u84 84),Z1346,Z1346⟩,⟨(R u120 Z2068 120),Z5693,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7042,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z704 u94 94),Z4442,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1553,Z5254,Z1553,Z1553⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5841,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3454,Z7180,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z87,Z3708,Z7347,Z87⟩,⟨Z976,Z4702,Z976,Z976⟩,⟨Z1777,Z5501,Z1777,Z1777⟩,⟨(R Z2635 u52 52),Z6813,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4050 u84 84),Z7547,(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z5042,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1952,Z5619,Z1952,Z1952⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6921,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u12 Z548 12),Z4230,Z7782,(R u12 Z548 12)⟩,⟨Z1375,(R Z5152 u84 84),Z1375,Z1375⟩,⟨(R u121 Z2121 121),Z5732,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7069,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z774,Z4484,Z774,Z774⟩,⟨(R Z1600 u79 79),Z5292,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u126 Z2377 126),Z6723,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3508,Z7205,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3578,Z7250,(R u1 Z10 1)⟩,⟨(R u65 Z840 65),Z4540,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1669 1),Z5434,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2454,Z6752,Z2454,Z2454⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3780,Z7428,(R (R Z192 u76 76) u84 84)⟩,⟨Z1054,Z4953,Z1054,Z1054⟩,⟨(R (R Z1843 u44 44) u52 52),Z5544,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6850,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4100,Z7606,(R u71 Z366 71)⟩,⟨(R u120 Z1223 120),(R Z5092 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u7 Z1987 7),Z5654,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2920 120),Z6961,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z635,Z4346,Z635,Z635⟩,⟨(R u12 Z1402 12),(R Z5185 u84 84),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2180,Z5772,Z2180,Z2180⟩,⟨Z3359,Z7120,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R Z7284 u111 111),(R u65 Z27 65)⟩,⟨(R Z888 u26 26),Z4592,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1724,Z5458,Z1724,Z1724⟩,⟨(R u121 Z2535 121),Z6772,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z266,Z3825,Z7474,Z266⟩,⟨(R (R Z1102 u30 30) u54 54),Z4989,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u116 Z1863 116),Z5573,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2748,Z6885,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z427 65),(R Z4150 u84 84),Z7662,(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z5115 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2041,Z5674,Z2041,Z2041⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7010,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z679,Z4400,Z679,Z679⟩,⟨Z1464,Z5237,Z1464,Z1464⟩,⟨(R u108 Z2269 108),Z5812,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3430,Z7157,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R Z7317 u111 111),(R u1 Z43 1)⟩,⟨Z943,Z4652,Z943,Z943⟩,⟨Z1760,Z5482,Z1760,Z1760⟩,⟨(R u116 Z2590 116),Z6796,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3868,Z7511,(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),Z5014,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1919,Z5602,Z1919,Z1919⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6903,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z493,Z4206,Z7741,Z493⟩,⟨Z1358,(R Z5134 u84 84),Z1358,Z1358⟩,⟨(R u120 Z2073 120),Z5703,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3060 121),Z7047,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4450,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1565,Z5264,Z1565,Z1565⟩,⟨Z2295,Z5855,Z2295,Z2295⟩,⟨Z3472,(R Z7185 u111 111),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3715,(R Z7359 u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨Z984,(R Z4906 u84 84),Z984,Z984⟩,⟨Z1790,Z5515,Z1790,Z1790⟩,⟨(R u116 Z2643 116),Z6820,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z334,Z4064,Z7568,Z334⟩,⟨(R u71 Z1172 71),Z5049,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1961,Z5625,Z1961,Z1961⟩,⟨(R u120 Z2858 120),Z6925,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u12 Z554 12),Z4240,Z7798,(R u12 Z554 12)⟩,⟨Z1379,(R Z5158 u84 84),Z1379,Z1379⟩,⟨(R u121 Z2128 121),Z5738,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R (R Z3289 u56 56) u63 63) 64),Z7074,(R u64 (R (R Z3289 u56 56) u63 63) 64),(R u64 (R (R Z3289 u56 56) u63 63) 64)⟩⟩,⟨⟨Z798,Z4492,Z798,Z798⟩,⟨Z1614,Z5301,Z1614,Z1614⟩,⟨(R u126 Z2386 126),Z6731,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,Z7210,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,Z7258,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4556,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5439,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2474 64),Z6757,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3786,Z7444,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,Z4960,Z1072,Z1072⟩,⟨Z1848,Z5551,Z1848,Z1848⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6860 u111 111),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4116,Z7613,(R u71 Z370 71)⟩,⟨Z1235,(R Z5096 u84 84),Z1235,Z1235⟩,⟨(R u7 Z1995 7),Z5658,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z6972,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z649 u79 79),Z4354,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1412,Z5212,Z1412,Z1412⟩,⟨Z2206,Z5779,Z2206,Z2206⟩,⟨Z3378,Z7129,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,Z7296,(R u65 Z31 65)⟩,⟨(R u90 Z908 90),Z4602,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1737,Z5465,Z1737,Z1737⟩,⟨(R u121 Z2544 121),Z6780,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z270,Z3837,Z7489,Z270⟩,⟨Z1112,Z4994,Z1112,Z1112⟩,⟨Z1876,Z5587,Z1876,Z1876⟩,⟨Z2758,Z6889,Z2758,Z2758⟩⟩,⟨⟨Z436,(R Z4160 u84 84),(R Z7675 u111 111),Z436⟩,⟨(R u90 Z1322 90),(R Z5119 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2053 u56 56),Z5681,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3022 57),Z7022,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z689,Z4416,Z689,Z689⟩,⟨Z1484,Z5245,Z1484,Z1484⟩,⟨(R u108 Z2274 108),Z5821,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3441,(R Z7164 u111 111),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R Z7329 u111 111),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),Z4666,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1764,Z5488,Z1764,Z1764⟩,⟨(R u116 Z2602 116),Z6800,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3902 u84 84),Z7516,(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z5023,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1923,Z5609,Z1923,Z1923⟩,⟨(R u126 Z2816 126),Z6909,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u12 Z503 12),Z4214,Z7748,(R u12 Z503 12)⟩,⟨Z1364,(R Z5141 u84 84),Z1364,Z1364⟩,⟨Z2083,Z5713,Z2083,Z2083⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7055,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u7 Z722 7),Z4464,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1579 u63 63),Z5270,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6714,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3493,Z7192,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3733,Z7377,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z995 u52 52),(R Z4910 u84 84),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1805,Z5522,Z1805,Z1805⟩,⟨(R u116 Z2647 116),Z6829,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4074,Z7573,(R u7 Z338 7)⟩,⟨Z1183,(R Z5061 u84 84),Z1183,Z1183⟩,⟨Z1968,Z5630,Z1968,Z1968⟩,⟨(R u127 Z2865 127),Z6934,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u12 Z563 12),Z4318,(R Z7809 u111 111),(R u12 Z563 12)⟩,⟨Z1386,(R Z5165 u84 84),Z1386,Z1386⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5748,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3321,(R Z7079 u111 111),Z3321,Z3321⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4506,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R Z1627 u30 30),Z5418,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u126 Z2393 126),Z6737,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,Z7220,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,Z7267,(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z4564,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),Z5445,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2498 108),Z6763,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3803,Z7448,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z4973,Z1076,Z1076⟩,⟨(R u108 Z1853 108),Z5559,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2731,(R Z6866 u111 111),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z392 1),(R Z4132 u84 84),(R Z7624 u111 111),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),(R Z5103 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2010 71),Z5664,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),Z6983,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z653,Z4364,Z653,Z653⟩,⟨(R u90 Z1421 90),Z5220,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2213 u44 44),Z5794,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3386,Z7139,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z7300,Z35⟩,⟨Z917,Z4626,Z917,Z917⟩,⟨Z1746,Z5471,Z1746,Z1746⟩,⟨(R u121 Z2551 121),Z6785,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z293,Z3854,Z7493,Z293⟩,⟨Z1121,Z4998,Z1121,Z1121⟩,⟨Z1894,Z5591,Z1894,Z1894⟩,⟨(R Z2767 u125 125),Z6893,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4168 u84 84),Z7705,(R u12 Z453 12)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5125 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u120 Z2059 120),Z5687,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7038,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z699 u94 94),Z4430,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5250,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 Z2282 108),Z5830,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3447,Z7176,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,Z7337,(R u65 Z68 65)⟩,⟨Z971,Z4680,Z971,Z971⟩,⟨Z1768,Z5494,Z1768,Z1768⟩,⟨Z2631,Z6808,Z2631,Z2631⟩⟩,⟨⟨(R u71 Z321 71),Z3927,Z7533,(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z5036,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1931,Z5613,Z1931,Z1931⟩,⟨(R (R Z2849 u56 56) u63 63),Z6917,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4222,(R Z7756 u111 111),(R (R Z541 u76 76) u79 79)⟩,⟨Z1370,(R Z5148 u84 84),Z1370,Z1370⟩,⟨(R u121 Z2112 121),Z5723,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7060,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z759 12),Z4476,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u127 Z1588 127),Z5278,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2344 u111 111) u125 125),Z6718,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3501,Z7197,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3739,Z7398,(R u12 Z158 12)⟩,⟨Z1028,(R Z4915 u84 84),Z1028,Z1028⟩,⟨Z1816,Z5526,Z1816,Z1816⟩,⟨Z2652,Z6834,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z342 7),Z4084,Z7581,(R u7 Z342 7)⟩,⟨Z1203,(R Z5066 u84 84),Z1203,Z1203⟩,⟨Z1973,Z5636,Z1973,Z1973⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6939,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z605,Z4328,Z7826,Z605⟩,⟨Z1390,(R Z5172 u84 84),Z1390,Z1390⟩,⟨(R u108 Z2164 108),Z5757,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3327,Z7097,Z3327,Z3327⟩⟩,⟨⟨Z811,Z4518,Z811,Z811⟩,⟨Z1649,Z5422,Z1649,Z1649⟩,⟨Z2403,Z6742,Z2403,Z2403⟩,⟨Z3545,Z7228,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,Z7243,(R u1 Z5 1)⟩,⟨(R u1 Z827 1),Z4528,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1659,Z5431,Z1659,Z1659⟩,⟨(R Z2425 u63 63),Z6749,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R Z189 u76 76),Z3775,Z7412,(R Z189 u76 76)⟩,⟨Z1049,Z4927,Z1049,Z1049⟩,⟨Z1825,Z5536,Z1825,Z1825⟩,⟨Z2659,Z6843,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z363 71),Z4094,Z7592,(R u71 Z363 71)⟩,⟨(R u120 Z1212 120),(R Z5089 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1981 7),Z5645,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2914 120),Z6951,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z625,Z4340,Z625,Z625⟩,⟨Z1399,(R Z5179 u84 84),Z1399,Z1399⟩,⟨(R u108 Z2173 108),Z5768,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3352,Z7107,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3611,Z7278,(R u65 Z24 65)⟩,⟨Z883,Z4582,Z883,Z883⟩,⟨Z1706,Z5452,Z1706,Z1706⟩,⟨(R u57 Z2518 57),Z6769,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z263,Z3822,(R Z7465 u111 111),Z263⟩,⟨(R (R Z1098 u30 30) u54 54),Z4985,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u116 Z1860 116),Z5568,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6875 u111 111),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4144 u84 84),Z7654,(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R Z5109 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2030,Z5670,Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z6996,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4384,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1447,Z5233,Z1447,Z1447⟩,⟨(R u108 Z2225 108),Z5805,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3425,Z7152,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3658,Z7310,(R u1 Z40 1)⟩,⟨Z940,Z4642,Z940,Z940⟩,⟨Z1757,Z5477,Z1757,Z1757⟩,⟨(R (R Z2585 u54 54) u58 58),Z6793,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z298,Z3862,Z7503,Z298⟩,⟨(R Z1128 u94 94),Z5007,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1905,Z5598,Z1905,Z1905⟩,⟨(R u126 Z2803 126),Z6900,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u90 Z485 90),Z4196,Z7718,(R u90 Z485 90)⟩,⟨Z1347,(R Z5131 u84 84),Z1347,Z1347⟩,⟨(R u120 Z2070 120),Z5694,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7043,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4444,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1554,Z5256,Z1554,Z1554⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5843,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3456,Z7181,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3710,Z7354,Z88⟩,⟨Z978,Z4704,Z978,Z978⟩,⟨Z1787,Z5504,Z1787,Z1787⟩,⟨(R Z2637 u52 52),(R Z6815 u111 111),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4052 u84 84),Z7552,(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z5043,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1955,Z5620,Z1955,Z1955⟩,⟨(R u120 Z2854 120),Z6922,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u12 Z549 12),Z4232,(R Z7784 u111 111),(R u12 Z549 12)⟩,⟨Z1376,(R Z5153 u84 84),Z1376,Z1376⟩,⟨(R u121 Z2123 121),Z5733,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7070,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z776 12),Z4486,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1606,Z5293,Z1606,Z1606⟩,⟨(R u126 Z2380 126),Z6724,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3509,Z7207,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,Z7251,(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z4546,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z5436,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u64 Z2462 64),Z6753,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3782,Z7429,(R (R Z193 u76 76) u84 84)⟩,⟨Z1058,Z4954,Z1058,Z1058⟩,⟨(R (R Z1844 u44 44) u52 52),Z5545,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6856,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4104,Z7607,(R u71 Z367 71)⟩,⟨(R u120 Z1224 120),(R Z5093 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u7 Z1990 7),Z5655,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6963,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z644,Z4348,Z644,Z644⟩,⟨Z1403,(R Z5188 u84 84),Z1403,Z1403⟩,⟨(R Z2187 u122 122),Z5774,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3372,Z7121,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z7293,(R u65 Z28 65)⟩,⟨(R u90 Z895 90),Z4594,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1726,Z5460,Z1726,Z1726⟩,⟨(R u121 Z2538 121),Z6773,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z267,Z3830,(R Z7476 u111 111),Z267⟩,⟨Z1103,Z4991,Z1103,Z1103⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5575,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2749,Z6886,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z428 65),(R Z4152 u84 84),Z7667,(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z5116 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2043,Z5675,Z2043,Z2043⟩,⟨Z3018,Z7011,Z3018,Z3018⟩⟩,⟨⟨Z680,Z4404,Z680,Z680⟩,⟨(R (R Z1469 u30 30) u61 61),Z5239,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2270 108),Z5817,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3433,Z7158,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,Z7320,(R u1 Z44 1)⟩,⟨Z956,Z4654,Z956,Z956⟩,⟨Z1761,Z5483,Z1761,Z1761⟩,⟨Z2596,Z6797,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z312 7),Z3875,Z7512,(R u7 Z312 7)⟩,⟨(R u7 Z1137 7),Z5015,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1920,Z5604,Z1920,Z1920⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6905,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u12 Z496 12),Z4208,Z7742,(R u12 Z496 12)⟩,⟨Z1361,(R Z5138 u84 84),Z1361,Z1361⟩,⟨(R u120 Z2075 120),Z5709,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3071,Z7048,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),Z4454,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1574,Z5266,Z1574,Z1574⟩,⟨Z2310,Z5858,Z2310,Z2310⟩,⟨Z3477,Z7188,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3716,Z7364,(R u7 (R u1 Z101 1) 7)⟩,⟨Z987,(R Z4907 u84 84),Z987,Z987⟩,⟨Z1791,Z5517,Z1791,Z1791⟩,⟨(R u116 Z2644 116),Z6821,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4068,Z7569,(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5052,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1963,Z5626,Z1963,Z1963⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6926,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u12 Z557 12),Z4246,(R Z7800 u111 111),(R u12 Z557 12)⟩,⟨Z1381,(R Z5159 u84 84),Z1381,Z1381⟩,⟨Z2131,Z5741,Z2131,Z2131⟩,⟨Z3317,Z7075,Z3317,Z3317⟩⟩,⟨⟨Z799,Z4494,Z799,Z799⟩,⟨(R u64 Z1615 64),Z5303,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u126 Z2388 126),Z6732,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,Z7215,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,Z7259,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z4558,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z5441,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2491 108),Z6758,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3789,Z7445,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,Z4962,Z1073,Z1073⟩,⟨(R u108 Z1849 108),Z5552,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6862,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z386,(R Z4124 u84 84),Z7618,Z386⟩,⟨(R u57 Z1248 57),(R Z5097 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1996 7),Z5659,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z6974,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z650,Z4355,Z650,Z650⟩,⟨(R u12 Z1413 12),Z5214,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2207,Z5781,Z2207,Z2207⟩,⟨Z3382,Z7130,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,Z7297,(R u65 Z32 65)⟩,⟨Z909,Z4614,Z909,Z909⟩,⟨Z1740,Z5466,Z1740,Z1740⟩,⟨(R u121 Z2547 121),Z6781,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z285,Z3839,Z7490,Z285⟩,⟨Z1114,Z4995,Z1114,Z1114⟩,⟨Z1879,Z5588,Z1879,Z1879⟩,⟨Z2761,Z6890,Z2761,Z2761⟩⟩,⟨⟨Z440,(R Z4162 u84 84),Z7677,Z440⟩,⟨(R u90 Z1328 90),(R Z5120 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2054 u56 56),Z5682,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3032 57),(R Z7024 u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z691,Z4422,Z691,Z691⟩,⟨Z1485,Z5247,Z1485,Z1485⟩,⟨(R u108 Z2276 108),Z5823,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3443,Z7173,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,Z7332,(R u65 Z65 65)⟩,⟨(R Z967 u84 84),Z4668,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1765,Z5489,Z1765,Z1765⟩,⟨(R Z2611 u122 122),Z6801,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3903 u84 84),Z7523,(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5027,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1924,Z5610,Z1924,Z1924⟩,⟨(R u126 Z2818 126),Z6910,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z519,Z4216,Z7749,Z519⟩,⟨Z1365,(R Z5142 u84 84),Z1365,Z1365⟩,⟨(R u57 Z2086 57),Z5715,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),Z7056,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4470,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1580,Z5271,Z1580,Z1580⟩,⟨Z2330,Z6715,Z2330,Z2330⟩,⟨Z3496,Z7194,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3735,Z7383,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z996 u52 52),(R Z4911 u84 84),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1813,Z5523,Z1813,Z1813⟩,⟨(R u116 Z2648 116),Z6831,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4076,Z7577,(R u7 Z339 7)⟩,⟨Z1193,(R Z5062 u84 84),Z1193,Z1193⟩,⟨Z1969,Z5632,Z1969,Z1969⟩,⟨(R u127 Z2866 127),Z6936,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R u12 Z569 12) u44 44),Z4322,Z7818,(R (R u12 Z569 12) u44 44)⟩,⟨Z1387,(R Z5166 u84 84),Z1387,Z1387⟩,⟨(R (R Z2161 u46 46) u58 58),Z5754,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3322,Z7088,Z3322,Z3322⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4508,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1637,Z5419,Z1637,Z1637⟩,⟨(R u126 Z2394 126),Z6738,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3525,Z7221,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3606,(R Z7269 u111 111),(R u65 Z20 65)⟩,⟨Z864,Z4566,Z864,Z864⟩,⟨(R u65 Z1700 65),Z5446,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6764,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3805,Z7455,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,Z4977,Z1077,Z1077⟩,⟨(R u116 Z1854 116),Z5560,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2735,Z6868,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z398 1),(R Z4136 u84 84),Z7635,(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5104 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u71 Z2013 71),Z5665,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6986,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z654,Z4372,Z654,Z654⟩,⟨(R u90 Z1424 90),Z5223,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 Z2217 108),Z5796,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3388,Z7145,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z7301,(R u1 Z36 1)⟩,⟨Z922,Z4627,Z922,Z922⟩,⟨Z1752,Z5473,Z1752,Z1752⟩,⟨Z2556,Z6786,Z2556,Z2556⟩⟩,⟨⟨Z294,Z3858,Z7494,Z294⟩,⟨(R Z1123 u94 94),Z5000,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1895,Z5592,Z1895,Z1895⟩,⟨(R Z2769 u125 125),Z6894,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4172 u84 84),Z7706,(R Z465 u26 26)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5127 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u120 Z2062 120),Z5688,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3047 121),Z7039,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z701 u94 94),Z4434,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5251,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 Z2285 108),Z5833,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3449,Z7177,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3694,Z7338,(R u65 Z69 65)⟩,⟨Z972,Z4686,Z972,Z972⟩,⟨Z1770,Z5495,Z1770,Z1770⟩,⟨Z2632,Z6810,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),Z3939,Z7540,(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),Z5037,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1937,Z5615,Z1937,Z1937⟩,⟨(R (R Z2850 u56 56) u63 63),Z6918,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R Z543 u76 76),Z4224,Z7769,(R Z543 u76 76)⟩,⟨Z1372,(R Z5149 u84 84),Z1372,Z1372⟩,⟨(R u121 Z2115 121),Z5725,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7061,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z770 12),Z4478,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u127 Z1592 127),Z5283,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6719,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3503,(R Z7199 u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3754,Z7399,(R u12 Z159 12)⟩,⟨Z1032,(R Z4917 u84 84),Z1032,Z1032⟩,⟨Z1817,Z5527,Z1817,Z1817⟩,⟨Z2655,Z6839,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z343 7),Z4086,Z7582,(R u7 Z343 7)⟩,⟨(R Z1205 u56 56),(R Z5068 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1974,Z5638,Z1974,Z1974⟩,⟨(R u120 Z2907 120),Z6940,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z609,Z4330,(R Z7834 u111 111),Z609⟩,⟨Z1391,(R Z5173 u84 84),Z1391,Z1391⟩,⟨(R u108 Z2166 108),Z5759,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3328,Z7099,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z814 1),Z4520,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5424,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2406,Z6743,Z2406,Z2406⟩,⟨Z3546,Z7231,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,Z7248,(R u1 Z6 1)⟩,⟨(R u1 Z830 1),Z4530,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u1 Z1663 1),Z5432,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2426 u63 63),Z6750,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R Z190 u84 84),Z3776,Z7413,(R Z190 u84 84)⟩,⟨Z1051,Z4931,Z1051,Z1051⟩,⟨Z1831,Z5538,Z1831,Z1831⟩,⟨Z2665,Z6847,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z364 71),Z4096,Z7599,(R u71 Z364 71)⟩,⟨(R u120 Z1217 120),(R Z5090 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u7 Z1984 7),Z5648,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6953,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z631,Z4342,Z631,Z631⟩,⟨(R u12 Z1400 12),(R Z5181 u84 84),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u108 Z2175 108),Z5769,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3353,Z7110,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7280 u111 111),(R u65 Z25 65)⟩,⟨(R Z885 u26 26),Z4584,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1712,Z5454,Z1712,Z1712⟩,⟨(R u57 Z2521 57),Z6770,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z264,Z3823,Z7468,Z264⟩,⟨(R (R Z1100 u30 30) u54 54),Z4986,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5570,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6877,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4146 u84 84),Z7660,(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5111 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2031,Z5672,Z2031,Z2031⟩,⟨(R u121 Z2962 121),Z7003,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4392,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1458,Z5235,Z1458,Z1458⟩,⟨Z2235,Z5807,Z2235,Z2235⟩,⟨Z3427,Z7153,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,Z7311,(R u1 Z41 1)⟩,⟨Z941,Z4644,Z941,Z941⟩,⟨Z1758,Z5479,Z1758,Z1758⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6794,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3863,Z7504,(R u7 Z304 7)⟩,⟨Z1129,Z5008,Z1129,Z1129⟩,⟨Z1911,Z5600,Z1911,Z1911⟩,⟨(R u126 Z2806 126),Z6901,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u90 Z486 90),Z4200,(R Z7720 u111 111),(R u90 Z486 90)⟩,⟨Z1349,(R Z5132 u84 84),Z1349,Z1349⟩,⟨Z2071,Z5696,Z2071,Z2071⟩,⟨(R u121 Z3058 121),Z7045,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4446,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1559,Z5260,Z1559,Z1559⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5845,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3458,Z7182,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3712,Z7356,(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,Z4714,Z981,Z981⟩,⟨Z1788,Z5509,Z1788,Z1788⟩,⟨(R u116 Z2640 116),Z6817,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4054,Z7556,(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5045,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1956,Z5621,Z1956,Z1956⟩,⟨(R u120 Z2855 120),Z6923,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u12 Z551 12),Z4234,Z7786,(R u12 Z551 12)⟩,⟨Z1377,(R Z5155 u84 84),Z1377,Z1377⟩,⟨(R u121 Z2125 121),Z5734,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7072,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 Z777 12),Z4488,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1611,Z5294,Z1611,Z1611⟩,⟨(R u126 Z2382 126),Z6725,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3512,Z7208,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,Z7252,(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z4548,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1674 1),Z5437,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2463,Z6754,Z2463,Z2463⟩⟩,⟨⟨Z194,Z3783,Z7434,Z194⟩,⟨Z1067,Z4956,Z1067,Z1067⟩,⟨(R u108 Z1846 108),Z5547,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2700 116),Z6857,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4108,(R Z7609 u111 111),(R u71 Z368 71)⟩,⟨(R u120 Z1228 120),(R Z5094 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u7 Z1992 7),Z5656,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6965,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R Z646 u79 79),Z4350,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u12 Z1404 12),Z5209,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2189,Z5775,Z2189,Z2189⟩,⟨Z3373,Z7122,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7294,(R u65 Z29 65)⟩,⟨(R u90 Z899 90),Z4596,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1729,Z5462,Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z6774,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z268,Z3833,Z7478,Z268⟩,⟨Z1108,Z4992,Z1108,Z1108⟩,⟨Z1871,Z5579,Z1871,Z1871⟩,⟨Z2755,Z6887,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z430 65),(R Z4154 u84 84),Z7668,(R u65 Z430 65)⟩,⟨(R u90 Z1316 90),(R Z5117 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2048,Z5678,Z2048,Z2048⟩,⟨(R u57 Z3020 57),Z7016,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z682,Z4408,Z682,Z682⟩,⟨(R (R Z1470 u30 30) u61 61),Z5240,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2271 108),Z5818,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3437,(R Z7160 u111 111),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,Z7322,(R u65 Z62 65)⟩,⟨Z961,Z4658,Z961,Z961⟩,⟨Z1762,Z5484,Z1762,Z1762⟩,⟨(R u116 Z2598 116),Z6798,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3881,Z7513,(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),Z5017,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1921,Z5606,Z1921,Z1921⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6906,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u12 Z499 12),Z4210,Z7743,(R u12 Z499 12)⟩,⟨Z1362,(R Z5139 u84 84),Z1362,Z1362⟩,⟨(R u120 Z2076 120),Z5710,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R (R Z3095 u44 44) u52 52) u58 58),(R Z7050 u111 111),(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R (R Z3095 u44 44) u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z719 7),Z4456,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1577 u63 63),Z5268,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5864,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3488,Z7189,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3719,Z7370,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z992 u52 52),(R Z4908 u84 84),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1797,Z5519,Z1797,Z1797⟩,⟨(R u116 Z2645 116),Z6822,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4070,Z7570,(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z5058 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1965,Z5627,Z1965,Z1965⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6929 u111 111),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u12 Z558 12),Z4248,Z7802,(R u12 Z558 12)⟩,⟨Z1384,(R Z5161 u84 84),Z1384,Z1384⟩,⟨Z2136,Z5743,Z2136,Z2136⟩,⟨Z3318,Z7076,Z3318,Z3318⟩⟩,⟨⟨Z800,Z4498,Z800,Z800⟩,⟨(R u64 Z1616 64),Z5305,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u126 Z2390 126),Z6733,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,Z7217,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3594,Z7265,(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z4560,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),Z5443,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2493 108),Z6759,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3792,Z7446,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,Z4964,Z1074,Z1074⟩,⟨(R u116 Z1850 116),Z5553,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6863,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z387,(R Z4130 u84 84),(R Z7620 u111 111),Z387⟩,⟨(R u57 Z1251 57),(R Z5098 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u7 Z1997 7),Z5661,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z6976,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4356,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u12 Z1414 12),Z5215,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2209,Z5784,Z2209,Z2209⟩,⟨Z3384,Z7131,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,Z7298,(R u65 Z33 65)⟩,⟨(R u90 Z910 90),Z4616,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1743,Z5467,Z1743,Z1743⟩,⟨(R u121 Z2548 121),Z6782,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z288,Z3840,Z7491,Z288⟩,⟨Z1115,Z4996,Z1115,Z1115⟩,⟨Z1888,Z5589,Z1888,Z1888⟩,⟨Z2764,Z6891,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z441 12),(R Z4164 u84 84),Z7691,(R u12 Z441 12)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5121 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2055 u56 56),Z5683,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3033 57),Z7026,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z693,Z4426,Z693,Z693⟩,⟨Z1487,Z5248,Z1487,Z1487⟩,⟨(R u108 Z2279 108),Z5826,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3445,Z7174,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,Z7333,(R u65 Z66 65)⟩,⟨(R Z968 u84 84),Z4674,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1766,Z5490,Z1766,Z1766⟩,⟨Z2613,Z6806,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z318 71),Z3915,Z7525,(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),Z5030,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1925,Z5611,Z1925,Z1925⟩,⟨Z2825,Z6911,Z2825,Z2825⟩⟩,⟨⟨Z535,Z4218,Z7753,Z535⟩,⟨Z1366,(R Z5144 u84 84),Z1366,Z1366⟩,⟨(R u57 Z2089 57),Z5717,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7058,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4472,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1583 127),Z5273,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2339,Z6716,Z2339,Z2339⟩,⟨Z3498,Z7195,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3737,(R Z7385 u111 111),(R u12 Z155 12)⟩,⟨Z1023,(R Z4912 u84 84),Z1023,Z1023⟩,⟨Z1814,Z5524,Z1814,Z1814⟩,⟨(R u116 Z2649 116),Z6832,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4078,Z7578,(R u7 Z340 7)⟩,⟨Z1194,(R Z5063 u84 84),Z1194,Z1194⟩,⟨Z1971,Z5633,Z1971,Z1971⟩,⟨(R u127 Z2868 127),Z6937,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z599,Z4324,(R Z7820 u111 111),Z599⟩,⟨Z1388,(R Z5168 u84 84),Z1388,Z1388⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5755,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3325,Z7089,Z3325,Z3325⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4514,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1638,Z5420,Z1638,Z1638⟩,⟨Z2396,Z6740,Z2396,Z2396⟩,⟨Z3528,Z7222,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3608,Z7272,(R u65 Z21 65)⟩,⟨Z871,Z4568,Z871,Z871⟩,⟨(R u65 Z1701 65),Z5447,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z6765,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3806,Z7461,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z4979,Z1079,Z1079⟩,⟨Z1857,Z5564,Z1857,Z1857⟩,⟨Z2738,Z6869,Z2738,Z2738⟩⟩,⟨⟨(R u1 Z402 1),(R Z4138 u84 84),Z7637,(R u1 Z402 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5105 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u71 Z2016 71),Z5666,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z6987,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z657,Z4374,Z657,Z657⟩,⟨Z1427,Z5224,Z1427,Z1427⟩,⟨(R u108 Z2219 108),Z5800,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3390,Z7146,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,Z7307,(R u1 Z37 1)⟩,⟨Z926,Z4628,Z926,Z926⟩,⟨Z1753,Z5474,Z1753,Z1753⟩,⟨Z2560,Z6787,Z2560,Z2560⟩⟩,⟨⟨Z295,Z3859,Z7495,Z295⟩,⟨(R Z1124 u94 94),Z5004,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1897,Z5593,Z1897,Z1897⟩,⟨(R Z2770 u125 125),Z6895,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4176 u84 84),Z7707,(R u90 Z472 90)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5128 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u120 Z2064 120),Z5689,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3048 121),Z7040,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z702 u94 94),Z4438,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5252,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2289 108),Z5838,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3451,Z7178,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,(R Z7340 u111 111),(R u65 Z70 65)⟩,⟨Z973,Z4688,Z973,Z973⟩,⟨Z1771,Z5497,Z1771,Z1771⟩,⟨Z2633,Z6811,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z325 71),Z3942,Z7541,(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z5038,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5617,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2851 u63 63),Z6919,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4226,Z7770,(R (R Z544 u76 76) u79 79)⟩,⟨Z1373,(R Z5150 u84 84),Z1373,Z1373⟩,⟨(R u121 Z2117 121),Z5726,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7062,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z771 12),Z4480,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u127 Z1594 127),Z5285,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2346 u125 125),Z6720,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3505,Z7203,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3756,Z7400,(R u12 Z161 12)⟩,⟨Z1044,(R Z4919 u84 84),Z1044,Z1044⟩,⟨Z1818,Z5528,Z1818,Z1818⟩,⟨Z2656,Z6840,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z344 7),Z4088,Z7589,(R u7 Z344 7)⟩,⟨(R Z1206 u56 56),(R Z5069 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1975,Z5639,Z1975,Z1975⟩,⟨(R u120 Z2908 120),Z6947,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z615,Z4332,Z615,Z615⟩,⟨Z1392,(R Z5174 u84 84),Z1392,Z1392⟩,⟨Z2167,Z5762,Z2167,Z2167⟩,⟨Z3337,Z7100,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z817 1),Z4522,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5425,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2408,(R Z6745 u111 111),Z2408,Z2408⟩,⟨Z3547,Z7232,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,Z7249,(R u1 Z7 1)⟩,⟨Z833,Z4532,Z833,Z833⟩,⟨(R u1 Z1666 1),Z5433,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2427 u63 63),Z6751,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3778,Z7417,(R (R Z191 u76 76) u84 84)⟩,⟨Z1053,Z4935,Z1053,Z1053⟩,⟨(R (R Z1842 u44 44) u52 52),Z5540,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6849,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4098,Z7605,(R u71 Z365 71)⟩,⟨Z1222,(R Z5091 u84 84),Z1222,Z1222⟩,⟨(R u7 Z1986 7),Z5653,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6959,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z632,Z4344,Z632,Z632⟩,⟨Z1401,(R Z5183 u84 84),Z1401,Z1401⟩,⟨(R u108 Z2177 108),Z5770,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3357,Z7112,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,Z7282,(R u65 Z26 65)⟩,⟨Z887,Z4590,Z887,Z887⟩,⟨Z1723,Z5457,Z1723,Z1723⟩,⟨(R u57 Z2522 57),Z6771,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z265,Z3824,Z7469,Z265⟩,⟨(R (R Z1101 u30 30) u54 54),Z4987,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 Z1862 108),Z5572,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2746,Z6884,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z424 65),(R Z4148 u84 84),Z7661,(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z5113 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2035,Z5673,Z2035,Z2035⟩,⟨(R u121 Z2963 121),Z7009,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4396,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1461,Z5236,Z1461,Z1461⟩,⟨(R Z2241 u111 111),Z5809,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3428,(R Z7155 u111 111),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,Z7314,(R u1 Z42 1)⟩,⟨Z942,Z4650,Z942,Z942⟩,⟨Z1759,Z5481,Z1759,Z1759⟩,⟨(R u116 Z2589 116),Z6795,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3866,Z7506,(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z5010,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1914,Z5601,Z1914,Z1914⟩,⟨(R u126 Z2807 126),Z6902,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4204,Z7735,(R Z488 u76 76)⟩,⟨Z1355,(R Z5133 u84 84),Z1355,Z1355⟩,⟨(R u120 Z2072 120),Z5698,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3059 121),Z7046,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4448,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1564,Z5261,Z1564,Z1564⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5848,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3469,Z7183,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3713,Z7357,(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,Z4716,Z982,Z982⟩,⟨Z1789,Z5514,Z1789,Z1789⟩,⟨(R u116 Z2642 116),Z6818,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4056,Z7567,(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1171 71),Z5047,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1957,Z5623,Z1957,Z1957⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6924,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u12 Z552 12),Z4236,Z7797,(R u12 Z552 12)⟩,⟨Z1378,(R Z5157 u84 84),Z1378,Z1378⟩,⟨(R u121 Z2126 121),Z5736,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7073,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z782,Z4490,Z782,Z782⟩,⟨Z1612,Z5296,Z1612,Z1612⟩,⟨(R u126 Z2384 126),Z6726,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3515,Z7209,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,(R Z7254 u111 111),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z4554,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1675 1),Z5438,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u64 Z2464 64),Z6756,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3784,Z7438,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,Z4959,Z1070,Z1070⟩,⟨(R u116 Z1847 116),Z5549,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6858,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4114,Z7612,(R u71 Z369 71)⟩,⟨(R Z1229 u84 84),(R Z5095 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1993 7),Z5657,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z6971,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z647 u79 79),Z4353,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u12 Z1411 12),Z5210,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2200,Z5777,Z2200,Z2200⟩,⟨Z3375,Z7123,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,Z7295,(R u65 Z30 65)⟩,⟨(R u90 Z907 90),Z4598,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1735,Z5464,Z1735,Z1735⟩,⟨(R u121 Z2542 121),Z6779,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z269,Z3835,(R Z7480 u111 111),Z269⟩,⟨Z1109,Z4993,Z1109,Z1109⟩,⟨Z1873,Z5582,Z1873,Z1873⟩,⟨Z2757,Z6888,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z431 65),(R Z4158 u84 84),Z7673,(R u65 Z431 65)⟩,⟨(R u90 Z1317 90),(R Z5118 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2052,Z5680,Z2052,Z2052⟩,⟨(R u57 Z3021 57),Z7017,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z685,Z4414,Z685,Z685⟩,⟨(R (R Z1472 u30 30) u61 61),Z5241,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2273 108),Z5819,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3439,Z7162,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,Z7326,(R u65 Z63 65)⟩,⟨(R Z964 u84 84),Z4660,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1763,Z5486,Z1763,Z1763⟩,⟨(R u116 Z2599 116),Z6799,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3887,Z7515,(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5019,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1922,Z5608,Z1922,Z1922⟩,⟨(R u126 Z2815 126),Z6907,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u12 Z500 12),Z4212,Z7747,(R u12 Z500 12)⟩,⟨Z1363,(R Z5140 u84 84),Z1363,Z1363⟩,⟨Z2078,Z5711,Z2078,Z2078⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7053,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u7 Z720 7),Z4462,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1578 u63 63),Z5269,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6713,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3491,Z7190,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3722,Z7372,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z994 u52 52),(R Z4909 u84 84),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1799,Z5521,Z1799,Z1799⟩,⟨(R u116 Z2646 116),Z6823,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4072,Z7572,(R u7 Z337 7)⟩,⟨Z1182,(R Z5059 u84 84),Z1182,Z1182⟩,⟨Z1966,Z5628,Z1966,Z1966⟩,⟨(R u127 Z2862 127),Z6933,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u12 Z560 12),Z4316,Z7803,(R u12 Z560 12)⟩,⟨Z1385,(R Z5163 u84 84),Z1385,Z1385⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5745,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3319,Z7077,Z3319,Z3319⟩⟩,⟨⟨Z804,Z4500,Z804,Z804⟩,⟨Z1623,Z5308,Z1623,Z1623⟩,⟨(R u126 Z2391 126),Z6735,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,Z7219,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z7266,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z4562,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z5444,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2495,(R Z6761 u111 111),Z2495,Z2495⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3801,Z7447,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,Z4972,Z1075,Z1075⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5557,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2719,Z6864,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z389 1),(R Z4131 u84 84),Z7622,(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),(R Z5100 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2007 71),Z5663,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z6982,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z652,Z4362,Z652,Z652⟩,⟨(R Z1416 u26 26),Z5218,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2212 u44 44),Z5790,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3385,Z7132,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z7299,(R u65 Z34 65)⟩,⟨(R Z913 u84 84),Z4624,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1744,Z5469,Z1744,Z1744⟩,⟨(R u121 Z2550 121),Z6783,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z289,Z3841,Z7492,Z289⟩,⟨Z1118,Z4997,Z1118,Z1118⟩,⟨Z1893,Z5590,Z1893,Z1893⟩,⟨(R Z2766 u125 125),Z6892,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z447,(R Z4166 u84 84),Z7699,Z447⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5123 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2058,Z5685,Z2058,Z2058⟩,⟨(R u57 Z3034 57),Z7037,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z696,Z4428,Z696,Z696⟩,⟨(R (R Z1495 u94 94) u125 125),Z5249,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 Z2280 108),Z5828,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3446,Z7175,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,Z7334,(R u65 Z67 65)⟩,⟨Z969,Z4676,Z969,Z969⟩,⟨Z1767,Z5492,Z1767,Z1767⟩,⟨Z2626,Z6807,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z319 71),Z3918,Z7530,(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z5034,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1928,Z5612,Z1928,Z1928⟩,⟨(R Z2848 u56 56),Z6912,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4220,Z7754,(R (R Z540 u76 76) u79 79)⟩,⟨Z1369,(R Z5146 u84 84),Z1369,Z1369⟩,⟨(R u57 Z2095 57),Z5720,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3255 127),Z7059,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z758,Z4474,Z758,Z758⟩,⟨(R u127 Z1586 127),Z5275,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6717,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3500,Z7196,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3738,Z7387,(R u12 Z156 12)⟩,⟨Z1025,(R Z4914 u84 84),Z1025,Z1025⟩,⟨Z1815,Z5525,Z1815,Z1815⟩,⟨Z2651,Z6833,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z341 7),Z4080,Z7580,(R u7 Z341 7)⟩,⟨Z1199,(R Z5064 u84 84),Z1199,Z1199⟩,⟨Z1972,Z5634,Z1972,Z1972⟩,⟨(R u127 Z2869 127),Z6938,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z602,Z4326,(R Z7824 u111 111),Z602⟩,⟨Z1389,(R Z5170 u84 84),Z1389,Z1389⟩,⟨(R u108 Z2163 108),Z5756,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3326,Z7090,Z3326,Z3326⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4516,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1640,Z5421,Z1640,Z1640⟩,⟨Z2402,Z6741,Z2402,Z2402⟩,⟨Z3534,Z7227,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3609,Z7273,(R u65 Z22 65)⟩,⟨Z876,Z4570,Z876,Z876⟩,⟨(R u65 Z1703 65),Z5448,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6766,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z247,Z3818,Z7462,Z247⟩,⟨Z1082,Z4982,Z1082,Z1082⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5566,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6871 u111 111),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4142 u84 84),Z7644,(R u65 Z415 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5106 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u71 Z2019 71),Z5667,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6993,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z663,Z4376,Z663,Z663⟩,⟨(R u90 Z1433 90),Z5225,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 Z2223 108),Z5802,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3417,Z7147,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,Z7308,(R u1 Z38 1)⟩,⟨Z932,Z4630,Z932,Z932⟩,⟨Z1755,Z5475,Z1755,Z1755⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6788,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z296,Z3860,Z7501,Z296⟩,⟨(R Z1126 u94 94),Z5005,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1899,Z5594,Z1899,Z1899⟩,⟨(R Z2771 u125 125),Z6896,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4182 u84 84),Z7712,(R u90 Z476 90)⟩,⟨Z1341,(R Z5129 u84 84),Z1341,Z1341⟩,⟨Z2067,Z5691,Z2067,Z2067⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7041,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z703 u94 94),Z4440,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1499 u125 125),Z5253,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5839,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3452,Z7179,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,Z7342,(R u65 Z71 65)⟩,⟨Z975,Z4696,Z975,Z975⟩,⟨Z1773,Z5499,Z1773,Z1773⟩,⟨(R Z2634 u52 52),Z6812,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z3946,Z7546,(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),Z5040,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1951,Z5618,Z1951,Z1951⟩,⟨(R u120 Z2852 120),Z6920,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u12 Z547 12),Z4228,Z7776,(R u12 Z547 12)⟩,⟨Z1374,(R Z5151 u84 84),Z1374,Z1374⟩,⟨(R u121 Z2119 121),Z5730,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7063,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z773,Z4482,Z773,Z773⟩,⟨(R u127 Z1597 127),Z5290,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6721,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3506,Z7204,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z164,Z3757,Z7405,Z164⟩,⟨Z1046,Z4925,Z1046,Z1046⟩,⟨Z1819,Z5530,Z1819,Z1819⟩,⟨Z2657,Z6841,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z361 71),Z4090,Z7590,(R u71 Z361 71)⟩,⟨(R Z1207 u56 56),(R Z5071 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z1976,Z5641,Z1976,Z1976⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6949,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z620,Z4334,Z620,Z620⟩,⟨Z1393,(R Z5176 u84 84),Z1393,Z1393⟩,⟨Z2169,Z5764,Z2169,Z2169⟩,⟨Z3339,Z7101,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z823 1),Z4524,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5427,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2412,Z6747,Z2412,Z2412⟩,⟨Z3550,Z7241,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38325 ok38325)
