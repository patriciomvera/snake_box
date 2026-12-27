import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s26086 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035947767908483083) (lf 90117) (lf 90117)) (node (lf 15637815433) (lf 9150449850652492824628) (lf 15637815433) (lf 15637815433)) (node (lf 14966907031) (lf 101164465717260) (lf 14966907031) (lf 14966907031)) (lf 3277089)) (node (node (lf 1695883) (lf 8633850929201975492632) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 1035927976699265078) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6778806307) (lf 792724799788285990) (lf 6778806307) (lf 6778806307)) (lf 3539301)) (node (node (lf 10268893321) (lf 9150359765465805717532) (lf 10268893321) (lf 10268893321)) (node (lf 16711622809) (lf 128651317035080) (lf 16711622809) (lf 16711622809)) (node (lf 62129856897071) (lf 999907975236354118) (lf 62129856897071) (lf 62129856897071)) (lf 1080947480969019403)) (node (node (lf 123705863954589) (lf 810742497637990444) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 8191029983444245594120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2039929) (lf 1053941278180196404))) (node (node (node (lf 89070240874630) (lf 1117015861950873696) (lf 89070240874630) (lf 89070240874630)) (node (lf 11745452195) (lf 981883683269722164) (lf 11745452195) (lf 11745452195)) (node (lf 52232909840411) (lf 747680007421476886) (lf 52232909840411) (lf 52232909840411)) (lf 3178801)) (node (node (lf 3288604689) (lf 8043600154838469885976) (lf 3288604689) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 1053947873035092032) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13208400242012121219142) (lf 999890383050309670) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539313)) (node (node (lf 8043492070650799079562) (lf 8264961085922410414108) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548469) (lf 1035947769519194202) (lf 1548469) (lf 1548469)) (lf 1080995317913796814) (lf 85771235917852)) (node (node (lf 2617548835) (lf 8265006130714777223212) (lf 2617548835) (lf 2617548835)) (node (lf 15772377291) (lf 7305658325498614562824) (lf 15772377291) (lf 15772377291)) (lf 1720444884563640382) (lf 100062269456395))) (node (node (node (lf 9740205138888510980100) (lf 1053968763756265483) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488486564) (lf 9150639001836842729524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123710025195727) (lf 828753601236353050) (lf 123710025195727) (lf 123710025195727)) (lf 3440961)) (node (node (lf 5570224147) (lf 1080947480969412632) (lf 5570224147) (lf 5570224147)) (node (lf 20669964338) (lf 1080969471202197568) (lf 20669964338) (lf 20669964338)) (node (lf 9076870068535266164902) (lf 1044943977012838448) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408255)) (node (node (lf 6375612447) (lf 1035913683047874588) (lf 6375612447) (lf 6375612447)) (node (lf 12953575599) (lf 8855491120846208843872) (lf 12953575599) (lf 12953575599)) (lf 132507057856721) (lf 94567328710700)) (node (node (lf 10773348923200854310916) (lf 981879285223211052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5302214727) (lf 8191210127429340741640) (lf 5302214727) (lf 5302214727)) (lf 3547567) (lf 105562445217856))) (node (node (node (lf 9887652997286160605194) (lf 136348502573176) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879702695) (lf 1053942375476953142) (lf 11879702695) (lf 11879702695)) (node (lf 6510223393) (lf 1071984265401319456) (lf 6510223393) (lf 6510223393)) (lf 3211601)) (node (node (lf 10256632915856673923078) (lf 83571340247064) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653869361651925142) (lf 1035951066443415624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 129207851638955) (lf 15570763864) (lf 129207851638955) (lf 129207851638955)) (lf 819738698689216523)) (node (node (lf 14966841503) (lf 9150593952646429409308) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744801) (lf 9150639029324633423974) (lf 141300197744801) (lf 141300197744801)) (lf 2023603) (lf 819754091852234763)) (node (node (lf 127005875298467) (lf 819754093060210740) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 6272586616372495335436) (lf 1712209) (lf 1712209)) (lf 3293455) (lf 126452897726536)))) (node (node (node (node (lf 155659) (lf 119855828156506) (lf 155659) (lf 155659)) (node (lf 1044931881714614408) (lf 98962757976116) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16510599318) (lf 999876089399148556) (lf 16510599318) (lf 16510599318)) (lf 3211559)) (node (node (lf 1433759) (lf 6715425574329711493144) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 100064014663734) (lf 132503030849709) (lf 132503030849709)) (node (lf 15772442787) (lf 909828290939273254) (lf 15772442787) (lf 15772442787)) (lf 3359083)) (node (node (lf 12416458905) (lf 810733699665920028) (lf 12416458905) (lf 12416458905)) (node (lf 12685041835) (lf 1008926170010091610) (lf 12685041835) (lf 12685041835)) (node (lf 61030076833871) (lf 1071984267951456326) (lf 61030076833871) (lf 61030076833871)) (lf 83571339624459)) (node (node (lf 123705863938193) (lf 7084369473998944649260) (lf 123705863938193) (lf 123705863938193)) (node (lf 126457663250566) (lf 693629115311538184) (lf 126457663250566) (lf 126457663250566)) (lf 25233924184) (lf 1080962875944468532))) (node (node (node (lf 1105927) (lf 123153758814219) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8855446060660679245876) (lf 1417261) (lf 1417261)) (node (lf 122060489179290) (lf 127555698081814) (lf 122060489179290) (lf 122060489179290)) (lf 3391797)) (node (node (lf 10805715085) (lf 819738703521300504) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 8265123235300205346880) (lf 3557187603) (lf 3557187603)) (node (lf 128108608643239) (lf 1071984265803972646) (lf 128108608643239) (lf 128108608643239)) (lf 3375481)) (node (node (lf 1279039888305635340) (lf 9150404801462079504412) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559213) (lf 9150666044325327929434) (lf 12953559213) (lf 12953559213)) (lf 1076488969238724782) (lf 1080949679992307723)) (node (node (lf 12013838499) (lf 94564711465004) (lf 12013838499) (lf 12013838499)) (node (lf 14027415693) (lf 7010555456314998652936) (lf 14027415693) (lf 14027415693)) (lf 17249018081) (lf 1080963975187660854))) (node (node (node (lf 106507) (lf 1117019160754192486) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 1116991672091082804) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967070927) (lf 747685504979615776) (lf 14967070927) (lf 14967070927)) (lf 3162439)) (node (node (lf 10403111059) (lf 981868288362102808) (lf 10403111059) (lf 10403111059)) (node (lf 12685090997) (lf 9150620994035402981440) (lf 12685090997) (lf 12685090997)) (node (lf 16712016103) (lf 127555160703024) (lf 16712016103) (lf 16712016103)) (lf 100064618266635)) (node (node (lf 4228112407) (lf 85770363273244) (lf 4228112407) (lf 4228112407)) (node (lf 12819292319) (lf 1080987064327864416) (lf 12819292319) (lf 12819292319)) (lf 141303419117745) (lf 1008900880973791243)) (node (node (lf 12148056227) (lf 8855446056262632734764) (lf 12148056227) (lf 12148056227)) (node (lf 7449731143) (lf 909801897425715208) (lf 7449731143) (lf 7449731143)) (lf 3227913) (lf 1116998269764829248))) (node (node (node (lf 11611119757) (lf 702645109585575960) (lf 11611119757) (lf 11611119757)) (node (lf 12819226795) (lf 8265123229802647207990) (lf 12819226795) (lf 12819226795)) (node (lf 123710025113761) (lf 1044928583044513828) (lf 123710025113761) (lf 123710025113761)) (lf 3227993)) (node (node (lf 12282159251) (lf 1053925884144992280) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719541) (lf 123153758814280) (lf 106115288719541) (lf 106115288719541)) (node (lf 1062978719843958954) (lf 7674737351848366751806) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 83572212432920)) (node (node (lf 53328528793625) (lf 1080949679992897564) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197695649) (lf 9150666053121420951658) (lf 141300197695649) (lf 141300197695649)) (lf 8523817079) (lf 981883680853491723)) (node (node (lf 15637733541) (lf 8486322028001467220020) (lf 15637733541) (lf 15637733541)) (node (lf 53331750363153) (lf 8781343810401557757964) (lf 53331750363153) (lf 53331750363153)) (lf 3277079) (lf 128651921014856)))) (node (node (node (node (lf 548883) (lf 123152013983755) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 1116991671688036404) (lf 1400875) (lf 1400875)) (node (lf 53332287234073) (lf 828750302432985110) (lf 53332287234073) (lf 53332287234073)) (lf 3162411)) (node (node (lf 1187857) (lf 8264952076524132401176) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 9150639002936354357302) (lf 11879686289) (lf 11879686289)) (node (lf 195719848542244) (lf 127555698212902) (lf 195719848542244) (lf 195719848542244)) (lf 3539307)) (node (node (lf 10404368998033136959498) (lf 8486313007608072929308) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819194011) (lf 9150593986731289870426) (lf 12819194011) (lf 12819194011)) (node (lf 110620845065368920025317422) (lf 1071971067906162768) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 819740903416971292)) (node (node (lf 123708011454609) (lf 819749696892747820) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852041) (lf 7305631303900850290696) (lf 48933703852041) (lf 48933703852041)) (lf 136905708339384) (lf 98964502642699))) (node (node (node (lf 581639) (lf 131948912345099) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 1053941275965554740) (lf 26941055082509) (lf 26941055082509)) (node (lf 794653) (lf 1044943975268007958) (lf 794653) (lf 794653)) (lf 3359031)) (node (node (lf 11879456905) (lf 8633941001194523066392) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 8855419045659984740416) (lf 12148170899) (lf 12148170899)) (node (lf 131407143526599) (lf 891806190613872682) (lf 131407143526599) (lf 131407143526599)) (lf 3473785)) (node (node (lf 12684861595) (lf 8265006121918684200988) (lf 12684861595) (lf 12684861595)) (node (lf 1564735) (lf 1053965465221365856) (lf 1564735) (lf 1564735)) (lf 202317723713584) (lf 85770362912779)) (node (node (lf 15235080355) (lf 1116987273641525292) (lf 15235080355) (lf 15235080355)) (node (lf 1712269) (lf 792708307113869320) (lf 1712269) (lf 1712269)) (lf 17248821441) (lf 100064887291958))) (node (node (node (lf 1155211) (lf 1117021359509012586) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 864791190724673590) (lf 4228259887) (lf 4228259887)) (node (lf 6510338137) (lf 855771896036704288) (lf 6510338137) (lf 6510338137)) (lf 3293511)) (node (node (lf 1286291) (lf 981868290106933272) (lf 1286291) (lf 1286291)) (node (lf 30239992635415) (lf 1008926169741606984) (lf 30239992635415) (lf 30239992635415)) (node (lf 61030076604459) (lf 108863999901766) (lf 61030076604459) (lf 61030076604459)) (lf 131950455947275)) (node (node (lf 10805829783) (lf 8634058096983858167836) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 1117019159478976612) (lf 175926223028272) (lf 175926223028272)) (lf 9445818464107209818288) (lf 1035922479140667403)) (node (node (lf 10846928735012479320070) (lf 1116987273641754668) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966989007) (lf 999873890375893000) (lf 14966989007) (lf 14966989007)) (lf 3178765) (lf 123151745351687))) (node (node (node (lf 81605370723245044590002182) (lf 9150287705672744402968) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 8855419040162426601526) (lf 16040583343) (lf 16040583343)) (node (lf 123709957996704) (lf 7674737337554715590692) (lf 123709957996704) (lf 123709957996704)) (lf 3318163)) (node (node (lf 18143619768329) (lf 6715389547731715719196) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639129) (lf 136347495727176) (lf 12416639129) (lf 12416639129)) (node (lf 15906726061) (lf 936853182003937342) (lf 15906726061) (lf 15906726061)) (lf 1008889885857349643)) (node (node (lf 35736342732817) (lf 9150620974244193681436) (lf 35736342732817) (lf 35736342732817)) (node (lf 9445602264933595545760) (lf 6051207670890045292552) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8523800631) (lf 1008905279020367883)) (node (node (lf 15637880999) (lf 819754096684089396) (lf 15637880999) (lf 15637880999)) (node (lf 101553901350691461298454544) (lf 828753600296828940) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3195163) (lf 136348502523976)))) (node (node (node (node (lf 1335431) (lf 1053965467167572064) (lf 1335431) (lf 1335431)) (node (lf 129204361732267) (lf 8486484157588052852788) (lf 129204361732267) (lf 129204361732267)) (node (lf 1794139) (lf 6272631657866327261206) (lf 1794139) (lf 1794139)) (lf 3440941)) (node (node (lf 5435957261) (lf 8855247886883911794712) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 981890277923422272) (lf 132503030833297) (lf 132503030833297)) (node (lf 61029808365639) (lf 8191246172719034187814) (lf 61029808365639) (lf 61029808365639)) (lf 3408241)) (node (node (lf 120407060603027) (lf 810733703289798684) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466222497946) (lf 1080983764853358682) (lf 104466222497946) (lf 104466222497946)) (lf 132507192058063) (lf 1008892084880637963)) (node (node (lf 8265006124671624773776) (lf 9150404810258172526636) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12175256455500754599946) (lf 7305649318299359805448) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1941693) (lf 864791193341919286))) (node (node (node (lf 1630343) (lf 136348770959460) (lf 1630343) (lf 1630343)) (node (lf 1351106279510409228) (lf 8634112153373526245428) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 69825364451359) (lf 127553415872534) (lf 69825364451359) (lf 69825364451359)) (lf 3309887)) (node (node (lf 14027202705) (lf 1008889885857742872) (lf 14027202705) (lf 14027202705)) (node (lf 1466531) (lf 8634085138372831739968) (lf 1466531) (lf 1466531)) (node (lf 135805726941351) (lf 127555698294832) (lf 135805726941351) (lf 135805726941351)) (lf 3219847)) (node (node (lf 846764701413228684) (lf 864776898818342940) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 69823216672815) (lf 8634112177562782056544) (lf 69823216672815) (lf 69823216672815)) (lf 141303419363561) (lf 819749699509993516)) (node (node (lf 1351717) (lf 8486484153190006341676) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 127555697967112) (lf 5436465227) (lf 5436465227)) (lf 3350935) (lf 981890277923356683))) (node (node (node (lf 1155085) (lf 1117024657037197319) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 981884780365283382) (lf 4228243495) (lf 4228243495)) (node (lf 53332690018337) (lf 8191291205416773091360) (lf 53332690018337) (lf 53332690018337)) (lf 3490121)) (node (node (lf 1482909) (lf 1008889887871205400) (lf 1482909) (lf 1482909)) (node (lf 105015777091735) (lf 1080983764853276744) (lf 105015777091735) (lf 105015777091735)) (node (lf 1630361895557480490) (lf 114361558040656) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 774702707851493400)) (node (node (lf 12819095707) (lf 1008892085149630492) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421857) (lf 128651317035108) (lf 106115691421857) (lf 106115691421857)) (lf 974899) (lf 1116987274648551468)) (node (node (lf 12282290339) (lf 9150638997438796218412) (lf 12282290339) (lf 12282290339)) (node (lf 16040714443) (lf 1071984263790706696) (lf 16040714443) (lf 16040714443)) (lf 3162383) (lf 6711476231))) (node (node (node (lf 1433745) (lf 774702703623634968) (lf 1433745) (lf 1433745)) (node (lf 62126769446959) (lf 8634085132875273601078) (lf 62126769446959) (lf 62126769446959)) (node (lf 1859683) (lf 127554355396644) (lf 1859683) (lf 1859683)) (lf 3375461)) (node (node (lf 1261056276323049494) (lf 8264916049926136627228) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 12416622745) (lf 1117019159478976584) (lf 12416622745) (lf 12416622745)) (node (lf 1957999) (lf 1044946177512521798) (lf 1957999) (lf 1957999)) (lf 1035911484024225803)) (node (node (lf 53330676293649) (lf 1116978477951549468) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033746499) (lf 7010438362724686807048) (lf 5033746499) (lf 5033746499)) (lf 16712130743) (lf 1035926877187244043)) (node (node (lf 15637880997) (lf 864790091213045812) (lf 15637880997) (lf 15637880997)) (node (lf 15101206673) (lf 765688908372852748) (lf 15101206673) (lf 15101206673)) (lf 3490077) (lf 1008926172627337306))))) (node (node (node (node (node (lf 155653) (lf 1080983766665396314) (lf 155653) (lf 155653)) (node (lf 15637880969) (lf 864790092957876276) (lf 15637880969) (lf 15637880969)) (node (lf 16577716375) (lf 7674737324360576057356) (lf 16577716375) (lf 16577716375)) (lf 3195173)) (node (node (lf 1302663) (lf 8855211858086892765208) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795126800) (lf 1053942375477182518) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7181492323) (lf 8191147093527231856678) (lf 7181492323) (lf 7181492323)) (lf 3359079)) (node (node (lf 12416393367) (lf 774704906270769180) (lf 12416393367) (lf 12416393367)) (node (lf 9150449853405433594008) (lf 1117024657037197384) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69826572574799) (lf 127556637098054) (lf 69826572574799) (lf 69826572574799)) (lf 1116976279532273688)) (node (node (lf 123705863954585) (lf 8633886968994110799916) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736546106405347334) (lf 1044917586049024008) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 206716307161176) (lf 1080962874132037639))) (node (node (node (lf 872488965) (lf 1117015860944044043) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 1008905279289163828) (lf 15772016811) (lf 15772016811)) (node (lf 122610245001371) (lf 6494019608349008805910) (lf 122610245001371) (lf 122610245001371)) (lf 3211569)) (node (node (lf 5436088337) (lf 819738701776470040) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 1080969471201968192) (lf 1466419) (lf 1466419)) (node (lf 13208400242012121219110) (lf 127554489614374) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359091)) (node (node (lf 1286173) (lf 819740900799725596) (lf 1286173) (lf 1286173)) (node (lf 1548461) (lf 8855491117547673960538) (lf 1548461) (lf 1548461)) (lf 1080995317913796782) (lf 1035913685262712860)) (node (node (lf 2885984291) (lf 9150449846254446313516) (lf 2885984291) (lf 2885984291)) (node (lf 129207314800843) (lf 7674593206973476683784) (lf 129207314800843) (lf 129207314800843)) (lf 1720444884563509310) (lf 100064887078966))) (node (node (node (lf 9740205143287027277830) (lf 1080990361923141643) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707655931444491223180) (lf 1053941277307781172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123710025195679) (lf 7453250302382673575962) (lf 123710025195679) (lf 123710025195679)) (lf 3473729)) (node (node (lf 1237139) (lf 1116976278525247512) (lf 1237139) (lf 1237139)) (node (lf 169328347856932) (lf 1116998268758032448) (lf 169328347856932) (lf 169328347856932)) (node (lf 9076870067985174806694) (lf 909823887658270768) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441023)) (node (node (lf 2080595991) (lf 1053928081825792028) (lf 2080595991) (lf 2080595991)) (node (lf 12953575583) (lf 9150639026026098540640) (lf 12953575583) (lf 12953575583)) (lf 132507057660081) (lf 981879285827190828)) (node (node (lf 10773348927598900822020) (lf 1008900881242652716) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6375989323) (lf 7674737322161552801800) (lf 6375989323) (lf 6375989323)) (lf 3383707) (lf 1035933476472012864))) (node (node (node (lf 95118293082253) (lf 136347898544139) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 1080963973643829302) (lf 12819243183) (lf 12819243183)) (node (lf 53332287299617) (lf 828753601907441700) (lf 53332287299617) (lf 53332287299617)) (lf 3244369)) (node (node (lf 10256632915856606773254) (lf 8634112137980363456536) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 1053965465221333064) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1071986469458690250) (lf 130854232637528) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 864774700399067160)) (node (node (lf 1318945) (lf 1008892086894460956) (lf 1318945) (lf 1318945)) (node (lf 106115557171377) (lf 1053968765098475622) (lf 106115557171377) (lf 106115557171377)) (lf 1859763) (lf 864790088797028363)) (node (node (lf 8486322024707295297670) (lf 8043600170231632674868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412361) (lf 828747003226963980) (lf 53331750412361) (lf 53331750412361)) (lf 3326223) (lf 126450682888203)))) (node (node (node (node (lf 286731) (lf 119856096591962) (lf 286731) (lf 286731)) (node (lf 1044936279761125512) (lf 1035926877187407924) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16510402710) (lf 127552744783884) (lf 16510402710) (lf 16510402710)) (lf 3227943)) (node (node (lf 1695903) (lf 7084360455804573614104) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 8634112154473037873206) (lf 12953460911) (lf 12953460911)) (node (lf 128658297348258) (lf 936849888703545382) (lf 128658297348258) (lf 128658297348258)) (lf 3391851)) (node (node (lf 12416393353) (lf 8043591149838238384156) (lf 12416393353) (lf 12416393353)) (node (lf 12684976283) (lf 8486511200076538052698) (lf 12684976283) (lf 12684976283)) (node (lf 69826438324303) (lf 127556905533514) (lf 69826438324303) (lf 69826438324303)) (lf 774704900767711243)) (node (node (lf 123708011454621) (lf 819749695013699628) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852103) (lf 6493974564656153624584) (lf 48933703852103) (lf 48933703852103)) (lf 140754200477928) (lf 1116991672695062580))) (node (node (node (lf 73735) (lf 126450683117579) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 9150593965840568942644) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698496154) (lf 7674737329858134196246) (lf 14698496154) (lf 14698496154)) (lf 3424565)) (node (node (lf 11879456909) (lf 864774696171208728) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 981890278594658368) (lf 12282405043) (lf 12282405043)) (node (lf 135805726957799) (lf 792726998811541546) (lf 135805726957799) (lf 135805726957799)) (lf 3408249)) (node (node (lf 10805813403) (lf 819740902544556060) (lf 10805813403) (lf 10805813403)) (node (lf 12953559197) (lf 1080983765792981082) (lf 12953559197) (lf 12953559197)) (lf 1974385) (lf 1116978478555529244)) (node (node (lf 15235063971) (lf 1035922479140896812) (lf 15235063971) (lf 15235063971)) (node (lf 1941707) (lf 7305703361494888349704) (lf 1941707) (lf 1941707)) (lf 17249018049) (lf 1080963973643681803))) (node (node (node (lf 221195) (lf 126452293746699) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 864791188845625398) (lf 1433647) (lf 1433647)) (node (lf 14967070879) (lf 1044931881311010848) (lf 14967070879) (lf 14967070879)) (lf 3211591)) (node (node (lf 12013723795) (lf 8634058094784834912280) (lf 12013723795) (lf 12013723795)) (node (lf 12416622757) (lf 9150639008433912496192) (lf 12416622757) (lf 12416622757)) (node (lf 16712081641) (lf 1071953475720118320) (lf 16712081641) (lf 16712081641)) (lf 105562176487435)) (node (node (lf 6375596055) (lf 8265123215508996046876) (lf 6375596055) (lf 6375596055)) (node (lf 864796144030826654) (lf 1117015861346893920) (lf 864796144030826654) (lf 864796144030826654)) (lf 9445818464107210014928) (lf 1008900883859898412)) (node (node (lf 12148121765) (lf 9150593961442522431532) (lf 12148121765) (lf 12148121765)) (node (lf 7449862223) (lf 936823495189987336) (lf 7449862223) (lf 7449862223)) (lf 3260681) (lf 105562176995392))) (node (node (node (lf 774704907479523466) (lf 8043483061248158040088) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040452267) (lf 981884781036519478) (lf 16040452267) (lf 16040452267)) (node (lf 141302345490593) (lf 792723700276658212) (lf 141302345490593) (lf 141302345490593)) (lf 3277145)) (node (node (lf 12282224791) (lf 9150666008041444212760) (lf 12282224791) (lf 12282224791)) (node (lf 12416639157) (lf 126450683117640) (lf 12416639157) (lf 12416639157)) (node (lf 1071985919098699946) (lf 891817185730150462) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 981868290710913048)) (node (node (lf 53330676293663) (lf 1116978477548732444) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197630113) (lf 1117021358905032810) (lf 141300197630113) (lf 141300197630113)) (lf 8121147495) (lf 981883684142137396)) (node (node (lf 12416589991) (lf 8633895980591412068404) (lf 12416589991) (lf 12416589991)) (node (lf 62127843385361) (lf 720652912099065868) (lf 62127843385361) (lf 62127843385361)) (lf 3293463) (lf 131948912115719)))) (node (node (node (node (lf 548899) (lf 123154631262304) (lf 548899) (lf 548899)) (node (lf 10994466657705893576714) (lf 98964502806580) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 66526963769369) (lf 7010483406417541988374) (lf 66526963769369) (lf 66526963769369)) (lf 3195179)) (node (node (lf 1140957193) (lf 810731502521712664) (lf 1140957193) (lf 1140957193)) (node (lf 16174686381) (lf 1053942376819408950) (lf 16174686381) (lf 16174686381)) (node (lf 195719848542244) (lf 1071957877524906022) (lf 195719848542244) (lf 195719848542244)) (lf 3285391)) (node (node (lf 10671595675) (lf 8633886960198017777692) (lf 10671595675) (lf 10671595675)) (node (lf 12013887643) (lf 1008926171754922074) (lf 12013887643) (lf 12013887643)) (node (lf 132507192090855) (lf 1071984268622544976) (lf 132507192090855) (lf 132507192090855)) (lf 85770967253020)) (node (node (lf 7084274890716363292816) (lf 8486322023603420708908) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1477229061658452038) (lf 7674566185375712411656) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 140754200363192) (lf 98965375664180))) (node (node (node (lf 1122439) (lf 131950724382820) (lf 1122439) (lf 1122439)) (node (lf 1351106279510458404) (lf 1080962874132430900) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1826911) (lf 909809594007109654) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 14026940553) (lf 9150449835259330035736) (lf 14026940553) (lf 14026940553)) (node (lf 1499315) (lf 9150566950839874437184) (lf 1499315) (lf 1499315)) (node (lf 131407143526567) (lf 1044943976610185258) (lf 131407143526567) (lf 131407143526567)) (lf 3506553)) (node (node (lf 10805813389) (lf 864776897073512476) (lf 10805813389) (lf 10805813389)) (node (lf 69823350956087) (lf 1080987063388242016) (lf 69823350956087) (lf 69823350956087)) (lf 1657386792661942320) (lf 810742494416699403)) (node (node (lf 12013887651) (lf 94566456295468) (lf 12013887651) (lf 12013887651)) (node (lf 15906513037) (lf 891813890416492552) (lf 15906513037) (lf 15906513037)) (lf 1157561459784024256) (lf 105557948628999))) (node (node (node (lf 1269899) (lf 1117021358502264843) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 8855301946572114755638) (lf 7449485359) (lf 7449485359)) (node (lf 6510338129) (lf 891800693055733792) (lf 6510338129) (lf 6510338129)) (lf 3342663)) (node (node (lf 1482899) (lf 1008889886126374936) (lf 1482899) (lf 1482899)) (node (lf 34638307581975) (lf 119853479051336) (lf 34638307581975) (lf 34638307581975)) (node (lf 1630363545429098570) (lf 999907981276201030) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 136348502523915)) (node (node (lf 12819112095) (lf 8855419025868775440412) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 126452293746788) (lf 175926223028256) (lf 175926223028256)) (lf 9445818464106941382832) (lf 1053936877918584843)) (node (node (lf 10847144907794593103878) (lf 94566456524844) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040730831) (lf 127552476348424) (lf 16040730831) (lf 16040730831)) (lf 3195149) (lf 123154362794056))) (node (node (node (lf 1187979) (lf 6641602569237720039448) (lf 1187979) (lf 1187979)) (node (lf 8781505959783715651750) (lf 9150566945342316298294) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 140752589668512) (lf 891802892078989348) (lf 140752589668512) (lf 140752589668512)) (lf 3375457)) (node (node (lf 48930482233367) (lf 7084324429206577840156) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711622839) (lf 8456536136) (lf 16711622839) (lf 16711622839)) (node (lf 1974509) (lf 127556100227134) (lf 1974509) (lf 1974509)) (lf 1008889888743620632)) (node (node (lf 53330676293661) (lf 9150638988642703196188) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 6124994647185017716744) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7986798647) (lf 1008905281906409524)) (node (node (lf 12416589989) (lf 864790089333997620) (lf 12416589989) (lf 12416589989)) (node (lf 15101206735) (lf 7453232280287582666764) (lf 15101206735) (lf 15101206735)) (lf 3244315) (lf 136348770959432)))) (node (node (node (node (lf 1204363) (lf 1053965465221333003) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 8634058110177997701172) (lf 11611234467) (lf 11611234467)) (node (lf 6376087635) (lf 6493992586751244533782) (lf 6376087635) (lf 6376087635)) (lf 3457325)) (node (node (lf 2214731785) (lf 9150395792063801491480) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 1008911876090298432) (lf 12953460881) (lf 12953460881)) (node (lf 65428391780423) (lf 1044943976341749798) (lf 65428391780423) (lf 65428391780423)) (lf 3441009)) (node (node (lf 14698127515) (lf 7084369465202851627036) (lf 14698127515) (lf 14698127515)) (node (lf 103366039781530) (lf 1117012562409193562) (lf 103366039781530) (lf 103366039781530)) (lf 132507192058031) (lf 85768618082311)) (node (node (lf 8265006124671624741008) (lf 819749698637578284) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12175328513094792527882) (lf 738665111585325064) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 17181802684) (lf 100064886849590))) (node (node (node (lf 1122313) (lf 8456536071) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 9150620987438333214772) (lf 97318390292621) (lf 97318390292621)) (node (lf 12913153249393756454942) (lf 1071939182068957206) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3350935)) (node (node (lf 7674638256168252833928) (lf 83569595187224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466515) (lf 9150593972437638709312) (lf 1466515) (lf 1466515)) (node (lf 135805189808295) (lf 7674737344151785357360) (lf 135805189808295) (lf 135805189808295)) (lf 3416479)) (node (node (lf 2214846491) (lf 981870486714122268) (lf 2214846491) (lf 2214846491)) (node (lf 69823216672799) (lf 8855473106447699329120) (lf 69823216672799) (lf 69823216672799)) (lf 132507192074449) (lf 864785690750451723)) (node (node (lf 55528894341157) (lf 8634058105779951190060) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465223) (lf 7305766411889671651336) (lf 5436465223) (lf 5436465223)) (lf 3449251) (lf 1008911878707740736))) (node (node (node (lf 80999653353768227677749252) (lf 1117024658043895920) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 1008906378532159542) (lf 7449468967) (lf 7449468967)) (node (lf 53332689952801) (lf 1044949473497317408) (lf 53332689952801) (lf 53332689952801)) (lf 3162443)) (node (node (lf 98966516727954) (lf 1053925882802765848) (lf 98966516727954) (lf 98966516727954)) (node (lf 135802505339063) (lf 1117012562409111624) (lf 135802505339063) (lf 135802505339063)) (node (lf 131407546245347) (lf 999913478834339920) (lf 131407546245347) (lf 131407546245347)) (lf 774702701744422923)) (node (node (lf 14966579355) (lf 8486511165991677591580) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 1117024657037197412) (lf 106115691389089) (lf 106115691389089)) (lf 811059) (lf 1116987273641295883)) (node (node (lf 15503515811) (lf 9150666019036560490540) (lf 15503515811) (lf 15503515811)) (node (lf 14966972615) (lf 6051207673089068548108) (lf 14966972615) (lf 14966972615)) (lf 3211535) (lf 9060515912))) (node (node (node (lf 1695889) (lf 8043555118842196099096) (lf 1695889) (lf 1695889)) (node (lf 35737416605713) (lf 8855446061760190873654) (lf 35737416605713) (lf 35737416605713)) (node (lf 6913040483) (lf 1071984265669754916) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 10330573015638421454856) (lf 774704904525938716) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16711622837) (lf 126452293746760) (lf 16711622837) (lf 16711622837)) (node (lf 62129856929895) (lf 936857580050448454) (lf 62129856929895) (lf 62129856929895)) (lf 1053925882802143239)) (node (node (lf 87045020344130017658339344) (lf 810742495758942252) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1630279) (lf 7305586267904576503816) (lf 1630279) (lf 1630279)) (lf 2023655) (lf 1053941275965161479)) (node (node (lf 15637717129) (lf 8486367063997741006900) (lf 15637717129) (lf 15637717129)) (node (lf 16174948497) (lf 1044928581433901068) (lf 16174948497) (lf 16174948497)) (lf 3178785) (lf 119853479051271))))) (node (node (node (node (node (lf 286725) (lf 1117012562409111563) (lf 286725) (lf 286725)) (node (lf 828759099600830600) (lf 981883680853655604) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16510599366) (lf 891789697939456012) (lf 16510599366) (lf 16510599366)) (lf 3227941)) (node (node (lf 1433735) (lf 9150359763266782461976) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 1080963973644058678) (lf 11879702701) (lf 11879702701)) (node (lf 15772475619) (lf 855785095410728998) (lf 15772475619) (lf 15772475619)) (lf 3424615)) (node (node (lf 101715631349911) (lf 6715425576528734748700) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819341483) (lf 131949851967560) (lf 12819341483) (lf 12819341483)) (node (lf 69826572574767) (lf 1071965570348023878) (lf 69826572574767) (lf 69826572574767)) (lf 1116976279800709144)) (node (node (lf 123705863938201) (lf 9150395803058917769260) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736546106338197510) (lf 6493947543058389352456) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 25233924214) (lf 1080962875676033076))) (node (node (node (lf 2483101701) (lf 1117015862219309152) (lf 2483101701) (lf 2483101701)) (node (lf 15771984035) (lf 8486511179185817124916) (lf 15771984035) (lf 15771984035)) (node (lf 14899962058) (lf 792716003695263766) (lf 14899962058) (lf 14899962058)) (lf 3309873)) (node (node (lf 5436219409) (lf 8633895965198249279512) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 1116998268757803072) (lf 3691421747) (lf 3691421747)) (node (lf 131407277777123) (lf 1071947978161979430) (lf 131407277777123) (lf 131407277777123)) (lf 3424627)) (node (node (lf 18143888236557) (lf 8486322014807327686684) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548445) (lf 9150639022727563657306) (lf 1548445) (lf 1548445)) (lf 1080995317913600174) (lf 1035913683047514123)) (node (node (lf 2886000675) (lf 981879282807144492) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173398212746) (lf 747672310840082440) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1720444884026638398) (lf 1035927978913873974))) (node (node (node (lf 83572548509830) (lf 1117019160485757030) (lf 83572548509830) (lf 83572548509830)) (node (lf 8707709976289488486540) (lf 9150666023434607001652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101321423) (lf 7453277323980437848090) (lf 15101321423) (lf 15101321423)) (lf 3522881)) (node (node (lf 1269907) (lf 83571340017688) (lf 1269907) (lf 1269907)) (node (lf 20669964324) (lf 105561572802624) (lf 20669964324) (lf 20669964324)) (node (lf 136905372803303) (lf 936845485422542896) (lf 136905372803303) (lf 136905372803303)) (lf 3473791)) (node (node (lf 4228112411) (lf 1080949679992668188) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372719) (lf 1053965466563592288) (lf 106115691372719) (lf 106115691372719)) (lf 141303419314385) (lf 981879286095626284)) (node (node (lf 10773348927599370608644) (lf 8486511174787770613804) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7449731147) (lf 891787498916200456) (lf 7449731147) (lf 7449731147)) (lf 3178761) (lf 1035933474257109003))) (node (node (node (lf 10537279629) (lf 6346382606463792283672) (lf 10537279629) (lf 10537279629)) (node (lf 16040468655) (lf 1116992771199664182) (lf 16040468655) (lf 16040468655)) (node (lf 12986944728738332016672) (lf 747687704002871332) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3342673)) (node (node (lf 10671562903) (lf 9150620972045170425880) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651826838) (lf 1080987063388209224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1071986469458690218) (lf 127558248497246) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 83567715745799)) (node (node (lf 35736342749213) (lf 1035913683048103964) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557105825) (lf 9150666050922397696102) (lf 106115557105825) (lf 106115557105825)) (lf 16510632114) (lf 98965106786356)) (node (node (lf 12416508069) (lf 8264961099116549947444) (lf 12416508069) (lf 12416508069)) (node (lf 62127843434569) (lf 7453178237092054122508) (lf 62127843434569) (lf 62127843434569)) (lf 3162391) (lf 126453166161992)))) (node (node (node (node (lf 548875) (lf 123152013983751) (lf 548875) (lf 548875)) (node (lf 1044936280432230536) (lf 1053941275965325364) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 135254830006422) (lf 1071984264059142156) (lf 135254830006422) (lf 135254830006422)) (lf 3309863)) (node (node (lf 1695919) (lf 810731500642664472) (lf 1695919) (lf 1695919)) (node (lf 16174686383) (lf 9150620988537844842550) (lf 16174686383) (lf 16174686383)) (node (lf 23891583074) (lf 101166210547750) (lf 23891583074) (lf 23891583074)) (lf 3441003)) (node (node (lf 828750302635278472) (lf 8264952078723155656732) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819259563) (lf 8634085152666482901082) (lf 12819259563) (lf 12819259563)) (node (lf 69826438291535) (lf 999913472794493008) (lf 69826438291535) (lf 69826438291535)) (lf 810733703893778460)) (node (node (lf 123705863905425) (lf 8043600165833586163756) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535120453641) (lf 828750301493461000) (lf 44535120453641) (lf 44535120453641)) (lf 1153058410315186360) (lf 1116991671687872523))) (node (node (node (lf 188423) (lf 128649974808587) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 1008905281033994292) (lf 26941055131661) (lf 26941055131661)) (node (lf 794715) (lf 891795195497594902) (lf 794715) (lf 794715)) (lf 3473717)) (node (node (lf 14026940557) (lf 8043645190834743672856) (lf 14026940557) (lf 14026940557)) (node (lf 1482931) (lf 8486484164185122619456) (lf 1482931) (lf 1482931)) (node (lf 131407277777095) (lf 1044931881982099498) (lf 131407277777095) (lf 131407277777095)) (lf 3424633)) (node (node (lf 88521223397517) (lf 864776895194464284) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685058221) (lf 1117012562812010586) (lf 12685058221) (lf 12685058221)) (lf 62129856716849) (lf 1116978477548142603)) (node (node (lf 11476983971) (lf 1053936877918814252) (lf 11476983971) (lf 11476983971)) (node (lf 1663117) (lf 7453277314084833198088) (lf 1663117) (lf 1663117)) (lf 17248952545) (lf 1116992771199516683))) (node (node (node (lf 352267) (lf 1080992562489983082) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 8043645207327418089526) (lf 3288719403) (lf 3288719403)) (node (lf 1008928926708908190) (lf 101165807894560) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227975)) (node (node (lf 10537345171) (lf 8855419023669752184856) (lf 10537345171) (lf 10537345171)) (node (lf 846777897163571364) (lf 9150666030031676768320) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 136355549880550) (lf 1071984266475061296) (lf 136355549880550) (lf 136355549880550)) (lf 123154362793995)) (node (node (lf 6375858207) (lf 981870487385358364) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 1053968763756265572) (lf 1581121) (lf 1581121)) (lf 9445818464107210014896) (lf 94564711235595)) (node (node (lf 98967590576290) (lf 1008900882987483180) (lf 98967590576290) (lf 98967590576290)) (node (lf 14027448523) (lf 1044949471886704648) (lf 14027448523) (lf 14027448523)) (lf 3293449) (lf 105562445430848))) (node (node (node (lf 253963) (lf 702645111464624152) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 8486484158687564480566) (lf 12819226791) (lf 12819226791)) (node (lf 141302345375905) (lf 1044931881579446308) (lf 141302345375905) (lf 141302345375905)) (lf 3162463)) (node (node (lf 6715326495144419672198) (lf 1116976278928293912) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526455) (lf 128649974808648) (lf 12953526455) (lf 12953526455)) (node (lf 16175177963) (lf 8191246185913173721150) (lf 16175177963) (lf 16175177963)) (lf 981868290979348504)) (node (node (lf 35736342732825) (lf 85770363502620) (lf 35736342732825) (lf 35736342732825)) (node (lf 7121298999747529801888) (lf 1117024657439916144) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8121147447) (lf 1008905279020367879)) (node (node (lf 15637815463) (lf 8855256909476329340980) (lf 15637815463) (lf 15637815463)) (node (lf 12396644407632502259728) (lf 738667310608580620) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3326231) (lf 131948912115723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035951068658057312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 8265123228703135580212) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 66526426767385) (lf 7305631311597431685142) (lf 66526426767385) (lf 66526426767385)) (lf 3375405)) (node (node (lf 2214731789) (lf 8486313005409049673752) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 9150666024534118629430) (lf 106114751766673) (lf 106114751766673)) (node (lf 23891583012) (lf 7674737338654227218470) (lf 23891583012) (lf 23891583012)) (lf 3309935)) (node (node (lf 120407194837147) (lf 8855247889082935050268) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466222563498) (lf 1035947767908565082) (lf 104466222563498) (lf 104466222563498)) (node (lf 132507192090831) (lf 127558247759960) (lf 132507192090831) (lf 132507192090831)) (lf 981870486713761803)) (node (node (lf 8264866511433774596240) (lf 8633895976193365557292) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1477229061658451976) (lf 720650713075810312) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 2105581) (lf 864791188308672519))) (node (node (node (lf 1237127) (lf 136348502524004) (lf 1237127) (lf 1237127)) (node (lf 1351106279510458380) (lf 1116991671688265780) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 69825498701915) (lf 936831191771381782) (lf 69825498701915) (lf 69825498701915)) (lf 3522871)) (node (node (lf 11879587985) (lf 864774699795087384) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 981890280339488832) (lf 12282388643) (lf 12282388643)) (node (lf 127008828350631) (lf 8781559999676346351658) (lf 127008828350631) (lf 127008828350631)) (lf 3539321)) (node (node (lf 12684894365) (lf 8633941003393546321948) (lf 12684894365) (lf 12684894365)) (node (lf 69823350956079) (lf 1117015860944076896) (lf 69823350956079) (lf 69823350956079)) (lf 202317723467824) (lf 810742500255236140)) (node (node (lf 15235113123) (lf 8265123224305089069100) (lf 15235113123) (lf 15235113123)) (node (lf 1941645) (lf 936849886690279432) (lf 1941645) (lf 1941645)) (lf 3227907) (lf 105557948629003))) (node (node (node (lf 1400971) (lf 1117021359777448042) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 9150449851752004452406) (lf 3154468903) (lf 3154468903)) (node (lf 6510338081) (lf 1044943975939096608) (lf 6510338081) (lf 6510338081)) (lf 3408201)) (node (node (lf 1286297) (lf 8634085116382599184408) (lf 1286297) (lf 1286297)) (node (lf 11437512784544503578662) (lf 1035947767908483144) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1630363545429098538) (lf 127556637884486) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 9060728843)) (node (node (lf 14966595743) (lf 9150566931048665137180) (lf 14966595743) (lf 14966595743)) (node (lf 175926222913568) (lf 1080992560946430052) (lf 175926222913568) (lf 175926222913568)) (lf 9445818463007429755056) (lf 1053936880133685292)) (node (node (lf 10847144912193109417990) (lf 8855473077860397006892) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893198023) (lf 1071931485487562760) (lf 13893198023) (lf 13893198023)) (lf 3244301) (lf 123151745351691))) (node (node (node (lf 1187975) (lf 6715389545532692463640) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 981884782781349942) (lf 1450033) (lf 1450033)) (node (lf 1153045214564843680) (lf 936838888352776228) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3490145)) (node (node (lf 48929945346057) (lf 774704902646890524) (lf 48929945346057) (lf 48929945346057)) (node (lf 136901614297241) (lf 1053968763756265544) (lf 136901614297241) (lf 136901614297241)) (node (lf 16175177901) (lf 1071961172301512766) (lf 16175177901) (lf 16175177901)) (lf 83569594793995)) (node (node (lf 35736342700049) (lf 1053928083168247836) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933327044768) (lf 6493929528659879837704) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16712130791) (lf 98965107015732)) (node (node (lf 15637815461) (lf 8043645206227906461748) (lf 15637815461) (lf 15637815461)) (node (lf 16174948559) (lf 1044926382410612748) (lf 16174948559) (lf 16174948559)) (lf 3391773) (lf 9329164360)))) (node (node (node (node (lf 1335435) (lf 1053965467436007520) (lf 1335435) (lf 1335435)) (node (lf 129204227498147) (lf 8855419039062914973748) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376087627) (lf 738672808166719510) (lf 6376087627) (lf 6376087627)) (lf 3506477)) (node (node (lf 3288473609) (lf 810731504266543128) (lf 3288473609) (lf 3288473609)) (node (lf 16174817457) (lf 105559827742784) (lf 16174817457) (lf 16174817457)) (node (lf 61029808136231) (lf 909818390100131878) (lf 61029808136231) (lf 61029808136231)) (lf 3457393)) (node (node (lf 14698143899) (lf 819740898920677404) (lf 14698143899) (lf 14698143899)) (node (lf 104465551409306) (lf 119855223963738) (lf 104465551409306) (lf 104465551409306)) (lf 131407411994831) (lf 85770967482396)) (node (node (lf 8265006124671490523280) (lf 864785691287486508) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14698537163) (lf 6494001586253917896712) (lf 14698537163) (lf 14698537163)) (lf 69826438225983) (lf 1008906381149601846))) (node (node (node (lf 9739988966106397196292) (lf 8456536075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 1035926878798266420) (lf 95119232770189) (lf 95119232770189)) (node (lf 12913288357932668928030) (lf 1071984264730230806) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3375425)) (node (node (lf 1204243) (lf 1035911484024619032) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1035933474257403968) (lf 1482805) (lf 1482805)) (node (lf 9076870068535266394278) (lf 891809489148756016) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359103)) (node (node (lf 2214846487) (lf 1008892084880998428) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719070564040734) (lf 9150621011627589025888) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 141303419363537) (lf 94562832187399)) (node (node (lf 55528894275589) (lf 8855419034664868462636) (lf 55528894275589) (lf 55528894275589)) (node (lf 6376005711) (lf 7674701293364533772296) (lf 6376005711) (lf 6376005711)) (lf 3482023) (lf 1008911876090232843))) (node (node (node (lf 9887580933094851559428) (lf 1117024657037197323) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449600047) (lf 100062269603894) (lf 7449600047) (lf 7449600047)) (node (lf 6510288977) (lf 999887084515426336) (lf 6510288977) (lf 6510288977)) (lf 3195211)) (node (node (lf 84022336846697872777953286) (lf 1080947480969642008) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 119855223881800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 131407411962027) (lf 127557308973136) (lf 131407411962027) (lf 131407411962027)) (lf 810731504870522904)) (node (node (lf 12819095703) (lf 8634085118581622439964) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744825) (lf 131949851967588) (lf 141300197744825) (lf 141300197744825)) (lf 1666396739890462770) (lf 1116987274916986924)) (node (node (lf 15503581351) (lf 1116987274044571692) (lf 15503581351) (lf 15503581351)) (node (lf 16040714439) (lf 6272568601973985820684) (lf 16040714439) (lf 16040714439)) (lf 3244303) (lf 6711476235))) (node (node (node (lf 1302667) (lf 8264916047727113371672) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 9150593966940080570422) (lf 62126769446957) (lf 62126769446957)) (node (lf 7181475939) (lf 828755801064947750) (lf 7181475939) (lf 7181475939)) (lf 3424613)) (node (node (lf 1261056276323049480) (lf 8633850931400998748188) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 12953526425) (lf 1080992560946430024) (lf 12953526425) (lf 12953526425)) (node (lf 69826572574827) (lf 8191291226307494019142) (lf 69826572574827) (lf 69826572574827)) (lf 1053925882802143243)) (node (node (lf 87046200935750735069642768) (lf 8043591158634331406380) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630151028807) (lf 7674521149379438624776) (lf 56630151028807) (lf 56630151028807)) (lf 16577781943) (lf 1053941277911760948)) (node (node (lf 12416589961) (lf 8633941016587685855284) (lf 12416589961) (lf 12416589961)) (node (lf 1080987069898670224) (lf 792710506137124876) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3211553) (lf 119855827943514))))) (node (node (node (node (node (lf 548869) (lf 1117012563684425818) (lf 548869) (lf 548869)) (node (lf 1044936280432230564) (lf 1008905279020531764) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14899789974) (lf 936825694213242892) (lf 14899789974) (lf 14899789974)) (lf 3162407)) (node (node (lf 1695879) (lf 774702707247513624) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 1116992771199893558) (lf 106114751783085) (lf 106114751783085)) (node (lf 15504007331) (lf 891813892429758502) (lf 15504007331) (lf 15504007331)) (lf 3457383)) (node (node (lf 10805780617) (lf 7084360458003596869660) (lf 10805780617) (lf 10805780617)) (node (lf 12819341467) (lf 136347898544200) (lf 12819341467) (lf 12819341467)) (node (lf 69826438324327) (lf 1044957172628963398) (lf 69826438324327) (lf 69826438324327)) (lf 83571944439832)) (node (node (lf 106113677893777) (lf 810742499382820908) (lf 106113677893777) (lf 106113677893777)) (node (lf 15503843527) (lf 7453178234893030866952) (lf 15503843527) (lf 15503843527)) (lf 206716307161176) (lf 1080962874132037643))) (node (node (node (lf 2483134469) (lf 123154363039840) (lf 2483134469) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 8634085131775761973300) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14899962010) (lf 101165136805910) (lf 14899962010) (lf 14899962010)) (lf 3375413)) (node (node (lf 9731940489) (lf 9150404799263056248856) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 105561572573248) (lf 3557187619) (lf 3557187619)) (node (lf 128108608643271) (lf 1044957170481479718) (lf 128108608643271) (lf 128108608643271)) (lf 3252619)) (node (node (lf 2214830093) (lf 8633895967397272535068) (lf 2214830093) (lf 2214830093)) (node (lf 12953559221) (lf 1053962168028708954) (lf 12953559221) (lf 12953559221)) (lf 1080995317645164718) (lf 1053928081825431563)) (node (node (lf 11476967587) (lf 1008900880974020652) (lf 11476967587) (lf 11476967587)) (node (lf 1712331) (lf 6494019600652427411464) (lf 1712331) (lf 1712331)) (lf 17249018097) (lf 1035927976698888203))) (node (node (node (lf 1138699) (lf 1117019159478976523) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 1080962875072053300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101321375) (lf 828753601639006240) (lf 15101321375) (lf 15101321375)) (lf 3547567)) (node (node (lf 1466515) (lf 8265123213309972791320) (lf 1466515) (lf 1466515)) (node (lf 12416622771) (lf 8634112159970596012096) (lf 12416622771) (lf 12416622771)) (node (lf 16175145191) (lf 999895880608448560) (lf 16175145191) (lf 16175145191)) (lf 3539327)) (node (node (lf 6375596059) (lf 1116978477548503068) (lf 6375596059) (lf 6375596059)) (node (lf 12819292335) (lf 9150666047623862812768) (lf 12819292335) (lf 12819292335)) (lf 132506789224625) (lf 1008900883591462956)) (node (node (lf 11611185315) (lf 8634085127377715462188) (lf 11611185315) (lf 11611185315)) (node (lf 6375989319) (lf 1044943974328483848) (lf 6375989319) (lf 6375989319)) (lf 3211529) (lf 1080969472745799744))) (node (node (node (lf 11611021453) (lf 6641530511643681980440) (lf 11611021453) (lf 11611021453)) (node (lf 11745452199) (lf 100064014434358) (lf 11745452199) (lf 11745452199)) (node (lf 141302345490641) (lf 765702102512386084) (lf 141302345490641) (lf 141302345490641)) (lf 3178841)) (node (node (lf 12282175639) (lf 9150638986443679940632) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 1117015860944044104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1071986469458493610) (lf 130857454469230) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 83567715745803)) (node (node (lf 35736342749209) (lf 1053928081826021404) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197695665) (lf 1117019159881777254) (lf 141300197695665) (lf 141300197695665)) (lf 2023543) (lf 981883683873701940)) (node (node (lf 11208532105) (lf 819754094939258932) (lf 11208532105) (lf 11208532105)) (node (lf 62128917192777) (lf 693631314334793740) (lf 62128917192777) (lf 62128917192777)) (lf 3227927) (lf 128649974579207)))) (node (node (node (node (lf 286739) (lf 123154362826848) (lf 286739) (lf 286739)) (node (lf 1044936280432214152) (lf 1080962874132201524) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 66526963769417) (lf 7453178242589612261398) (lf 66526963769417) (lf 66526963769417)) (lf 3326247)) (node (node (lf 7600842271574581133446) (lf 8043591147639215128600) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 1035927978309894198) (lf 12953460909) (lf 12953460909)) (node (lf 195719848542244) (lf 999900283486847014) (lf 195719848542244) (lf 195719848542244)) (lf 3457387)) (node (node (lf 10404098780955983101962) (lf 810733701544968220) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819259547) (lf 8855446081551400173658) (lf 12819259547) (lf 12819259547)) (node (lf 69826438291503) (lf 127557308186704) (lf 69826438291503) (lf 69826438291503)) (lf 810733698323546123)) (node (node (lf 123708011454617) (lf 8264961094718503436332) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933166964745) (lf 7010483398720960593928) (lf 48933166964745) (lf 48933166964745)) (lf 140754200477880) (lf 1116991672963498036))) (node (node (node (lf 319495) (lf 131950455947364) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 1035926877187637300) (lf 24741897609229) (lf 24741897609229)) (node (lf 745501) (lf 8191246163922941165590) (lf 745501) (lf 745501)) (lf 3522869)) (node (node (lf 10805715081) (lf 864774698050256920) (lf 10805715081) (lf 10805715081)) (node (lf 12148170915) (lf 8634058116775067467840) (lf 12148170915) (lf 12148170915)) (node (lf 135805324288199) (lf 101166478983210) (lf 135805324288199) (lf 135805324288199)) (lf 3449251)) (node (node (lf 10537361549) (lf 8043645193033766928412) (lf 10537361549) (lf 10537361549)) (node (lf 12684992669) (lf 1035951066443448416) (lf 12684992669) (lf 12684992669)) (lf 202317723713616) (lf 1116978478823964700)) (node (node (lf 12013854883) (lf 1080958476085690412) (lf 12013854883) (lf 12013854883)) (node (lf 1941713) (lf 7674638242969750470664) (lf 1941713) (lf 1941713)) (lf 17248952513) (lf 100064014286859))) (node (node (node (lf 614411) (lf 1080992560946429963) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 8265006136212335362102) (lf 3288719399) (lf 3288719399)) (node (lf 1843297) (lf 127555698163744) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 1253523) (lf 9150566928849641881624) (lf 1253523) (lf 1253523)) (node (lf 1499191) (lf 1116998269160849472) (lf 1499191) (lf 1499191)) (node (lf 1925227) (lf 936857586492899398) (lf 1925227) (lf 1925227)) (lf 126452897726475)) (node (node (lf 10805829787) (lf 8486484144393913319452) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 1080990361923141732) (lf 35738356162593) (lf 35738356162593)) (lf 8892402629997261095088) (lf 94567328940076)) (node (node (lf 1368103) (lf 1080958476085919788) (lf 1368103) (lf 1368103)) (node (lf 14027448519) (lf 8781587002582412951560) (lf 14027448519) (lf 14027448519)) (lf 3326217) (lf 119852807815175))) (node (node (node (lf 647199) (lf 8633778871607937433624) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 8634058111277509328950) (lf 16040452263) (lf 16040452263)) (node (lf 140752589668560) (lf 101166076330020) (lf 140752589668560) (lf 140752589668560)) (lf 3277151)) (node (node (lf 1253401) (lf 6641602571436743295004) (lf 1253401) (lf 1253401)) (node (lf 136902151184567) (lf 131948912345160) (lf 136902151184567) (lf 136902151184567)) (node (lf 1941739) (lf 1044943977952362558) (lf 1941739) (lf 1941739)) (lf 1008889888475185176)) (node (node (lf 53328528777241) (lf 8634112140179386712092) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595545776) (lf 6493884492663606050824) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8523800679) (lf 1008905281637974068)) (node (node (lf 12416508041) (lf 9150404814656219037748) (lf 12416508041) (lf 12416508041)) (node (lf 12396716473473078771728) (lf 1044925282898968588) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3490073) (lf 131950724382792)))) (node (node (node (node (lf 1204359) (lf 1035951066443415563) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 981883681524891700) (lf 11745468587) (lf 11745468587)) (node (lf 1549291054346862616) (lf 1044923084546768918) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3391789)) (node (node (lf 3288473613) (lf 8633886957998994522136) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 1116992771602710582) (lf 132504104607917) (lf 132504104607917)) (node (lf 1892455) (lf 891803991590617126) (lf 1892455) (lf 1892455)) (lf 3375473)) (node (node (lf 10537361555) (lf 9150395794262824747036) (lf 10537361555) (lf 10537361555)) (node (lf 104466222563482) (lf 1053962166686482522) (lf 104466222563482) (lf 104466222563482)) (node (lf 132507192090799) (lf 130857453863000) (lf 132507192090799) (lf 132507192090799)) (lf 981870490002604060)) (node (node (lf 8265006124671624773784) (lf 8855256905078282829868) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1663051) (lf 1044923083607244808) (lf 1663051) (lf 1663051)) (lf 2105533) (lf 864791188308672523))) (node (node (node (lf 1368199) (lf 136347495727115) (lf 1368199) (lf 1368199)) (node (lf 1351104630041640972) (lf 98964503035956) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 69825364451407) (lf 999881586957287446) (lf 69825364451407) (lf 69825364451407)) (lf 3211583)) (node (node (lf 14027071633) (lf 981868287690866712) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 1008911876358930496) (lf 12282388627) (lf 12282388627)) (node (lf 135805726941383) (lf 101166881636400) (lf 135805726941383) (lf 135805726941383)) (lf 3187075)) (node (node (lf 103914654638221) (lf 9150449837458353291292) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823350956063) (lf 123153758847072) (lf 69823350956063) (lf 69823350956063)) (lf 132507192107241) (lf 819749693805658123)) (node (node (lf 8338730055520019054755) (lf 981879283478380588) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129756332376204) (lf 101164197281800) (lf 129756332376204) (lf 129756332376204)) (lf 3318163) (lf 105562444988480))) (node (node (node (lf 1663115) (lf 128651317035019) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 864791192469504054) (lf 7449468971) (lf 7449468971)) (node (lf 53332690018385) (lf 936836689329520672) (lf 53332690018385) (lf 53332690018385)) (lf 3457353)) (node (node (lf 1482905) (lf 9150593950447406153752) (lf 1482905) (lf 1482905)) (node (lf 11437512784544503578646) (lf 1053962166686400584) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1630363545428901930) (lf 111063023157322) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 702645113813434392)) (node (node (lf 10671579287) (lf 981870489130188828) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421881) (lf 1117021358502264932) (lf 106115691421881) (lf 106115691421881)) (lf 974947) (lf 1080958476085461003)) (node (node (lf 11745419427) (lf 9150620983040286703660) (lf 11745419427) (lf 11745419427)) (node (lf 14966972619) (lf 8781650052977196253192) (lf 14966972619) (lf 14966972619)) (lf 3260685) (lf 123154631229512))) (node (node (node (lf 1302673) (lf 7084324427007554584600) (lf 1302673) (lf 1302673)) (node (lf 35737416622125) (lf 1008906378800791606) (lf 35737416622125) (lf 35737416622125)) (node (lf 140752589553824) (lf 999889283538681892) (lf 140752589553824) (lf 140752589553824)) (lf 3514795)) (node (node (lf 48930482233353) (lf 8043555121041219354652) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953526453) (lf 1080990361923141704) (lf 12953526453) (lf 12953526453)) (node (lf 1941677) (lf 1071984267414585406) (lf 1941677) (lf 1941677)) (lf 1035911486239457304)) (node (node (lf 53330676293657) (lf 9150666010240467468316) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602263833815416992) (lf 828744803935240200) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2040055) (lf 98962757812235)) (node (node (lf 12416491657) (lf 8265006135112823734324) (lf 12416491657) (lf 12416491657)) (node (lf 16175079633) (lf 828755799320117260) (lf 16175079633) (lf 16175079633)) (lf 3440925) (lf 1008926169741606923)))) (node (node (node (node (lf 1335443) (lf 1080987063388209163) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 9150566944242804670516) (lf 15772000427) (lf 15772000427)) (node (lf 6107586635) (lf 828753600967917590) (lf 6107586635) (lf 6107586635)) (lf 3522861)) (node (node (lf 5435957257) (lf 819738699897421848) (lf 5435957257) (lf 5435957257)) (node (lf 16174686353) (lf 1035933474257174592) (lf 16174686353) (lf 16174686353)) (node (lf 65427854647335) (lf 936839987864404006) (lf 65427854647335) (lf 65427854647335)) (lf 3482023)) (node (node (lf 14698111123) (lf 8043600157037493141532) (lf 14698111123) (lf 14698111123)) (node (lf 1581245) (lf 9150621008329054142554) (lf 1581245) (lf 1581245)) (lf 131407411994799) (lf 85768618082315)) (node (node (lf 1335331) (lf 8043645201829859950636) (lf 1335331) (lf 1335331)) (node (lf 15772278987) (lf 828753600028393480) (lf 15772278987) (lf 15772278987)) (lf 1720444884563640414) (lf 1008906378532012043))) (node (node (node (lf 79791760533807327459983364) (lf 9329164388) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6936768500368374268044) (lf 8855491096656953032756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101321435) (lf 7453205266386399789082) (lf 15101321435) (lf 15101321435)) (lf 3408193)) (node (node (lf 1812127763) (lf 1053925882802536472) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856932) (lf 1053947873035321408) (lf 169328347856932) (lf 169328347856932)) (node (lf 8781695141208057757862) (lf 8191246178216592326704) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3383707)) (node (node (lf 4228128799) (lf 85768618442780) (lf 4228128799) (lf 4228128799)) (node (lf 12953575607) (lf 1035951068054077536) (lf 12953575607) (lf 12953575607)) (lf 132507191877809) (lf 94567060275244)) (node (node (lf 10773348927599370608674) (lf 9150566939844758159404) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7449747535) (lf 855758701897170952) (lf 7449747535) (lf 7449747535)) (lf 3514795) (lf 105559827677195))) (node (node (node (lf 9887652990688889487364) (lf 131950456062064) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 1035927976699035702) (lf 11879702699) (lf 11879702699)) (node (lf 6510288929) (lf 127554086961184) (lf 6510288929) (lf 6510288929)) (lf 3178833)) (node (node (lf 10256524826167014998022) (lf 1116976278525476888) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653869361651925158) (lf 123152013983816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 131407411765419) (lf 122058139484248) (lf 131407411765419) (lf 131407411765419)) (lf 810731505138958360)) (node (node (lf 14966579351) (lf 8855446047466539712540) (lf 14966579351) (lf 14966579351)) (node (lf 106115691323553) (lf 136347898544228) (lf 106115691323553) (lf 106115691323553)) (lf 2023651) (lf 94566456066059)) (node (node (lf 15503646887) (lf 7084369478396991160372) (lf 15503646887) (lf 15503646887)) (node (lf 16040845519) (lf 6493929530858903093260) (lf 16040845519) (lf 16040845519)) (lf 3260687) (lf 9328951368))) (node (node (node (lf 1433739) (lf 8486276976612030644248) (lf 1433739) (lf 1433739)) (node (lf 62126769446929) (lf 1008906380545622070) (lf 62126769446929) (lf 62126769446929)) (node (lf 6778806339) (lf 828759099599880230) (lf 6778806339) (lf 6778806339)) (lf 3457381)) (node (node (lf 10805780631) (lf 8855211860285916020764) (lf 10805780631) (lf 10805780631)) (node (lf 16711688377) (lf 1117021358502264904) (lf 16711688377) (lf 16711688377)) (node (lf 69826572574823) (lf 1044949476047454278) (lf 69826572574823) (lf 69826572574823)) (lf 1080947482513244184)) (node (node (lf 106113677910173) (lf 8264952087519248678956) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027628456416746422278) (lf 675614716802023432) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2023607) (lf 1053941275965161483)) (node (node (lf 15637881009) (lf 8855301945472603127860) (lf 15637881009) (lf 15637881009)) (node (lf 16577716423) (lf 1044931879968833548) (lf 16577716423) (lf 16577716423)) (lf 3244321) (lf 119856096378970))))))
set_option maxRecDepth 524288 in
private def p26086 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37220eac02f03a91a8e01c8d5c8bc70f042f1469f827a36ca34acd55081117ae1de85ea828b09640a2469380723822347c13d1bed189609e86248d1301246fc46858722357a020c02b008100f6015803c807f00ac01f410f8096043a0e8c02f03a1017e024805e8223012c088405b8092016a1cdc04f07350dfe018837e870b00c41c2438380620e0a071c02d01c5037e01680de81c300b407040dd805a03721ccc04f07310176024805c80c301240304215809a08522f7c6af0bdd19f635786848c671abc31946778d5e19f230bc6bb0c2d17d635d85f4802b1a9c00a46698d4e19a2302c6a70c09196e35b8df28c8f1adc32d46458c8e1912317c6470c5d187e323861e8ceb19dc33a46598cee19622fcc6770bf11a1e34f868e8d071a7c34346578d3e195a33fc69f0cfd157635f855c8ce31afc34446658d7e1a0a31dc63b0cc919be33886948cd71a4c33746038d2619aa300c6930c0116d635c86028abb1a8c2ae40158b6a00520bdc09b005605ea70fc5770b1d35de02a8d7684cf015413341e3806e078a113c055044d03b601a80ec808b00cc022412180a604826c1c5751b05346601b8d189c3b03dc0be4105806a054408280ec82f705ec01e4db982a200d407f8db89c3708dc70cc62d0c371a7c30d4d618b62358270bc32d1c2b13dc1204e138b52188e2bb858a8c27188c3094e118b62383e1948d288c7310ac22643758ce218e21b6c3750b2e0db2706c049012e08c4013805a9c1703140104dbd9b7a08522efc26b0a51074e01781d280e3177c0384e0981720f3c0474e07817238161e8808e93ab275402f4e03851a023a700c6490b89178e015804f0bc60e026ffc6a10c8e19141aa4dfd85e20b7a6e1c05100ae0eda0eac1d500e1192e325865d8d72197214cc299011d19360388dc301bd177602883b68bb301c42ec85dd0d6e1a9c2e2864d007e001c1bf43a580ae0e926ebc65f07d905160a2804b1bad37ee169800e9baf02fc1698dd69bf3008c02f4381877200ac1bc838d070137de01580f101bd37ae22d8dea9beb17243314df38bb201c26e4cdab03a5369e0158da69b6f026c021c02b0085369e012803c8c4b03c404d824f001d18360158da68bd7116c1f8400f805617ac338860d03a2003c0028db68bd700ac2e685eb1b91075631281d49be3179c2f94def84ca14a26f6c1a7048927564ea80708bb7176c0384d4980e235241f64deb80e20fc46a4cd490bb137666f2835482f737640bd4de98b921752109c04d0425379e0c784769bcb1ab432045b98b7219926f1c5690b091ab635786ac8bc317840384d999b320afa6f0c42d168934d635a8d349b8302a46e046bd8d7e1af46cf4ddf87be11326eec0a700d5376e01a815d05b203b26dec0711b7a184a308c6b70c21182e353860a9bb317fc2e4c6a70b91375e01680711b86038a6eac0490462017a6e9c2bf1ba336642c246219b3616122e9c6b90ba50a0e31082829b9f348c33c46258c4a182a4eac5d90d6e1742035c05100d5194e27e89d48bc7194c2dcc0710b72178a6e6c5dd00e1372e353864c9b9300f400180dc9b8f016c14085d30c471ae43114dc59b8601c22f3c6a70bcd370e2f386258d4e17722dbc5b70c493706028813300d5179635b85e49b6700b4012809b01e2369e01e80711b4e1712303cdb30c0d36fe35b86068be31ae42f846498d6e19226dec6b90bb536ee2fd817c9b73030c0764db781ba00f46dac5e51b671adc2e24d5180ae35426d8c5b70c1936be0c584749b5b1b04345c6bb0d1536ae30680710b6e17826d4c2810c4301c43108da78d6e17626d2c2f30b191a7636285310b7b16f434e4d278ad2170c2d046358ad2349a2e0c5c10c6906be0d781b10ac935d61958d748b87170c35e4da381ce0b8a6d0c56b0b05367e2b485a29b3b161c6cdc2c11b331aac314c6bb0c5116ee35685bb0c820d422e1c5c30d52161a6cbc27506a136562bc85ab05de163a6c1c5a71b05364e2b485869b23355c0104d8f8ae2168a6c6c17706a5362e31e86318d7e18c26c4c17306a518ae31583530b7619026c3c6bd0d7e189a6c2c2a505811a962d582ff0b1d17be352855c8b7f16fc2f74d83898a162a6c0c5bb0c660b5a6bfc31706320ae41134d7d8bee35ee357862a9af3007c245406580ca062409c4d77836a09ac1134d75830e019409c426784ce089a6b9c5a90b1535c62cf852f0d7a1afc34b4d6f8ae20ccc16a4d6d8352069c18d4d6b862e0c6c02a81a704d2089a1eac05707aa0e926b4c2f7064e0b326b3c0ff0186036a6b2c5a90b25358e191831a9ac30ca42cd4d5f87162f1a1c4c0390af60e22083c033015e041c02245e98d2617a26aec389095f129c25785649ab70c8415682cc9ab3020404380209aaf06a40d585649aab15ec2038d5380720f541c44d5187ae0e926a7c55f081135362d585928cdb15d42c8419d8d6e19b20cbc19d00ee065a6a5c3d107f9352635b865e9a8f09942934d4588da166a6a1c4670b3535062d8859a9a7f1024203857b1a7b0f3c69dc039071134e601980b3008934de2b68d358826161a699c4f71a630cbc2cd4d2f8656166a696c585091e34ae355867b8d7619ea694c4f70b35349e2c285a11a4b1aa4691c6bf0d7934862d482f50b1d347e2b685869a3b156415f4d1b84fa14d268cc1ad04ce078a119c27d0465) (q (ReplayFast.packedGroup 6 0x1aa2a9c07500e600822a7c54f0b2a154a72bc39d1cad3c5673e858897cf0c7c5f34f13872e134a788c5ad07ee11da787c6ab1e1b19ec2464f0b863e166a784c57f0ac93c1e2bc82f30b1d3c1623e848c9e0715fc2044dd39e0619fc24785570ab6374a781c62d0d623c0616185590b093bfe2bf84049dfb35ec33b8efb9d320b0277cc595073e0eda77bc4fd08fa1c942694ef5865e13dc03482449de70ccc1a94e3180ae01547184ef186de3bbe13a85309ddb19dc34d4eeb8aea16ac2c64ee988fa3b9e2478e9b9d361a02772c05700a610a2771c53b07f93b8669185a089d713a427584ed0a4d3b7e27c85a09db313cc76c4edd8cfe18b276dc32900a2015414b8ed29daf0cac02880531dad3b6602b805107ee0eda76bc18b0271129625285649da30cb47684ed58602387a769c4f504893b460e582469b0336043614ecf87fa0eda766c05700a610aa6e2c0231b8a00fa765c05100a604e2764c0e71d553b1e073840908160f6c3514ec5836606d42b24ec38aca06d418d4ec1878a0de424e83849d7f02fc3264ebd84b205346e64ebb8ade168275cc0b502a7054c0474eb7816a3ad60aa808e8d7b1af43544eb39a2e328c24e8d029d631254757cd2b0b09191e01a86468197054c0c980cb01b20c0a756c47d09253aa6298830f8b7a1ac2082ce7d1a3d032e0a98193033615dc2d4858b0b1e0c947548105061e032c2648eab8812102c72cc3db1a750416754815303260c9418d81170696023408246119cb20dfa082c577033616a42c781050c213aa60a987a68c8f00e420346118aee102c351858a873710841cc421584c60d2a009c3c509a2095c04c805d0ba21844323839b00260852753c02300b93a966408ca5013a0f143264ea380aa09a40474df189de13926e2c5c70ba61a22326c02d0c99043e0a1810f1be2037a309c295065213dc03382448427093414086130425038609e8dc501c1399e26a8e378662084418a4beb9af619025f3c33f05660c52421c84306ed211e691859e8c3b063c30e48439c6e11da415c4a30cca19e240bc5ab0b351f8e27e85a08f8b16a473a47a784d20d2a3bcc5a71c691d46276859a8c3b11dc23983771c6e0dc211ac7a7108e08d43a884f70c3a1be62d48e728c3b08d43a884f7102e187437c859a8e4b123433b868c8df30cbc21887248c3b205c11a87510fc61e9c423804b009216ac2d387c510860f9c218872500d2035437c817708222fac6038be7029e02dc0cd45f98b4e166a11ac7a7108e1b3c023882b1d461de406c80d301ae1c9401086f9055e08d42d48431102d08d62fc87a7108e01240268235046e06e417d8d690b261f14265827d108517e602580490c2a187433885f91cce04a42cd816d064e1f12751c049009a3a860dd82370c3235ec33b8e9f85863a762ad84929d3718bc15f4e998ab6123274ac2ad063539fe2bf840c9cdb16c42374e658b5a166a16bc2a506660b5a425c6710c29210608d8801874210aa3d3c84b0ad239fc2c287250f4e20040258049009a1aac35485f50c2e1a2c69181291cce21042cd83230ea208d473683a11cc939b63d38801109615a421284330b460d3c73648418d1610c440b87a71002212c027804d0b5a210c26b88411d1f0e8472a4e7f81b21de406a86f90f4e2004027804d1d2a1aac314868b0582156c08d84d91d1e10aa3d3c6cf008e013c026842f0e4a034406a80d90df21de474a86ab0c521a2c73f82c10ab60a9426c87a710823a5e2bf8e510ac93a5642585690b0e10543f14e938afe039c1704e91843e358a26bc4fd09ad3a3e1d088409d1b062c1b84e7f85460ab473f4e8b87421092744c57f01ce1022743c11b084d3a162cc85970a953a0e35585869d0316bc2cd429985320b0273fc2c10ef10a662ac858685130a2414c4e7d9bca0d4a73dc1890302023a73cc27d046939de2778e75864a166a739c3230b3539c630f82369cdf087c2724e6d863e1f12735c21f062939a60d382269ccf13bc732c8411056398e027804d0ca13986356868c9cbf0a3c1b7465188fa1362005c02f0ca2372c6d88dcd0016074a72ec04f078a196a720c0b71c8138160aa80b71c09396e24284e29cb3380401f4e578892109272ac43f0849394e03481389ca3122401044b7896212dc2b24e4f891615921b2c36b06ca166a723c1331c8d181e0d08da70c0e0742726c2ab0599392e1de865a9c931aec01f415f82be03b271dc4ef09d136f61a583251c75069612a81a5009a00bc6de4e4781fe064a2a1c5490a86166a722c47b0925390e04980230079390623481989c7f0b3c1a54e3d869638ee159831a9c730d0c0474e3784c605847034e3589e6166a719c5270a4a38c624284e89c5f118c1f645158a2a023a2fec05d0ba617f2716c3df1bed38ae27684e89c5337d41f64e27857e18a431f83508a8315142a0859a9b77196c6dd4e2589d212240e64e09834a3822711cd57039938862e4804087bb0f7469d4e098c2208526fcc55d0c4d37de13885269be70574121c0c301d908fe1218599047d372609b806a9b8f13bc2cd4db389e209126afc64506a535760a3865a9aab09c41a540cb8196376a4eac6310c4d032e065831a8d7f093c35bc097004e08c435b46bb8b8e174c02e46b98afe0b7a172c60b03a10b7616e856105c91ade0248dc68d5f01244ea46a7805e) (ReplayFast.packedGroup 6 0xe3c06085890d561acc35a867b0c5219d43228465085a10c40fc8f37006e00d424d80e11dc6151c0bd81c318ca307416285410c4a0b241678f4f0e19070e04d8163006e00d40148025038632946108f3d074e094c09e803d193a39742e241c3838630ec1d383c9093a30cc78e837905a30e6432e8608838706841278025013603c4312803d05a217142e382c11b7e16d40e18f4903a505ee01b80351902332c6128c6b074e0f2412d8cc3009e1a7a070c09b006e00d461a8c9f18ea03c409e8025034200f40bd85c5069a36fc07083510d6f09646fd449b8136021c03a8037006a0ff461a8c9f18ea03c409e8025034200f40bd85c5069a36fc070849983fe3312070c037193e00d461a824f0c4a074c1678d10818314241c7840d0016051479b808700ea00dc06083fd193e07e463a8025034207fc662809d049e0384381803d0c0e0bf417885c51a2236fc0e940e1806e327c1278035186a020c03a80ef01e2315c0ca819b024604cc1a686b7180d0306284840d0016051479b84c7108a030441a847b1e7621842b3859f1e1a1b02060c3c909f23cdc369838f006e127424c849b193e3cbc2a28547074e166c6408c9d0592094c3c580c10e063ccc79e40c1806e320404e8035184200a40778109189204f40708ea5054a03046fc82c08a133cdc284853d881e104438180d508621caa284c00b081a12fc0a28f37010e01d401c8cfb07fa3b8c2a38d05197a14f442281f918e6142462981091e661502284c025007200dc64b86d3013a096c01a8c2d01e21a7c381803d0a120be42e288511c123d3410f8cb08a7b00e401b8c9719f6151c65e8035185a162435586b30c5219d4232862508620b442a082c105920c94386440d881a12fe2bd8f3a881b002c0a2840d1e6e021c03a803919fe0ff479784bf081e104438180d502121cac62a81730f9213062d78f0a897f00e4681440d871e002c0a28087010601d468783fd1e5e103462f81091e663a040cd440d871e002c0438075028a343c1d88c0b01260e9c68583c1009e3cbc1fe8037194600d461c802901e2103424e86ff1a2e33cc29e859b1e7615fc7a8440d8dee03542188722870b18a416243698982157c25f400b80160514043808300ea00e41f1836919be33641fe8f2f0a8a166c09a831f1c810da601c83e3070a0da40a28087010601d41c78ccf19a60ff479780d50a8a3c2c72043e399c20e3c66a4369828a3cdc381840f06d10e160a280ef08220da666c8bc119c1002e01a800b0822309c0788c4c8017051479b808700ea00e401b803500660434381840f19a2309c6468cd9189a04f41fe809b19c214ec2a383a719c632dc66b83c9093a0de40058384828b00e4019814506d22ecc1c88cd086d310341c883e707c603bc7a08f37010601d4799819b06d2166c279884d10b620bc36ec47d0daf3c3c2c446c98ad2167a1f4c3a109c50f8e2068391028a0f8c1f48f370d921c0c2c486ab0d5218a4691842d08621bac36b80d90dba0b04151811b064a0c5c1988d9f0e0d1bfe169825901c11b2601c810918a600e401b8c97006a30b404280831e7615fc36482fd069633aa206c1451e6e00e4019840d081e1044231870302122e42206c145006600e45e24169884611320a2c38d071600cc5db83e7028a103479b885b0716162435a8645071a0f8c1f481690da200dc01a803300522dfc5d2882f05fa0be40ff81f905e21eec3c28bb117361ea40dd824f05a60a0c09e835282d3103479b83e7028a216c1c585890d6616fc368838d07c60fa40418075006e00cc37f8169174a13340ff81f9092e2ec45cd824f03421a9c0a4813d177e2e541ad819a82d300dc01a803316e603ec0b484cd03fe07e424b8b7516e22e060d08f208f4b00cc5e94145828a10361c6803307162f4a0a2c3e307160e347a985af0a722f440a2840d006e00cc5d2440d883200cc206842317aa2e245e4440d810a020c01c803500662f5c206849d0afe15ec1a58b810f492e261bc8ec10c960e620a2c3e907c60e2c1c68f530b5e020c0428037006a00cc5bf8ba51e762e242bf814506962efa5e8c087010600cc2268bd09eaf0de41cc4f5582863afa7a8c08501063d427a9c4f3071a0e2c1f183e900662edc01b8033174a00d45bf8f37010a020c00b8f3b0afe166c1648f4f01b603bc0848b950d922efc7a8c35706951b2601482d304b21b240704f4f85920cac06a83029e9b1d643c581bb10693d2e31482be9e9311ec2464f47837612523ddc7bb07ce1f1a426c4f309de21327a2c329052e0dda7a1c03900662f441c68d009e8300e401a838d185a03c462946ff8dde0f9c37f4e27854a389a5d0c039006e00cc1c5839117413cfe74d8e449a23020c01c8035186a33ec169849d19e235546884f3d806e00d40198ba5184203c46244f3b807200d42054f398ade13fc6b84f37807200d42bb840a9e6b3cd401a803316ef2edc0798b769e6b00cc5c64f33810601d4798c19b06560652797c08700ea13cc1fe4bc1810601d40cd81950656021c2a083fc970300d40198b8105a62f02796c3511e5719143634f298c520b02793c27504113c96190859a9dc7021c03a8ee29e47172c327838d06fe001c01f400b849e002a790c24f0d4d3c7e19183169e3b068412d81d29c430fb471086629e37029c0224f1980f601e42944f179cea))) (q (ReplayFast.packedGroup 6 0x1be0148393071e0e3432b8d0e801f002c12a8029007200d400780e100de0e446678c2b03f203d423b8c71021219542cd81ff197613dc1da86d90462300a037c03901c21964668400f8016095401c800f0a120f8a007c255001601bc2348029007200d40e98c551862026c09e800f075e166c0d28cef01060e9c67c41a5806a00e4618813d01e2026c01b86b71935020e01b80391936020c1ab8d55060a342465983c509a20692007c035007230c409e80f1013600dc64d808500ea005c167862519820bc400783af0b360b241b180db065e0a82007c039006a30c401b8c9b0a7e342412d800e83a70954005806f08d23c441ca417b8afe3b22037c02900723404669839119fa11cc32a8392805300e4014806f069e05ec2338cbf03fe341a0bdc03901c207fc65d8391197901be1c6838f00de119c687849919b101be66f8d1503fe331a014c037006a00a404e806f071a0e3c0bd84bf19be343461b8d1503f211b463b8c5d0762009409e81d3181112fe2d88085010600d4235846718ae30d431282cf05a60d2c678417b9942119c64f406f807200dc1a7806f1932119c0bd434f99a2334c1c88467199d01be037824f069e027401c84bf1a0231cc23381f901c112fe07a8391097e05246fd44bf8b5216c4042808300721b3c1a584bf0d7e0bc438144bf85e21c1a037c24f069e02742d485b1010a020c01c806f097e1b8c07a83910c0e0b3c169834b0d9d12fe0d0824f013a1894365869f0da61b546f18d251b1d0d3e01c8035185a30bc1c88467185501be127809d0b5216b42d8806f097e1b441a786cc8da316c4042808300721b4437180f51bf6181c71f86ce8dc734042358c528da300e401a8c1508d630ba1a7c24f013a16c40428083007200d41a786cf06960b3c312860701ee30b2367cce908ce33b2366c7c70f921f2c6f185690a0634942cf44bf8b5216b42d8803907223d0c1df83e508d6217c3e3885b18a60d3c31a4255801600e401a80330c8e095425f86cf178a05ec5e18b7b178e07e45cc81a10cb216c42d685a908d607fc5c88bab01e6028c36686d1069e1b2c1f287c68da300cc01c808501062eec178834a8d9f12fc01986470d9e2f2c5e983bb03f22e6c32c803700662e940d08bd3006a2dfc0428083005216c42d685a908d607fc5ca8bb1027a028c12786cb177e0d2c16781d10c16373436986d50da214b469346cb849e04f401482d3069e07443658daa8d9f12fc0198647010a020c01b803507162e8c5be8bcd0cb216c42d4846b03fe2e4c5d780f30d9a1bac36786e30f911bae042808300661f2c371c34f05e20d2c5de46cf814200a42b48de30d52348c2cf85a307920d3c36586fe8d9b1b8c3838703069e1afe35e8de28cb311dc32a86578b3613cc1ca46558212005c164813501b512fe01c803317662edc1c58bb484ab002c3238039006e00d4019846708d209545d98b9f021a3cd470f87070e0615a46f186a91a4612fc2cf849d0ded14f6118828286fb13d42cd41d3849e068411886af00be0df42ea860b03a50956005864700320ebc6a182c904aa0c8c0e642558016191c1d383b1075e14f46a182c907ee11a432a808500ea005c192832301b60a8407782548cab14dc01b80331e4d14f62338f0a8a6f002c284c3f70729127e2b6849b9ba2361212ac039006e00d4019802917562e745c58b75175a2dbc09e804f0782025437f8ba9060e0c145c28ba704aa3afa1cac4bf1e6e13321c9c3af0b35051608d82b3062d002e0a2800b09360e341c78395006e0e4c6518c9f1e763cbc1d38ee3104e157c2718ca50a0e206224dc145001600dc019849b174a0e4c1cac4bf10290e4e79b8821093e12742c186a9108e209a0a2c00b0d9a020c01c803500660e4c1f0817b0936340c5e28cd1185a07e404f814503fe32f4127839518a63d0409e86250d3e1bbc6fd82cf077e0bf46758d551a090e560418075007204240ca819b024604cc1a686bf18090e4e0058f3710420e54043807507fa00e424d8cd10726340c32a86570a8218a435882c90b061dbc2ac82c08937002c79b8821082a1bbc06b8f3b0ede209c2bf8de30f3a103635583998c5236121cac821010a020c01c8037006a333c64a8c2b19f610543778f3b0afe0bf43ce834b05a633a20bdc039006e325c5d08c94828b31cc1c88c7081c333fc1c88d028183193c6e585e91b9a002406f400b81c2113c0058039006603045e240e19e6e14f2060cf370a7a0384060800b00662e6c0fc8bd281c300cc0058bb68183002c79b853d0f4a002c79b8145018214f4043807500662f2c5db8b9507fa3cbc2a280e11e66166a070c109172903060dc800b010e01d401b803301820ff4070817b0a7e08220bdc0c11e5e021c03a83fd037200dc019817b0a92082c79b859b006e00e41b4803500660d8c16482931e9a103c7598bd516fe2e9436787c30792096c09e81a102f21a9a0e1c55f081505ee01b81b900660822070c08700ea002c06083fd028a3cdc0198017038615040bd80db05920c9c5db840f01c105ee06c832f02f63d320e1c00b006a00cc0b1810d028a3cdc06a82fd01c205ee2078589072a196435940e18e5605cc3e440c1828a3cdc0438085006e00cc5d18bcb179a103c20884bf0e06211406a849d0e562f3c0b985270a721f2429b8f0a8017103400581450a12) (q (ReplayFast.packedGroup 6 0x32547564c378ab22e2a5e8ce8717a2243c4848919186e103c487847d1e1e364a5e8c43117a230de1d38ba708fa109c6048057072e1dbc5dd82b91e0a19e433884d3186e30762bd849c9817076c24381b697a3326c511472b8b5a3072389c427023a3024743805709ea0c8c1ce8713181610c43958bd098170e7427a8c0b0646047402b882117a11c765158431122d1c4e2138c091d0e0e7427a8323023a015c67784310e262ecc14480210e3a090423e8cf299df0e7427a8c0b0646047402b8cef08fa1f4c5d9828900420904679c1b91aae159c6964cef873a13d4605811d00ae203c5d98cee97a32ecc5e84cf185660d1c18a471d89ea0c8c02b871d17a133be27a832300ae203c5e84ced81422e02675c33319be117c2288ce986a63cac6c74cdf8666347c08286a908aa348c6c74cd98afa127266bc1731de5334e283858d1b5a3aea668c2b30af21592661c435198516ee2dd8584999f0d2c18a46578ad2195c2c64ccb85660c72663c3331c4d33167578f04998716346d68cba998306ec4ca4cbf968610b45924cbd885a254265dc5070ade167a610c1df184132de6bd8d1c99670a4c77a4cb182e62e22652c22706292fce159831b17e60482602c121180a0c62177c2b317ce0cfc2bc82ef04ce0b7a651c3491d45328633286a8993b11ec2b58d2c99370fdc5d34bc98c521a2c5e482c099330cc46cb4c97853a0dba64acedd058932067968ba298f337bc2aa4c77856631d62be82e297ab2f5468f4c73854a36642c34c718156153a61dc5a7187531965f582c498af099c62b4c5d87ee11d262bc2ed0c4931561fb854a98a70a7c7014c3b8af2132c6d24c37945a141c5124c3583be37f2619c56b0b0930c627c8550985f063c2394c2d83762eb2615c31f102d1636241850709a507ae2c681eb0a99309618f82b3067e0c5a610c57d0c490f362d383cd07b2132c2a54c1d879a11ba5c4c333171130561f0846e981716b47394c09823e109a5c9cb931485301e6af86c6980b048471e4c03885a2ad25f9c2b306920c525ebc5690ade2d423e9c00b0fa52f561528d9897a30a241208bcf838e00822e1c5c3080d2f360b9816d11a5211e194884697972bd42c34bc98ab613625e3c057178b034401047a58f4a24ca5e1cbc115be10544694bc1881e104c45d4bbf81160d2a5dec17310dd2eee02b8e0a976f0ca440b4bb5818a036a3f8c00b0fe1041619981048fd3002c3f44bb3823e086c0104bb18a0e2c525d7cda114792eb615282c2975716a42cd4ba99bb2161a5d3c5ad08dd2e965bf8a2a974715c419985a09743044c09c4087810e0e925b7c3f70b5a2dba5cec57708092e6e5ba87c78f8e1b0a5ccc2e1172b055c064812097270ccc4f54b91816e0ff25c5cd990b112e263158d84970b1aac2c246578cae1a325bfc42d143d2df634c852e96f70f9c2974b758ade13fc2cf4b739af60b125b8c9f30666278257bc4fd0a0e2bda59dc4fd0a0e2cea5b7c2930aa12bd61c286aa90c3008442fc2bb0ac9216e2168a18909b03a473f46bd8d7a161a423c28f049103860708afc908b13f4693482f8c5e0b02415c40d1a3d209e3178d84902b366c68f47cb89ae13f43e4c6870d8a16823e3c6ad1bc51f0e27f8eba8ecb002c3b247bb8ad234b23d4c28f06d91e960b788ae8f3b35f4162471380161c4a3c2ce6109ad1c8e135854c8333053c0cc470d85220922383c26b0a491c0e2b4856d13e11bfe6c98d1f13e11bde04f8e20806715bc01946ef813e3c8a375c02f1d791b8e04d8e1c8bc7027c2f1439389e20e4a36cc0271ba91b561318eb8821f02fc08745eb814617aa0b4c15b02d11b4e0ad82548da316bc7a246cf8666363a344c0930d1114de15685368d9b16a470f46cb89ba35da35bc049009a1c9c38586550e3d1a7e0fe82030a9d1a4608d84288d0b0c441b94659837608da32bc6ad0b09195673181bb1ce21a42312c2b305bd164e18085928c0f13bc3bb877f0c0b398c2ecc47d0e49170e77f8db88b6b10b43b4453786420c52291c5d9000200343084521815237221adc535061e1622065c35b019514260708afb09f62c02070c4ff09fa2bd2007c00f179a1a145e9400f801e0382268c4951dda14c225fc1a104b2074224ec5650933121c01043058ad20c121f7c5af0aa10f8e25683dc84cf06b413343b582a202a4723416987ae05a21bec32f0b5a0df21cac521011a148a1c9c21f04810d8e23d8e4509fe20aa1abc5b50c110d3e2b5847b1e1e16120e0c5d50c0a0702182c5c30b3d0a062dd858884ab108c09041d38092013c5f941a584fa0d5203ac1370b3501be0b28280807b0c3c29740398d62162201bc5b907dd00d60d081d0806713fc250402989fe0ccc75d4017864a0482005c00b0866191a007c38f071a343a005c00b04aa003c1c6838f00de005c68781ff19b1005e1c78029010a01d401c80350066005c1d7859b034a00dc1f1810d0a8e00f4150832b064e036a01ec017065a0cbc06d4037810a01d401b803506c607cc0ff8c7918be328c61c8025013603c401e85c51b7e0c8c150853f1a2e127478e406f84aa003c1c7838d001600a403781d319b2195423b41d380160954007838f00de069401c8037006a14dc1f18c5f194630e4664809b01e204f4312824f1bf60b3c7a88cf2834b11a432a8cde810706ec1628edd0929) (ReplayFast.packedGroup 6 0x167c2d285571ccd345634c86970d16348c26b8e371a293b3e27e85710b3d35fe1a58d7e9d9336641878da09d830bc46d14ebf89fa14ba75ec27d0b75386e70d82be9d730a942b682d49d6736e469f4a3d8ad628f2757c5590b413a961a9863f0c522eb4539842d14f935f603e8d7c9d37014402b807301023b3a742ce0306293a0e00c81b70442023a6bbc4fd1aed38fe71f8e1c9d03014c03e807f069638f273fc053003a2f22738c42d119d2a3e2b4856d0ad62a3a730c7730ede387272ec40f1119391e20a8a069c8310b45024e3f810a089a5d7cd93175d38f618b831900aa380a713c05300aa0c62710c07300fa066c7654e1d864a380c0108e0b822e2f22704c42d137d380e15c82bb004137ee13e83509bf3097c1134def84220c626f0c4fd0d91376606a88ce807b00f46c94dd58906141c7338eba9b93104c20780d5117d30d62be8c349b7f3cb42d04dab89fa1aac354868b1a46135c20e86c89b373aa46f14d9989fe14ba6cbcde30d52348c20e8cba9afb02240b08d7e9aef0f9c01e8de29abf2dcc30c4d1589fa134c2ab85a098af0cfc5f3857f18ad34462648eea8cdb13243364d0d80420ae424e4d03837615a447e4cff8b0a13fc01e4cbf8ad215b45494cbd84fa06ec71348fd9bc634b4355855b1e95142e4e38b31079b06ec6e941098ab23a6a043c8fd0a1623f40848cff11fa021c0848cbd11fa021c0848cbe810f0f3403484f311fa0c8c0438bc70436071c12343cd821223f41e68cbf197b10c465e4cbf961a10bc4ae43cd879a378459343cd879a340c65f4d0b885a2d0a681c569079a340c2168b171a16104c06a88ca9a1710b44dd8d07837615a45e54d03938e2cc40dd8d0301aa2b8c20a88d499ff286c2168a2691fb326c47e4bb392262aee2188a2691fb23f427985f9073a13cc2d38d83074e2aea5c4c4f51ce523f60848e87084e1fa41ce8c0900ae2e241d6802105722ecc68087e900ae33fc60e88fc9a0b10c44b94bb389e604741918289176609125c4c45d0fd22ae45a28b43144e2cc44ae85690b0a1aa43188d231036015c010819f05720d3c59c8cfd14f20a945c48ba30d9e35bc0b281710796096c3534d0396862f2c5134d018862244a67fc43112e923f6218896f12ce23f44b9894308f615bc0dd8ba6977725d422fc43116890f3627983cd074904260848d8308be04225d2c43112312e7621889a69577132c63c8e8492cb05b45c4445f9aa62e72084c1090a16117c0848ba512ca2aec0848bba9577259422f8109157531665398ab306662cb255dc45d18b233e423e8aba998710d43674abb998610b455d89cb169629f4669c33303760a942b882c3175a1b0c31385a308361572661ca73137e2c445598b2d054a15c40dd8333058619043618ef308aa168a62cc3970566316467e8cc3064a0e5c6698331062a0844328868d0cee3ab40dd89bf085a272a669ccff085a2d2c6698b3c99ff2c7c6698b2c99872c6c5af8b3519862d4267ec57d090e159267ccb1b085a2cd24b2c45f02121c92486c0ab00d51c963928b11085e2582392c42d0862255222fc10919f2117c28587251219216e13383148e4b0c941d2808b011a11740438057072e336c49c8cfd10b6259423e82110e4a194267ec47d0e4a163242dc85b14492fce1598bf3018a0c6a67cc109121a021c5e34cdb944210b45164c59864a021c1598bc9022e2f4602b802097930c6c18b8269044d24e650b842d1445243622f81090a162136426890d085e2852426c42d0862242a22fc45d08bd130e53b842d14d5117e261810908be24e44268bbb810e2f1c10d8cb2974f103c12b848e909b142c395847d174e10b44e081bb1a5a0f542b5856d1642213453a4ba788fa27340dd8d2d07aa15ac2b68b3f14fe2136159884d1e120e942438d589273142c3958963085a255a261c1090a16117c08484c2926324bc2168930898724e42618ab70e2710b455544c3810e0f541cb8713085a2c741d28bc715a615a41ec840f0b0e337c3558a6b0d16163458a84870afa130a389c325010e015c1cb8b37074a15a4046808b178e1c4c10880d517922f0c7414713966e259438944c383c2130a4b2c01f0572127418a857d069524e64a6842d12b1117e084850b08be0424217843116261cae2b48cc488bf042422f4713965e141c39586a91a4618d45d183310e261f4e2b183148e5730cc597471394ee1ade1598f088a171cac1d2445f885e10c464d8b088213042422ec4f309810b0e6bd82c284af34ac2c1416b957610c449b41099d0e1c4c084816b04ae1174228890088bb1c4c0848e8702d6095c2188c9b139611460dd8cee84af3a1c4b5843119362cd20b5cc9b0e3904263898e8717a22e9c084893311e611f40dd848f0cfe1ac46f1893882131c4c5e88e87174e1adc0b581790d561f4c2c4845d08be11442078413074e316466d810910d105e633d8f0482d73a1c0b58c9b12b105ae743893f081e05ac2c3856912d905ae743893f081e23ec1cb86ab0d6a18a43458645070a05ac2ad82c082d7134c26c825704560d544b6817908aa05dc0b58cdf0b1a142c43681d51246259417881df191d2e9e2188cf90fa70e9c5d3871317a2109c67781bb069e1f4c4e28bbb090e0ae467dc57b0ac933e61d38ba71d0e30245e880db08623a24679c49f14ed2bd657a858899df)))) (q (q (ReplayFast.packedGroup 6 0xae42b0811b08563cec5e347598ce211f408482b30546021406a8759085a1dbc43d89c1133e3abc4c6476f83763a0c15f8a75114218bc2b48d348eb30acc1568759085a27d47528a208eb303542078413111919c63ac867102120acc1778e09037610b46b58a728eb3042415682ef16fe19c6338810905660ab415d82b905460bbc743811b0866112c224876f1d9a3cb43ac80208edf11f44f7878b149119c608482a305de02143388ee903763822338c109010a0ab41778b7e810b0c9406a8e2105660aec15c8e870236112c6bf80850041124e2b084928a1715b466241098ede19c408482ef0a162d0a084c8210e5619c44e6882108fa1dbc0dd8d2d0212123a410c76f0ce20bbc4e581bb1042382c1928e7f16e61a343618b4b1baa307459e476f8ce203643b789b91c160c9473f8c1d137529be192811b1d8615fc64049bb869e28924dcc67105de03645154671885a19c2440c7c71bc11d9e06a88808e87035444b46bd8ad21af2338cdad174e1e3c06a87670ce2104c43d8451119519c63b38ba70f1e36b433889bb164e06ec2b48c7318ae29ba338cba718ae19c201cc039091d19c63b38ba70f1e0c9406a8dad1cfe38742b48671131a1d0c43d8d370d561aa43458d231baa386c4dc4e1d938229d42b686708ecf2e9c62b80d9174e1e3c50d83251442035444787671b5a39fc4f18d370d561aa43458d231baa286470dc57b0aca121c70e4d0784a202946d44c9785da0cfc42d4c3785da30da338c1bb0ce130de2d78c96974f36b406c83251cfe386c2bf80d51d86046c7708ba70ad230dc4dd899f10f6104c2c386ab0d521ad43458d230c8a37546c68e3f137130de0dd8d07082633bc4654ba7864a386c2bf8ec3023603646d68ee11e1211e406a89c111a206ec2098add186e2e9a770c3250afe3b0c08d80d51cfe27d450d888f082605dc51085690b0e1aac35486b50d16348c3228dd506a6286471fc33119fa38fc18a4ec199fa387270dcdad1c363b0464080d51a06267c4c68eaf10f523f60dd88fc9d83386c6d680d9190227d44f180d5111e3abe2098cde9d4b337c4f14e1b9c3632044e08c81164e3cbc53a4e8383760a947734e1b81b22884640c3251d0e046c6404dd984fa346c23083549b5b10b417780d91b5a1e3c50f89bf164a06ec6b58c5714e535ae1528ee88f1f0c9473f811b1ad62f2418d82670f1d36b617780d9064a36b42bf8ec30236287c4df845116490b0e16186c29b5b36b406c82ef1c36046c50f89bf1566376462c81bb02ee3a9270dc2ef064a0c5c18d87a71d860cc41088d7d0af63a1c58f8a1f164a141c7574dad85de0c946d6857f1d063b0a6f7c2a51c3536b606c8dad064a0bbc06a8def1d07046c5964def862e0cc45678a971e8a23b26d6c2ef1491320622587a6968b07240104b41837235a24e2ca8716ae3a1c2198ecf103a2d6a2f7c2a50ae217ba3c7c32502360c6c0da831706863a1c2248d751d051e2e3c5878f064a35d440e808f148a0d046f789c4967715fc7604b398c2e18fa4e2c4fd1d9e36b426a481d8b5e134201cc67f007117662ec8f4a9033094c14146718b0634ac75644d189e639d2249c11b1c063c8a177cd1109260bbc55b8b311386204c40783250ef22ccc13e84d114ee0acc59b8e0b09fa1adc66c8e1d165e06d42b783150a620cc4335cee10d2d13461778493156e270c1928779166609f45988b3708770ccc27e8c8085df10ec17784930ce2036451389c714f20a940dd8f3f0e262ce221dc4930ce22ae44e380d9144e06ec40c881d064a1de45a0827d168a15dc0688d0d167213fc268407180e219ac21d46719a22036419287790aee3d04249867112fe27343a389b50e96272427e80d11a1a271477e8ef70ade1b0c20e859e8ce3036424983250ef219c42288a288ce30c943bc85771e8211f424980d51e6e38840688f3d025e34340898b3b1e1e03b478385951e0a19e433d86710d32134c297839707c20eda42dc2b310b61892705c325003e382a5a4ca6906662c4a59fcecd1c052cee59d8b3f16913b8e27e87c88927124c688c5ab1e6931960dd8f1c98070aec5e4471385fe3442299cdcf1d59124e7a083250ef2124c79980d509263d04389842d163a26dc4648b1709fa09f40bb83550c8616f429983e715a5124e19287791e82124c21689bd164603642288a1c892710b406c84931e82300c4be89bb09fa26945bd8efd0d35300e06a8f4f01b20c947a08e2104fa300c50d88cb037605dc6328354980715dc0688f371a1a300c7714f4f89263d042168aaf09fa2a645bd8c039dda3c12249c0d518063d0421684929e7b15dc1928f3c89272c9c4e088d108fa09f40bb80d9144206ec1aa863f0cf6124a601cf4118053d363678d871759386e0dd8e1a8f931f247a54eaf9d5e3d2e23e84d49d5f1a343438d7b0d8a3abc1604f45854a2faa7a1c42d1435194e28386529e83046c19285771d9a3cf679b8e031d853cd617f8e1e9e6710b458c4f2f854a3cb60dd8ee89bff37fc29a4f279e1a0d425f5cd8d17d60b02791c3251d873b0c5e44f21823610aa78ec2a51e7d3c3e204840b07b61132786c5bd0c85365e27e8d9a8caf365c32b4eff89fa2e8a775c2f30b211e9e18d87a7062d3b8e13e8d1b0a620f9c2844e6784fa14c2332c6650d2d2cfe27d8b3e8b4b1a6434b868b1a46) (q (ReplayFast.packedGroup 6 0x1bba4e2c4ed138931ce2d88dae87270c8c1c946d9812e1b62347c5791a4118762d8861c818300b4060461181e21bbc1c685e90d1e0044001861098df012c7aa4c6b938e0212633c4c90b15300673e858497fb099475b4bf998f2152a5f6c4351b1d2ebe0748eaa974f165c2aa4b7f81d20b8a0f2c2e103ca0b9a5bec05300ae01f431c8ee496f715847874b45851a145c2a747d7864a014c02a807d00fe36f471346f38de6103c20986e88de71bcc20a87d6897312e42b24b2f886611ca566c0d51c412a5e01081171c7928f6159874293b73c642a849d5887e109a4e3c3251cc9271628984e49377014c02a831a934711340b4899982c20c5a4c2c98519562ff41178c6a930b2614115823117f126165f6822d18cd21463b38f08902b0464213425f84be099427247e9866218d20abc157019203b2315c62b057d14a6138852885af15c416b47c7949a10d45274775975a275416b4115822a109a158c57d0ece1592157c2af056200823b3c2b5056e00823b2c11908551d5621985a48e8715fc6d1473f80d20eda291c0310a451ce631986c28dff018c09c46538b0a378c51e45a58f8e1b22285c3411c710bbe2788d60852b0cbc031829504890b0e28582c305de0c941598e7f010a15fc7848ec31e76271c329449390a21f8a1f9c3e102c611da177c2b3010a0c9408d82ef00ca0c6c5e4831707e6006465142ef864a046c18d8bc90e7e088417742c3810a17bc16144519aa20eda161c3b305861144249872b135a10543b344939366105406a888688a30ecc16180d908a232fc24988fd141a10543a144939602105406a88e888a31cac2288a13082a035444e4475866618d2161c0d90e7226ec16189dd1346276c4c2899908370ccc15285710e8e1f8a161c9bb08fa0c945a28493138a06ec40a86ff0b4a0a9466982c3159a3b3c20d84748b4b29542d28a948e7f02141928d7d030211c239cc085064a2eac2d480d50aee03440af858b075e132423784451a751cd62bd84bc8767142c1d946ff93ba3cbc54b450b810a127619285b10b36062c59743b381b20ecc2c0849d05720acc06a8303039a1bfc63781bb0566142c39f8e028a171ce428587548dff036424e82b9039a0ecc2c082b301aa0c0c63786ff0e69057e205815f08091cd63b28e028dff01540288735195e08bc600449d810a17bc1d986dd010a124c24e83251cfe1fa42bf8f09138e194c761449d876612742c486dd0d5618a43ba449d8766036437f849d0fd228fc4fe8983148609f46c986b10b7a14c427f89c71471127623e8e0b064a39fc2bf8f3b093a12346958bae8dff0ecc06c86ff13d628fc4fe89830ada160c13e86b50c8a2e4c1a846ff8766036437f81790d551cfe005873e8eeb0b0416282a519810ece04285ef010a0c941d982b31cfe382c407857f1e123b0c79d8d0d0ca7122c089812b025e3b1418a834702121dd21d9c0d9076626ec1928b451cfe382c5bd80d506061fc44e28c1d19de0e540dd8ce30ca627725bdc32502363a1c3ac87a6968b0c943f88e811c050ece0428325175616a41d9856105720aec159858b075e356423b84c91a7636e420543b3810a16a47838085064a2eac2d483b302562cbe1d7847693772a445658b6b066626ea537c07900ee0d2a4e3c3251cfe3b024e2ca01148a261450f85a5149126ee4ec8a4115222da465e8aca8767021419287a71afa06041d944d3883a134a4dcc5ef0109214671b8f4a859b2d14166483586660d42410c4fd1d52364a1d9c3b3027117be2d684d088eb13f42f7868d0d86134c20e8ece8767166c1d98474902b2acc4df8a731652316465e480f887e3a1a3fec4cb0b151e3e33d8b7c8eeb11c423b84450b2a0e941db45a584fa13f42d285308edf0bcc36640cb830a032a3acc325022635f2348c27d1b7d169627e85a5083a3452338c333180e2e8a177c3251cfe021408d8bc900ca0064047839d08821a42084c3f907e6023a042c109010a203c4098e030212021459882ef166a203c4098e0b09262c2459b8657183a2cba042c10905de02145ab8759085a19c458b47598826035446d467185de04240428b5701b228c441084938f1e29ba042c1090926021406a8bc0810b10b40428493021219c43ff87fd1c0519c615682b305463b3433885691b3a1dd47014671946e20545444085821202143c7842d08ba2c642498ad31aee2c72042c493021219c4159808501aa10b42618aab163a3abc4644671892604241928e7f085a29bc06a8aab163a1ff446485690826337c2c38a6b0d561aa43458d231baa3b0458a449382120bbc06c8a35092619c415182b319f204241778b5f138a1d1e79486c08ce3124c08482ef0f1e33e2249c10905de33e408482ef106a20e42498a6e82130bbc08482a3055a0acc3388747144e2d0c4e38a7903760afc31786b50e9715b42c247478ce2042415d82b905461d6479687470e9600823acc1090ce20ab415c8e608ce3042415d82b905de19c43ac8dc910aa214401047598ce204243ac876f10430acc1518cbf1b391dbe33882ef10a2215470181088eb3042415686710efa1e04701467182120acc15186710ede1d6406a8821081e104c7968878904310b43958e1c8eb3042415682b30ce21d643b780d5085a336c4f1888f08ba34dc50e8a050d6213f42de8b7a8f170a6c047476f8212) (ReplayFast.packedGroup 6 0x13fc6a54bdd9e7a15525edcc1917b62f72323cecd087e275472a80c50c8e0e9c34a84711b72170c1598cd91aa53f662bf8ec500413ace2378eb308e5057e20580c302bd3f5e27f87c31afe128a7eac1cf1add3f4e11281b6992b3254722426d84da078a5cecb9d11e93f4621789a49b17362c16a4fcf89fe366a74fc1bb1d3d3b7e23c85571dbe139207dc02d005603ea7e6c4131b253f2e17a8e1e9f9339447154611877618427e3c13d02f935e66bc80da9f0f169c7c34c238b6216a41814c1980b22f6c60c8231184536962648da49f8b13f47a54f59878e11641bf8f59082d0e6e1e1839a8e8707643a14a3d85e228f27e1c5df0a520c527e0c4f1176d3efe2d38e1e9f7b03140a781209f7716b43a84a3d83be28f27dcc4e9075a091a1f4c4ef07d13ede2448f3a8b27169c2c94fb589e2087c7d9c323048d3a7e33d86291d3d3c9e2798e6497632c745d88b169b0f2eb46c38ba29e2b144c69042978b5e13d414b85548a2b145c28a4eb582da3c52404c56b0ada15a44048a751642202c75a88d103be0bc43b387429d6b3ad42b48b1d0aae1b5a75ac569082a2b72634cf270a61005e00b831497ff015c1eb8eb497df31a45ff8bef04562fea7d8c5950b320dba7d7c42d11713a362d8832b1d19386606281209b930a5c1b74d4b88f637225c6c0b91a952dde5bb8b8c857f386415f4fad81420a0a7d5c4f11e66090427c8eee86bb13c410f84e885b70b6c1ae834a9f53008424482251e770e8471d4e4b89de13dc042473f89ee1cfa6f5c5630abe0b7a005c00b1e7532b61de814d0cb5054e138815298db0cac1b94c6998d232b41178c6c98d308c41168c688a7f099429f82a09b6b028c7254da7872a149c1ec84e8952f0c9454b445b8136184206ec0dd1b6a369a21ec45b0879193633183ec81830e34020400d877604f4079838b0182003432640c181e60e2c09e80c0897737ac06f42d385a6074225ac4b50976159225cc4ef1cb512ce25984b89f4f3c7c133831c989b05046264fa5877e09746e64e2f877638ba7d1c09b01ee00fa060c0c106fd3e7629f83fc9bd736d40214c4d877a37aa255c13f04a2196a020c09f0081129625584a4982325b42178b1c865b13d4149832c971b31345c680f51821306e68f8a8897bf0c8c7ce4bdb97b608bc1158bde97b72f6c1168c1a9f4303ac7814dc5812637127cfc5751b47144c6d1464d8c9a0304008837e9f3b358c0ac83149f37060c2384f9985263e5e0dc83929f2b11345be808e9f2705b433846238b4e188a768c05100aa3b427c8c05100a639827c7cedb00aa3e240428563138a13aa0d1c0a5034539fe73f86ce9f1b014402a8db296fb02045be4f8b8b2e38827c4c31f13753e1e149854c9c6313c47184f8589ee39ca769c05100aa3b4a7c1ce3309cd3bae2bc8eea9f03165c7bfc2b313753df627784e689d7020403f805700aa13aa7bdc12502f9397e1948e5e9ef30154029832306313dde02a80531eeb0c7c18c4e9580aa014c1908e949ee7354c69e83b69ee313d42fc482f9e0a33143408559105d3dbe2bb85b284af095c7824c73864608ec131831b02b2023a342c06909ee16c40c58e610d0a044c143810908a231ca7b6c95708622c4a7b5c3b7072e3bda498c931086210bc5544f6986463d9c10d8e849ecf008408f8e3c9ecb046c59f8e6106b20c5a342c3230d0a0912196c32d039609027b1c2a905813d8613884e49ebf37a43444f5d88663a2a7adc39f09c537462b68dd117593d6632486669eab046c6124e019c021b8a7a9c18b08e53d4610f8be69e9f0eec1f64f458ada30027a0c89b0376237a79ecbfd0a953cde28d854c9e6b15f417345338a661f8a799c4f11e5712142724f2385fe397a78ec2750d0d3bc610d8d629ddb06e46964bfd87be2ff26d2c5791b4926660ad89989dd30a9c1604ee78b3204e200cc01d00320c947424ee18afe039c2054ec1886a1b22757c4fd09a9309e1ef8c26938b12144e246098c12174c36c4ea98a26396a752cd6b11d93a0617681df040d39fe7958ef2861f0c3c29a41c1804e08c40e086d89cfb009401f4c2784e214925bbcb7701ee03c46134e6f8b623c2a05fc0bf01bd39ae42f80da9cc30cac09c4e4d804600fa5f0c3970849084e026804b17c1068e0d1822b042538fe18f83709c7316c41d78f0a9c6f16a423b4e2f871638ba70ecf1b0409386e18f842708560f5c2858e3c9c171584204481789de205a704c4ff1c8a35ac33d83310d323bc26e4c52f1dda1232655c6351b360cc46554daf83be36b62be8da3890a12f2683c3bd029a341a6c0c331039e0b7a6bfc6830d890ba619382e89afb0a3c1c94d778a62053419c8cda9a9b0bfc2658d4c9ad71f0c6e78e4485d30ba47264cdb814a0ef46d4468788fa19fc3438cdb091d34de27e87e906e609d46cd44c189ea13023bac5710ee934d62b88d811b1d101670283cf080934ae111821701091b8e1e0837906fd0d8622c81410dc50d661b083590b351c1e26f870680b708a402d4d21890a31e23f8c11b0fc30c9418b47db8b5e1d42005c00b0aee1fc2005c57b00161f84005834f0fb534562d78e3499c714c4187c30f0b09337e2b1855f05c5336e7a581b904220902660c4f50b5e0a5c2a64caf864639aa655c27506dd328e63c821f0fa531e62788e6e86c715bc1b146ef8776))) (q (q (ReplayFast.packedGroup 6 0x28f64bc8431169525765d28a2c87cb0f9455c895d02da235251cc92d02ee24f2518c0cf00411b2609d86c882a702dc0a94a278ade3cf229ace770a690b4e2658f8684b30964169400d8146003250dc3291e4528361e08f5693fb02e47ce49eb8b6230ba4d1c5b11ea5164e265859293070c043364935898a3e7a29fc0b90a7d244e76b8f8e912f06ac0e6484381263932383c3d90e0d1e2e0958fbc8f0313b475442138092084a1ebc3d713451dfe2d387fc8efb0ad467e477b863e38f2364c0951ef514f618086cc817f050c05f410b821634e204bc0970a7919d62118d5084d709ac26f8e688ce716a4237446581a212621f2c3e502de05dc49a43e5977a22c20b3c0870849040e0818166819714ac0658a2707ca021468043e58206032c1f283eb8b663e12081c0cb144e10b450d84311226176c1f585a7147e290c0658a27085a286c2188913141a19d451c83e513fa035444b817707ce040c23286731a461b3c4f5868585e619b233ac0cb144e0f9c27f856f1ae2176e2198e868b3b13d469843eb81960fac29acd3301090fae0658bb2860b18cc16a41038196289c7a185770196289c5068411112e040c51f83e7060a16441f582b31d8d0fae52183e513fa2e4c7f384c914710c161f289fd05ea0c12081c5771b063efc0818e571a76102a1f2cd1102cf29040658a2702ce0fac4898e871e850c164f58a430ae2032c513877d0f020d345c983e5086610d41828a1b112e0c0c0bb857706a6190431e86331a46168401484f91472132429a85630862109c4898119183914d62b2873505463f521f2cb93148627ac36786c70c8a0f940658d8d144d059e2198a430ad2059a282c32f1ee10fae0658aba82cf059c1f2c897060b032c513843101aa244a0b3c167060a16bc0658a27086238d41958912860b0f940b380cb144e290c4fe8177060a0fac520430582ee104c7f0830487d7290c61d89eb172633a2182c1770826364c18286b309f219d42a783e108c90f960b384c707ca132c52043e5941a032c513840f14723684355867b1e9228c20b3c16714610b860f081b682cf28fc0b38a390196289c5218a0d07ce35c42818505147e032c5138a0d07ce1dec3bf877d0f0210c448980d5112e104417084c914821af46c986b10d6616f433a853508ca05dc09f80a11b5208a416142e181aa15ec6878bc5171a34e46ab81af0411059e0658a2714863ce41f38a0c8197032c4898167087e10bc50d41ff8b52163a065c0cb03fe29042d4816708661b2451f8e1309920b821adc4c91ae50b8651c847707c23ce452140cb83fe29042bb816703fe29042d4858b0b1e062c4fe818908661b2451f84c905e628e45188a0d0196290c1ca8b931e7213fc6a5838b19e90a2e2d8832b10863a3213cc2df05c22e547d341ff9486378c3648a3f02ce10cc2d286bf03fe13fc51c86b50c8a0d6c489842f14360cc413c89fd17260d542be81df056605b46fe889684f3059c22184410efa1e0413c828b0f150d6e0b384330b4a1afc3648a3f09fe28e4198877d0f020c941ad83e5172627f434282c314610f962be81df05660b9c18b8c6706290d6e3be832502362cfc18b41ff8d9228fc27f8a3903fe27f413a833104f316c43be8781063e0dbc1b982fd0316244c2178a1b01b6007c7b341ff86621b2451f877d0f022e4c13e857d13060c8c1598f1f03be0c5463382e683ab13fc31a4167982a290c2d48a410ad216c44fe86c9147e1dfc0ff8a0d14620fac20a8de31d920d6c35586b10d521ad413a827d04f209fc33d85bd0c621914297850302ce075474c8d6f0d4e2e042408d2c83ab16a45208a431bc61ad43228167147227ac0ef8983141a16a452084150b6227f42cb85950ef61dfc2ed81d50ba632341f2816d12260184034824903f22fd20b3c5b113fa290c0b3833706a50fae0ff88970d9230542d48a41148616c44fe8a3f089e1dec3bf8de30d621aa435a85bd1a4619146cc85350a5e28e413c827f0a0628f44f586cf07d6196c03885fb1de610bc0be43eb82823bca1f2cc9f08da31220ffca310d9228fc50683eb07ca30542d48a41148616c44fe8de30d6a19141a78cff0a0a14b41a88a3914861dfc198833717260ccc2ce8c2103aa077c65381ff190533fe3648a3f0b5229045218de30d620d3c51c85bd0b6227f42cb877d0f0214c431a827d06622e4c4c181df05660c5478f8f3518cf03247ec4c15982a27f47a98913085e3f8a60acc671482290c3648a3f0ad2161460a86b10b7a346c4c18e730d9228fc5218c67148215a42c286b10b7a305468d84f71305319e67f857518cd33fe60a8a43147233fc7f48a4099ff1b2451f856f19fd3fa63648a3f148613fc2b7866b1e0e2e4a7f3ca3f1fcb13fc2b7866a9fc7286c7f1846e9acb0c046b24fe3874e10920a9c3d302a53f8613a8ba88d931b2464d4c5d8b5a3172364c3f70b5a13cc23b8fe11482290c6f18a4102c610cc35486b51a46191436484f90aa209d41b2835513f93f8627985ad0efa1e041fb847709962f726e4c3290b5e3722136c26d1a320c527efc1bb1e7d3f767ee8b650a0e2da27eec4fd09fe2d825b5cb6716da13ec5b54f9d87a63e727edc6b901d93cf624185070945045622581149aff0c8c1244d4b88f62dd46bf80328f1f13f43c78f0499b313a4271826b0a4d19ae335852e9833) (ReplayFast.packedGroup 6 0x10bc54c89a9066214dc1088fc5154208947b349a99bc61aa469186350f861f8c80e48819dde140c3288de30d6a191444089451de605b406b88c09103378c35a864506661afc219863509f213fc27e8b2f106a09f44d48c09084a22041d089ac91033a544408fe302da035c45f49a9935234d67e888f4935322042178ad51a422b5a440c9411a42250a3dac3331bc618d435a84f909fe13f43228aeb15da20d43d9cd2104fa26a2328ce950a063bbc5828949154e406c35a842f0c8a2b7406b88c502da3d140d283311ed226ca281c0d90a06407c777856d0ca234d455187b50f6627cc681899d1d720cec19c88811542087c6e981b91f7922066818de30d6216f427e88811f1e3a5a69acde30d52348c2b6833317461b3c1e580cb0fda1fac56c8a0f087223f42dd8b2f04a63eb2065cde30d52348c5d184f906661ad4322856d00521f8c20680cb203225ea328c11b064a15b46f186ab0d1634d455189f31a06267475c83311e420c641cb8211043e19445504eb99bc61aa469186350f861f8c27c8a9f1a422a8269ac6a91a46176c367440d881a378a065ca0b1a42032a35ec2ad1d22045c7f14503a03e3bbc54e833301b22824152850315a63a1c21986bd1a6a39fc07980d51175140e777901f01b2140c5774ced89f206e46c34503953a282419987dd0ada3fec6f186350d7e16ec59786a90a0613fc21c8ced0c623ae280fceef20361aac31480d91b0a284a777ca6714c63bbc5258de30d6229642de902d1316399c27c84ff09fa407a816c79b205a18d41988f689ddf29745318a6701b227846f18dd31a061ac40dc898b0b7a3b1c777902d89f213fc27e8a5f1a4229825d9c3f7176540ae21f8408a05310c45745027865e394a812c56d0c42284a811c28f18db16c40c58c6ca043121479d501d89f2407280fca6119ea297a78ec4fd1e39407654f8cf515410a2e0c58ed70516268a7bdcf7b0d7d406e2c28de30ada299a80cc27d1069405e28e851f011d24ee218893a9ee310c4496459d8b3a3dc280ac431140d404e21788b68a4314847934f71864a3dc2808c94710d2104c49e500f9812036a806c16d0349402e13e8f85135140262188ae4a00f10c456f5005925a10c454d5003923a10c452d4a59923a10bc52c5001850a0a440474fff80f209bc7fec04504113fee5788a091ba229727fcc07b0116064a7fbc42d15313fd62168a589fe73b147de4ff1940e0f344d34e419c82281a7f7cae1085a2b527f6c1af04093fae2168ada9f7b0cbc7de4fe98416081c7f3c0b100893e565088bb9993a282a005c00b177135460058d5097eb002c5fa4d91801636425e7c00b179d28c60058a308ef7002c3bd4d0180163402232c00b08c9054e00581528517002c1454bdd80162f72629c00b18a52ffe0058bfe8933002c24c4c1d8016307228ac00b0a2931ce0058c729ed3002c7b442b180160ac27b3c00b1ecd3d960058f649d6f002c7ca486180162182742c00b1d09386e0058e1a880b002c2024bfd80162ff254bc00b152d2f460058bd090a3002c428450b8016142a5e2c00b17890abe00582ae8213002c084476780161d9a59fc00b167d380e0058e029c7b002c71e4d0d801634325e3c00b178d3a8e0058eb69cf7002c75146d580161b5230ec00b0c390a2600582889c0f002c73d4e05801638121d9c00b1c0d023e005808e8043002c010437d864a0df47dd83b29fc7394463c4fe19f0a39dc1614fd98372211a290c3f709e6326c23b852108a13f5627b8bb69f9310bc49f4fbf885a2b7a7dec4f700d2091a78ec5bd1e3a14c2169c4f505a533de1918cf69f53002c400811f07420c447e447d3843e1f4c1ae4e2d9c5a0c444004e2d89de0e8479d84e7090a38b27d3c6991ccd3e860058801023e3ea27cfc5651ca3002c72842cd80160b32786c1a51e1a399a031c0631ae13c2e2778f0a9f3b13c42cd40dd829e04ac0c9409d813a03727c7ccdb0a5d3e1e0dc8ec69ef710cc4d14f718ea202127abc2ad0f4d051619281449ea7008c37b4c0f809e012c6074f438d563cf633d8f489e470a4c7634f1f84ea3b1e197806909ee0922754c3e1061d3a5e2b68ce29d1b0c8479346ff830e1bfa726c225063533de10f8e910632158c15981611aaa31e2189c3130ac933565b58cf69773217c6c8445b99ca33541e38cd5189e3374614845b17712f96024804f17c90e0e1e483829bcb0c8c18a4db3877e14b41f84da988ee0554237422b8b0a1aac3458ce3045613526d0c2751f2d362e2788489043a139225dc0f5097535c6191821f1b65005e00b831c9a9f353c39a4d5d809635726a8c489146134c618f83149a4b347c6928ba29487290c6a74d2d899a3382680ce030f4d2dae7ee8b6a8c97283432586e299ff16b41fb8555076e02ac67e4c07980e1f0a67ec06b076d33d61d084b899d312240db4ca78ade10d42d14c9f9b160d4a641c42f1439319e2178a16989310c44484c2f885a223a49dc42d127530564ac842f1611256e4ad842f16152b4649e842f15a12fd63b38e969767165c237847708662eca5dec42f14092ece0b18e7e974b111c7d04b9380a208fa597c3531bca378a55dc8cf157310bc4384a4194822462521ce5903850f0e0258421078601c2520c42f144128fe0b18b2e85330d4c31f86410c521ab414c42838796094c0a081710505)) (q (ReplayFast.packedGroup 6 0xe2130c1cb1e4500e601c825706aa095c2c083030b121aac33d80390b5a372467084c71e0a2a04544865714d500e6042803904ae09841aac5890d5619ec78286a91a461a2c31489e7150a2a2440782c109fa3784535855b09a500e61918e2104ae00e42c486b50c8a1b744518a7702ee0d5413a8d2d1d8d098619184f51cca0c8c1498ed30b0209846968a7884c316042c486a91a461aac33d832304c206e475689e7151229dc5408b8b19760a8c21a8c8114d500e611482570f2a1e5c01c8a530b121ac435485bd1a46295c27e8821108a3784683852e87cb094466d40398646294423e858106062af401c425797763c4c5638abf04ae0f942b685830d6a191447186a91a460d3c62a48e392de238c7b68b6298ab2d545a6802916b10f965638bbb07ca16b46e48d791c320c847ab43e584ae2afc1f28ac781b22eea55fcbbb04ae3c4c563834f157d2eee2b682570b061aac3148ac59b0a040a1f2c3e5020a2eea55ec1b918ce098618182608a1705dc78f835484af315468f86ab0cf6036412b8f050c8e3a34285425798aa2af406c82571a612af678980d904ae2af44998d270c8e2b1432b8aaa9a631e94082896d08622cda62acc551a6238bc12b882b121e3ad44494e2f8ada160c355862904ae361419280851e4e3dea62ac56d0b061ad432286ab0c5234c462a82571b0a243c449816d1de628da62acd310ada160c355862904ae31547178d851ef538be1918581052629e47698d2d838e2f1262ac257064616041818d2d04c206e46e88f8f18a9095e2b682569a6315b42c186ab0c5219ec7828d8513f129e614984f5098e34c41244261852613d453c41e384c2078a70ec42f14992f360dc8a798482092468c8e1c90db10c453c47a590da2f343d28ab6880b023420242958b020a5235ece950d791bfe19486fe9b6702946d9443d877a10f2308c0a31c5d026e04d86109af32e946bc47d386461f4a74bc4471f35286e2d58a1a97cb012c5f24e1b9d9a386a639c05118e510160408404895702842554db5828236d221ec14108793a167668f669c4f3de47b449599c4e3a1246ece9711b911fe23f848c90db24cc436817712b13ad675a8f8f866628da692c47d17c1319e2638ce09583319c487450b9822142c1998d2515813dee51b89e7146634944fc4f758b5a2e22667c323199d1c3627b80670e193db60b68ef2999f2f7c6674f459bc63c7435840978092025a560cac111ba3ad44b44a7b9d2a07246ad432794e210b453d42f7885e29d20e4c1c90ef90abe19382f71d2a034c1574f138af6034c74a8d0c92c73db4216842f12c53bbe216843112993ae6491842f14d5263e4788431131d3ac627e8ce29cef076c73b4e9791b622bc77f88e09a4b13f4692484f8b2a165c12042cd909e398c41842af855e0b3273bc21b036d379e2d88de69cd7243c2188a2292bf257c2178b0e9c8310c44914b5389fa2d4a6aac1591aa938c633a8e309c7f045c0104c55946e3154517411d823a10aa718c9990f4d300e08f8c029b9310fc75948819bc2220426b4da199f6121c3be4d79888e3aca6b4cf1b041134c61818f1b041d349e2188ab699ff248c660c43114ed32ae2b485a08a3320ac5444387831602121b4c519070e0da2651c5b11a5d31562838d26986f0acc6ea446f87be11ba5d7d02912910a5e2bf8bae82a7330414b81531b910fd61fd83f5011d2f8647e84f319fe13e47894ba798a608225ccc29307252d06218890e965f0a4c10f8ef495c70c7c19f8c36953335e4735454b89da144c2a549a98b322e9a1a4c3470692023a496c4f319fd23f62d684f318a922062198be0903310c44b647ed85660cfc5cc8c248efb034c0104537867e38fa28ec77d1461142e499842f15550bf619f82ed18410b5e1918ca2852b0a5429b82d70a16147417e872b135a340c081451d935e340c50742fd8a160b5c14a853701960bf428e84311fe21fae2778e6e85fb1fac68182fd108239023f5c2fd1fe210b442089a48a3b242468188f48a17032c16b85370ad20ab46b481b91d610bf60c585b10ad23dec23b833107c231b413a830e852b032c18f829505fa251427b84311a822b9217ec29505ae406c358853701960c7c17e84f71e3a250c2188d4115c50bf627882fd0a162504737843115c1142e10f86131a4238c428e85038a16380c69842fd8d6216f4355867b09fe39146d08530852b0b5c29b80cb063e0bf414a872b15c610b427b80691eca2b5a14ac0cb05ae14dc17e8295043e13c474d8fbd0a0606e46e98f948ca306e46be42fd851e31b41988f7a852b38c414a428b85fa0a2a14ac4f1043e348414a86508a6f297480d86ab0c5214dc3f4cd851411187617e861c8f6b16c473b46518a3a147c285808f02263dd229bc2d715de032c18f80d9127e10c456f85b11b8e2bb427e82f71955140e35e821f09f21fa429b42d781962bcc533856d05ae284c1e689b31ba606e41478393198a2c0216bc0d912920ab457980cb20361aac33d843115d239bc2778b0116823ab2065ceef0a061944440856d1bc61aa435a8d230c6219143da80cb0fda1fac5518a0f128a0ccc5d186cf11fa0b5c77983510796052c0b888188197378c3558629019636144f947b595de1ed454e488194260a9481246518a063bbc2b6865111022a74551892d1d2a0c846f186ab0d16) (ReplayFast.packedGroup 6 0x6dc1108433133208441a5832d075228f40b58baf048e319c19985d90a0e2a321d4c7a5150e2d7c73f8ac2865b00e45e9816b147a0cb47a486791a461b3c65d8a90865b065c3d28c8118a10b266a98e59084909861578a7b05f6032c0698c5483bb2f241b48e1881a713b406941598636056470c40d39d2a034c61c896e8397032c0e582610396032c16489b88397032c26382ad14f60be40ee832d03960a4c27a8d7f1e3612cc104432d855e0ab419080cb03ba146c0f786cb19f5077615782c90072032c2638a7b06423a5417d81dd03960a4c27a832d0492153c10b8f7507520fd408e872483bb032c74681dc86d30224113815883bb29ec15780cb055a0b2419081dd05f2057426382ad06423a542bd83690e6a353c24389991d86113418bc11f00410b260658781138a08940698bd0850b086c14242c79cae0e8466c428583960ab41578ccf050a385a0d1c1a30a61099e0eb81ee82bb055c3d3815d062d097e2188b4684b310940904247848e03dc0798b78848f2e3c07a8c1283bb077413381ef862a0d2c0acc31502b20c6a0d0c5b31c0e04e2065c0d914f60bec78984cd05f20abc0658039072a2dac19082ad048e2f6478d81fd03ee07bc6068ccd18f632a45b181a10c1230f4022825914de083a123c2af1e2629ec17d80cb05f200e462f8b6b072a133446a8391071e344c69e8d088477354c1ee84e2819729ec5dd82f9055e0b1c16480cb020e042c022807701a611c421f8120819729ec17d8f1305f20abc11d8d19099a032c0698247001e13bc1d384db09d1091e6a983dd1ef908ee53d82cb05f63c4c2668209048e0144486823b050a2a2c244877c848f29ec17d8f13099a0b2c10482c905f20abc12f84f11da2091a12fc4cd0196034c27784db1ee6097c05c800e8197294c14a80cb16062a945838af9128e05b46034c8195862a1c1998b5e98cf2b2c1998a90811b02340df8ca498bf294c5818947154a2c1c5328aff09fa3e4a61cc2250ef9091e123821d0ef925ae217896a98533b8c57f4bbf91ce23ac27e88ec977729ec17c82fb055e3c4c5dd83210216011426e8a6f00f616cc2668dc700722dac46a820f1a76344c684838b01952eee53d82fb055e16cc29a8a7b05f60abc17c8f13055a0c8426685b316c62eec6e38197072a2dac6308bd9187a03c461c887091ab00e446a4ac79d2a1df2410c5151041136e24484da84bf097c15044db9ca2136c02a896e838b338462780f3185106fe0468bbe800b06fc00281c489bb01e403d852689b70e5472884dd09b601fc56343058ae2168418286c2841f133466a41e3841e078c10548e591d6239475288de98ab00e43924c3991ae05cc4594bd3967a2f0621889709777371c01c40cb81962a945328333160d2ebe438843111ad2e2e04480770541048609087a696c7055c6f9831696a719dc74e4af79ce2235a275c4eb10a12b1e4b78d590a4d2b1627d8b52957f2cd4218896a957b25c42178b1e952710b458f4a8b89de2682540c4ef1d36394253ccb6b19cd1b460ab81388a13121467d415382a61b421c6c38d173d038628480e094c3323407a8c1e94a70a54461438d990e0e3464549a19b4e13924b7c4e509ce015c728492198be2f4c0788c3882a73b6c0a9422f98c62fc41178c7c91ab2dac1ca8d168a13142446a48e989fa19aa471cd17199214b468748dd8862249246acaf7160922c66828b4281c3038458048a58afe039c815486f994216123cbcaf3082a2382115c56909fa08aa32bc3f708a2326a310c49905610d5627a835489373b1c77a81a700aa2a5a1aac29303be131c6b48248807300e406b849b06aa2a0c65f8a930206378c355867b1d3218821aac03901ae0d5424d80390f2e2a246f186ab0cf6035432b479789361e5a1fcc3f908ed20be490842f14d10d5601c80d7093600e41aa80d510de33fc41789e490df103c06a900286ab1624355867b01aa0d5224dc49b01ae00e224dc86f0ada126a437c03910de035c45888a491a710c448a48b18ada161435586290c8e36146628ac0915301540288246914b15b42c286ab0c5236146628e6a8a4316b4290486f81aa00e2422cc8312291bee06a832313761bec518482198a615423cad01512111bf6039807f05411bee15c821b06362f7c70c403980721e5437d88a5082a298237dc56d0f2a208445885850d6a19143548d230d5618a437d86fd0072211443788a9089e23a47798ba30d9e20d40b281710796094c21780709153235420788be908b03645624821904200e420a87950ada21142c286b50c8a250c7b68b00908b1e5455048218f2a15b406c849b8936040a3cac7951042228c66285691151208601c84150f2a29743958a668f2f3314417856913e11e563ca856d0072161435586a90cf618a46918d851e0a224c5e0832111a63c9c46e4795807210543ca87971d1a0a523cbc58100721e5406c856d0f2e161435a8645082a40447b68bae8f2f00e420a856d0b0a1aac33d8f0515391e5601c84150ada161435586290cf63c143f4472982de268236ec81f08621ca212bc6ab0c5219ec77d403984ae00e436e8f1315161624355867b1e922a0a36ec2570072040c2c486ab0c5219ec77d8a8289a72cfc3f8403984ae134c01c85890d5619ec32bcf050c8e3ae2269c25700721624355867b06ab3c1467f403981b2))))) (q (q (q (ReplayFast.packedGroup 6 0x117e6f185890b0a15b422f47119be2089401047038656158c4dd8489152d147e277844d1bbe3d6a28dc85b152d14360ab80ed05761f8222fca7f081e299a17bc4ef146235440e382ca85073b347d040d3811a034a0a6c32307d2147c15d8bce81a7034c01c814d05ee127c14143e98646087c1c98fb500a2380c4ac81bf0ef90a0e2b685850d6a19143548d230a1a0a0c523879314060fa44c383e514810fa62c286b10b7a1aac33d8e6708be13e40e483e8850715b42c286b50c8a1aa469184ef0a36087c141842f0e0620d419982751dbe3bb41c94283845227fc3c387830d9e20d45d182831de5146e2b685850d6a19143548d230a3610bc38186cf106a10cc13e8e8b12f91c0e4fa83a1084a1d54219848516ea27ea28dc9ff0d9e10cc74588448a1b241c48c8915106a2e8c014827d09f2244469088ee85ef034c01c850d079a146c381899b0f620f9417b470381a614341e6851b0e0600e46f186ab0d6a18a4322871105820b14151876d837228f2388c14d01a600e4217898d158e0e8421284850866264a381c03913121e641f28e1c8a37034c1e68039123623c449587111bc6374c35a81b90c8a1dc2286c14d01a600e438189f1120a16143548d23085e27b424289e8829b0534069803910da23e42868f15151e161435486b51a46191448183310eda146c6c485bb04ea0e4c0dc8dd1123e24ac65389248a37053443688f901a6143401c890306623c5454785850d5618a43e3851b14ad1f1e35f8d850f8d1db6069803912060cc478a8a8f0eda16ec13a83930372374416b4903843e0c8c65787a506311db601c8a4f0a373e646e8450d8a5600e438185850d521ad46918f1512ba1914286876d007227d428d89de8a1b14344fb47719c0628f23b6c431120a330c485450d845228543b6877113ca28945d186cf106a3bcc287850d08723eb247cc0d310da053447c803891ff3d74367486d9eea0532395c21f03dd053606980390e56053447f886d08be2df47d048ff81a61cac0a680391206237447f80389207340c42688ff96fa20043aa811f1ca1216e11289588e5715a42b6872b0e05053606980391db23e840a6858508be1aac4c383991335117e1e68a40829b034c01c83f71db213bc2d68eb31af211142198c5318621692069c08d029a216c22f856d01a5117e662845e81a7034c53f485b8b623e14481845f0e063312328c31f1e4d117e0a6885b09ee19444ba8e6f08bd194642d814d05de25743288dd291f32df41f2485b91fe23e442d88ff91fe240e0a683cd093e266a47fc7eb020523e60a683cd10db2734218890290b705344ae472b879a266a0a6c569198a02340a68de30d5618a4081885b0e563614436485b829a040c20689268e573844046872b10b605346f186ab0c52040c6c2899490b70534417c5691a06331408147d389f234821f2c3a110b61f4a0a6c08d02990b5e417843107c905363f582d7029a21341e68dd1037235f446ec8dd085a10bc47c48dd936a10c447b4327939210c447f414d85ae11743f58de30d6216f41a6898f04520ca4193884d1ba606e40a686cb11b90f96216891e829b378c3548d230d6216f4341847b1b321f0c27f8b750066114c6cd814d00621e7c1f248dd91ba256a4c7c98f1a06213216bcde30d52348c2b483a1132e109421985a305ae16924cbc997090a1d524cbc45d09de378c355867b03920be24c9cde30d52348c4f483cd132e2dd44c94af98b5e3c2a563c9ed079a1d544c649ed93c61d561f48e8b09f21d524f4c9ed13c627a47ae8b748a3f087c690851f03dd220615c88809523229421f900e94f7076459d4a6f83923c2251eccaf19320e4a4d4c4850561257e14e84c71d0122062448fd2890f121c44042e1890e0b82132c2651ffd0f0e0468e22828f051c1e148d98146313246ac3251ec9220615c8e7690b73ea47168e8a8f4b014c701477d815631ca365c21f1f5518261888ee68a9f13c410f8c7917be405c4d0451b97da3b0416bc33109f20b5a28bc2111101145676e8f46896705ec1ee44a7881e105446c43ef85660c7c19f885b0abe3c22170c2b505c10f7614b80da87530c7c64b436981aa3974448435d844a2f120c8c5b107de11dc6d481910a290d2e1d0835c865b0c8c10f8fb886433d7c72142fb8af621820c1c183031a145217cc3a107d2336426e83d319f90bae1108502859708747dc41c3894e070a164c3f513510a165ca840884db355c72742679dde3052130c95f086210b44a9425f87ea153a12cc9010862272a123c25f12ed080e01080c30811030601280c0839311e4246408d9d2a07240468d5a83e335ac6c0836282bb05dc0ae41cb839e06de23d84a282d713fc733408d85d602320aec16d11f104865d98f2681a710c449540cb96922aa2046c08d050a2b1a046c0d903960abc06980cb055a0c847e1808b011a0f641ef801f04b1032e06982ad06423a5406582af0a2e30e40f740d394f60b2c53d82af01a6032c0db816b03960ab41908e9505f207c41018209053e007c0ae81210592150c2798cfd1c62101a090c15d0242022c4cc8d3b080d080e68c826683e309b40468369174d06de085869e81a7034c065416b81963a340b5415982b206d40ee416b94f60bec15782f90196072c0fc81f10406034c13082c9032e00e419082ad02ba3a543be84070386) (q (ReplayFast.packedGroup 6 0x23451d43a9875207b457182b3184a0cfc17682df16d60e5472f828f0b2a16c41b68b3d09d6211c0f48ce689d704b45e043a983da0ea2271c2c316a109c63958caf04e21af21d9cb7114250dc6046810286d7224c44e8c1911310be64fb8a2904fa25fa16ecdc70205002e54a800b15090a6e04281ed83da0bf419f870309d507b6176833f03da3ec41b6882705da0acc7c482fd15c62f9c1118f510536138c3f68e05076e02a416e429b8a4e137416e41ed86d60a6c413831f05663e245f382231ea207b44cc83b305bb13bc67e41ed85da309419f8ce503da0b7417c8b9486d70c7c1b8836b1b8d0be641382ed05fa2b8c3f682f886e310cc14d882705da0c7c17e8ae317ce088c7a8833f06e216543f684e30a4e33f23f6c55f084a1fb2413cbe709c21ada0c3c187011d1fbe108821f185116465e68e088a37058473d41ad835a2c0c28d8945011a209a28dc85b15de06b4581812301a610c457282bd085e2a4456c41ad835a16444a241ad90b6146c572886d118222d4551817715de1fbc0d681b9037626bc7de88ef84362f1245acaef0b5616447f0894490db164406a8944835b2c1428d8ae5035a0d4c315863d0ab2348c2d18433086a22d22c8d0090a37146c6888aa28a3716a428d8f0714c5146e28d89450b222304582896510b516462c882a510b5164628d89450b522bbc3f78f85135e10bc56c80d71f42283c7968afc8a3716a47f08aee8953132472c41ad8a362bf45778b05035a298c1998aa3055e283c2548f2f135d146e58281ad14c60ccc551831f102d12a658281ad14c60ccc43641ad86620bcc2bc82b30c4a1fbc2c785910b2e0c540d686b70952146c24548b59d0e2b6239cc57105aa1ce46c748af854a0ccc5f5486d8662286c551485b811a283a413cb050ad216143558aef141e340c4d78827160a15a45778cc515f9209e41381b90709209e0348fb482a70bfc2658152904b3a7c7d34821866212923f0c2f318411f6e10882b31bc91f1e0dc8dd08f6316146f1856b15f51c36701831c849f093c01a46f38186364236bc0d50e1a1e4c35b847908ca3b6437986d68f27086401c470d86ca04da07ac0f301ea2e5a2ecc1a7011a07321a5c41316e90be6277834b05f10bde2ec82f712c11766386808d14562cd406a85d914fa1e4c3ccc8270d011e4e4128021011a28ac3cc8825179e3ef410e879285ef20943868021011a048c06d82f70d0218bc3d88a7d0ece29ea3d8c08d1b0a28aa17bc08d14562cd417b87999e8e272a17bc70d104a2cd417b87939e0a2d0a17bc323011a0bdc06d470d811a28ac59a80cf018e176453e8d850c5a19fc3c981bb0e1a272a3c9ccef168614247228b3c8e1b033c2ec8a7d011a28ac6c2862d0cfe03140638b351e0a3a445a145d9811a28ac59a88250afe1d9c2ec801f01860a5c101840b0a12077c79a816107b62d0c3518cef037206ec4e5832320021c347fe45d9811a28ac59a882501b62fd45a1879313962f3c3cc8fbd168e08442ec84fd16951e4e0dd87928f330a4c5e78ec68f2720945fa8cef16850ffe1ff8d5682df28e40b7816d15351e0e43b888b115e340c45a477d89ee35fa293c3d30a4d1d0e7a088848da3316c630852d189515062bf85408c2715bc7eb41ff8af207fa28ec51d02f517764fc81771125153e579843515a50d1e27f8b5885233e047e54063856632bc74883470b3a153c14880628b3b045c7284541856e2dfa1bbc5950b320dda29cc2b503b2355c7628ce88a3f13bc16388010232136a28dc29717e9117e15b80c308bd12961598cae86cb15f40ef8364892326cc0dd8a128827373c7a4436986d2104c723445f83be31d2222c0d117e90e7e15a874286cb131c6d143598a860eda11dc05500a209120f1c4f7038e2f442ee8bce831301545c9413781a604dc034823b043200e41498d70826f023411d8137043200e427780d30b020c942a080d506060e9c69c878103c50606192851a826f08ec1ac8219007213bc0698e651e2206040c4813686b3034c10c803904760d945a2835886cb086401c823b01a616743eb8539178a0d742448df086b30c943eb8e0306ba07ba021cdf5008504de2778597026e0edc02b839f1041078e046845b0416078c68c84891c5508ee069836506b20c9411d8219007213bc0698d451a8634fc1d886d086b308ec06983590b2e04d423b4359843208ec01c84ef01a6371c1ac8db9026611ac34a83b686b311c47658445088e0d64701850888b707340d38e2486b3380c1ac81170f4d0f6608b831a86cb035406943599ca21c446fb851a861b045c4b7423b843216042d9803909de39d40694219811a002a0d4c7e302f21b02005c0d3047613dc40e8d6101a608ec27b80690656117c355867b001605fc0c38e9b0352371c1b28ef51d8e08640dc808f09223be41cf847907a6138a0d4c67b1e0a034c186823a8017034c11d845f0d5619ec03480d51f22398406881571e0a0084699830d1ca208746c58ef50c263ef471d83d913fa351c1b38045001606a40b484a50712116a186c4f700d2040c7ec83848477034c11d818b06560b0c72583591eee146a11dc23b0b623f84069423b81a60cac7c880d50efa13bc3ed82831c06146c2848df306820d0c186823b0a3e101a186c55f06190b1e27782c68efb0214069430d81a23944545830d1f3d) (ReplayFast.packedGroup 6 0x3bc0008c91008a018402a805718fa322400981230326036c1af82ab1fb5004e5cf802301320f8475380130baa324c6e583e3190e0e3437140618a8215fc0a8802109c6098c1af819301ba3b146de405b80ae0182020c0ef0002011403d808d17e202640128c47173e081401180410b8e174c5308db91ace15fc091805b078501ee0778001008a01be5cf805f8722323201fc3bf077a324c5fe8c8e804b03bc0648b9f000f0114000c0ad0001000e2e58db6800301bc645805f17e200041dc803e8003017c5f88c8d000e2e7c0548c4700de322c23180b7012200047148fa28003017c5f880a9188e001c5cf800100de322c0398003004a318c03d8c870136307c20186f280f7017c5f880a9188e001c5cf8c8d000202dc0488401183e04f425d405f80e601ec000807900be311c7518c7f000e2e7c05b80b31b8a08a4118822d18c6176463e40b587723222059c07300f6000403c805f188e3a8c0038b9f00de322c53080c308061004030cd9100c2321a02fc007173e008c6468001016e01bc64584631f46171c2e785d30c7602dc0378c8b012201dc02e83ed077202ca003c007190e01ec3518c90800f01bc64583bb015e311c6468001016e184433186611b9619742e9805f000e0dfa02fc0a717e202bc623809100ee017402f8123024a1064058ce191881018663f8c63018237a436c405f812201dc02e8a0d016500fe1d68c88800301bc6458c8f0002115c6464001991e000464380b917e200fc62380af041900fe024803100de322c1de80b701220e0402f806f19160ef405a8b9f016231fc128824d190a31f401f86610cba174c0308c8906f20e6c1424061812201e426f86d918c639a41148311078a018205ac06f19160ef405b80910c9a008c05b85c904a9017e649805f18fe02d46238031016e01bc64583c907e217ac331865f07060674287843c87e301bc64583bd016e0244280864d070702dc6e583828793311c024806f19160ef405b8091070336d46eb405f809200c40378c8b077a02dc04882530a5a36cc46c86610cbe311c2e98cad1aba02bc6428c41173e008c02f40b98002321c0188c8f016e01bc64580ab015231fc62383ad1912013c05c8c9304a614b446c40b9991e322402780a9188e05040558c7f014e2e7c018806f191602dc1c08c7d049a178c05c88d8870332240538b9f00de322c1c080c1047a1762060cb9f0182318a1c0c06f19160ef405b80910b8a173c324863b07020fc405cc4970a561372000cc8f017200021e2c125188102e60378c8b077a02dc01f86630b9202e463f80ab016a02c45f88c47173e008c12acfa3191902e61298c9107c6324a000c06f1916323c1de80b917e2029c054803f173e311c0378c8b016e02440648000807f02dc0378c8b01220fb2000c02b0cc6197c2e48db5000200fa05cc06f1916323c1de80b70172311c0578f53173d08365cf802300de322c1de80b70ded02e66478141009201bc64583bd016e02446a48163016e01bc23887d0816f01bc645807b191a0e2c6438c91015a1a8a059c255191102b60398e0280df02b40598bf1173e02dc721806f192602cc5cf80b9041a3232142c311188108361c78c9107c6321a05cc5c70ba602dc0378c9301662e7c0568bf1017231fc135820c84ab048c0928c41018a0952135cdc50db208a41168c6304d631f2106cc891c02321c0378c93016602e4106853b095a137205bc0b3173e02dc62380c981ee323202fc05f045a0c4463e406f817231fc12980b3173e00ac0568bf10046012405b8c4701220a1464383c9191a0e3c7d185c50b8e173432d85d30b6e050409d813d191e310460f80c918c63834118806e8193032403984031b210a1603d8389017231fc12980b3173e02b45f88023009202dc6238c8d01ee0a142008c1f08b20f141d38c8888b304f4048860c850b02cc5cf80b7188e323407b80b918fe094c01580ad17e201240488c8f08b20f2c0a08dbb00e2048c0928419050a310235ec0691ed60f843c746b986621f822cec573066613fc6df428782360a1a299c7650041046608c88008a4f2104042451f89fa3b1c77a81b904223f143e48cb70d1913ae13e8cc68593314c16444e38ece1ae21fcccad1bad083e1fc8647041e2af21fcc20f17a50a1e67b8e86841f0a1c1078b3d085a210458f4287841e021459e8325109210b458f811b167e23bc18d420f89d60c941438ac91092083c1988b6706662a34159831516a20ea65e282d984360894161420f864a3c9c10789d7050e2b245b2827d06a218fc74f8b50841f13dc034828715920af44248b671a6603541078d711f6a09d40dc8cc700c62a32107c4cd16a22d9c5b28b61072a3f747b5820f19ce119c69f82d9184506360c683f8850f1174271828709ee147a143c3a909c6149c1438c6d167a085c194831902362a4a293c4e30652149c089817f1ca5149e29384e310922cf42168b1f02361bfc7438449011d149e1d4902309c50ea65a8834109c621241d484f1043e26842b18d630b3a138c28fc3290a3d0ea65b28b6707522a342b88331069a2d847ee81a38fc61b142de87c90a66068c474451f8d7a25c2271c4e312e2149c3f58b61011a2d444eb83a9151a3cbc51d44e38a3e1ed4271451f967a10b458f881d0a3e021235ec4311a822cf2293c43116790ea62bf83a889d7))) (q (q (ReplayFast.packedGroup 6 0x348c4498ead08fa001444a8507144e3aec65d84a10b1a12fc1e38379083a0b42002c103000a21cc6f186ab0cf6224c756847d045622646f186ab02061a2c002889308fa131c36b810310ce10c45f08890800b378c355867b020600b40028ead112500b623e8892800b06e4114832300720acc6f186b10d061aac34582cf0206222c0168331066a37941088eaf113200c444a8507144e3d2c01a8357000900c61918354805b378c3548d230ad2040c3f186351132141c1aa8894805732ac26a802786621f6a012c56b10de128a009c1b91e7d00461998dbe801b30b4314863f054a189c3188cd31b0e331c3ba8f4d1ade3bcc12d827b02960f2c22a8070800f0f7c2944003811a036a000cc8d000e0004643801319160ec45f8802b191200940138001190e00ac64483c1001a004c64583b117e2000c2278007015a041c60f8c47012a00440928e55080e111c05840278002321c0158c890782004c64583b117e201240188c8d071e2e7c64880ad1a72041c013402b80260e9c64540138002321c646838b0776000c2278007082e199c33486490cc61b8c0098c888047170c2384013875a2fc404c83ec800332340068003089e001c0008013173e01140838101183e008c6458471006e105c3338e97087e179470c80908047004c5cf8001008a040460f800d0006008c5f88107188e001c69f8647088e38646208125021d004e0118bf10026001c01d802b191634f42bd832104520f0c105822f095e01540d980208057008c5f88013000e32341c888430b9e18ec2e586010b8e174c049800d0006113c1f683bd077e0ee46478c9319121b4c02b826b188231fc364803f188d008e64680070762322c0158b9f013e0e440218022805700341d8801300a20084000806b0006041c0f18471090e3962009c0070002007c00d80bd0186031460f8c410286004c5f880df0bda18ec0118b9f14620112011c3b119163234001844f013e0e4401140138186307c0628c410286031c05e8c8d0006113c00380df0bce17a42ff85cb0d92311c0838b9f10860e446458c91079e1a8a006c00d17e20ec4000801300822e7a009c00d17e204cc623812f188204ec001844f000e048c64580a302fa17fc2e480131b6d008e1d680b507d9004e02f8c8a801b048c02d8b9f0026311c0118c8b00be0032011c02b188204c40098c4700b62e7c0018c8d0246008c04983af00ba350c2eb8c8f0c020d82015c013188e016c5cf80230126000c091844f000e17f4364401380b62e7c01181230006001c0958c4113aa004c016806f1915004e0c280930056113c0038469074e323c6468c890026051c2108c8704961bb41e78e0680b700040204011827a3f1c00885fa80830354022402d9086024c35d40118c9217941bf801101bd0036051800700463922001c0070082322c646800d190e000c60f8037005a2e7c04f805b1172035c06a810d140e24f40b184170cce180c2f285cb017e210c73e879d0251016e0068c870082322c0168b9f013e32340018c1f006e001c000846308ae311c64783db02aa39641c4805b188202fc2f485cb108639f45f88c6300a204cc1ff80619462065202dc053018a3432016c041191632340068c870006307c01b802d020e311c0518463027a1f54648820107c631fc6498db3077e094c2dc4037805a0e446488b9f03f608041f1810718c631fc6498c47014a0efc129852d08c604f404b8bf1075a00dc0278c88800732340208c8b0002000c1c88b9f02020112001cc8d0082322c0068c870802323c22b8007117204045cf8c8d0082322c1c8800d190e001c2008c8f08ae22e420b80ff0c06000c623400d991a0104645800700020dec1c5800d018602cc2318457188e323c083807b01fe36e42018b9f17e21ba40098c8900c2016a006c0b7191a0104645838b06f6000460f8407081610cc2bf809b173e041c0228c4701ae118c0068a0715d2296c19c82a50e71026e00386ef013617a462380bf0f16310205bcc8d0082322c1c583bb06f6001c0008ecd016e307c203844b0892023c125800d188e041c5cf809f0a4631bc0a48c41190a04ac1a08198816f3b34646804119160004059846308ae311c647815501fe36e4224819b011e0d1427140b3991a0104645838b000e22e420b81010c061bbc5cf40418002010464383cf1a7a0ff42638c908083323400383b1074e2fc46448041004a02b60808d3880830e9c64483c10762074c5f88041188e00c46468001183e02b46488027071e01145cf4027988e307c09e8095000e04340fd820118c631fc01386d9046217542e886af0bce12ac12680bf190a0a1463e40ad86f2001c7ac86e30c96323c327841907a211342f4815b012302fc6204041991a001c1d883a717e232240838025973e004e1c783790782210c2e2864906fd001e00080ef004a311c0098c8b000e2e7c53081511b7215fc048819b1e6210140204091804a311c0098c8b000e2e7c530800101de05440618091026a0ebc6a2409183260abc06d40419a2a2e42009c01301de3c6c020407b82660ed41578d668083004c0128c471b8204cc0778001008205441da8e110329004e0098007008329845cf400781de001a009c01300820094623815101de055c000807b0a1a1dec0c9407b82a203b400d835f037e1b52009c541004a311c0a8804117e2) (ReplayFast.packedGroup 6 0x9c6c18a24804f043451580c1017a125c0868a2b0ca61ad432286ab0d1628b44fb8027020602f41598a230eda3272013c4830a0e13540138634821b28b40168a2913ee04344f280290826288a086ca23005a28a45168497017a1dcc20987c3066203b415981031bca017410d8a3107b903b641080bd92fe02f451280d7145202dc4f280ed13ee28b4083c57309fe037205bc1070abe02dc51586a5016e28ac17980d7017a28940838a23145225fc4fb82f9145a15bc27f8dbf1cce0cc434d8deb021719f40e5410781da27dc06b8a29017a289417c8a2d0b3a1adc4f240ed816e344451540d7816e28ac26580b70c4628aa05ec0bd016e28ac07680d701ff15d42d3893509da13140f540d781ae27dc51680ed017a121405b8a2b099236bc4f283330ae215d425e81cf05f20d44320863305aa0a8c28440ed81ae27dc51680bd016e28ac4bf84f90a2628a417c8e670d2e1a8469186451746279435c835081bf13e400840d7816e1c4c51540bd817a28a408180b71456035c4f280df0e2627dc17c843b1459037e06b89e5017a28a44bf8103016e28ac51284fb0ae628b406e8d1113ed0376199869081af035c0bd808507b9035e05b80c98d0a28aa05ec085017902de05b8a25069e288a060c137144502de5118137017202dc05fca230dae02f6003884c8173121435b40b79452040c17e82f91b2e28b2054c0a9037609f411c82c50c5218fc09381a4815306ec6af4061851e06241948c2517ce0cfc176821b1f620dbc1b688470b6202a4096814f00c102d636c8111025102ce7a4867b0d3219e469184ff0f8630645ba80291aed02c61d5842a815b287c6c28a72815710b446b4093877a094405283f880570234002c88d01262264055889107ce001444e802b112502ae0028577000a024c2d4809f1e0e222444a8899113a1a944458333180e0fcc7f2409f8aea0d6a04dc6650a5d025e1928bab0109024e04b88670126312204bc097000b226c0028892812f024c04ac5a70a69024e27986df0b5a0fdc4498005113619cc71b84cb17b900b62d385770ff900ae015802d112100ae0158c2e805b14ac709836b09922252015c5770a560dac44a878f0206121442f80db0056203c448402b8aee14ac36f843110ce03441b58d0d112900162c08093000a024c2c0879300562254081847d005a226444e87bb0372257a016c02d10e60ca444e8093020613dc7a2402d8b0208a4016889c800b2274002889a8057040c23e889b0f2630cc35586a90d16348c44e802d0a0e00aa016c89b005a222c10c8c57113600b4048888a805b226c0168093826e1b7c141888f085e1114433409183da0862038c323186d01be217894680d70234508405f8ade36fa003c05f000e165c2d68b7d1f4201c47018c1d000e16b45be8fa1011a01ac02f85af0a4e165c70185a709e601bc2a283b719fa016403c84b3007207bc108871d04b23a8455f406f800e16b45be8fa1011a01ac701859702ce266402f85af0a4e01c401085a700de15241fa822119e2075c04a80390372025a037c05f000e16b429384f319fa3c640374071803e300a035c0070b5a16bc2cb805f010e2df4035406f89e60fec63883b680d7112c1d086751c063b0c2bf87a6800f13cc73a800700be01ac2ec807080d7001c2798f2500be01ac049839d0cea01bc263859b013609b42ec809081371584711406f80d6024c003805f09e63c9433a839d00de166c0488e2281330d24665406f834e01ba049c05f1d9a001c2798f250372024c496845d1c46225c42885770072025e458871d19de2afa049c05f1d9a001c27984c703ea07a42cd811d0856176418380930a7609cc1fa406b89e63c940b3400780d6001c038cecd10023edc18b4007800e017c2798c6b00e224b45be8097053e0a3467e811d07e9025e02f84f318d6001c038892d16fa15342aa811d07ea09bc04ac20702160822049c4f3076e024c67e4071898e001c02f84f300e20edc78b80938156276a038c00700d614ec2a383f716fa13cc2cd811d08560fd408f830704e6075c010400780d613cc7928057073a021c211859b012201c415c8c0b0e1a001c0b08c5301290246043805709e6158418e816118a60244003809480e313cc0358f25010e108c2cd839d00ae01c404881610e19024626384f30592314c79b40718916015c701856480d701ac1d0839d09e602440388093098e0e741d084f30bbe02561d38550812701542258c528123017c03583a109e601bc1ce809117f206d40d98cfa81230e9c03540719e4a021a037c2271bf21c8a035c4f30b360c2c215405f89e60c8c2cd8293064616b45be805f085601ac70a811f179d01ae02f85ad16fa10ac08f806a80bf0c8c279859b0526017c02b8bcf109e01ae10d802080bf01ac1d0805f073a108c02b832309e6007c15d8e8513320c6c73d828900ce0fec1248e350b5e3404037857f01d202ec13681f703ce31da037c5ad0b5e033c0cb406b80be0e7421180570646394c0aa82891d8e35b45e2405f9dca10941f2808d010d017627b86bc80b70c7c10b8341063100fe0f68102807b00f401f8a330f12010e2228136807b00f45234041935212ca01fc8d31452191c422403d8ad2040c6628a32807713f401e4037818a04bc06d402d869a001601c82cf020615a46f186ab0d621aa433d868b0d06)) (q (ReplayFast.packedGroup 6 0x584074840b07b6073422f8eeb064634a427b824503ee39ec05d84670b6502be0cc80c501d20adc00d801f0afe023420583dd0a12117c17982ed056212bc25b80f51a7207f478d8045015e1a7c3be8079044e04d40798bef02ba1b4444140f381ee03ca09ac47713aa165c09a40f781ee2614471832681ef104420a82f681e706b447186d11d8603cc2cb8bdb08ee057207ac2b7011a0f74074857f0816117c176801b003e080c1ed81df05ce058425b84af06620bcc2848433018a082413a86d504c61a4c8008c531d86165c23b80f5001a03dc35f8783094e0a0207bc743177e31ea07ac92101ea03da0dfc2b7096a150207bcb8301ee305a0dac515185906a61248609047d069e3cc8f48834738e46f3419d811a0322063c01f01a2031c0ee415d82ba219443b817310f905760ae872911e5066e75681028333007c00d8a30832b045c72884ef12b2355427241939d3e18fc34c8dd8830b3ab404681bb000905f6046830282b7104c3e140e181c205162d48f8481c300ac44185a90aee384c3528f07099221dc43a887f1e9219e46918029110d00ae2658e12801b024c00688ab01c222fc0a28af903590036046815b0056230c46280e1117e05140d686e70dca00140c2887901fe22f423d800d02f906160a281ad0056230c2d380e1117e13b4739417d9876227a0adc145035a038445f81b9011a00140dd817c805705140ad802b118a06e40d680e1117e340c0becb9910f1056e0468dd3000905160158145118614ac04988c51bc61ad43228d0310f2294c6e981b9028a230c07088bf01220acc51e88aa828b05140ad8d95113d056e46282cf028a16ac07088bf05fe1c4c45e815b10f213c4194828f0b22024a0adc1450e2622f4157800502a70a947ef8092828b22ac0a288c50666023400286e70dca024c65e8153016622f20a9c8ab011a00140a288c50666024c65e887902a609d407088bf1a4233b41c9415381c222fc2b8859d00221f4c45e4145828a21e40468005113e0acc462857901c222fc04982f3037607c445e848519a1051644f852b01c222fc27886e90646018c4348431175622e2070c15b099e024c462817d028a0d343898153143622f407081ad066215bc0d14145918a0234002815b115606140d6841b113e0bcc0a2856f0cda22f20a2c15b011a001446288ab030a06b420d889f05e60514434843103fe22e20a2c15b011a001446288ab030a06b420d889f05e6064c1988145116e1b347d74193811a00144628093115606140d684fd02fa36fc13a851e830b2314455808d000a05f40ad8c3b05a6227c27c8ba307321b020bec09308fa2314046800502b61b9c3728879037605f4455800d113e30ec0d684fd104905f60468005012606ec462815b0b560bfc38988bd02fa06b418f8e0882fb35340adc15b0055059e0dc806082b7059c0d6815b099e230c04988c51bc611f43c987bb079a1ac40dc8879065e13d414983550d0e141c45e416782b6230c04988c508fa1eec1e68d9703723c7c43c415b91861b9c372886902b606b4462810f9bc613f46cb86b1086218d42d282510b7a043c297415b90d2001c80940ff8a2603fa0acc1ed07dd0546178839e829f071c243414b807a29120a3c05506b904f603f82ea827713c416541358ac60562099c4f1065904c624284da825b13cc32b412787a611ba092cfe10125047619289bb1c7e2f22087c0a5077a0fe2049c093000e2b4c7df8093000e2b4c27989c71f91024e0878a5d01262a7457981ad023a365457885690b0a1aac354868b1a4607b45f3851715d90476569811d0866043c52e8093153a06b43ef8af31b2a2bc45cd85a515d613f44d48aec823b043c52e8093153a0abc2bf8fbf0b6211cc4d18d670811043e0498a9d059e0a5457885ab021e10cc08e8125127e176c0874125821e10cc0498a9d055e048c0929007084e27ac5da4125821e10cc0498a9d059e0a5457885ab023b153c7598ade821f024c54e82cf052a2bc457981ad063e043c3138d231d9e205c576410f81262a7415787e88127043c56f809314ba023408e893f011a282457980d5115e22ea08eca0919622bca087c093052a2bc4087809f15d5043e049829515e216a45798a5d035a402c2ce409381261dbc087409395e2024c087c34d05662b7c3ef842d08622b4c49f811b064a14d47b7831b021b3b145e2409395e606b42b485850d6a19143548d230566024c0868331067e18d43e187e3153a13e45758aed0f660d42049caf3035a15a42c286a91a461ac42de844f0fb21f7c3ee893f085e2b4c0878aed09fa1f8c6f08d97012614ba087c755100235440468bb4821b1f7c57983250fe20c5456982111b56060457640ed88c219aa064c0c11456009c05e8a2914462b8c10c40bd81da009c51580bd0432288a05ec0c90206009c7a880bc81db032408180bd1f82009a064c027017a03247ea8a2a8193288c05e8027065213dc7a28a2c8183009c2d58e0f0179009e51189f7145a03044f283330ae202fc51480270352040a013c0bd0ee6009c1f2884c804f009c51280bf145203044f28a2d13ee02f43b980c9043a2f12064cf331dea13e413a869d1745030651680c1020602fc51480bd09ee009c5128a2306463d1406440c1945a009c51280ed0192009c51280bd0fa618d205fc0c11456009c05f8a248183) (ReplayFast.packedGroup 6 0x10c44c1823502d620a20ccc157025e05740cc8593103d06662188196825f05740cb8199025e10c4378412f82ba023409781af017603220d7c19702da05740ab804b009204a42fb8d7b1b0a10c440f8c3b0f3d06660ae81970092013473c861b0c8610c480686f082bb055c0d7815d033206c40df876f0dc106fe0ab8049035e01340ae81991cf206c404f82350c2a348c0148708836301240268e790c3e1a8434783010cda08d473384ff0f5e06fc41e4199836206fc0cc86f4837f01240268dee836306c43d585930dc106c661d868f0e0105760d7819702ae012c024804d02da057475081290bee35ec6c2883118761e820d7c44f011a065c08f8157035e30ec05b878702da05720d7c08d032e055c3b081af000a05b40ae802b0f0d06be04683010cda164c3c88235020e1e1a05bc0b70d1e00120cbc12f032e04bc024811f0e160134750871e83571da4217870e823f06ac08f81b1035e10bc3fb41b1825e06ac0d787188357047c0978431085a1c5208fc1ab023e055c2188145105106ae08f812f0e6106760468790832f0234387411f832e047a05fc08d017d047e0ce81ab025e0c8c09d82bb023e266403387a6835706740ab8f85064613dc5d587790276011c027804d036203a471384230622309c7b78cb51a1a06ac11a419d8646055c3bc84f7175630240d88047033a159c2b78d0d046906c609786dc833b055c097832309ee2eac0ce87270862206a0cec04f009a1f2c1988e2682af04bc39681570862191c4114197808e0f920abc12f032e1cb2097c12f02ae186406c88371dfa1e320abc12f033a1d6c024804d106e19640ab419d833a06be09d8022833b04bc4118047033a1d6c216880502360344074419d845204bc4118085085a2104402412f833a02bc04280470aee0344097411582360c9408a8d00835713fc27d885682bb0124026815c835302343b1419d8b5234cc09d8325175613cc19285a91b8e3f840278049009a1d343df8831107a20b473c884b09ad06666b284cb1061057673c8b39034904ee688813b02ba39ba0cbc42f100905760cb8853027616c42cc808d0f1a34a43ad815d106d065e277831f1a8204ea0aec049009a195209dc15d02763444216880482bb3444411413b9a220574429813b0e5a0cac43180851eaa1eb42b88197098221720cbc11b10c6012c0278049009a14ac27e87cb066201a479083190e0e2fa20aec13b10821cb20abc08d0f1904ee218882282570ab41384043879a04ac0218229011a03242168527144104ae021812b079a023448c4043811a010c048882e808704ac0218d031bc61ac435a85bd0c8a023448380c9109a3764003891480871f5c1148043010904be7018f9e82570f34218819c81d716bc2768d2e817710c4387407b80aa015c03f80811f05008e32384f700f60eb41d380bb08a20f5401140bb80f6015c19180bb0af6121409d8860817701ec1d3800f0c8e354c01184471c3233da03dc003001e191c075807b088e386419180511a0101ee1d8800f0c8e11c403d80bb1c161bec7fc40eb89ee0c8c1db8d4309ee0edc0078647064634fc0618b9501d2015403e807f180902ee20383890811003e0688323001e035400180bb0dfe386c71e80e91be60d0c76b8b7b137502ee3eb80e8815f03542bb80d11a2203641918f850b523e2c0578d911fe5003e02980d1025e003c2bb8f85004236442ca80ea801f003c02980d109321e9467d400f832e057409580d50006055c05d84cd038a00347f3800f1aa634f439f400f8646101c0078b8d09ee350a05dc19701760574095812f01aa000c191839502ae13340e2819906da00e453c419986620c440d4824503720ddc01c88e4832f0354001817d051e3bd406a800302fa04bc147812b00a60c8c18883730b2a04d45e240bb82ba04bc0688053064613c47ce8e51033216cc0cb8367026a02ea0ccc0d100a639440cc821d0175066600182ef01a2014c72884f109d225bc5e38d550031065e06880531ca213c406a800302ae065c27481690d29065e1918f9d02ba16cc09583110f51057614984f5025e0c8c09a80d100a6008209dcd57091204ea09acded049103a60108e031de1000e00180e9056602642bf826c80070acc001801b0269000e1918d2909ee0acc0ae8c1d1b8608ec2a18e9b08da3b2c001415d856605ec77084b5167503a607480e709ee0572074c4f701d2057619188a9056615fc2058f031cb204d6784862108ca019a074c323115215fc07480211d8a3ef407bc08d01e903ae7628fb2806f0acc2bf803701ce0a4417a82e3035e28c201bc2f3056615fc7848323011a03d40688d110d9a387c0578e210b2a06ac76281b109c609047d98cdf04c600dc0758dbc81eb019c06d40998132158c15a82b7017503ce0bb862a817713c45e884e900aa0082057c0211c42036a04cc57f1e12026405784f1052604c2057c3231f1a3e7a04cc0d100cf02bc074857f08160a5c03381f3037d019e14b806705da117a033c57f0036007c10180af01320664033819708d63e141e1409981d20adc2bf81e480cf02bc074857f0816023400d801f04060f6c06280bb0786019c11e8098817715fc00d801f04060584074840b052e02bc15b80bb098e006c00f81cd064613dc12284b704d2097a05dc0e90afe102c14b82b7095e15fc00d801f0406)))) (q (q (ReplayFast.packedGroup 6 0x59e0048dcc827700242f040158012005208cc0090d4d03c607884ed1cca0d940468325096503c608c80ef027603c40468a131bc61aac345810308fa131c01886d717c103c609d80f1023203bc0dd84c7006226cc6f186ab0d1626b436b8d2482771ec4355867b011a04ec0abcf05020504ee3d886ab01e206ec2d68f85025f05e44d6411f82f22c02078cdd30b5a02345098de30d5603c4276812f023e1b5c3c0890907422ef208cc08d0372046409d80f10d561ec209dc119037216b404684ed023e374c097c08d1ce625ea08fc3cd17710466077808d0dae03d2078c67b03363ab474f8f75135903161918a311a52086c0e3884e816b13f427f810301673cac107409d887e27aa04cca1d00db26f41e68b1880c30afc1194047808e2b72026ccb913fa3372023cb1d008e0134030404780c2011c04c8b2c808f0184023858100da2c72030c08d144202740598b2d016a2ad42c486ab0c5236141628a7503720bb40308158816b02cc596808d11a2288404e80b51626258c06281b915e9031604e8b1d079a16244e086b50c8a142a05ac08d144202cc59688d1013a20242c386ab0d661ad42fa86290b7e191406289571b0a05b47b18ba901f20d4c5e5814904a20cf431b85f10ba602d2062c0b3165a023404e88090b0e1aac510880b105629d458e8e9f06fa27040318cc5164d02ee1768536816702345108b1d016616a47098f07099229d459082a51fbe3e144e040b391a215dc5898d11156a05dc3bf8b2b07ce37fc13e89c1001e258a04ecb1d013a234420a8411165a2c4c2d480ab813e15dc783815f1cb23aca04ec04714ea0b3c0368099811a2884180866d034e2c82036c1371659013653a80479016147201fc03f1166011c40e804c808f012c5d788df008e23ac02588ed11ce013e02e8084809b2ebc025c03f116616c418f8d29008e239c46f808d000a22143a182c50c5a19fc0c24047808e00fc45987eb175d011e2778047007e22cc3828ca311ae10b446783a102322a041638c1d0a6606cc79d4049801202ca023c03f116616bc02384ed1a5e2eba023c03f11661c141fb84ed053a064201fc03f119e02ac0268047009623ac27a8049007e02341fb80690e7e1144043404d91be012401f88cf05862ae2025c049011a001446f804b110a02a416188708097237c02488e7007e233c217887100ba23b2024c4ef008e0c9402488eb1cca00fc57b404991be0124442808d0e86011c002870511da13ac45383a90566011c19287050636045c5fa4049801e011e55d803f800e023400288df11d600fc43880a9110a0c8c1a68d290c8e16ca01fc80f064a001c1a685b3108234a40424009807e047c00486ab1bc620f41e6819c807f047c00486ab1bc61d7c001811f032e0024355874a80130234023812f013200240dc8047025e00fc1a683e880130024314811f1bc6161468e8790808f023402380090c2e04bc08f804b009230cc2c282350ada121435b8736809300fc024804d1cf21e1c0dd88308097185c0ab80090c52047c7808732808f0024025804f023e011c021881108621c7a027c12f09da39940278235138a0c24284404f9866047a025c12f09da271c004811f0096204441e80d51f9a1bd2025c11f18661b5c11a40478e9210c43854009811a011c0048617007e012402686070e6639e43c3804b138e001c0d5404b8e66047c0218776808f0024097803f069a0234023802701760a1c2da4047807e0d34011400982760af40978049009a13bc004845b0bb20eb45fd81f917ed0026314813b1e52011c0978167044a0084152800900da012c02780d1018a030c162817d1b82377448683ad187e303c5c38c4501e202720bec047025e089401080c5146200fc1a6811f0b02012c0248be517c6138435b817c82cf0a942ad804703320eb410980c50042059c0cb4199825e011c025804f009a310c71d80c51ca1065e08f81370f41059e08f812f008e007c440848905c21c440e7823509f200920aec2a3058104ee01f86b50c8a18a409780470ee206e4162412f825e181442b811f007e0d3401c8de30d560acc33d812f027608d42be81c90ac904ee097811f1e86378a097c82d023e04bc34686ad1bc620f2097c11f007e0d3401c812f08f21ada097c04f009a136201fc11f007e161408f85690ada1ebc08f856b046a0bf4097403f825e1aac345803f08ba047c4188091059900fe097803f0275055e024804d046d04ee0ab808d0275055e355811f043218a46c287a08277047c10c8776807f047c355868b025e04ec7318157079a023401f4157825e1aac33d813b0d16398c0ab815d023e07b408181671ba5057615582e903723914247823508f215f42b24157823e02443a9413b83da20b40ab883c825f06a409d812f0e75055e08f804f009a1e146f1413b80061efc09b811e825f01340248ea10f7d047e08f8197027604bc21787b8825f04ec08f81970862191c3de411f823e04bc0ab808d0e65055e097811f032e055c218874882af04bc08f815702ba1d5c0cc85930db50666097811f02ba1d5c0cb8157009601240b681290bee35ec6c28c3b0e6d05760978197023e055c025804902ba1b6c0b681290bee35ec6c2876f0e6d0576097811f02ae1a3c39b83010cda1d7c11a833302b61d32097c19702ae0124026815d025e066473c861f0d42) (q (ReplayFast.packedGroup 6 0x340bb833300220d4c31e8d23014206b477f80a50862250a052c33306a618f469187d31745026e0248097001a05dc199801106a618f469180a1035a3bfc5d184f900d6026c05b8e5b0742029205bc94312ca0dc204dc09b010902866c180088137012404b800d02ee0ccc00883530c7a348c5d184f91cfe10d421985710012121404684c90e6a073c64f8e87054a2812024c049001e400a024c049035a1e6c52d834d1316023404989e10152247408a8ff4812f00444c1800880930124004801101fe01ac04b90028093296c004806b0862247419785f8802300bc57d8a5f15c2024c0088a9f009210c4007894080930ccc01789ab086225040468a0b01aa0a940dd80f3001900be008802f009201ac00486f915d210c4007894880930124046802f00d600245098aa7136630ec04981ad015225243e2802f013501260178a67009226ca04dcae9085a149c0234049805e02340a98a12805f012401780b700d60024046897b13c215e461d82f3035a024c5db89f301420cc431281cf01ad012601780b700d60024167808d12f630ac04d8e73076627cc0d685a91fca301c23080bc805f00bc15280b700d600240248c2b013626740d687470051012601780b70136042c0d6806b001230ac15282cf01263cfc02e81b900920fa43f3410b80d600241918bab035a30ac74d900506661674603827502de031400640a592762b42017c0b700d60024615809b035a00bc4ce80031495026e03580090b4e2e242fc8325000e34d2017c4ff0126035c01780a1066e0cd404d8f3f1c8a0a9c33c867b03a2348c34c8db116ea14bc05285308137026c19a8337005e13fc25f860b02ce09fc2988f3d0d31026e23d84ff0ade042c6a584a1077a026a085c3bb078e3ce2050c47b09fe3aec6038c691fca1b0c36280a1027e118433e860f006618ec7a740d788f613fc05b856f00d6002430984a3066a1a0c33e86c50d362dd4297853108a60ef413f83ed0cbe06643e886f90e7902de06b81ad09fe042c092806b001230ac08580d7035a02dc52582b3001215e404982f3037607c2092c8250125042e0358009185602344f9856f016e035c0d684ff04fa36fc19889e10566024c0048579035a13fc2b78e6705e61a6c08582de81af02dc0358009187617e4192800714b102de05b8093011a01ac0048c65185627ca05bc08d0012024c08381ad0996169c23d8e83016e13e428381030ea20c9447e8794816f024c23d8e83011a002408381ad0b260034114806b0ce205dc0b680d7138e2422035c00900d606b42cc877880d702340978157002201ac4f98595001213bc27b8125020625ec48484fd08623c340b680b682af01ac509412f80d604bc03589e1002201ac4f98a13087609f427b897a825f13bc081406b812613dc03589b300222a9c2ca812f035a02a40928948825f16643bc800880d713dc008859900d626740dd84ef09e62a840d684fd1e5a3ab415185590cee06aa035c0090b3201ac3bc81ac80d713dc09784ef135a01ac20d898a80d713dc097800905e6055c47a843100d5055e27b84ef058504be41280a909ee13f427782c31285047e27f882480d700240ff89a680233444004c01100d602340498793021e1aac33d8157002201ac04981a9023e0024007801100d6024c3c983cd021e04bc35540098f26043c355800902f2250a004c3cd0c8e34d42178ad70f9e00247ba81ac823f024c3c9810f023e1aaa0d4c0930022010c03581a9010a2e720d4c01100d6000c3c9406b80d60044049829501e3043c355867b00df0acc537406b8126004409b801100d601bc008808d012603c43ca8dd303722e645ce40f18022024c078800d03521d0447a842f1f4226920d4c5ad09da3b641fb847703062dba037c01100d601bc00880930dae043c3548d23012221043eb81810662051c65989b3134e26ac65389a480df024c07880d5001901ae08786ab011a024c0218e9f01e2001406a8909085e001c502404f80520612008c06b009e00440078946809f024c0088947160e013c552806f035a1fcc4d882c3037613ac53282b31e12142414b8e50802306a44d88011000629920d5c68d0d86124a008c011136206a6037804f035a2a9405480928023013c55287f30646024c583833312ca15c401f81a909ee00440e38a30835301bc3f781ac802315c40278aa500de06b412082750b3a004421d820f09f23cac57f404f809e251c217843115b6191c573404f80de06b40d48093160e06ac0278afe835706a457388411fd506a62d8812480df001c56d806f0bde2b9c0038fea834f015402b8e3a833b0ae4726419b88620322043c00707ae021a0c2cba30d9e0f2c19982a50c8a18bc2e0835106a62eb46b780a102820612052c0a5077a04ea09fc56f09fe11ec33f86831c8a093c251402589fe11ec167810f004a2e6c7e78c9d0c6a1ac412786830b7a182c0198d99077602940be410f800616142ac85571bc6043c4e9848d0d0218bc04680030582261a087c10f0b12378c046813f114a035452083cd182104fe09f83cd0f2d04fe00284151425043e0018de3021e000c2c48de3081e066a051c13f077e028c19e83750275066e04980431365043e59b80431399031e15980030c8e031c60e40098012043a0ccc0091959065e0048fa48323002466d418580122e020bec0090dd5) (ReplayFast.packedGroup 6 0x232400a801d119a0004009802b0095007604680a5002a001445680010026012c43580a901c1000600a800101a6029408786ab004a3a7c021887b09ee22b400e8dd303721ad432286290d62057451e832311963c74023404390120004069810f0d56009474f801d1ba606e428e8745031213dc13a8ea91b850076009801d008628c476c880280870004069810f0d56009474f8013002a010a00ec00101a6043c35580251d3e004c00a801d008723347ba887a803b000406982b5003a004c04680430df60262012c013011a00543b58005146200940218a1c804b0004069808d0ed600540028a31056a01c40dc8025143215f40f082e1043601ba012c00101a6009402340718002034c046876b002a001451882b5021e1aac33d8e45143215f40f086fb00df023400a8005014a27d4069810f0d6a19144be8dfb066237f2000c94d0026029400a809b016e2aac3ff87fb1192043c35886b50b7a1914518819f00de26dc0218b19034a346c7338dfb05e207640b88165032e0974172800080df02dc00a88c90ffe28c415a86fa80873dd42908f110306028200ac009002602940118043002a2c6c03880a5156605b40378013137e06ec162862d0c5219fc31f8e45034a083c59484c707ee16b447e892d0a96049c1d2401580e201bc4048415002a02ac0b68bcb05322ea42c3882b1b3a1aac35982a7055217d42df80f90382052409481110be6179c07140ab814a2aaa00ac415002601c403780a501a6043c35586b10d6619ec2fa86291d3e0e142de85bf1ec63ba40dc81bd002a05b44cf8f75064613dc55880471e8a009455786cb1559005607d80fd01f202ac23f8014815717542f986890252050c088406f8086023450f8809082a02944fa85870d5619ec038816d008e04144f1806f142d01c602189551012023420a85870d5618a448580ef01ea361448f4043802616a407780aa806f029455680130b523c1c5558a4d18ca3e144cf4031943a132450b8a19008e104c0144013806200b40094031806e2c440568047014a00e4586810f0d561aa4691868b0cf6004c58480431d5a26d403881b916160a4c26381df040e0bc401840ad806e2c4458480b7008626d410f832317e500de39280b70862099c021800311ed004e0608b09018200dc05680bf161e0294554808d01921fe400980470196259465e88c711ba260c0628b0b04ea1672060c431002502fe01b82d6815b004c01b80bf01ae029404d4013806e247c046890b014a24bc4a9894b0e2e004c4a88047066610ec77f84fd04ea09f43638d8711ee19140dc832309ee3634120886b043628c2009c03712a6011c046890b123e0a94052892f0e2e0ccc4a68cbd11ee05341f48013129d00de052808d015a011c13080f31216255449780370182254425288f70fc2253c27f8825129903064aa8579099e03041598278806f03cc0568261066203b44a8804712aa13f407f803711ed03fe046890b014a24bc13e83511b7e18fc2ac8f2881db03cc4a58261066202944978717008e26a44a7856f09fe03b460340f384c210c405680f3136a00dc58840f3811a066c0528931086202a458440d788622c42060c2f312a902b60528581011a16cc06080d7013202b449888dd0152099a06bc0a50b020faa060c08d121625341e68f8511ed02b64be8043142d029604680a505fa12ca052c0a5016e344458d808d008e030419480d7164a13dc78e862d0159035e0608d11016e0bbc39240c19a2202dc58d89bf011a287c53987250b623cbc7858b24817f10c453440b781a6023405f8a16814b34440528b2901a62c62052c0a5016e034c05fc49f14d502de0528d11163602fc7ba80b6817f34444df8a73054a2be47968b24816f344439240a5811a344450f80d3142d0286244801f0e21026e16780d30136127c04689f8813715b40468b8501360b3c0698a37014200e43148bad03720fa2050c2cf01a6026c4b680a1085e011a050c56d059e034c01c809b12da274c00384ef16ba09f42c2830f19c61aac1f084f90c2e10bc02383a109ce0edc10880591cf1026e167803901a615b404d808d0b0a1aa435a8d23030a243c21788ff142d026e167809b011a0ccc0ea856d0d7e3004219816318ba160424f814a8137034c199856d0072161435f86a90d6a348c322809b19ae10d447f894c81370ccc0ea849f017e2cca049ca510072264413e85690f4616ec035c331030101261828c9f0e720f2c28881410cde04ea017c05d05850036006850709f62d72008cb4d158a2d3a006c34716a9002604680091a2200340088008801b00bc54f80930092002400685a9005e01ac2b3857914be0ccc6c286270c52348c31f85a3012f28fc1a9406b801a002403587c5001200342d4858f005e1f944a0842f15aa3e841808a9881270024006809f005e2bea024c009005e282c008c09f001b00340178011009200242188fef128200dc2934049805e2b84008c00d0d0a0022006c00900221c4c0068a9b1ee200343db8a9b022a3fda006c08d0092284c5338ae9086225240498bad0c5210b431f804701aa00346c6833109a5024e024801115d210c44a480930fea12440a78bc4809300440048049012e026c49e808d018225944c1800c8137025c02483330012004404680c1015e360c4d381ad197a024a04bc009013602bc04d8049012e))) (q (q (ReplayFast.packedGroup 6 0x56157821909821944064801508620214487401581d62d02009c42d0003007400a8aab003a0054009800101b202bc4fa8083133d00766888012802b023400a8a17011a005400e89e3002600943428a18804b005400e89e3002630ec50e802504fa25f413a8047000200a40e78f8706c500a600a801d13c6004c61d8a1d05e6011c0ad80130af200a2015c6990d2e19ec6918e4516ea3aec01a860b02f9009600a801d13c6004c61d8a1d05e615e40238025143215bc27f85310d361a5c33e8d23036e3aec0e7802986621892012c0131876287402381df0992009427c84fd1b5a040a012c013187628746d285a9017a1324179800907ce0134673401d80520004161808d002a007450e8047005225f413e857101be005400e8a1d008e00a44be8107143213bc00081471e5500760168012802b000406a801d005600544578046803b010c015801502ee113c0128047037600bc025801d032629c200ec0130d0a0094015801d002a05dc023844f037600bc11480130002012c02e82f3010a387c14b86b70b2a04c200ec02b002a011c4578042802b007400a8a6b003a011c0098b090b5200da00ec059002616a401281bb008e00c400e8c3b0026360c64a8a6c803b011c01280130b5200c400e809f00b900c60188c2c80bb00940238a71023e29b202cc0250376011c0258b0f09d629a415980130af20bcc33681f11615012e00980950001010e00a8a6a804b00a4012402f854a0ccc3154025802615dc01289b50e8a011c015800101a222bc4c6808505663e7a012c025136e004c2d48fe1000100ae0158001005e133c16188c8805f232c009800109de1f1446388c9005621ec0098001064a1de40c988cc80571bb40098001008e01a4282802b119635c47da82750372331c03188a08057004c00080470a0a233402e88c8804b05140094015802a00a44db4015800208a4023801d002a09f43ff8025162a15bc27f8dbf06620c94159808506ba0c52012c6850025005600a8b18803b1dbc00940159876004e0238001003a004c00a8025007200ac27689c71612004c00a802500562aac6758a6a8057004c09b8025804a00a60078000804b0094267801d13720002012c0250566004c08786ab0cf629ba012c001064a3dfc2228b16803b00940098015003a00e408786ab0cf602340818f05142d0096009801d008e15a40128b23198a2c62012c013002a007401c810f0d5618a433d80251df62c5a012c015003a004c01c810f0002009402385690d52348c6cb87e304ea0cc424d4025803a00940158029136e0b0c0004029802600541e68aab00522c5a015c0250026005400e808d13ea040c4be802984fa365c0234025804a023450e402580da004a00ec013011a007404c801d10060004031801d163204dc009401d803a004c023802504ae378a012c013008e378c3548d23011a00544fa802b005e278c23a802909f20092017c047005602343b58063000100ae00a808d13ea004c6f186b50c8a1ac42de897d04fa05ac41a8a190172278a00ec0470ffe004c0008de30d521ad4691802b00c60072015c0131bc61ad432286b10b7a005455589b704fa05ac41a8b15017229aa012cd2114310076000832f14d600545558047025600a40c28a16802b00041958013002a1ffc7bf81368033378c3548d230d6216f42b487e31b2e3afc767833b0672064200ac015178a000200ac08d002600640a782fd03b608645358a17002a1f1c440401585fa08640238001065602141c38b170b6234dc00a40198572004c0238001003a009410d801917ce0cc410c8bb10c690096009804700020cac04283871bc616c435586a901761a2c6918219162a375458b401d8026011c000809103022c5419881d5002b207458c4013808e00040098b2909e6271c40e88071636007459789bf011a287c0dd8445143e2acc00a8b10803b00040098b291636201c161806909e6271c1928e03178a03640438359026900565398c59054a3d3422a862a80272c6c009867b003a123424a84790372005409989be803b0004023802f164900560dd802480271a64295880700020c940098595002a007402c8069075a26fc161802b1c76380c1ec8130805708447508025811a287a00ec02b0026165400083250a56011c4038f6b164a010c77c801d0446023c08980250341007602380130b2a00ac7b58b251df2010c7da89bf100e007473385031565010e00985950a56201c000807900860b6424482b918162682021c325008616cc71f8064808735d408b85528057011c1f083a71d7e14bc60c8b2509f212e41074025864a05fc5d0401d89f213fc05940158026165400083250d821a640238807002a26fc16185d90302380c198831b0f86045c107896f09f21684733857115660bf45394015802616540238807000201a402e8b25043e35c413a8e030a623a4427c830c802700047f08b1a800300540008b1b002a00040128b2912aa00ac00e80a9137e004c0528022802b007400a80130d1e00940218a71123e16a40158a6b01523e144c64043802616a4015801d008e00de6c280318666189c3148d230c7e025c367402b811a00540098001143e1a3c4f18025003a00c46b24025800200542c988070a3a00542c9801d008e004c000812114e50076052808d13ea00540008ab3060219b401b4015802a) (ReplayFast.packedGroup 6 0x260a580c900120f9c79c806f090a10b40009021100215ec189400d8376209427c8f2b042208cc0308b530c31001e00a80070af600143238001085e018c00f8e031a1a368467d8509019e019c061801b08f200340af8013038612c46c28571054a23f4313855d00b6107c77b4015802a01bc003800508f6191c000842f00b2007c00c805b1d1a12cc00d8e83002500667a4867b0d32001c1a58c1902d610cc1f08e6d004900560038e110045001e00a8069000a001c038808d00da0a0c00684fd08fa123477b86790d020e5c691862f084a0b0421985590b3d00560168431003d003600c8f85002a003401185b28033006400880548033023400a804b007a003402681030152001200ac01900aa10bc00a4019800e0004216804709e616b409680751e210016002801880f3001405a403f800a00fa038c005048d01be002820e80db001438e4069800a1c92031c0050e5d0176002885880b700144bb4059800a240202ac00512e501460028a00809f00144f7404d800a2b2a025c00516d1011e0028b428087001452a4041800a272a01ec00513b100ee00289dc807300143ae4037800a29f201ac005159d00be0028b6c805b00145a54029800a2922013c005152900960028936803f00144bc401b800a245a009c005125100360028013000200347088d0a802700140098f21001a046c02d8e870dfe2ffc813401391623844006c08d000a00344b98011800a0b0c00c400d800a00345a1831f10aa048c2178e6f00021874017400d800a113c04288b0800b004c00f8005001a3c4428e8013003e006c0088029004e1c843e081731025007e012801280370014178800d189e131c0bd4013802203dc002400d800a00a4013803500220234006872112661c6c47d8969005a09f42b48041002500360148027085e000400d800d0862191c55b400d804e003421886471665006e2178001006a009c2188647138500367668005021e1ad432286b10b7a009c13e8dfb034a399c198816d1f42003441d802c801b001415980271b2e003461a88da802f109c0004011801e0014014801100a6015403e807f1b7a332a008c0370022006c00285810ece0c9408e8f27003e076406a8647018e3c245d2826d1d8a133452180171bb63fa201bc01b010a00d600180048063205400040118afe0012006c00d0021006e002857f000a00a429c801b065e00c45668bc480630cbc2778fbb00f62f1200dc0050a7202340e68bc509de001408786b10b7a00a40138055003601443e0874f1b8625bc1f0853f1a362fbc29d8832805300140018029000900b6167810f0d621ad42de86451cce346c0d28dfb04ba028a014c2ed02b1009e0788136804b001408786a91a460bc41598e93066200946cf84331d11009600282f1004a0acc749833102a2063c08786b50c8a058c1a987cd1461009600280e70afe3a240aa8f0f1d9a147200cc019005a000200cc96b00322b0c0148cf9003212745614019805a00044b5800f16be009c2f78b5b064a20e44e8827d00322d5c27e843b150e00946df80c717ad00965af80270bde2d6c4e8827d00322d5c21d8a87056615fc19288390662043418a401993a22d7c01385ef16b60d340128018805f2ed4058402d8c8e2afc4078026805300a424e8526805313dc03488d4804f003c042884119f100965af8ac3022e20e413e808d146a00941a8863f0c7a18a4691815d0f8630741074025907201aa00cc3251072006400ec19d17890066561832510722d5c7938bc516b6007c71e84fd01d20cc44e8827d18d100560038000802725a44b68eb112cd002e0dd8c94800b04dc002800b011a27e424f8a508017001401c80090016005404d801913a6004c00e841501aa238200ec83f004a1ad432283251f762d740358dfa802720fc04d8013166d006600a8005011a006400e8027178620aa013c005002a035404d401d8136009c1b4810501aa177200cc015000a026c046800b0072006427689c6803315b400c8981139e161435486b51a46013a00cc3330ada3af4206803c802b00140058a89002a29dc7208a770f46004e08a8012802b001401c8015064a024c7dd8a84802b001401c8e8f1d71002e002800f0136248c0118cc0800b006400282190012002c20a849f1145002e10c80050a32007400282af002a20ac2d882190b023ae4195818b1b8e2a0c69b84d10015007610c8005003200545e1882b0432130a00ac21900320054002801d178620ac53b85271c8100966c98c1a803b16c46e4401980323b3400e85b1031e11dc4f5844108860634518813d0211007600e80d5000a20ac10c8cfe803b006410c80050012103c3238cf28033068c10c80d504cd005614782191c2208a4002834d002a29dc59b880d08ba2ccc00c8dd11f2e2cc200ac01309ee0094194828f0476005410c84c10039009600a821910310076004840f086225a41f3803b07ca259a00ac0051c22086414784f700d203547638bc30372005400e842d11aa000200ec28f045208641a68a77101a13046b88b3300322cc200ac21917aa2a22002c219055e279c2b68009002a28cc00285830d6216f451b801d017a0f9c01d8ec90a5e040c51784f919ea24e200ec2af002a08645198a370b620074195818b1a6e0b7200ec2af0432243c21786470001001620a840f000a0324145809d1581)) (q (ReplayFast.packedGroup 5 0x57c046877f1a22001420480c30486036c03e808900ee022c0078bc50542011469d83c303b6132410440058012000c2bb800702be1dfc1ed8e59000a13242c585950b2e002c0078bc508ca0f0c0ed8ec50e6a0994719852502d20eb4011813902aa011a005c5770b16165c0048003000e057c1ed8005011a34445da800b02c23402005c5971c7900260018577000e057c2d48d7309523aca003c53d0aee1dfc4c180070646033c2bb8d11000613dc7558e9b01ca00840e38ec5048208544ac4007800e15dc76a83c30b2a260c29e877f0602033c74d8eab004204047f640079daa15dc2cb877f1a22033c0018b8b0dfa08540108ec512b10016029805700fa18e2001c08d0002002407a80030ede34447c58f068007000400480f500060344002800680130a4428e400799a2394404240058ede000600380010016392c0078017010a111400c40018016003c14d8085011a2074725801b022e04c400984f9000200240144001801e002c725801700020214008800503762dcc21686c3005a00dc2b8806b0b41002e0128011000a003c4e38ca3001600d401782c3011a00a4006803b00dd002e04689c7001e007c00282c3099e0004008800b002a06ec00e805d004e0a942b88f4d19a6331c19984370872120423d827b04ee0464024401d904a003427f806e802b003c16180170022052c0278107002a01bc27c8079090a089417d400b801e001406a803f138e007c1618011059e02e4037856f08f6002c0a5801d04fa13fc34d869700be3c3433e8d23066a05d401984a316ea0f1c015400b801e0b0c05c806f0016004200fcca3001e0014161801100a206ec0da804301723254037401d829605ac0374011801e004400f800f00720c9400e8117000a2fd401082d903290076192800f0072007200fc01f19460096277800f0021007e00780410a6a1654216800080330c945e28147032a0672000c0190001006e0078085064a06745e280178fae328c489807b0109000600b805700e601f403f80810fae00046518eb6802f005c011803c802f007c00d8325001e005c3ac80251c060c6a012c32500ca39ec71e401b8036009200fc3250b36003c042804b0062007c01e404b864a34ac18d83190ac63d82018c00f010a0c940ce804b02722a5c7018021063600c406180cd0a36058401e803f014e138442f82db16ed012e0078085009605fc0c3404b864a2b3400c801c804b0094000c019000100ee005803a808f106422640018852000201ec42b000100961ce800080470e84000401f8746000200dc4410001006608d8000802b15c406e4013834e1c42004c0c9001210cc21a8e8b0001) (ReplayFast.packedGroup 0 0x40018577000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26086 : (runProg 6 (evenMask 217) (s26086,get4 s26086 0) p26086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h102 h106 h107 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u102 (R u98 Z1743 98) 102) 106)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have good : Claims4 f s26086 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4631,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1015 84),Z5350,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u107 Z2233 107),(R (R Z6997 u28 28) u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3472⟩,⟨⟨(R u71 Z326 71),Z4780,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1203 u20 20),(R Z5494 u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2516 57),(R Z7584 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3783⟩,⟨⟨(R u74 Z574 74),Z4935,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u84 Z1440 84),(R (R Z5704 u100 100) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2832,(R Z7827 u108 108),Z2832,Z2832⟩,Z4039⟩,⟨⟨Z788,(R Z5202 u114 114),Z788,Z788⟩,⟨Z1788,Z6761,Z1788,Z1788⟩,Z3071,Z4300⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4666,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u93 Z1060 93),(R Z5396 u127 127),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2310,(R Z7223 u108 108),Z2310,Z2310⟩,Z3545⟩,⟨⟨(R u7 Z342 7),Z4805,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1232,(R Z5594 u100 100),Z1232,Z1232⟩,⟨(R Z2634 u52 52),(R Z7627 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3832⟩,⟨⟨Z647,Z4959,Z647,Z647⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5831 u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R Z2872 u127 127),(R Z4100 u114 114)⟩,⟨⟨(R u1 Z814 1),Z5240,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1905 102),Z6811,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R Z3233 u61 61) u64 64),(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4695,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1124,Z5413,Z1124,Z1124⟩,⟨Z2429,(R Z7322 u28 28),Z2429,Z2429⟩,Z3616⟩,⟨⟨(R u1 Z402 1),(R Z4846 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R Z5640 u114 114),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2664,(R Z7716 u52 52),Z2664,Z2664⟩,Z3882⟩,⟨⟨(R u7 Z714 7),(R Z4997 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1581 93),Z5847,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2916,(R Z4208 u100 100)⟩,⟨⟨(R Z887 u20 20),(R Z5291 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1990 7),Z6853,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3339,(R Z4448 u114 114)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4730 u127 127),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u71 Z1161 71),(R Z5450 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2469 46),(R Z7488 u52 52),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3690⟩,⟨⟨(R Z518 u43 43),(R (R Z4893 u114 114) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1390,(R Z5688 u100 100),Z1390,Z1390⟩,⟨Z2764,(R (R (R Z7764 u28 28) u52 52) u108 108),Z2764,Z2764⟩,Z3991⟩,⟨⟨(R u71 Z751 71),Z5040,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1642,Z5864,Z1642,Z1642⟩,(R u121 Z2957 121),Z4255⟩,⟨⟨Z958,(R Z5315 u100 100),Z958,Z958⟩,⟨Z2030,Z6920,Z2030,Z2030⟩,Z3388,(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4646 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1019 84),(R (R Z5357 u100 100) u114 114),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),(R Z7031 u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,Z3500⟩,⟨⟨(R u71 Z330 71),Z4784,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1212,(R (R Z5498 u114 114) u127 127),Z1212,Z1212⟩,⟨(R u121 Z2551 121),(R Z7591 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3801⟩,⟨⟨(R u74 Z584 74),(R Z4940 u100 100),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R u93 Z1478 93),(R Z5817 u114 114),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2837,(R Z7832 u52 52),Z2837,Z2837⟩,(R Z4047 u127 127)⟩,⟨⟨Z799,Z5209,Z799,Z799⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6775 u108 108),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4304⟩⟩,⟨⟨⟨Z88,(R Z4671 u127 127),Z88,Z88⟩,⟨Z1076,Z5400,Z1076,Z1076⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7255 u28 28) u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3564⟩,⟨⟨(R u71 Z362 71),(R Z4812 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),Z5625,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2643,(R Z7632 u52 52),Z2643,Z2643⟩,Z3858⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z4964,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨(R u126 Z1541 126),Z5835,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2877 u127 127),Z4111⟩,⟨⟨(R u65 Z845 65),(R (R Z5252 u100 100) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1954 102),Z6830,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u126 Z3302 126),Z4358⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4704,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,(R Z5417 u127 127),Z1128,Z1128⟩,⟨(R u107 Z2438 107),(R Z7419 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3642⟩,⟨⟨(R u65 Z424 65),(R Z4877 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u74 Z1326 74),Z5645,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u84 Z2701 84),(R (R Z7728 u52 52) u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3915⟩,⟨⟨(R u7 Z722 7),(R (R Z5001 u100 100) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1591 93),(R Z5851 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2924,Z4227⟩,⟨⟨(R u84 Z892 84),Z5295,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1996 7),(R Z6870 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3353,Z4462⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z4739 u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1169 71),Z5481,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2489,(R Z7510 u52 52),Z2489,Z2489⟩,Z3727⟩,⟨⟨(R u107 Z535 107),(R Z4900 u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1421,(R (R Z5692 u100 100) u127 127),Z1421,Z1421⟩,⟨(R Z2770 u125 125),Z7777,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4004 u100 100)⟩,⟨⟨Z765,(R Z5044 u114 114),Z765,Z765⟩,⟨Z1651,Z5869,Z1651,Z1651⟩,(R u57 Z3019 57),Z4283⟩,⟨⟨(R u84 Z1000 84),Z5322,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2048,Z6931,Z2048,Z2048⟩,Z3427,(R Z4498 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4651 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z5361 u100 100),Z1023,Z1023⟩,⟨Z2260,(R Z7192 u28 28),Z2260,Z2260⟩,Z3517⟩,⟨⟨Z334,Z4792,Z334,Z334⟩,⟨(R u84 Z1220 84),Z5504,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R Z7595 u28 28) u52 52),(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,Z3809⟩,⟨⟨(R Z625 u29 29),Z4947,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1487 93),Z5821,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2848,(R Z7845 u108 108),Z2848,Z2848⟩,Z4064⟩,⟨⟨Z804,(R Z5216 u114 114),Z804,Z804⟩,⟨Z1836,Z6786,Z1836,Z1836⟩,(R (R Z3121 u108 108) u122 122),(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4683 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z5404 u114 114),Z1088,Z1088⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7276 u52 52),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3572⟩,⟨⟨(R u71 Z366 71),Z4834,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),Z5629,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2651,(R Z7669 u108 108),Z2651,Z2651⟩,Z3862⟩,⟨⟨(R u74 Z684 74),Z4984,(R u74 Z684 74),(R u74 Z684 74)⟩,⟨Z1553,(R Z5839 u114 114),Z1553,Z1553⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4119 u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z5256 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 (R u98 Z1963 98) 102),(R Z6835 u108 108),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,(R u126 Z3306 126),(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4714,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5437 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z2455 46),(R Z7457 u108 108),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3649⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R Z4882 u127 127),(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨Z1355,(R Z5680 u100 100),Z1355,Z1355⟩,⟨Z2735,(R (R Z7750 u28 28) u108 108),Z2735,Z2735⟩,Z3963⟩,⟨⟨(R u71 Z736 71),Z5032,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5855 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2928,Z4235⟩,⟨⟨(R Z938 u20 20),(R Z5301 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2012 71),(R Z6878 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3372,(R Z4485 u100 100)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4749,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),Z5485,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2502 u108 108) u110 110),Z7547,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3756⟩,⟨⟨Z551,Z4922,Z551,Z551⟩,⟨(R u84 Z1428 84),(R (R Z5696 u100 100) u114 114),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2807 126),(R Z7787 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4023⟩,⟨⟨Z772,Z5049,Z772,Z772⟩,⟨Z1655,Z6750,Z1655,Z1655⟩,(R u57 Z3031 57),Z4287⟩,⟨⟨(R u84 Z1005 84),(R Z5326 u127 127),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2055,(R Z6961 u28 28),Z2055,Z2055⟩,Z3443,(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4658,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1053,Z5392,Z1053,Z1053⟩,⟨Z2295,Z7203,Z2295,Z2295⟩,Z3530⟩,⟨⟨(R u7 Z338 7),Z4796,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1224,(R Z5590 u100 100),Z1224,Z1224⟩,⟨Z2625,Z7615,Z2625,Z2625⟩,Z3827⟩,⟨⟨Z632,(R Z4951 u127 127),Z632,Z632⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5825 u114 114),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2857,Z4095⟩,⟨⟨Z808,Z5220,Z808,Z808⟩,⟨(R Z1893 u38 38),Z6799,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 Z3208 126),Z4320⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4688 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5408,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2417,(R (R Z7288 u52 52) u108 108),Z2417,Z2417⟩,Z3611⟩,⟨⟨(R u71 Z370 71),(R Z4842 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5634,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2657,(R (R Z7695 u28 28) u52 52),Z2657,Z2657⟩,Z3868⟩,⟨⟨(R Z702 u110 110),(R Z4990 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1571,Z5843,Z1571,Z1571⟩,Z2909,Z4196⟩,⟨⟨Z864,Z5287,Z864,Z864⟩,⟨(R u7 Z1981 7),(R (R Z6846 u28 28) u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3328,Z4439⟩⟩,⟨⟨⟨Z247,Z4721,Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5446 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2461,Z7480,Z2461,Z2461⟩,Z3658⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R Z4888 u127 127),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨Z1373,(R Z5684 u100 100),Z1373,Z1373⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7759 u28 28) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3982⟩,⟨⟨(R u71 Z745 71),(R Z5036 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1635,(R (R Z5859 u114 114) u127 127),Z1635,Z1635⟩,(R u57 Z2941 57),Z4246⟩,⟨⟨(R u84 Z945 84),Z5308,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2019 71),(R Z6883 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3382,(R (R Z4489 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4772 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1191,Z5490,Z1191,Z1191⟩,⟨Z2507,(R (R Z7562 u52 52) u108 108),Z2507,Z2507⟩,Z3775⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4930,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u84 Z1434 84),(R Z5700 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2825,(R Z7821 u52 52),Z2825,Z2825⟩,Z4031⟩,⟨⟨Z778,(R Z5056 u127 127),Z778,Z778⟩,⟨(R u1 Z1672 1),Z6755,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z3048 121),Z4295⟩,⟨⟨(R u84 Z1011 84),(R Z5346 u114 114),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u102 Z2071 102),(R Z6978 u108 108),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3456,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4640,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1016 84),(R Z5351 u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u107 Z2234 107),Z7017,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3489⟩,⟨⟨(R u71 Z327 71),Z4781,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u20 20),(R Z5495 u114 114),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2518 57),Z7585,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3784⟩,⟨⟨(R u74 Z575 74),(R Z4936 u127 127),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1443,(R Z5705 u100 100),Z1443,Z1443⟩,⟨Z2833,(R (R Z7828 u52 52) u108 108),Z2833,Z2833⟩,Z4042⟩,⟨⟨Z791,Z5204,Z791,Z791⟩,⟨(R Z1790 u43 43),(R Z6762 u52 52),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4301⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4667,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1064 93),(R Z5397 u114 114),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2336,Z7227,Z2336,Z2336⟩,Z3546⟩,⟨⟨(R u7 Z343 7),(R Z4807 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R Z5595 u100 100),Z1235,Z1235⟩,⟨(R Z2635 u52 52),(R (R Z7628 u52 52) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3833⟩,⟨⟨Z652,(R Z4960 u114 114),Z652,Z652⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5832,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R Z2873 u127 127),Z4102⟩,⟨⟨(R u1 Z817 1),Z5245,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1911,Z6813,Z1911,Z1911⟩,(R (R Z3234 u61 61) u64 64),(R Z4348 u114 114)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4699,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1125,(R Z5414 u127 127),Z1125,Z1125⟩,⟨Z2431,Z7337,Z2431,Z2431⟩,Z3617⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4847 u100 100),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z5641 u114 114),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2665,(R Z7719 u108 108),Z2665,Z2665⟩,Z3883⟩,⟨⟨(R u7 Z716 7),(R Z4998 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1582 93),Z5848,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2920,Z4222⟩,⟨⟨(R Z888 u20 20),(R Z5292 u114 114),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1992 7),Z6864,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3341,Z4450⟩⟩,⟨⟨⟨Z287,(R Z4731 u127 127),Z287,Z287⟩,⟨(R u71 Z1163 71),(R Z5451 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2472,(R Z7491 u28 28),Z2472,Z2472⟩,Z3691⟩,⟨⟨(R Z519 u43 43),Z4894,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1391,(R Z5689 u100 100),Z1391,Z1391⟩,⟨(R Z2766 u125 125),(R (R Z7765 u28 28) u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3998⟩,⟨⟨Z758,(R Z5041 u127 127),Z758,Z758⟩,⟨Z1643,(R Z5865 u127 127),Z1643,Z1643⟩,(R u121 Z2962 121),Z4263⟩,⟨⟨Z969,Z5319,Z969,Z969⟩,⟨Z2035,(R Z6922 u28 28),Z2035,Z2035⟩,Z3390,(R Z4495 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4648 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1020 84),(R Z5358 u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R Z7032 u52 52) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,Z3501⟩,⟨⟨(R u71 Z331 71),Z4786,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1213 84),Z5499,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2556 u97 97) u114 114),(R Z7592 u28 28),(R (R Z2556 u97 97) u114 114),(R (R Z2556 u97 97) u114 114)⟩,Z3803⟩,⟨⟨(R u74 Z586 74),Z4944,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R u93 Z1481 93),Z5818,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2839,(R (R Z7838 u52 52) u108 108),Z2839,Z2839⟩,Z4055⟩,⟨⟨Z800,(R Z5210 u100 100),Z800,Z800⟩,⟨Z1823,Z6782,Z1823,Z1823⟩,(R (R Z3118 u108 108) u122 122),Z4306⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4675 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z5401,Z1077,Z1077⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7273,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3566⟩,⟨⟨(R u71 Z363 71),(R Z4826 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),(R Z5626 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2644,(R Z7639 u108 108),Z2644,Z2644⟩,Z3859⟩,⟨⟨(R u74 Z679 74),(R Z4965 u127 127),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u126 Z1542 126),(R Z5836 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2878,Z4114⟩,⟨⟨(R u65 Z847 65),(R Z5253 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 (R u98 Z1956 98) 102),Z6832,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,(R u126 Z3303 126),Z4359⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4707 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5431 u100 100),Z1129,Z1129⟩,⟨(R u107 Z2440 107),(R Z7442 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3644⟩,⟨⟨(R u65 Z427 65),Z4879,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u74 Z1328 74),Z5648,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u84 Z2710 84),(R Z7729 u108 108),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3923⟩,⟨⟨(R u7 Z723 7),Z5029,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1604 u127 127),(R Z5852 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2925,Z4228⟩,⟨⟨(R u84 Z901 84),Z5296,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1997 7),(R Z6874 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3355,(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4743,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u71 Z1171 71),(R Z5482 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2490,(R Z7518 u108 108),Z2490,Z2490⟩,Z3729⟩,⟨⟨(R u107 Z538 107),Z4901,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u84 Z1422 84),(R (R Z5693 u100 100) u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2771 u125 125),(R Z7778 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4018⟩,⟨⟨Z768,(R Z5045 u114 114),Z768,Z768⟩,⟨Z1652,(R Z5871 u127 127),Z1652,Z1652⟩,(R u57 Z3020 57),Z4284⟩,⟨⟨(R u84 Z1001 84),Z5323,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2049,(R Z6942 u108 108),Z2049,Z2049⟩,Z3428,(R Z4501 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4652 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1044 u29 29),(R (R Z5362 u100 100) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2261,Z7193,Z2261,Z2261⟩,Z3519⟩,⟨⟨(R u7 Z335 7),(R Z4793 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1221 84),(R Z5505 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7596 u28 28),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R u93 Z628 93),Z4948,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1490 93),(R Z5822 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2852,(R Z7848 u52 52),Z2852,Z2852⟩,(R Z4074 u100 100)⟩,⟨⟨Z805,Z5217,Z805,Z805⟩,⟨(R (R Z1839 u34 34) u52 52),Z6788,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,(R (R Z3123 u108 108) u122 122),(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4684 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5405 u114 114),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2401,(R Z7279 u108 108),Z2401,Z2401⟩,Z3575⟩,⟨⟨(R u71 Z367 71),Z4836,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5630,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2652,(R Z7671 u52 52),Z2652,Z2652⟩,Z3863⟩,⟨⟨(R u74 Z689 74),(R Z4985 u114 114),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1560,(R Z5840 u114 114),Z1560,Z1560⟩,(R (R Z2902 u54 54) u64 64),Z4191⟩,⟨⟨(R u65 Z854 65),(R (R Z5257 u100 100) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1966 102),(R Z6841 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R Z3315 u127 127),(R Z4421 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4715,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5440,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z2456 46),(R Z7470 u108 108),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3651⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R Z4883 u114 114),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1358,(R (R Z5681 u100 100) u114 114),Z1358,Z1358⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7751 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3967⟩,⟨⟨(R u71 Z739 71),Z5033,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5856 u114 114) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2929,Z4239⟩,⟨⟨(R Z940 u20 20),(R (R Z5302 u114 114) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2013 71),(R (R Z6879 u52 52) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3373,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4768,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1177,Z5486,Z1177,Z1177⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7548 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3758⟩,⟨⟨Z553,Z4924,Z553,Z553⟩,⟨(R u84 Z1429 84),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z7792 u52 52) u108 108),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z4024⟩,⟨⟨Z774,Z5052,Z774,Z774⟩,⟨Z1656,Z6751,Z1656,Z1656⟩,(R u57 Z3033 57),Z4288⟩,⟨⟨(R u84 Z1007 84),(R Z5340 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z2058 102),Z6965,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3445,(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4659,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1054 93),Z5393,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u46 Z2296 46),Z7204,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3531⟩,⟨⟨(R u7 Z339 7),Z4797,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1225 84),(R Z5591 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2630,(R Z7616 u52 52),Z2630,Z2630⟩,Z3828⟩,⟨⟨(R u93 Z635 93),Z4953,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5826 u114 114),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,Z2858,(R Z4097 u114 114)⟩,⟨⟨Z809,(R Z5221 u127 127),Z809,Z809⟩,⟨(R Z1894 u38 38),(R Z6802 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4324 u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z4689 u114 114) u127 127),Z141,Z141⟩,⟨Z1105,Z5410,Z1105,Z1105⟩,⟨(R Z2423 u43 43),(R Z7289 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3613⟩,⟨⟨Z386,(R (R Z4843 u100 100) u114 114),Z386,Z386⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5636,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2659,Z7713,Z2659,Z2659⟩,Z3875⟩,⟨⟨(R u7 Z707 7),(R Z4994 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1572,Z5844,Z1572,Z1572⟩,Z2910,Z4203⟩,⟨⟨Z882,Z5288,Z882,Z882⟩,⟨(R u7 Z1984 7),Z6849,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3333,Z4442⟩⟩,⟨⟨⟨Z268,Z4722,Z268,Z268⟩,⟨(R u7 Z1148 7),(R Z5447 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2463,(R Z7481 u52 52),Z2463,Z2463⟩,Z3661⟩,⟨⟨(R u74 (R Z487 u66 66) 74),(R Z4890 u114 114),(R u74 (R Z487 u66 66) 74),(R u74 (R Z487 u66 66) 74)⟩,⟨Z1374,(R Z5685 u100 100),Z1374,Z1374⟩,⟨Z2746,(R Z7760 u28 28),Z2746,Z2746⟩,Z3983⟩,⟨⟨(R u71 Z746 71),Z5037,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,(R Z5860 u114 114),Z1638,Z1638⟩,(R u57 Z2946 57),Z4247⟩,⟨⟨(R u84 Z947 84),Z5310,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2021 71),Z6903,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3384,(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4776,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1196,Z5491,Z1196,Z1196⟩,⟨(R u57 Z2509 57),(R Z7566 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨(R Z571 u28 28),(R Z4931 u114 114),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1435 84),(R (R Z5701 u100 100) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2826,(R Z7823 u108 108),Z2826,Z2826⟩,Z4033⟩,⟨⟨Z779,(R Z5196 u100 100),Z779,Z779⟩,⟨Z1765,Z6757,Z1765,Z1765⟩,(R u121 (R u107 Z3058 107) 121),Z4297⟩,⟨⟨(R u84 Z1012 84),Z5347,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z2072 102),(R Z6980 u52 52),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3469,(R Z4625 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4643,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1017 84),(R Z5355 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),(R Z7018 u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,Z3491⟩,⟨⟨(R u71 Z328 71),Z4782,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),(R Z5496 u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2544 121),(R Z7588 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3787⟩,⟨⟨Z578,Z4937,Z578,Z578⟩,⟨(R u93 Z1475 93),(R (R Z5706 u100 100) u127 127),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2834,(R Z7829 u108 108),Z2834,Z2834⟩,Z4044⟩,⟨⟨Z797,Z5206,Z797,Z797⟩,⟨(R Z1791 u43 43),Z6768,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4302⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4668,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1067 93),Z5398,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z7244 u108 108),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3550⟩,⟨⟨(R u7 Z344 7),Z4809,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R Z5596 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2640,(R Z7629 u108 108),Z2640,Z2640⟩,Z3837⟩,⟨⟨Z654,Z4961,Z654,Z654⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5833,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R Z2875 u127 127),Z4103⟩,⟨⟨(R u1 Z823 1),(R Z5250 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1923 u97 97),(R Z6814 u108 108),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R (R Z3235 u61 61) u64 64),Z4350⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4702,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1126,Z5415,Z1126,Z1126⟩,⟨(R u107 Z2432 107),Z7347,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3619⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4848 u100 100) u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R Z5642 u114 114) u127 127),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2697,(R Z7723 u108 108),Z2697,Z2697⟩,Z3884⟩,⟨⟨(R u7 Z719 7),(R Z4999 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1584,(R Z5849 u127 127),Z1584,Z1584⟩,Z2921,Z4224⟩,⟨⟨(R Z890 u20 20),Z5293,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u7 Z1993 7),(R Z6865 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3351,Z4451⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4734,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1165 71),(R Z5452 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2479 u64 64),(R Z7497 u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3696⟩,⟨⟨(R u107 Z526 107),Z4896,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1392,(R Z5690 u100 100),Z1392,Z1392⟩,⟨(R Z2767 u125 125),(R (R Z7766 u28 28) u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4001 u100 100)⟩,⟨⟨Z761,(R Z5042 u114 114),Z761,Z761⟩,⟨Z1646,Z5866,Z1646,Z1646⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4266 u100 100)⟩,⟨⟨(R u84 Z998 84),Z5320,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2036,Z6926,Z2036,Z2036⟩,Z3422,(R Z4496 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4649 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1021 84),(R Z5359 u100 100),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z7036 u52 52),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3505⟩,⟨⟨(R u71 Z332 71),(R Z4787 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1215 84),Z5501,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R Z7593 u28 28) u108 108),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3805⟩,⟨⟨(R Z597 u108 108),Z4945,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u93 Z1484 93),Z5819,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2842,(R Z7843 u108 108),Z2842,Z2842⟩,Z4058⟩,⟨⟨Z802,Z5214,Z802,Z802⟩,⟨Z1825,(R Z6783 u28 28),Z1825,Z1825⟩,(R Z3119 u122 122),Z4307⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4679 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5402 u127 127),Z1079,Z1079⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7274 u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3568⟩,⟨⟨(R u71 Z364 71),Z4830,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5627,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2645,(R Z7641 u52 52),Z2645,Z2645⟩,Z3860⟩,⟨⟨Z680,(R Z4979 u100 100),Z680,Z680⟩,⟨(R u126 Z1544 126),(R Z5837 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2888,Z4115⟩,⟨⟨(R u65 Z849 65),(R Z5254 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 (R u98 Z1957 98) 102),Z6833,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,(R u126 Z3304 126),Z4363⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4710,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5435,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2451 u127 127),(R (R Z7449 u28 28) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3645⟩,⟨⟨(R u74 Z467 74),Z4880,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R Z1336 u122 122),Z5650,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7732 u52 52),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3947⟩,⟨⟨(R u7 Z725 7),(R Z5030 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,(R Z5853 u114 114),Z1606,Z1606⟩,Z2926,(R Z4231 u114 114)⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R Z5297 u127 127),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨(R u71 Z2007 71),(R Z6876 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3357,(R Z4468 u127 127)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4745 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),Z5483,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2500,(R Z7520 u52 52),Z2500,Z2500⟩,Z3750⟩,⟨⟨Z540,(R Z4903 u127 127),Z540,Z540⟩,⟨(R u84 Z1425 84),(R (R Z5694 u100 100) u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2800 126),Z7779,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4020⟩,⟨⟨Z770,(R (R Z5046 u114 114) u127 127),Z770,Z770⟩,⟨Z1653,(R Z5872 u127 127),Z1653,Z1653⟩,(R u57 Z3022 57),Z4285⟩,⟨⟨(R u84 Z1003 84),Z5324,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z2052 u38 38),(R Z6955 u108 108),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3430,(R Z4503 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4654,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1049 u29 29),Z5390,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2262,Z7195,Z2262,Z2262⟩,Z3527⟩,⟨⟨(R u7 Z336 7),Z4794,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,Z5506,Z1222,Z1222⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z7613,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3824⟩,⟨⟨Z629,Z4949,Z629,Z629⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5823 u114 114),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2854,(R (R Z7849 u52 52) u108 108),Z2854,Z2854⟩,Z4091⟩,⟨⟨Z806,Z5218,Z806,Z806⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6789 u108 108),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R u126 Z3201 126),Z4317⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4686 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5406 u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2404,(R Z7283 u108 108),Z2404,Z2404⟩,Z3579⟩,⟨⟨(R u71 Z368 71),(R Z4837 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R Z5631 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2655,Z7677,Z2655,Z2655⟩,Z3864⟩,⟨⟨(R u74 Z690 74),Z4987,(R u74 Z690 74),(R u74 Z690 74)⟩,⟨Z1562,(R Z5841 u114 114),Z1562,Z1562⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4192⟩,⟨⟨(R u65 Z856 65),Z5285,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z6843 u28 28),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,Z3321,(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4716,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z5441,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2458 46),(R Z7472 u52 52),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3653⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z4885,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R Z1363 u28 28),(R Z5682 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7752 u28 28) u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3971 u127 127)⟩,⟨⟨(R u71 Z740 71),Z5034,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5857 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2930,Z4240⟩,⟨⟨(R Z942 u20 20),Z5304,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2016 71),(R Z6880 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3375,(R Z4487 u100 100)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4769,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R Z5487 u127 127),Z1182,Z1182⟩,⟨(R Z2504 u110 110),(R Z7557 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3762⟩,⟨⟨Z555,(R Z4925 u100 100),Z555,Z555⟩,⟨Z1430,(R Z5698 u100 100),Z1430,Z1430⟩,⟨(R u126 Z2813 126),(R Z7793 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4027 u114 114)⟩,⟨⟨Z775,(R Z5053 u127 127),Z775,Z775⟩,⟨Z1657,Z6753,Z1657,Z1657⟩,(R u121 Z3046 121),(R Z4290 u114 114)⟩,⟨⟨(R u84 Z1009 84),Z5344,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u102 Z2059 102),(R Z6969 u52 52),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3452,(R (R Z4512 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4660,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1056,Z5394,Z1056,Z1056⟩,⟨(R u46 Z2297 46),(R Z7211 u108 108),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3533⟩,⟨⟨(R u7 Z340 7),(R Z4798 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1226 84),(R (R Z5592 u100 100) u114 114),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2632,(R Z7619 u108 108),Z2632,Z2632⟩,Z3829⟩,⟨⟨(R u93 Z641 93),(R Z4954 u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5827 u114 114) u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2863,(R Z4098 u114 114)⟩,⟨⟨Z810,(R Z5235 u100 100),Z810,Z810⟩,⟨(R u102 Z1899 102),Z6807,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3231,Z4342⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4691 u114 114) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1108,(R Z5411 u127 127),Z1108,Z1108⟩,⟨(R Z2426 u43 43),(R Z7292 u52 52),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3614⟩,⟨⟨Z387,(R Z4844 u100 100),Z387,Z387⟩,⟨Z1288,(R Z5638 u114 114),Z1288,Z1288⟩,⟨Z2661,(R Z7714 u108 108),Z2661,Z2661⟩,Z3880⟩,⟨⟨(R u7 Z710 7),(R Z4995 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1579 u29 29),Z5845,(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2912,(R Z4205 u100 100)⟩,⟨⟨Z884,Z5289,Z884,Z884⟩,⟨(R u7 Z1986 7),Z6851,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3335,Z4443⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4723,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1149 7),(R (R Z5448 u100 100) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2465 46),(R Z7483 u108 108),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3663⟩,⟨⟨Z514,(R Z4891 u114 114),Z514,Z514⟩,⟨Z1388,(R (R Z5686 u100 100) u127 127),Z1388,Z1388⟩,⟨Z2758,(R (R Z7761 u28 28) u52 52),Z2758,Z2758⟩,Z3986⟩,⟨⟨(R u71 Z748 71),Z5038,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1639,(R (R Z5861 u114 114) u127 127),Z1639,Z1639⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4248⟩,⟨⟨(R u84 Z950 84),(R Z5312 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2022 71),Z6905,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3385,(R (R Z4491 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4777,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,Z5492,Z1197,Z1197⟩,⟨(R u57 Z2512 57),(R Z7568 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3778⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4933,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u84 Z1437 84),(R Z5702 u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2827,Z7824,Z2827,Z2827⟩,Z4035⟩,⟨⟨Z780,Z5200,Z780,Z780⟩,⟨Z1771,Z6759,Z1771,Z1771⟩,(R u121 Z3059 121),Z4298⟩,⟨⟨(R u84 Z1013 84),Z5348,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2081 u100 100),(R Z6988 u108 108),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3470,(R Z4626 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1018 84),(R Z5356 u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),(R Z7027 u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,Z3498⟩,⟨⟨(R u71 Z329 71),(R Z4783 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R Z5497 u114 114),Z1210,Z1210⟩,⟨(R u121 Z2548 121),(R Z7590 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3789⟩,⟨⟨(R u74 Z583 74),Z4939,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u93 Z1476 93),(R (R Z5707 u100 100) u127 127),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2836,(R Z7830 u52 52),Z2836,Z2836⟩,(R Z4046 u127 127)⟩,⟨⟨Z798,(R Z5207 u127 127),Z798,Z798⟩,⟨(R u107 Z1808 107),Z6773,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4303⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4670 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1072,Z5399,Z1072,Z1072⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R Z7253 u28 28) u108 108),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3563⟩,⟨⟨(R u71 Z361 71),Z4811,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),(R (R Z5597 u100 100) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2642,(R Z7630 u52 52),Z2642,Z2642⟩,Z3854⟩,⟨⟨(R u46 Z667 46),Z4962,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 Z1539 126),(R Z5834 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2876 u127 127),Z4107⟩,⟨⟨(R u65 Z843 65),(R Z5251 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 (R u98 Z1951 98) 102),Z6818,(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,(R u126 Z3301 126),Z4351⟩⟩,⟨⟨⟨Z194,Z4703,Z194,Z194⟩,⟨Z1127,(R Z5416 u127 127),Z1127,Z1127⟩,⟨(R u107 Z2434 107),(R Z7413 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3620⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4876,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u74 Z1317 74),Z5643,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u84 Z2699 84),(R Z7727 u108 108),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3886⟩,⟨⟨(R u7 Z720 7),(R Z5000 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1590 93),Z5850,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2923,Z4226⟩,⟨⟨(R u84 Z891 84),Z5294,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1995 7),(R Z6867 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3352,Z4458⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4735,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1167 71),(R (R Z5453 u100 100) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2488,(R Z7508 u108 108),Z2488,Z2488⟩,Z3725⟩,⟨⟨(R u107 Z529 107),Z4899,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1393,(R Z5691 u100 100),Z1393,Z1393⟩,⟨(R Z2769 u125 125),(R (R Z7768 u28 28) u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4003 u100 100)⟩,⟨⟨Z764,(R Z5043 u114 114),Z764,Z764⟩,⟨Z1650,(R Z5868 u127 127),Z1650,Z1650⟩,Z3018,Z4282⟩,⟨⟨(R u84 Z999 84),(R Z5321 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2047,(R Z6928 u108 108),Z2047,Z2047⟩,Z3425,(R Z4497 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4650 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1022 84),(R Z5360 u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2259,Z7182,Z2259,Z2259⟩,Z3506⟩,⟨⟨(R u71 Z333 71),Z4791,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1219 84),(R Z5502 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7594 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R Z620 u29 29),(R Z4946 u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1485 93),Z5820,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2843,(R (R Z7844 u52 52) u108 108),Z2843,Z2843⟩,Z4059⟩,⟨⟨Z803,Z5215,Z803,Z803⟩,⟨Z1827,Z6784,Z1827,Z1827⟩,(R (R Z3120 u108 108) u122 122),Z4308⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4682 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5403 u114 114),Z1082,Z1082⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7275,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3570⟩,⟨⟨(R u71 Z365 71),(R Z4832 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1270 121),Z5628,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2647,(R (R Z7648 u28 28) u108 108),Z2647,Z2647⟩,Z3861⟩,⟨⟨(R u74 Z683 74),Z4983,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u126 Z1546 126),(R Z5838 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4116⟩,⟨⟨(R u65 Z851 65),(R Z5255 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 (R u98 Z1962 98) 102),Z6834,(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,(R u126 Z3305 126),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4711,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5436,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2454,(R (R Z7451 u28 28) u52 52),Z2454,Z2454⟩,Z3647⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4881,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨Z1341,(R Z5652 u127 127),Z1341,Z1341⟩,⟨Z2719,(R Z7749 u28 28),Z2719,Z2719⟩,Z3955⟩,⟨⟨(R u71 Z733 71),Z5031,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,(R Z5854 u114 114),Z1614,Z1614⟩,Z2927,(R Z4232 u114 114)⟩,⟨⟨Z917,(R Z5300 u114 114),Z917,Z917⟩,⟨(R u71 Z2010 71),Z6877,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3359,(R Z4481 u100 100)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4747,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z5484,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z7527 u28 28) u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3754⟩,⟨⟨Z546,Z4921,Z546,Z546⟩,⟨Z1427,(R (R Z5695 u100 100) u114 114),Z1427,Z1427⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7780 u52 52),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z4022⟩,⟨⟨Z771,Z5047,Z771,Z771⟩,⟨Z1654,Z6720,Z1654,Z1654⟩,(R u57 Z3029 57),Z4286⟩,⟨⟨(R u84 Z1004 84),Z5325,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2054 u38 38),(R Z6957 u52 52),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3437,(R Z4504 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4655,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1051 93),(R Z5391 u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2264 u42 42) u43 43),(R Z7200 u52 52),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,Z3528⟩,⟨⟨(R u7 Z337 7),Z4795,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,(R Z5508 u127 127),Z1223,Z1223⟩,⟨Z2613,(R Z7614 u108 108),Z2613,Z2613⟩,Z3826⟩,⟨⟨(R u93 Z631 93),Z4950,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5824 u114 114),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2855,(R (R Z7851 u52 52) u108 108),Z2855,Z2855⟩,Z4092⟩,⟨⟨Z807,Z5219,Z807,Z807⟩,⟨Z1871,(R Z6791 u52 52),Z1871,Z1871⟩,(R u126 Z3203 126),Z4319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4687 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5407 u114 114) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2415,(R Z7287 u108 108),Z2415,Z2415⟩,Z3608⟩,⟨⟨(R u71 Z369 71),(R Z4841 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),(R Z5632 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2656,(R (R Z7693 u28 28) u108 108),Z2656,Z2656⟩,Z3866⟩,⟨⟨Z692,Z4989,Z692,Z692⟩,⟨Z1563,(R (R Z5842 u114 114) u127 127),Z1563,Z1563⟩,Z2905,Z4195⟩,⟨⟨Z859,(R Z5286 u114 114),Z859,Z859⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z6844 u28 28) u108 108),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3326,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4719 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5442 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2459,(R Z7479 u108 108),Z2459,Z2459⟩,Z3656⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4887,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R Z1364 u28 28),(R Z5683 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7755 u28 28) u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3974⟩,⟨⟨(R u71 Z742 71),(R Z5035 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1633,(R Z5858 u114 114),Z1633,Z1633⟩,(R u57 Z2939 57),Z4243⟩,⟨⟨(R u84 Z944 84),Z5305,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2018 71),Z6882,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3376,(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4771,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1184,(R Z5488 u114 114),Z1184,Z1184⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7561 u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3763⟩,⟨⟨Z564,Z4929,Z564,Z564⟩,⟨(R u84 Z1431 84),(R Z5699 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7796 u52 52),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z4030⟩,⟨⟨Z777,Z5054,Z777,Z777⟩,⟨Z1658,(R Z6754 u28 28),Z1658,Z1658⟩,(R u121 (R u107 Z3047 107) 121),(R Z4291 u114 114)⟩,⟨⟨(R u84 Z1010 84),Z5345,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z2070 102),(R Z6972 u28 28),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3454,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1058 93),Z5395,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u46 Z2300 46),(R Z7217 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3534⟩,⟨⟨(R u7 Z341 7),(R Z4801 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1227 84),(R Z5593 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2633,(R Z7623 u108 108),Z2633,Z2633⟩,Z3830⟩,⟨⟨(R u93 Z644 93),Z4958,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5830,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2864,(R Z4099 u114 114)⟩,⟨⟨Z811,Z5239,Z811,Z811⟩,⟨(R u102 Z1900 102),(R Z6808 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R Z3232 u61 61) u64 64),Z4343⟩⟩,⟨⟨⟨Z163,(R (R Z4692 u114 114) u127 127),Z163,Z163⟩,⟨Z1123,Z5412,Z1123,Z1123⟩,⟨(R u107 Z2428 107),Z7301,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3615⟩,⟨⟨(R u1 Z398 1),(R Z4845 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5639 u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2662,Z7715,Z2662,Z2662⟩,Z3881⟩,⟨⟨(R u7 Z713 7),(R (R Z4996 u100 100) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1580 93),(R Z5846 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2914,(R Z4206 u100 100)⟩,⟨⟨(R Z886 u20 20),Z5290,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u7 Z1987 7),(R Z6852 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3337,(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4726 u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1158 71),(R Z5449 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z2467 46),(R (R Z7484 u52 52) u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3689⟩,⟨⟨(R Z515 u43 43),(R Z4892 u114 114),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1389,(R (R Z5687 u100 100) u114 114),Z1389,Z1389⟩,⟨Z2761,(R (R Z7763 u28 28) u108 108),Z2761,Z2761⟩,Z3988⟩,⟨⟨(R u71 Z749 71),Z5039,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1640,(R (R Z5862 u114 114) u127 127),Z1640,Z1640⟩,(R u121 Z2955 121),(R Z4251 u127 127)⟩,⟨⟨(R u84 Z952 84),Z5314,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2023 71),Z6906,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3386,(R (R Z4492 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4779,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1202,(R Z5493 u127 127),Z1202,Z1202⟩,⟨(R u57 Z2515 57),(R Z7578 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3780⟩,⟨⟨(R u74 Z573 74),Z4934,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u84 Z1438 84),(R Z5703 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2830,(R Z7825 u52 52),Z2830,Z2830⟩,Z4038⟩,⟨⟨Z787,Z5201,Z787,Z787⟩,⟨(R Z1787 u43 43),(R Z6760 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 (R u107 Z3060 107) 121),Z4299⟩,⟨⟨(R u84 Z1014 84),Z5349,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u107 Z2232 107),(R Z6990 u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3471,(R Z4628 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26086 ok26086)
