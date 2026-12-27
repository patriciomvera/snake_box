import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s23295 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 8855473075661373751336) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 5903588682303826657288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114362968260748) (lf 16175186128)) (node (node (lf 918828891648401540) (lf 8265096207105371308084) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 7010501420816051503126) (lf 97318390243469) (lf 97318390243469)) (lf 118761551593620) (lf 3391773)) (node (node (lf 10256777031044682629126) (lf 9150620988537844842550) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855784546461073558) (lf 792726999885283370) (lf 855784546461073558) (lf 855784546461073558)) (lf 123710025162911) (lf 3482023)) (node (node (lf 4228112407) (lf 9150621005030519259220) (lf 4228112407) (lf 4228112407)) (lf 125907840311491) (lf 135805726941383) (lf 8855392004271011168284))) (node (node (node (lf 2483101701) (lf 1026922981165400108) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 7969660049559096819724) (lf 1384489) (lf 1384489)) (lf 14966972619) (lf 17114783975)) (node (node (lf 2214731789) (lf 128657491656756) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 7969903249436533407766) (lf 16040452267) (lf 16040452267)) (lf 135804653068487) (lf 3522881)) (node (node (lf 10805764233) (lf 1008922877246570580) (lf 10805764233) (lf 10805764233)) (node (lf 12550758555) (lf 855780693203468336) (lf 12550758555) (lf 12550758555)) (lf 53332690018385) (lf 819754097288069172)) (node (node (lf 6509830173) (lf 1144050659156230230) (lf 6509830173) (lf 6509830173)) (lf 12027736550504854511622) (lf 62129454227497) (lf 837768498012127272))) (node (node (node (lf 188423) (lf 837769598329077812) (lf 188423) (lf 188423)) (node (lf 96768366002340) (lf 891789699013197836) (lf 96768366002340) (lf 96768366002340)) (lf 15101206733) (lf 140204310388927)) (node (node (lf 14027202705) (lf 9150620987438333214772) (lf 14027202705) (lf 14027202705)) (node (lf 132503030800529) (lf 891797395594592282) (lf 132503030800529) (lf 132503030800529)) (lf 14564384981) (lf 3375445)) (node (node (lf 120407194837147) (lf 128658162794596) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551866527) (lf 7969885257028256448574) (lf 140200551866527) (lf 140200551866527)) (lf 1013431976446263456) (lf 1080980466318344199)) (node (node (lf 15235063971) (lf 139653682069604) (lf 15235063971) (lf 15235063971)) (lf 14564335753) (lf 13503521126143398363182) (lf 8412535045109425029160))) (node (node (node (lf 1384585) (lf 1008908583192756276) (lf 1384585) (lf 1384585)) (node (lf 1053937981860438178) (lf 7969786154746709934100) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14430134467) (lf 3244301)) (node (node (lf 1220629) (lf 1053954475205165110) (lf 1220629) (lf 1220629)) (node (lf 3557072917) (lf 936836690403262496) (lf 3557072917) (lf 3557072917)) (lf 120410684874907) (lf 3375461)) (node (node (lf 1279039888305635348) (lf 1144037464345411660) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161584323) (lf 8781623065464292442182) (lf 14161584323) (lf 14161584323)) (lf 1603338648727093284) (lf 6715425576528734748700)) (node (node (lf 99517413499043) (lf 87970325725196) (lf 99517413499043) (lf 99517413499043)) (lf 981897982156300482) (lf 140203773452463) (lf 8265096200508301541416)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117021361723605032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 7969660047360073564168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5436465223) (lf 16174940336)) (node (node (lf 1187975) (lf 8855392017465150701620) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 7010555464011580047382) (lf 3288719399) (lf 3288719399)) (lf 52232641372183) (lf 3162407)) (node (node (lf 12282159251) (lf 139653681692726) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220062870) (lf 7969876238833885413418) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 122610245099679) (lf 3424633)) (node (node (lf 10805829783) (lf 9150666041026793046100) (lf 10805829783) (lf 10805829783)) (lf 13758931077) (lf 1108016365720846534) (lf 9150611967044938924060))) (node (node (node (lf 9463472261) (lf 9150503889449974857772) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 6125039685380314759180) (lf 2751782921) (lf 2751782921)) (lf 16040845519) (lf 16577781943)) (node (node (lf 3288604689) (lf 8486511179185817124916) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 8781587010278994346006) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8191327264458147414166) (lf 3227975)) (node (node (lf 14563942549) (lf 139652205330516) (lf 14563942549) (lf 14563942549)) (node (lf 1532085) (lf 891809490222497840) (lf 1532085) (lf 1532085)) (lf 1585320401457315920) (lf 128654941151284)) (node (node (lf 15100813471) (lf 139654621511800) (lf 15100813471) (lf 15100813471)) (lf 15503843527) (lf 13282160193960349040680) (lf 981883686087983144))) (node (node (node (lf 1237127) (lf 981884786404933684) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 972854492306014220) (lf 1400875) (lf 1400875)) (lf 123709085556881) (lf 140204243271870)) (node (node (lf 1812111379) (lf 139653681676340) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026295952) (lf 7969786161343779700768) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1777879) (lf 3490133)) (node (node (lf 120407194820755) (lf 128658297012326) (lf 120407194820755) (lf 120407194820755)) (node (lf 1144019321196232862) (lf 7969930293024530235454) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15369789635) (lf 1035951068658057312)) (node (node (lf 12013887651) (lf 139653682085990) (lf 12013887651) (lf 12013887651)) (lf 118760544960648) (lf 132507192090799) (lf 9150404808059149271080))) (node (node (node (lf 614411) (lf 1116994974249844788) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 909808495569223700) (lf 1417261) (lf 1417261)) (lf 8043744303020015894674) (lf 3244303)) (node (node (lf 10537312403) (lf 1053958873251741750) (lf 10537312403) (lf 10537312403)) (node (lf 99517749035156) (lf 1071944679627227168) (lf 99517749035156) (lf 99517749035156)) (lf 120410617757850) (lf 3506533)) (node (node (lf 88521223397517) (lf 139653681872972) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 8781587038866296668234) (lf 15235342531) (lf 15235342531)) (lf 125909249589412) (lf 1053941279320604700)) (node (node (lf 95119098552453) (lf 9396092940) (lf 95119098552453) (lf 95119098552453)) (lf 1053962173398212802) (lf 9372026984762365821102) (lf 8265105207707556298792)))) (node (node (node (node (lf 1597573) (lf 6715425585324827770924) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 738665112659066888) (lf 100617059360931) (lf 100617059360931)) (lf 7449731147) (lf 1859795)) (node (node (lf 1302663) (lf 8265105214304626065460) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 792716004769005590) (lf 7449468971) (lf 7449468971)) (lf 122610110882003) (lf 3522861)) (node (node (lf 14429905047) (lf 119860459159628) (lf 14429905047) (lf 14429905047)) (node (lf 450601) (lf 909820590197129258) (lf 450601) (lf 450601)) (lf 140202699579551) (lf 3539321)) (node (node (lf 12819095707) (lf 8855446079352376918102) (lf 12819095707) (lf 12819095707)) (lf 125908377247941) (lf 1108016365720617126) (lf 9150666010240467468316))) (node (node (node (lf 10000375941) (lf 1117012565899018284) (lf 10000375941) (lf 10000375941)) (node (lf 3288670217) (lf 7969732107153134878732) (lf 3288670217) (lf 3288670217)) (lf 62128917192721) (lf 8121032793)) (node (node (lf 10805715085) (lf 1144037462734798900) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 1071939182069088278) (lf 62125695672361) (lf 62125695672361)) (lf 9076798001593970114710) (lf 3342667)) (node (node (lf 118757994446996) (lf 15705260218) (lf 118757994446996) (lf 118757994446996)) (node (lf 1482909) (lf 8781560002974881234992) (lf 1482909) (lf 1482909)) (lf 123710025179345) (lf 954863185621057590)) (node (node (lf 15100813457) (lf 139653682036832) (lf 15100813457) (lf 15100813457)) (lf 14027382981) (lf 129207851638955) (lf 1053941280125911080))) (node (node (node (lf 9740061023700435124228) (lf 1053942380442861620) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102815948431523) (lf 7305604288900155785236) (lf 102815948431523) (lf 102815948431523)) (lf 16174948497) (lf 3195139)) (node (node (lf 12013707411) (lf 918836590779400246) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 7969849211738563002400) (lf 12148170899) (lf 12148170899)) (lf 1777877) (lf 3424599)) (node (node (lf 981871590655615122) (lf 136355146842232) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228259873) (lf 8781623061066245931070) (lf 4228259873) (lf 4228259873)) (lf 15504007331) (lf 139654620831864)) (node (node (lf 55528894275619) (lf 1117024664687673456) (lf 55528894275619) (lf 55528894275619)) (lf 1486230763019452426) (lf 140203907735759) (lf 128655344074792))) (node (node (node (lf 81000833945388945089052676) (lf 8265060178308352278580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 1071938082557460500) (lf 26941055082509) (lf 26941055082509)) (lf 186922882998292) (lf 3195157)) (node (node (lf 12147990677) (lf 9150548930943806783542) (lf 12147990677) (lf 12147990677)) (node (lf 3691307031) (lf 765702103586127908) (lf 3691307031) (lf 3691307031)) (lf 53332690001951) (lf 3457383)) (node (node (lf 1302559) (lf 8855401042256591503444) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 972891875701358672) (lf 1613893) (lf 1613893)) (lf 61029942616135) (lf 1053942378832248860)) (node (node (lf 125905424130181) (lf 10738270240) (lf 125905424130181) (lf 125905424130181)) (lf 1495239061920104516) (lf 62129856913489) (lf 1117012565630582824)))) (node (node (node (node (lf 1597587) (lf 1144013272941756460) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 7969849198544423469064) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14027448519) (lf 17114800375)) (node (node (lf 1695903) (lf 1144031965176578100) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 855766399552307222) (lf 12819243183) (lf 12819243183)) (lf 122610110881943) (lf 3522869)) (node (node (lf 7896026205551422750854) (lf 1117004870257147980) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 991285) (lf 1071950177185366058) (lf 991285) (lf 991285)) (lf 9371954918371161129118) (lf 3383707)) (node (node (lf 14966841503) (lf 9150621006130030886998) (lf 14966841503) (lf 14966841503)) (lf 8412670172895966150788) (lf 66528037642343) (lf 981879288041406504))) (node (node (node (lf 13221666949) (lf 1117021361992040492) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 7969786150348663422988) (lf 92919941079177) (lf 92919941079177)) (lf 123709085573325) (lf 16712122584)) (node (node (lf 11879456905) (lf 9150611980239078457396) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 720660609754202138) (lf 132503030849709) (lf 132503030849709)) (lf 66526963769431) (lf 3178833)) (node (node (lf 1269787) (lf 1080987068354396256) (lf 1269787) (lf 1269787)) (node (lf 105015911309487) (lf 8781623053369664536624) (lf 105015911309487) (lf 105015911309487)) (lf 123709958062288) (lf 1116992772206690358)) (node (node (lf 2885984291) (lf 8855473108646722584676) (lf 2885984291) (lf 2885984291)) (lf 14027382921) (lf 129207784521898) (lf 837769597523771432))) (node (node (node (lf 11342520453) (lf 918836590645182516) (lf 11342520453) (lf 11342520453)) (node (lf 129204361715875) (lf 720657311219318804) (lf 129204361715875) (lf 129204361715875)) (lf 14698586323) (lf 3178761)) (node (node (lf 14161207443) (lf 1026922981836488758) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 891800694129475616) (lf 12550824099) (lf 12550824099)) (lf 2040025) (lf 3440993)) (node (node (lf 18143888236565) (lf 9150539935839179931724) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 8781560015069509140550) (lf 4765294659) (lf 4765294659)) (lf 1876069) (lf 7527046286976412385308)) (node (node (lf 55528894341157) (lf 82472499068936) (lf 55528894341157) (lf 55528894341157)) (lf 129207314784459) (lf 131407411994799) (lf 8412634124301227360296))) (node (node (node (lf 112710479093893) (lf 9150503893848021368884) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 7010483406417541988374) (lf 97318390292621) (lf 97318390292621)) (lf 118761551708356) (lf 3277079)) (node (node (lf 14295670933) (lf 9150593966940080570422) (lf 14295670933) (lf 14295670933)) (node (lf 105015642742935) (lf 792724800862027814) (lf 105015642742935) (lf 105015642742935)) (lf 140202833862875) (lf 3309935)) (node (node (lf 6375612447) (lf 8855446078252865290324) (lf 6375612447) (lf 6375612447)) (node (lf 13758931139) (lf 1071975465952804952) (lf 13758931139) (lf 13758931139)) (lf 1612345848116068390) (lf 128655343976476)) (node (node (lf 6641602578041397330052) (lf 114362363281476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 112713566560397) (lf 1657386792662138960) (lf 8855464068462118993960))))) (node (node (node (node (node (lf 155659) (lf 9150620980841263448104) (lf 155659) (lf 155659)) (node (lf 8412526040113757855876) (lf 7969624018563054534664) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 112713499443340) (lf 16175186096)) (node (node (lf 918828892453732493) (lf 8412670159695316156468) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 792728653582860428) (lf 747680008495218710) (lf 792728653582860428) (lf 792728653582860428)) (lf 1761367) (lf 3440925)) (node (node (lf 10256777044238822162438) (lf 1144040761403949110) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107989974220161190) (lf 8781442906086034505770) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 140202833862863) (lf 3252619)) (node (node (lf 6375596055) (lf 1080992567657365588) (lf 6375596055) (lf 6375596055)) (lf 125908377182403) (lf 135805726941351) (lf 9150548916650155622428))) (node (node (node (lf 4630585349) (lf 128655344107564) (lf 4630585349) (lf 4630585349)) (node (lf 2751782949) (lf 675616916899020812) (lf 2751782949) (lf 2751782949)) (lf 16040714443) (lf 17114783959)) (node (node (lf 5435957261) (lf 1117012566435889204) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 909809595080851478) (lf 12819226791) (lf 12819226791)) (lf 122609976533143) (lf 3547567)) (node (node (lf 14563942551) (lf 128657089052756) (lf 14563942551) (lf 14563942551)) (node (lf 105015911276699) (lf 8781505959779352690736) (lf 105015911276699) (lf 105015911276699)) (lf 53332690018337) (lf 102266662084660)) (node (node (lf 10625756950164884652048) (lf 1117018066544164964) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14430036163) (lf 66527500738601) (lf 7527082322370501181480))) (node (node (node (lf 319495) (lf 7527091336166825705524) (lf 319495) (lf 319495)) (node (lf 92919873962120) (lf 909804097522712588) (lf 92919873962120) (lf 92919873962120)) (lf 16174948557) (lf 140204310257855)) (node (node (lf 7674638256168252833928) (lf 1144040761269731380) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 797232803100295312) (lf 7969930273233320935450) (lf 797232803100295312) (lf 797232803100295312)) (lf 15101272279) (lf 3391829)) (node (node (lf 120407060603027) (lf 1080989267377651812) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551833775) (lf 891817186803892286) (lf 140200551833775) (lf 140200551833775)) (lf 123709555343520) (lf 1080980466318344203)) (node (node (lf 11476983971) (lf 9150666049822886068324) (lf 11476983971) (lf 11476983971)) (lf 118761216065732) (lf 132507192090855) (lf 8486322021404397453352))) (node (node (node (lf 106507) (lf 1026922981702271028) (lf 106507) (lf 106507)) (node (lf 1053944579064430763) (lf 792714905257377812) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14430134419) (lf 3326221)) (node (node (lf 46731190509587) (lf 9150503894947532996662) (lf 46731190509587) (lf 46731190509587)) (node (lf 169328347742228) (lf 8781587015776552484896) (lf 169328347742228) (lf 169328347742228)) (lf 122060489244874) (lf 3391845)) (node (node (lf 1279039888305635340) (lf 9150611993433217990732) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235326147) (lf 999907975907491910) (lf 15235326147) (lf 15235326147)) (lf 125909316706469) (lf 7527082315773431414812)) (node (node (lf 125905692565667) (lf 90169349013516) (lf 125905692565667) (lf 125905692565667)) (lf 1053955576194228418) (lf 9372026984762366017742) (lf 8855392010868080934952)))) (node (node (node (node (lf 1106053) (lf 9150666016837537234984) (lf 1106053) (lf 1106053)) (node (lf 100616656707747) (lf 5903651732698609958920) (lf 100616656707747) (lf 100616656707747)) (lf 6376005711) (lf 2023651)) (node (node (lf 1302673) (lf 9150539922645040398388) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 7674638250666331865110) (lf 4228259887) (lf 4228259887)) (lf 1540282755513507910) (lf 3195179)) (node (node (lf 14429642899) (lf 9150666024534118629430) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 7969885246033140170794) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 140202699612367) (lf 3449251)) (node (node (lf 12819112095) (lf 1144046260975435860) (lf 12819112095) (lf 12819112095)) (lf 15369674949) (lf 1108016365720846502) (lf 9150620974244193681436))) (node (node (node (lf 10000343173) (lf 9150539918246993887276) (lf 10000343173) (lf 10000343173)) (node (lf 7046766631) (lf 7305631306099873546252) (lf 7046766631) (lf 7046766631)) (lf 1712209) (lf 16577650871)) (node (node (lf 5436088337) (lf 1053965470187388980) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 972859989864153110) (lf 1450033) (lf 1450033)) (lf 9076798002144061571222) (lf 3260743)) (node (node (lf 14563942537) (lf 1008923976758198358) (lf 14563942537) (lf 14563942537)) (node (lf 1532077) (lf 8781541988576371720240) (lf 1532077) (lf 1532077)) (lf 1585320401457315872) (lf 128654940471307)) (node (node (lf 10805813393) (lf 9150612004428334268512) (lf 10805813393) (lf 10805813393)) (lf 15503909063) (lf 131407411962059) (lf 8264952085320225423400))) (node (node (node (lf 1368199) (lf 8264961099116549947444) (lf 1368199) (lf 1368199)) (node (lf 10994466657705893576714) (lf 1071933684510949388) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 132505178579089) (lf 140204243140798)) (node (node (lf 1812127763) (lf 9150666023434607001652) (lf 1812127763) (lf 1812127763)) (node (lf 1080961228892078224) (lf 792721502327144480) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 15101272277) (lf 3539285)) (node (node (lf 120409073901723) (lf 1080990366889279590) (lf 120409073901723) (lf 120409073901723)) (node (lf 1144019320927797406) (lf 8191291221909447508030) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15369789603) (lf 1117015861950873696)) (node (node (lf 15235113123) (lf 9150666050922397696102) (lf 15235113123) (lf 15235113123)) (lf 118761216065672) (lf 140203907735783) (lf 1144014372184965160))) (node (node (node (lf 1155085) (lf 139650460450868) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 7969930269934786052116) (lf 26941055131685) (lf 26941055131685)) (lf 1744981) (lf 3260687)) (node (node (lf 12147925139) (lf 9150539923744552026166) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 7010510435711887654948) (lf 1499191) (lf 1499191)) (lf 999919527894007962) (lf 3539301)) (node (node (lf 10805813403) (lf 9150666036628746534988) (lf 10805813403) (lf 10805813403)) (node (lf 14161633475) (lf 8191327257303536304202) (lf 14161633475) (lf 14161633475)) (lf 125909249589412) (lf 9150395794262824747036)) (node (node (lf 125905692598437) (lf 96766955749396) (lf 125905692598437) (lf 125905692598437)) (lf 1679437) (lf 9372026984762097385646) (lf 8855401018067335692328)))) (node (node (node (node (lf 1335431) (lf 8412526040109193527340) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 6494001586253917896712) (lf 127005875298467) (lf 127005875298467)) (lf 6375989319) (lf 1859763)) (node (node (lf 1433735) (lf 8412679166894570913844) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 8781442895090918227990) (lf 7449468967) (lf 7449468967)) (lf 119311441748119) (lf 3211569)) (node (node (lf 100615985488019) (lf 1026932877709574220) (lf 100615985488019) (lf 100615985488019)) (node (lf 991287) (lf 7969930282029413957674) (lf 991287) (lf 991287)) (lf 9371954918371161194702) (lf 3187075)) (node (node (lf 14966579355) (lf 9150593984532266614870) (lf 14966579355) (lf 14966579355)) (lf 117111747289221) (lf 62129454243941) (lf 1144050655263916060))) (node (node (node (lf 11074117765) (lf 1144037462197927980) (lf 11074117765) (lf 11074117765)) (node (lf 7046832169) (lf 738667311682322444) (lf 7046832169) (lf 7046832169)) (lf 12396716465226540220432) (lf 206716307046488)) (node (node (lf 11879456909) (lf 8486529193584326639668) (lf 11879456909) (lf 11879456909)) (node (lf 7583703085) (lf 6125039693076896153626) (lf 7583703085) (lf 7583703085)) (lf 1777753) (lf 3391821)) (node (node (lf 118757323341960) (lf 136354073100408) (lf 118757323341960) (lf 118757323341960)) (node (lf 1417373) (lf 7969930285327948841008) (lf 1417373) (lf 1417373)) (lf 123710025179297) (lf 119858982346806)) (node (node (lf 1008894837821505680) (lf 9150666047623862812768) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14564253893) (lf 130857656139978) (lf 8855247895680004816936))) (node (node (node (lf 1188959098322862084) (lf 8855256909476329340980) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129204227498147) (lf 693635713455046676) (lf 129204227498147) (lf 129204227498147)) (lf 132506252353681) (lf 3350935)) (node (node (lf 14161191059) (lf 954865387798429750) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 8191210140623480274976) (lf 12550856883) (lf 12550856883)) (lf 16711885013) (lf 3318163)) (node (node (lf 981886983952629915) (lf 17047568570) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 401441) (lf 1071961172301643838) (lf 401441) (lf 401441)) (lf 15772442819) (lf 6715371533333206204444)) (node (node (lf 29140078370853) (lf 139654084771952) (lf 29140078370853) (lf 29140078370853)) (lf 120410416455883) (lf 140203907735727) (lf 1080966176425508904))) (node (node (node (lf 81000834017446539126980612) (lf 8412634130898297126964) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510458404) (lf 5903651740395191353366) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 186922681532436) (lf 3162391)) (node (node (lf 14295474325) (lf 128657491673142) (lf 14295474325) (lf 14295474325)) (node (lf 105015642841255) (lf 7969786163542802956324) (lf 105015642841255) (lf 105015642841255)) (lf 12913153249393488019486) (lf 3228009)) (node (node (lf 2214846491) (lf 1144031967324061780) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 8781623070961850581072) (lf 55531042021443) (lf 55531042021443)) (lf 57731273252903) (lf 9150404801462079504412)) (node (node (lf 125906229502117) (lf 96768029491236) (lf 125906229502117) (lf 125906229502117)) (lf 1495237412451287052) (lf 62129856913457) (lf 139652607836200)))) (node (node (node (node (lf 1597603) (lf 1053942379905990700) (lf 1597603) (lf 1597603)) (node (lf 8486322021408760414342) (lf 972852293282758664) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14966989007) (lf 16712130791)) (node (node (lf 1695919) (lf 1008926175378800692) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 7674737329858134196246) (lf 16040468655) (lf 16040468655)) (lf 119311441649815) (lf 3350935)) (node (node (lf 10805764245) (lf 139651668459596) (lf 10805764245) (lf 10805764245)) (node (lf 991273) (lf 7674701315354766327856) (lf 991273) (lf 991273)) (lf 9371954918370892693662) (lf 819740903148535836)) (node (node (lf 8191210140627843104918) (lf 1080992567791583318) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1630279) (lf 62129454243881) (lf 9150359772062875484200))) (node (node (node (lf 13221798021) (lf 139653681610796) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824393) (lf 792710507210866700) (lf 97318121824393) (lf 97318121824393)) (lf 132505178595533) (lf 16712122584)) (node (node (lf 14026940553) (lf 1144039661758087220) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849705) (lf 7969759136447480545306) (lf 132503030849705) (lf 132503030849705)) (lf 66526963769429) (lf 3211601)) (node (node (lf 10404098780955983101962) (lf 1117015865373425760) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015911309471) (lf 999895881279586352) (lf 105015911309471) (lf 105015911309471)) (lf 1013431976446263456) (lf 139650191646774)) (node (node (lf 11208532131) (lf 9150621013826612281444) (lf 11208532131) (lf 11208532131)) (lf 14564335813) (lf 1071985919098699946) (lf 7822239234749645635624))) (node (node (node (lf 11342585993) (lf 954865387664212020) (lf 11342585993) (lf 11342585993)) (node (lf 129205167055019) (lf 7969732111551181389844) (lf 129205167055019) (lf 129205167055019)) (lf 14295916739) (lf 3227913)) (node (node (lf 12013756563) (lf 128655344189494) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 7969903254934091546656) (lf 12550824083) (lf 12550824083)) (lf 122610245066955) (lf 3490145)) (node (node (lf 18143888236557) (lf 1144030867275546700) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 936857581124190278) (lf 5033746499) (lf 5033746499)) (lf 195720049893444) (lf 7822194192156302082076)) (node (node (lf 95119098552483) (lf 118756383326216) (lf 95119098552483) (lf 95119098552483)) (lf 129206509461699) (lf 140203773485263) (lf 9150503887250951602216))) (node (node (node (lf 112711552966797) (lf 1144026467618357300) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234469) (lf 7969714098252183502870) (lf 11611234469) (lf 11611234469)) (lf 118761551708308) (lf 3326231)) (node (node (lf 7822230220957683957892) (lf 1053967669344895030) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 855775195645329446) (lf 135802505322663) (lf 135802505322663)) (lf 123710025195679) (lf 3408241)) (node (node (lf 2080595991) (lf 9150593983432754987092) (lf 2080595991) (lf 2080595991)) (lf 14295802051) (lf 131407143526599) (lf 1116994972639232028)) (node (node (lf 8412526040113757855906) (lf 14496366680) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 114912724033677) (lf 1657386792662138928) (lf 9150611973642008690728))))) (node (node (node (node (node (lf 548875) (lf 1144040760464425000) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 5682263782215928414216) (lf 1368103) (lf 1368103)) (lf 114362968211596) (lf 132507124760752)) (node (node (lf 918828892453707908) (lf 8486457135990288580660) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1433647) (lf 7674611229068567592982) (lf 1433647) (lf 1433647)) (lf 52232775720983) (lf 3522845)) (node (node (lf 84023517546408279781031942) (lf 1080992565644099638) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220161174) (lf 7674701312056231444522) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 140202833862815) (lf 3375481)) (node (node (lf 6375858207) (lf 1117021364676395092) (lf 6375858207) (lf 6375858207)) (lf 14295867589) (lf 131407143297191) (lf 9150593952646429409308))) (node (node (node (lf 1409392645) (lf 1116994973712973868) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 6125012663782550487052) (lf 22542605918217) (lf 22542605918217)) (lf 14966972615) (lf 17114783927)) (node (node (lf 3288473609) (lf 139652607934516) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 7969930271034297679894) (lf 16040452263) (lf 16040452263)) (lf 135804653068439) (lf 3162439)) (node (node (lf 14563860617) (lf 1080980471284629588) (lf 14563860617) (lf 14563860617)) (node (lf 105015911211163) (lf 7674737344151785357360) (lf 105015911211163) (lf 105015911211163)) (lf 53332689952801) (lf 1008905281637974068)) (node (node (lf 10805829789) (lf 136355147104376) (lf 10805829789) (lf 10805829789)) (lf 15503777987) (lf 66528037642281) (lf 7822230227550390878248))) (node (node (node (lf 581639) (lf 7822239241346715402292) (lf 581639) (lf 581639)) (node (lf 96768366002312) (lf 7969930265536739541004) (lf 96768366002312) (lf 96768366002312)) (lf 14027432081) (lf 140203773386943)) (node (node (lf 1204243) (lf 1080992565509881908) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328744) (lf 972862188887408666) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 15101272279) (lf 3424597)) (node (node (lf 120409073885339) (lf 1117018064396681316) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200551833759) (lf 7969903271426765963326) (lf 140200551833759) (lf 140200551833759)) (lf 15504023779) (lf 1008923973335646294)) (node (node (lf 12013854883) (lf 1144046262049177700) (lf 12013854883) (lf 12013854883)) (lf 972891882010476680) (lf 140203907735787) (lf 1053942379637555240))) (node (node (node (lf 221195) (lf 128655344173108) (lf 221195) (lf 221195)) (node (lf 1053944578930204834) (lf 855765300040679444) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14698569923) (lf 3162383)) (node (node (lf 46732801187861) (lf 7896161326730020814902) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 972865487422292000) (lf 99517816152213) (lf 99517816152213)) (lf 122060489244826) (lf 3424613)) (node (node (lf 1279039888305586188) (lf 9150621000632472748108) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624729795) (lf 1071965570348154950) (lf 13624729795) (lf 13624729795)) (lf 15369781444) (lf 7822230220953321111580)) (node (node (lf 125906229436579) (lf 96766418878476) (lf 125906229436579) (lf 125906229436579)) (lf 1053962173398221003) (lf 9372026984762366017710) (lf 9150539916047970631720)))) (node (node (node (node (lf 1204357) (lf 1144046258022645800) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 7969687068957837836296) (lf 100617059377319) (lf 100617059377319)) (lf 7449747535) (lf 2023635)) (node (node (lf 1433745) (lf 1144030865664933940) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 7969786155846221561878) (lf 7449485359) (lf 7449485359)) (lf 1540282755513507862) (lf 3260715)) (node (node (lf 12282224791) (lf 1144050657008746550) (lf 12282224791) (lf 12282224791)) (node (lf 450613) (lf 891806191687614506) (lf 450613) (lf 450613)) (lf 140202699612319) (lf 3473785)) (node (node (lf 14966595743) (lf 1144050659022012500) (lf 14966595743) (lf 14966595743)) (lf 14295801989) (lf 1071983720075411622) (lf 1117021360918298652))) (node (node (node (lf 11074084997) (lf 1144030865128063020) (lf 11074084997) (lf 11074084997)) (node (lf 2751766537) (lf 7674566187574735667212) (lf 2751766537) (lf 2751766537)) (lf 62128917192783) (lf 9372063017957162926262)) (node (node (lf 5436219409) (lf 8855446060660679245876) (lf 5436219409) (lf 5436219409)) (node (lf 7583703087) (lf 8781623039076013375510) (lf 7583703087) (lf 7583703087)) (lf 9076770979996205891734) (lf 3293511)) (node (node (lf 87970997764232) (lf 1117010367815286870) (lf 87970997764232) (lf 87970997764232)) (node (lf 1532061) (lf 7674755358550294872112) (lf 1532061) (lf 1532061)) (lf 1585320401457250336) (lf 1116991672695062580)) (node (node (lf 15100813469) (lf 9150621011627589025888) (lf 15100813469) (lf 15100813469)) (lf 127008023044291) (lf 131407411962027) (lf 8412526037910170271784))) (node (node (node (lf 1630343) (lf 8412535051706494795828) (lf 1630343) (lf 1630343)) (node (lf 1342097980609806346) (lf 675621314945531924) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 16175079633) (lf 140203706269886)) (node (node (lf 10134659219) (lf 1144046258827952180) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 8781442900588476366880) (lf 12282405043) (lf 12282405043)) (lf 15101272277) (lf 3359063)) (node (node (lf 120409073868947) (lf 1117019163908309094) (lf 120409073868947) (lf 120409073868947)) (node (lf 516145) (lf 936853183077679166) (lf 516145) (lf 516145)) (lf 15772475619) (lf 139653010219104)) (node (node (lf 8338730055520019054755) (lf 1144046262183395430) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 118761216049288) (lf 132507192058063) (lf 1026922980896964648))) (node (node (node (lf 42334217805837) (lf 7896125296833490157620) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 936830093333495828) (lf 26941055131661) (lf 26941055131661)) (lf 48933972254741) (lf 3293455)) (node (node (lf 14295408787) (lf 8265105215404137693238) (lf 14295408787) (lf 14295408787)) (node (lf 4228309031) (lf 747687705076613156) (lf 4228309031) (lf 4228309031)) (lf 1826911) (lf 3359079)) (node (node (lf 88521223348365) (lf 1144050658485141580) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 972888577166475338) (lf 15235375299) (lf 15235375299)) (lf 15369535652) (lf 1144013271868014620)) (node (node (lf 99517145063557) (lf 91269531746326) (lf 99517145063557) (lf 99517145063557)) (lf 44535388921869) (lf 9372022478413690945710) (lf 9150548923247225389096)))) (node (node (node (node (lf 1597575) (lf 1053941280394346540) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 747672311913824264) (lf 127005875364007) (lf 127005875364007)) (lf 7449731143) (lf 1728691)) (node (node (lf 1695879) (lf 1053959972629168180) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 7674701301061115166742) (lf 11879702699) (lf 11879702699)) (lf 122610110881991) (lf 3424565)) (node (node (lf 118209782145171) (lf 128656552181836) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120623145) (lf 972870984980430890) (lf 8120623145) (lf 8120623145)) (lf 8265145767599913156766) (lf 3219847)) (node (node (lf 12819095703) (lf 1144037465016500310) (lf 12819095703) (lf 12819095703)) (lf 125907840311429) (lf 66527500755045) (lf 6641602578033813061672))) (node (node (node (lf 13221601413) (lf 9150611975841031946284) (lf 13221601413) (lf 13221601413)) (node (lf 7046766601) (lf 7969759128750899150860) (lf 7046766601) (lf 7046766601)) (lf 12396716473473078771728) (lf 16712122584)) (node (node (lf 14026940557) (lf 1053967669210677300) (lf 14026940557) (lf 14026940557)) (node (lf 7583703081) (lf 7010483408616565243930) (lf 7583703081) (lf 7583703081)) (lf 53332287348821) (lf 3440973)) (node (node (lf 118757994446984) (lf 17047437498) (lf 118757994446984) (lf 118757994446984)) (node (lf 102266662387868) (lf 936845486496284720) (lf 102266662387868) (lf 102266662387868)) (lf 123710025113761) (lf 1008906381149601846)) (node (node (lf 1335331) (lf 1144050659827318880) (lf 1335331) (lf 1335331)) (lf 13356277897) (lf 130857656139946) (lf 9150395800859894513704))) (node (node (node (lf 11342520453) (lf 9150404814656219037748) (lf 11342520453) (lf 11342520453)) (node (lf 129205167038635) (lf 6125039689778361270292) (lf 129205167038635) (lf 129205167038635)) (lf 8855446076609906966672) (lf 3482023)) (node (node (lf 10403111059) (lf 119859251167286) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 855771897110446112) (lf 12282388643) (lf 12282388643)) (lf 16711950553) (lf 3342687)) (node (node (lf 981886983952621714) (lf 1117024661466447984) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 175926021586976) (lf 1071964470836527172) (lf 175926021586976) (lf 175926021586976)) (lf 15772442787) (lf 8855193845887406506012)) (node (node (lf 55528357437477) (lf 139654621642872) (lf 55528357437477) (lf 55528357437477)) (lf 120410282221763) (lf 140203773485287) (lf 1116994973444538408))) (node (node (node (lf 112709673787525) (lf 8486421107193269551156) (lf 112709673787525) (lf 112709673787525)) (node (lf 1351106279510409228) (lf 7010456384819777716246) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1531272257522401300) (lf 3211543)) (node (node (lf 12147925125) (lf 1117012566570106934) (lf 12147925125) (lf 12147925125)) (node (lf 105015642841239) (lf 792723701350400036) (lf 105015642841239) (lf 105015642841239)) (lf 123710025195735) (lf 3309929)) (node (node (lf 2214846487) (lf 1117012568583372884) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 1071971067906293840) (lf 55531042086981) (lf 55531042086981)) (lf 1612349146718330950) (lf 954865386053599260)) (node (node (lf 125905692565637) (lf 114361021104176) (lf 125905692565637) (lf 125905692565637)) (lf 114912724082885) (lf 62129856716849) (lf 9150593959243499175976)))) (node (node (node (node (lf 873787397950718084) (lf 9150404810258172526636) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707362447494) (lf 6124985642184786214924) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 16040730831) (lf 16712130775)) (node (node (lf 927837191354318982) (lf 1026940573888315444) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452199) (lf 7969885235038023893014) (lf 11745452199) (lf 11745452199)) (lf 122609976631495) (lf 3408193)) (node (node (lf 10134659209) (lf 963886880972783700) (lf 10134659209) (lf 10134659209)) (node (lf 12819325099) (lf 7969849220534656024624) (lf 12819325099) (lf 12819325099)) (lf 9371950412022486253726) (lf 819747500218302504)) (node (node (lf 1318945) (lf 1117021364810612822) (lf 1318945) (lf 1318945)) (lf 12027664488512300269574) (lf 66527500754985) (lf 1144008874626744360))) (node (node (node (lf 7231862348606289805445) (lf 9150666019036560490540) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318121808009) (lf 8781442889593360089100) (lf 97318121808009) (lf 97318121808009)) (lf 15101206735) (lf 2040024)) (node (node (lf 11879587985) (lf 1053968768722321460) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833321) (lf 765696606027989018) (lf 132503030833321) (lf 132503030833321)) (lf 123709622509781) (lf 3244369)) (node (node (lf 10404098780955983101962) (lf 139653010636896) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200551866551) (lf 8781650074967428808752) (lf 140200551866551) (lf 140200551866551)) (lf 123709958062240) (lf 136351925198968)) (node (node (lf 11476967587) (lf 1144040764490956900) (lf 11476967587) (lf 11476967587)) (lf 14027366537) (lf 1957999) (lf 7896026211044618059816))) (node (node (node (lf 1187977) (lf 963872586918969396) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 7969759133148945661972) (lf 129205167022243) (lf 129205167022243)) (lf 14295916691) (lf 3178765)) (node (node (lf 14161240211) (lf 1116994974384062518) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 909815092638990368) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 122610245066907) (lf 3514795)) (node (node (lf 15944730714125) (lf 9150548943038434689100) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 8781587036667273412678) (lf 13356277955) (lf 13356277955)) (lf 195720049893412) (lf 8412490002516081475612)) (node (node (lf 99517145063587) (lf 9127657480) (lf 99517145063587) (lf 99517145063587)) (lf 129207314800843) (lf 140203773485231) (lf 1144026466813050920))) (node (node (node (lf 774704907479523460) (lf 7896161325630509187124) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 95119232770189) (lf 720658410730946582) (lf 95119232770189) (lf 95119232770189)) (lf 972894631594852500) (lf 3162395)) (node (node (lf 1237015) (lf 9150611981338590085174) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 972868785957175334) (lf 135802505322647) (lf 135802505322647)) (lf 123710025162959) (lf 3441009)) (node (node (lf 4228112411) (lf 1144037464882282580) (lf 4228112411) (lf 4228112411)) (lf 15369543875) (lf 131407143526567) (lf 139650460254236)) (node (node (lf 8412490009117514285188) (lf 5460866824533992112136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 114362968260804) (lf 1657386792259289136) (lf 1144039660952780840))))) (node (node (node (node (node (lf 548883) (lf 1080992564704575528) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 5903624711100845686792) (lf 56628540153895) (lf 56628540153895)) (lf 5436465227) (lf 132507124760752)) (node (node (lf 81605370723245044590002182) (lf 1053958873117524020) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 765694407004733462) (lf 3288719403) (lf 3288719403)) (lf 48934106488855) (lf 3244321)) (node (node (lf 10671546515) (lf 1117021362663129142) (lf 10671546515) (lf 10671546515)) (node (lf 1107986125593821334) (lf 7969849217236121141290) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 140202699612375) (lf 3408249)) (node (node (lf 10805829787) (lf 139653681938516) (lf 10805829787) (lf 10805829787)) (lf 15369609413) (lf 135805189808295) (lf 1144037461124186140))) (node (node (node (lf 4630683653) (lf 139650460385324) (lf 4630683653) (lf 4630683653)) (node (lf 3288670247) (lf 7305604284502109274124) (lf 3288670247) (lf 3288670247)) (lf 16040714439) (lf 16577781975)) (node (node (lf 5435957257) (lf 8412724202890844700724) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 936831192845123606) (lf 16040583343) (lf 16040583343)) (lf 9076798002144061571270) (lf 3211591)) (node (node (lf 10805747849) (lf 1117009268303659092) (lf 10805747849) (lf 10805747849)) (node (lf 855786745484361882) (lf 7969885249331675054128) (lf 855786745484361882) (lf 855786745484361882)) (lf 53332287299617) (lf 128654940471303)) (node (node (lf 123705863954589) (lf 17047568602) (lf 123705863954589) (lf 123705863954589)) (lf 14430101703) (lf 13282196226605860044900) (lf 7896017203845363302440))) (node (node (node (lf 1122439) (lf 7896026217641687826484) (lf 1122439) (lf 1122439)) (node (lf 96768365985928) (lf 8781587004781436207116) (lf 96768365985928) (lf 96768365985928)) (lf 132506252353741) (lf 140204243271902)) (node (node (lf 1543675923) (lf 1117021362528911412) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026328720) (lf 7674638256163890004000) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 16711885015) (lf 3473749)) (node (node (lf 102815008776339) (lf 139653279072356) (lf 102815008776339) (lf 102815008776339)) (node (lf 860289795624386718) (lf 909831585313407038) (lf 860289795624386718) (lf 860289795624386718)) (lf 15772459235) (lf 1026943869403299936)) (node (node (lf 15235080355) (lf 1144050660095754340) (lf 15235080355) (lf 15235080355)) (lf 114362498449544) (lf 132507192090831) (lf 8855256902879259574312))) (node (node (node (lf 352267) (lf 1080966177230815284) (lf 352267) (lf 352267)) (node (lf 1053944579064422562) (lf 891794097059708948) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14698569875) (lf 3211535)) (node (node (lf 10182981059645083369476) (lf 8265096208204882935862) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12148056213) (lf 8781623044573571514400) (lf 12148056213) (lf 12148056213)) (lf 122060489179290) (lf 3457381)) (node (node (lf 88521223397525) (lf 1117021364139524172) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 936859780147445834) (lf 14161600707) (lf 14161600707)) (lf 15369781412) (lf 8412526031313100505116)) (node (node (lf 99517413531813) (lf 114358605185036) (lf 99517413531813) (lf 99517413531813)) (lf 1053962173263995074) (lf 8855513644349823500462) (lf 1144030864859627560)))) (node (node (node (node (lf 1335429) (lf 1144050656069222440) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 6125057697579801018376) (lf 127005875314855) (lf 127005875314855)) (lf 5302214727) (lf 2023603)) (node (node (lf 1695889) (lf 981902378591240244) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 8191147084731138834454) (lf 4228243499) (lf 4228243499)) (lf 1540279456911376406) (lf 3326251)) (node (node (lf 14429708439) (lf 954875283671515212) (lf 14429708439) (lf 14429708439)) (node (lf 8120623157) (lf 7969903260431649685546) (lf 8120623157) (lf 8120623157)) (lf 140202699579599) (lf 3506553)) (node (node (lf 10671579287) (lf 8412724221582542372950) (lf 10671579287) (lf 10671579287)) (lf 15369543813) (lf 1108012517094375590) (lf 139653681479708))) (node (node (node (lf 13221568645) (lf 9150548925446248644652) (lf 13221568645) (lf 13221568645)) (node (lf 7046766629) (lf 720652913172807692) (lf 7046766629) (lf 7046766629)) (lf 62128917192781) (lf 2039929)) (node (node (lf 9731940489) (lf 9150593965840568942644) (lf 9731940489) (lf 9731940489)) (node (lf 3288703017) (lf 999881587628425238) (lf 3288703017) (lf 3288703017)) (lf 9076798002144061472918) (lf 3342663)) (node (node (lf 972865490509791368) (lf 125358956822628) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1482925) (lf 909823888732012592) (lf 1482925) (lf 1482925)) (lf 1585320401054597152) (lf 139650057429044)) (node (node (lf 123705863938193) (lf 1117021365481701472) (lf 123705863938193) (lf 123705863938193)) (lf 8486466157489704943750) (lf 131407411765419) (lf 8486313014205142695976))) (node (node (node (lf 1122313) (lf 8486322028001467220020) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 6125012668180596998164) (lf 129204361732267) (lf 129204361732267)) (lf 15101206673) (lf 1148553160883421374)) (node (node (lf 10403094675) (lf 1144050656874528820) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 7674701306558673305632) (lf 12148170915) (lf 12148170915)) (lf 16711885013) (lf 3408215)) (node (node (lf 837756402579759250) (lf 139653413290086) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 516129) (lf 972881980096708670) (lf 516129) (lf 516129)) (lf 15504007363) (lf 128658296594534)) (node (node (lf 1351717) (lf 1144050660229972070) (lf 1351717) (lf 1351717)) (lf 1663051) (lf 132507192058031) (lf 1035930180151722024))) (node (node (node (lf 80999653353768227677749252) (lf 981896881033019444) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 972858890352525332) (lf 24741897609229) (lf 24741897609229)) (lf 186922882998340) (lf 3326223)) (node (node (lf 10537312389) (lf 8855401025763917086774) (lf 10537312389) (lf 10537312389)) (node (lf 4228309015) (lf 7969759141945038684196) (lf 4228309015) (lf 4228309015)) (lf 53332690001999) (lf 3408231)) (node (node (lf 720662262378037388) (lf 8412679184486756958292) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 8781623067663315697738) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1892455) (lf 837769596718465052)) (node (node (lf 125906229469349) (lf 96767761055776) (lf 125906229469349) (lf 125906229469349)) (lf 44535388872717) (lf 1974385) (lf 1144031964371271720)))) (node (node (node (node (lf 1335443) (lf 9150395803058917769260) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 792708308187611144) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14027448523) (lf 135255098540210)) (node (node (lf 1433759) (lf 9150548929844295155764) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 7969849206241004863510) (lf 11879702695) (lf 11879702695)) (lf 135804653084887) (lf 3506485)) (node (node (lf 118209782210711) (lf 1080976073238118476) (lf 118209782210711) (lf 118209782210711)) (node (lf 434217) (lf 8781623050071129653290) (lf 434217) (lf 434217)) (lf 9371954918371161194654) (lf 3416479)) (node (node (lf 14966579351) (lf 9150611998930776129622) (lf 14966579351) (lf 14966579351)) (lf 125908377182341) (lf 57731273498665) (lf 837764099965550632))) (node (node (node (lf 11074183301) (lf 9150620983040286703660) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824421) (lf 765688909446594572) (lf 97318121824421) (lf 97318121824421)) (lf 14027448525) (lf 2040054)) (node (node (lf 10805715081) (lf 8855464075059188760628) (lf 10805715081) (lf 10805715081)) (node (lf 91882494582086001678942224) (lf 7305631313796454940698) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 66526426882133) (lf 3457357)) (node (node (lf 118757994430600) (lf 1026943872825852000) (lf 118757994430600) (lf 118757994430600)) (node (lf 1564735) (lf 972874283515314224) (lf 1564735) (lf 1564735)) (lf 123709622460577) (lf 1026920779659116598)) (node (node (lf 2617548835) (lf 1053968771943546980) (lf 2617548835) (lf 2617548835)) (lf 14564335815) (lf 130857655943338) (lf 1144013272673321000))) (node (node (node (lf 1122437) (lf 1144014372990271540) (lf 1122437) (lf 1122437)) (node (lf 102816082649251) (lf 7305631310497920057364) (lf 102816082649251) (lf 102816082649251)) (lf 14430150867) (lf 3514795)) (node (node (lf 12013723795) (lf 1008908583326974006) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 7969885240535582031904) (lf 12282388627) (lf 12282388627)) (lf 1843417) (lf 3408225)) (node (node (lf 1286173) (lf 139654621249656) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 909835983359918150) (lf 1597507) (lf 1597507)) (lf 8634112179769926238370) (lf 9150341751067296202780)) (node (node (lf 55528894308389) (lf 1144050660901060720) (lf 55528894308389) (lf 55528894308389)) (lf 129206375243971) (lf 131407411994831) (lf 139650460352552))) (node (node (node (lf 95118293082253) (lf 1053954475070947380) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 693636812966674454) (lf 97318390292645) (lf 97318390292645)) (lf 117112149942421) (lf 3227927)) (node (node (lf 14295408773) (lf 139652607950902) (lf 14295408773) (lf 14295408773)) (node (lf 100617327796375) (lf 972867686445547556) (lf 100617327796375) (lf 100617327796375)) (lf 123710025195727) (lf 3285391)) (node (node (lf 4228128799) (lf 8412724220483030745172) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021381) (lf 999917871512141912) (lf 55531042021381) (lf 55531042021381)) (lf 1612349146718330918) (lf 1026922980091658268)) (node (node (lf 125906229436549) (lf 118759067680816) (lf 125906229436549) (lf 125906229436549)) (lf 114912724082829) (lf 62129454063665) (lf 8486529186987256873000)))) (node (node (node (node (lf 872488965) (lf 119859251085356) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 7305577262904345001996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13893198023) (lf 16712130743)) (node (node (lf 1140957193) (lf 1035947773143072820) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 891795196571336726) (lf 12819226795) (lf 12819226795)) (lf 118211661586583) (lf 3506497)) (node (node (lf 14563860629) (lf 119860996030548) (lf 14563860629) (lf 14563860629)) (node (lf 12819325083) (lf 8191210149419573297200) (lf 12819325083) (lf 12819325083)) (lf 1843297) (lf 1008898684568207400)) (node (node (lf 2214846493) (lf 9150666042126304673878) (lf 2214846493) (lf 2214846493)) (lf 12027736546106338197510) (lf 66528037642341) (lf 6715425583125804515368))) (node (node (node (lf 73735) (lf 1144050656337657900) (lf 73735) (lf 73735)) (node (lf 792726454291169416) (lf 7674701295563557027852) (lf 792726454291169416) (lf 792726454291169416)) (lf 16174948559) (lf 140204310388959)) (node (node (lf 14027071633) (lf 8855473082258443518004) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833297) (lf 7969786158045244817434) (lf 132503030833297) (lf 132503030833297)) (lf 14564384981) (lf 3342673)) (node (node (lf 87421711769747) (lf 1035953271103864932) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200551866543) (lf 1071953475720249392) (lf 140200551866543) (lf 140200551866543)) (lf 123709957996704) (lf 1008922873824018516)) (node (node (lf 12013838499) (lf 1117021365750136932) (lf 12013838499) (lf 12013838499)) (lf 14564237449) (lf 62129856897071) (lf 8264961092519480180776))) (node (node (node (lf 11342585993) (lf 119859251150900) (lf 11342585993) (lf 11342585993)) (node (lf 837765199746654370) (lf 765693307493105684) (lf 837765199746654370) (lf 837765199746654370)) (lf 14698602707) (lf 3195149)) (node (node (lf 7748434236364146507923) (lf 139650460467254) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 7969930276531855818784) (lf 1482805) (lf 1482805)) (lf 122610245001371) (lf 3539297)) (node (node (lf 18143888187405) (lf 9150593979034708475980) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 972886378143219782) (lf 13624713411) (lf 13624713411)) (lf 195719848296484) (lf 9150359765465805717532)) (node (node (lf 125905424130211) (lf 81373255860236) (lf 125905424130211) (lf 125905424130211)) (lf 129207314768067) (lf 140203773452495) (lf 7896161319033439420456))) (node (node (node (lf 918820095555379332) (lf 981901279079596084) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879686309) (lf 6125057705276382412822) (lf 11879686309) (lf 11879686309)) (lf 117112082825364) (lf 3277083)) (node (node (lf 10256632915856606773254) (lf 1144039661892304950) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 7969786166841337839658) (lf 135801968320663) (lf 135801968320663)) (lf 140202833862871) (lf 3457393)) (node (node (lf 6375596059) (lf 9150611997831264501844) (lf 6375596059) (lf 6375596059)) (lf 117111747289283) (lf 127008828350631) (lf 9150503880653881835548)) (node (node (lf 8412526037914533249156) (lf 5682227753418909384712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 936861435992506508) (lf 132507191877809) (lf 1053968767917015080))))))
set_option maxRecDepth 524288 in
private def p23295 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x179a642c4cb0a71320e1d88478990309542da4c7f8a8e159a63ec5c50c0131ee0de826082c706840b14c798846179a62cc0b101392c7e00681f8951302fc62c4183830a060c5444a8f963e06045474c31831a02fc6184c7782be01ba63ac54d0b6531ce014807e98e3063c06a814e932313744c84c6f85de03fa636c4d70a8131ae30b8ba7003a152410044998232126409b4c69819e061c0b3814e98cf053c0a980dd09c506e613581b9056d18762aa861c8b0315ec2c0861698cb155c30b4c6385320b1a344c6250c8d0f061b483670c2d06de1e08130808717443234021836e0084344804298c310941d74c5f8092065404e43ef8c4613fc3254053803e0fbc029866100e131762ed864698b7151c2b2467d8b8a16da09ec67d0279310e0248c4298b314d40d94c5783320d1a62ac299033230ca629c1991741314625f845717a9171e2e3809c971b033408c467f832a012433f42fd88522e3217ac2fd05ea185a5d0c2a71741313e2a385b8971b191438947198a4e068a38bcba703f91c4e15385ea8e031c041a3470b86ba0eba381cba704011c06153864686b30d641cf46f988320eba379c6230c8d1bc61c385648ca3110c30442b7850e0adc12543098c8a0a9c1a5430186c60d8430b40c98c4613fc323407382ba032403942098602183c184413b81ea2e32039c28f0275018e205865080a3018c039403f807e0142021c043041104f6032813c873f01141cf406f80c601ba1cec04507390e8602283a0820b0104082410180820402081c041020503fe02080fe80e3018c03846e5885e0fc21e8c06907a11b4638586d08dbb1c2c37246b38e2e1aca340c7170d011a8e38186f28ccb1c4c33246a18d461a8234cc6a30d311a4635186908d0b1a8c34246db8dba1b6a364c6dd0d911bb638086f08d6f1c0435b46e78e021b9a36ac7190dd91a6e34d86d48d7f1a6c35f46d38da61be237ac6d30de92fae065804117d5085e0258216843f012c10f421b8096086a10cc04b04310876025821c8233012408c47bf80961efa33fc2a70e2918762a9801c898f131c126c61d0c6904ee033817d049a04ea1d7c04d075d093633f824c989b146428d8c4b88be13a2346c5c50c9919fe346867e8d631a6c3584c4988860ff233ec7130cf9311e00c8398988b033c00e4c4383120272620c01b073130fe08480de987b06ec0fe4c3b875612b261cc35b17ed30de15085ec986b135c2a14c33818230c620d809c985f11342a14c2d81720272615c4d70a7130a605a8082984f02d403e4c25852a027215fc2bf01392fc601a807e810f021c5f88100984702cc0258297013930862238608983f00cc0424c1d888a0272039c01f00e5306e150826698330edc09a466f8cde021a60bc03500f9199e2928b8e8ccb19940434021807e0894010805080a700fc0294023807e008c02946518a4a10d2004c009010e199c3284c15853617b2357c69b0d5d304e0de81f8971f021c21a8b8f0cc9304614d8600981f02cc1614c0d806e302e0dd81f89813022c16146618cb619825efc04b17bd092e033824a8def0a5c161468d8dee1a32331c6bf0d36198a5ffc0b305022ffa603c1c3053a099a32bc6570d912f7e14b8bde8e131c2c384466d8cda021a361c7170d85301610683029807083c1814bef81622fba5fcc19506911c5620e809c8d2710a428c468b815e2fe232dc7030cb50ade3458693056d197e38a865e980302d45ffc03300f92ff60ed824097f700d40404bf9805201f2329c6af010e194c33746698cd2021a5fbc087073e19a4354c7030d511a4e38a869297eb062c1a44bf3882e0272335c66b010d19de381867697e319dc38186688cd719ac33c80fe97df05b45f146738e2619ca5f6c19106912f9e14f83488d132f9c3444beb82f603fa5eec08b17b91a9638986a48ccf1c543334be985320d225f3c7130cb119c638a867097cb0a8c1834203853e098a0fdc1fb001e080a5f1c03100f92f8602582a317bf06ec10b46ff80960a8c0dd82188cab195437f4bdd811a0d225edc011003607e25ecc4250a712f5e2e5864897ab0e1423c41c5838a071c30b4bd3899e18d232bc6570e1d2f460888306979f114404e48138632204a5e6cba700392f2e36187170dad2f2622b84c1178f03cc23d4bc58896181a5e1c6830d8b1c2c3624bc18c3219225dfc61b0c6d2ef605e82c28d831b04366c7190d991a5638586949777005c00c85569773072c1508260976f0a7c12f4bb5853a09825d9c3d907f92ec6384870b0db12ebe0de827b04bd12be1b284ae975b107c1b283e897571aac33cc6f70cf12ea604a801c974f06fc0e08616974b10841f44ba38c02182414d8ba1885202725cfc0d308d12e76305861109552e6e0c685148c77186c31d4b99865624b25cbc089012206ca5cac4d50c7918e630c86389727025c0d94b91817a0b1a5c7c7130d712e3607581e100392e2e14d85ea895f107c1f044a9895e18342544b8983de15b228bc35f1711144e28b80990a252e261fa8b87882e0f825c2c1f703ca00725c1c1c304bd1b8e38b86e297031854306820f060d2dfe21e844f0139264606e815092f31844306858f0b120a9410b497192e225e425b899092e312e425d897096fb116c22e801c96f70acc2fe47bf83860a7410f47bd86260c6c3df84b90f791f1e189831b0f8d) (q (ReplayFast.packedGroup 6 0x25600a80949bdb118400e4d73822235ca6f5c313108937a618988489bcf069404e4de5841e163204ac09507d1378e19e86250c9d11ce2398de18d921ba26efc0990d11375e21182a11bad37761b6835f0ac9364614a8d909b57072c6d54ddb8c520c0a6ecc4230c01375e133801b07d13756231801c9ba716643194dd18c4e16226e7c3871a4937361c3856c9b9707ac2b34dc98626212a6dfc5451b7d371e0d081649b8b1b242394dc383d615b26e0c33b060936fe30d85889b7b118c30b4dbb8c32010a6dcc7ab063622ba474c30d11d136de18688f09b6b0c5c18c88089b670c6c3d64db18886101224cc499118d36be6b481348d3f12d407281a10d3e33526d6c0fd091936ae0de85669b53112c3044909861a24226d3c319061a23f26d2c319061a241a6d1c443070e0f1a6d0c31912ad367e18c89c29b3b0c644e3475186321d426cdc31b0f6536660c3809c9b2f1c1c3194d95854218126c9c131077e04b26c8c2a10c05363e1db858c9b1b18643254d8b819e03ea6c4c31310a1214e42983131195361e0d081609b0b12ec25a889690af0c4c42b4d71830e06ca24cc31b0f61039e0cb8498804f009c0734cf788be326263bc6131ae12a3e14c8cf68823009463b418383062a3a029c0a300a5018e055806287a310441e84c0b8472302a55bc193156d289e0598a26897b188c25e4d838b261572675c2a519d50c260cc8308998b02d46624a89831a2a22028c09f00a105560c981549323064c4c84bb98b5a2ee25c1c29d1705360604d83e2828b05142734d7f885235f6150809c9af705146ac4d7985a60c0a6bbc4bf08f135d62658cc89ae71324254446d852e0872073c46d01cd35c6193832b177135be0dd821a9adb18a418386130b1d35ae30a8306981700b46054bdf846e2f7a6b4cb8d026d359e21182a10b5e179a28cc4290332191428c4d658c46117c28384a69ac7141c6684d61806e03ea360c48f096e1b0249fc59f0b3224fa4dbc59f0b3226da247c4b7091d357e0598281058d35763148c738a8a1622164c23d01720b223ecc31b0fb100fe4c0837512c9007e00f803e82ab03740aa4ba1808e02bc5d0475d8a4e10d23adc0af18e51d663ac875d06ea1d6a6adc1bd03f9356622c84e49aaf064c6674d518c2e0c046a7c5510039339e25d8d06976b070c5da403f813e339c01f468986921a241a34ab78842137c28c4a2b8aa60f5c2d945e58376087a2f1c5e301361792513c279182d002603280cb02f600220b4c16900fd1a7e36186d70a5d1a6e234861689e71b6c34f422589e61a6c33d4151865a0542010c2250041282e3128d4e80071aac35486790cd2000c0804a078a8a159a2c8c6110c1612b22c6c5910c161632502ca05156e05745154a0582be05645134a0187b216ca4ffc6211aa127f64ff8a0713fa056c50249ff93fe28040ae8a0a93ff057c0ac89fe97972f2c23a4d558c3e352a6a9c4d90c793546026804b0b9616426a7c04b00920cf4169830a9a9b186431b4d4b8096012416683069a9301340258d478a8a163a2d8c5af0b6216226a2c6110c2a07326a1c011002a006c5be847c9a83175c2a685889a7f0d7c1f04d3d8c4a19220aac4dd02a934ee196807c98df06040638c6e9a730db430b4d37836214fa677c4c30a7233bc5bf4c83884616ac1b683e2897b13fc25e853908ae320c2534d3580920272699c04b013934c665f8706978701b45e14d2f8b9634b631086469a57115c694c62b0c2d1be61e486f90799133e2678bd4998f151c6278cc70b65349e1ec84029a4b15142b24d238a8e093c2da4d218c56129a68fc37d071e00725e1c165178611ca623c00d188d34762668cc09a3700d404246fd8dba1bf268cc061048d2bae1778aea97af18845eb4d1789aa18d268ac6c908dd344e03081329a23134423d4d0f80c204d2686c4bd19591b0636084709a171a643654d09803e00fa32bc65708e1341e31987071a0b1b8c2ae4d03853a070c10c4d01817a33fe11b86f699fb0a5c0dd8237043133ee0e481cb0c2d19b603382870cd93316662833300fd33e6060845486cf127c1b383ae99ef02f467ac18b013933ce05e8af9831a027250bc29504ee08c60de825e844f089c50b822915f1089e119822704622852678c3a3003933be024804d095133b6213864680e30fb40384ceb8b0a087a674c299068d339e330806e810f01040434ce580760072671c54f19c318a430b4cdf882a15c41cf4cdd831e035408c4cdb83220c9414f834699b30c945db42cb81660202162c2cb011a0b1266bccd719b21ed42d088b899b316942cf87ac99af232c3d985a3116d335625a847099a7187c31b4cd188be1392667c0cf029d33362a38c9299970e142404cc988b211e2663c2a1175d331605a80809987182c2b34cc188b211ea65fc6e30ab532f6265847a9977116423f4cb983de0ba265bc62b096132d61668ca2996718ac1824cb187161202657c061026d32b622b847a99570b341744ca987b213a229dc1ad0a75329e2658478994b0e442b54ca38c5604441824ca18a8e16ca64fc3d909c5327603083cc993715242b24c998c56044464bc4c9095532563158111098212aa649c38b0ac932462a5801c991f152c2a4801c991b11642714c8b8c1a138a15fc4470c010ae615c82be9913174c04e41a7835e069c04e4c87854e) (ReplayFast.packedGroup 6 0x185a6f3c0d70c2d06ae0d58de69c8339044674ed1832e0822048c04901220d241044e0988ce1392700c79f1c0238223cfc3190f3d3b3e21283ca9d9b0e8c1e54ecb8b2a167c45f4ec9906e07644604ec783b2075c3cd4ec586322142761c6290b153b0618c88cc9d7f135c6174ebd907a07644654e9580c2135c1e642759d2a09d268bc08f0a39187e30f8d169d770cfc2e986488893110461a4439889210e404e4eb9863222ea4b7c4b912dd3ade0798d109a9f153c6a74c49870a31224cac4b713293ad672a801c9d67082c758c061048532b625f8cac9d5f07740f6801c9d5b18a4107854f074a163a3ddc3130f753aae18c88a490af0c6442b4ea986322232753c8cf061a2432752c62b17a13a8e18c88a6909b0c4c18c884c9d430c644414e9f9c4e22ba71bc3191c6d37a618c8de89d3b01841e44e9b8b9634bc3018c550c01387e70f88789c17382c4514e998632220274bc2c108a218123ccc1d70f313a5634886ea9d270e144f14e918a160f4c2734e8f8a1e0e9c2544e8d8842145260ec43718393a2e00d84689d130f041d74e878aca00ec0fc4e85811e146a741ccf90182026c1634e8188c22e1273fc6210c9139f62308e029cf710841f24e7988c2185a5e5cbcb0a5139de18688f69ceb0acc2fd4e73871e15a2738c38707f939be21083e29cdb1744735c43f0c0139963138e649cd315142b44e678c5239961d5858e9cc70fc4730c6b70d8d33862a28ce09cbf07c42b6479f86260c6c3cf4e5d8836396e1e983fc9c9b108428d452596e22b942928b769c5301240238132969716942ce88be95a7023c28a4acf80b604b2291c5231696149c56945238a4614845674e0f85b20b6c00e4e01861a0c5c3e44dbb9c02100a6dac1f10ad135de04d8514988b1854306833d0609300e1af83e297a7115c6bb49e381e627062688480936318a410785450b1526963148c0292cf187c5e9483b8632389a3b8c38b1a491bd66a6890689a718442c544cf880a1a2c1e3416380da278a04ac163114202540b18e0f063226920b1c09502c611642728dbb1889058e04a81630656133c37a8d7b1c52232422c84e5027226c4269830d19a61dc2267c163099e0252269c83b1382076426986951b0d134e07084d319811a56341869505c5058e0b188c71192385c6c44163812a35ec7268e29065611642728139063226fc4b3878d135e20e40ec81631b6a1a0a72cc4d11981386e20b8e1a9c1f383c1f4836b06be134c23c44cf88b2133a72bc2970c05395631485510c2d394e01880b300f91e9e18d87a69ca301841e3479983b21e626dac6950dba0b8c6da855e82c701b40b14e4f8a96077c2b34e4d812a37e622c8df89c97152c0f185669c7f0c3440e4dbb888e3212622cdbb07c6006c00a8011099a31126ddc417190936d61b880e108fd35463148d509b4b116401d803708fd0fce0ec882a840f0b4c193409587e6369471f8e171a5e0fcc04a8db51b1a36ec19f834107ca0274195844b040e0c344794db587e6269471f8e171c41345668a86e8893336d424c4e49863222d2723c375197d38be1078e2e8f0b0cb43c247f1862e1fc2722c0610795390e18d87a89c830c6c3db4e3f87e6269a6d2cddd1c1e0fa237ac6191b1a36ec32383e319060dac27283230c2d1ab637a86ac88eb11d43744c6b82960d0427288158c1a192a1f9c3f31b8a0cac635881492130c643b9481592120fcc19588151c2e35346d248159c2e34bc1e9872910a238fc6c6833f068202742258207917a214440a88b50c120b040fd87b108da07542cb820715d938fe18988c69c7b0b0430448a9897622a2648c56d0ace0e546484c119822182260ac601182a1822635c32d18d538ee314830698d70e1c22184050aca1a2c3098da3009a31aa71cc68b079931ae1c384050aca15b4308860b006631aa484c8c90632242466989d4930f117c4b4c62b022212aa47dc4470a7d23a6223853891c31854193481b85820aec04e478f88861802362c45f094d1ad630c864687e71e3c71483f31c2e23a4714888707e71e3c1968e1707e638b4186877087e71e3c70b832b07e6039435a86c5061a38e440d46c5861a238235ac30d11f518e630c8d1687e734bc1e78877102a22d445e837500da0fcc35a86dd0d8a156c2ca88c70c7212cc237478f930e0cb43c78e2906562324072883b12d2270471cc1d906ea1a5c1714d3986d634e24c7c4b70976263a714cddd1c5138de18988109c6b11343004e33865a1dfa718c423013938be3148d789c5b0cb43b44e2b8c1a13926c8cd9104c138a61f18e0f882e37626f5cdeb1c1e222a6f5c3191bd5389e18688f89c4b16543194e0d882e14e26dccdb906323832703ce070ed5388e19b82ab06a911d636484749c430c646c44e1f861a238a70ec3170fb51e8e18d87a29c3737741f14dfd882e37f270ccd1f0ac93716233814d09c91a5e6e286969c2f0cf470ac6250c95384e1b2841f07c538461e1802f0795383e18688ea9c1b0c5c3fa4e0b861a23d2704c7b506222152703c3170ead291e5238a3d0bee292a702c3f5082e11e422d845907d1380e31186169c030fa420b84049bff03b461f4dfd884618126fdc52b17632ec43194c4588f211ec1af8c449bf313445ea4df7862e202a6fac31b0f4937ce18b880e9be300440ff4def862623ea482c3131209))) (q (ReplayFast.packedGroup 6 0xd3456a4a1d869e2d0a032c06700ca2af24e5c23903760be415182168cdf05dc055866e9377178c2f384290c9526e629c80bf0a7920064008a1e8b43168450e480194ae056c52845a1949e056c52a459b8b42166a3fcc15f02ba2ae22cdc59b0ff6202c2c988028fef1fec3da81d90f35074e0e981d5117116862d088010ff216643fb48018b2a167c40045a18b3a168c2d289b88b3716844e1859b137516862cb85a113953d6615385e89eaf151c7828c329eab33ec12f4f5383220c946334f5199f62eda53ac17714e93d3e06c81189e9b105c6014f4b8326053a7a2c563141529fe1768a7e8e3300b42b281fe853b02ac38c427997fe09e40e641c383860a7410b4f0f883e0d941d7474b8e9613a4272856906be39ba2bcc5990af139862ca85789c4b13e42724e0d854a08726b6c4f71c1a138a421c3130632210a6aac111026931062e58588971300ec6208200941700ec10049ed889a32123a8c1ef140d1d361668f0f1de90d8e0f78e4f1712159c1748363007203ac00e474b8c221394274836d1cdd1d2631186470a0e1d1e21083e08e8b15342c5473f854a0902358c46309591a3e01d8ef6894f12d43728e6108dd1066480830d11810f466188419094d0a460c380bf17e5092e0c3814e800302b4148840700ca000435883d080031a3c337800104951ce611c81bb042d103e207835b0739098e131825f039616ca39ac5471b951cbe2a385b48e5b171430147238b8a16d238fc72d0e461c7c18c830d0e72282c39e472d9a9a1c7a391c7230e421c7c1898d4d0e591c8e38f8a0b0e451c96204866a8e3f1cbc6a987508d8316bc1f1401380261d144f687350c56352c7a740138d821c94009874913da3d12360c0130e920134025874d0e7e1cd2009c74700261cd46aa871f0096011c36082428e8f354c3a58d550e3e012c02385950e8e35b439281ef048535b600987350e9b354c187874a8027354c3a58d550e3e024c044804b008e09141218013058e079c7a540138096355438f8047048609140058013057a35b41008d4b0c4a1d326b6cd531aaa1c7c0f78f4c93db354c189874a8d83073c3608d530e96355438f82f1061e1c940f787470aba1b8437386d50e1a15e42438e248e7f01246b646c19aa61d2c7a58f510d8204a47a946c18d823d4425989ed1aa61d2c6aa871f00960124023812d01c203e439f84710d921c3c12183130c660b9439a8573060e18a43a446c19aa61d2c3608f4b1ea70124023812d06622e5a360cd530e96038418c872501f21b0439f4f518092011c09a81331e9e03c45cb4f4f9aa63d363a58f4b86321c924f6c04b009227b232bc6570c653d262e28ca09e8f18a478d861306153d1639a86291a95355618d831706221d2c3928d550e693d0e2c28e409e8307fc19781fc80f701ec2014dd78b5e375a5d0c1991741104605084108cd7010433540038082000a79fc02d17993cf61d584c907953b1615e81e7048d35a630c8647054e36322f0c6210bc21922479ce9b17ad1f162b28e4f1a3d1bd631c890706320c6c76288510f8a135c479841d0dea11340308f3d026a18843118d69012e179a79ec061089e04d409b867f01d60fbc325850502313b1606486f506361f1426b80611b5e04d428281950c9923ce37a8c348e2b02fc38a46f58dea3cf4479864b0316191c153834706523b12479c4f911e53cf630c8f3b920e3ce618c88510652236a79bc2b306a932262e88c889e6b0a6c6794f3389f214fa798c1a10a5536d60308111099204ca6a4c2d705aa18a46a485451d5a347c6da8edc9b7b3b746de4f2f82120c1a796c11112d325a430a8cb29e5708e41834f298c1a183c06f4f27815e02026e4c54907061592144c289163a0d4c568483b90763722792c209046e159c791c6130c160c12790c20b03993c7e2c186169e3b06641a44f1b8c52163a78cc54b0acd3c5e1698ea49cf318ac73c4f1581e606b4266853d02de055423d4e1d9c3a21e2789c7f111453c460fc8f0f83763a92671c2cd19c53c3627a8cd09e170e0c22d847e95e7170c2da4aef95de2bfc51c826f15e52bbe577826b04e228d2577ca3104da2bba784c41b0a353c1e0a18e089df7026c77d4f05852a0a6c2da4f038a8e281c2e18a170b693c0614a825e9dcb151c2b38ee500761592604c09718113bfe5ee8efd85320b0a77dc08f05853be60de82649d0f184c0df8e86963f005c58f4ef786be0072080c0c702013a061b583e09a5334a46de8e809a2f022c68b4ef582223a946598ef385460862726ce4d09d13bc615385ec9ddf151c65085b9037a3b9a694c2cd1a511f2e18d83130f9537f623381431bfa39bc2744dfd89c613941f18143175105060a084e487cb37f41f24eed8c523b7430b4eeb862e1fb26fac3191be93ba6183849781b2185a248c491092e2e9a6dec62b1b791e5618c87949dcf16e42e4825e9dcb151c2dc8c130acd3b8e16782d100393b7616a8edc8123012c04980909dc3065c09a4edf811a023c2f64edd85ae0072720c2a504311e9e18c87a697f30c1c5fc83028f430c6418d87a097f30a7c5fc4df39c820c646f9413f827e03a40d2816e9db718ac23182d70c2d3b66086812e833706940cd4ed78222082276ac61506050a261a6834f15910086144802094271f9418b888a844f089c11a82330456284a769c0d101a6) (q (ReplayFast.packedGroup 6 0x3d0e12e8d1f18b53c7e25b8d0e9b3b0cc4314861b1075343e1ba846e99eb066428d4b0187b216e2578c07d011a02d45d9826088170ff4613840284e3184c3058302830b102c0c2866481530a9c67a400581520012137c271160209bc57a427184e209b45784ceb853617fc16345e38bc617ac21185b899cb18a41824c2d8376280a249c49307952eae61e832f03fd0a360e28218800f0d6c7cd4005851a19a2001c40902ea121c0018005000d0e76211839c800705d4243800286b310241ac45878a8e15aa298c5310a29036e06d80dd0b0d2c2631f86168b0f15fc2c38616820b04145d5840e957f0b5c06a82f9155d2aee2be8f1e955f0cac5da83268ccf191c30585b282f305e43334a61941a0f1a1cec29b1419000e001839c94bb03f40984a5b8cf61abc1d0448989120e822c2c585146b109c1d74a3183020a3a510c0bd1885286602582f70c2e0c0406c8b7d08d10e7e1ad839e8ccf102c3334a1589d21472506c04718590a3e033828f0cd1280e1808ce492d3060432945a98b520e7a47fc1bb1e811ab605685f7086916a635685a887d310841f44759821a0c12369c3f51e99170606c8eec897f08e461e43ed8da617021dbc5ef059106d604e8c890086106c30341178582182405d8246803f16141528427003e045c1d78f0f00360da410f85b9068a17b208bc01f022e0d1419d81b508be24d2110c059079906d600f811703320bec0ca8c96831f367445d4117803e1614152821d032a062c087c4c91a1d01ce0da821c803f3f1403982a50b0a3f141b28f0f084e37fc2f685ab031e007c087800f043e045c1668cb2821f0a942c28fc506ca3c3c2138dff0bda16ac0c7801f0652012c110821d0992043c0308135031a061c6688934856f0c4c47f422186ca3b8c7e1418f8096159c2b2838f04421792039c5851e1e314425f8457095e332428483b509ca061c0c78134803f007c0258fc506ca161478782a5043a045c7a1800f0371007e2c28fc51e1e007c0cb818d092a14242578651047604d200fcfc5084e16141528f0f003e12cc03986090ca20ee45578a15036b17941234073896616147e28f0f00e6045c4b4407384763f1421384b30b0a0a94787804b19d6003c00b810f026a01cc0d580fa803f3f141b28585054a3c3c00f84af0886194411d84c900960f341c481b5043e088608b81b99dba32ca0dac01700e603ec08781a5026901ce0878132803f3f142138585054a3c3c6ff85ed0116117c64f8141003e0af430483b7142a33ac2f2800f00fe0a0a00fc5851f8a3c3c22f8141084e0a946ff85ed193e088404585ef01060fb430483b707720ec450a8ceb0bca003c00b81b515de03ec087812f030e06e400f8a35140628e47dc8a30803f007c5848abb02ba1d6200fc01f141a01cc50c401f813e007c15b815d157d285608b8a098c5612aa0dcca5d1412296c5308a21013e06e21f6c5851f8a3c3c22f8427054a37fc2f68c9f06ca17fc67e823b1f8e33ac00783ed14293f1e22f81170c56325a7e2c585084e3f141d783690b723f142c282a5084e0ebc00d821f0bda189432581930a1a081c4984fc58b0a0a942138dff0bda16e430981c7043e3f0e08b8cb287db006c0e38567073108d605183ed080e08d40374fc1884e3d0c2c2801b075d1d76204875c9f4b019c7d24fbf8a06010a7dec3190f592bb601d8398942b108c1e383cd07c6132452b83ae941f00e407d474586321eba331c109026510ce0c980de846b198c21940878b861d12003c0870006001c1ce422f845e2bb411a8a0e845f08b41178a149f7706a429e4e879d0e07ea7dcc0a503713ede1ec85b69f6b036c0a7465d9e0a0c7e2e48602827b0c7c5ee40cb819604f432e4fb3969a0d3c5704fa78a8a172c3108fa70b113ec61d885649f5f0e2c2b64fad88861002620c6110c1a31027d5c42f0a5d30be25b84708997132c6174fa987162f4a7d3cd25076218027d2c28f0cd53e8e10782449f4333547cfc6c31f3b1b5c7984a2982ba28a2502c35b17ed200650288008347028c1f6843282b7056c0d14bf7808a028c5fb4f9b8d520e7a7ccc6af0cdd3d7e310854d1ebd3e5e2218387080a15b45ff86509f2b03b408584c102653e4e00c84651e9713a47a584e28e27141c379466188461c4a028c66100a13e367c6888a9f2308142bb4f8f9d9622cc2cc88b69dd70c647754f8d86ea21e27c5c0c702053e2615e865097e30fec5f84f87843e08fa7c2c18102013e0e0d485010a791e0e07287829f03143c021445388a63dc27bfc5d30c053df615d820d04893dee76a86009ef311443044f778b9e180a7bac31711713dce2278f718362150a7b7c629061538362a685b495971804565860288db383423686029edb15342ea85b49ed7066428a43e986d6136c1f44f699da600727b3c42b16f53d9619e8e2e9ec7116423d8d5789d2355c2714f61997e365a7afc5d50b113d7601880849eb707cc5034f359a920c0a793c39108f136f66de801c9dab10a479a414587b205126ffc6230a22192a6a8c6210baa162a64acedd1aa12abe22f8e8082ff05ec0bf8aae95e71164169814d1bfd2b5622b862b022212b2565c6b518aa2f02014c0291e4d2af622b8c94957310a47ac4a578a9a2bca52ac0cf01a61392528c44707f928962e18c7482bf057c0ac8a24949f183476a4a1f9596) (ReplayFast.packedGroup 6 0xa5c11d44bf805a12fa395c0c119d51ca63228ab88e4f15346a8470983823d12352c4c115a91a0614c8bf482db05b474f46738c463e0232dc0b517e119660238f3e8bf70b5c7744009808200222dfc00d1bf915e64ff8e9a8aeb1434635422585aa3952080c225020114ae2d985b9084e35f20b4cde91c1502c6058816889e3137c746448b806e2f320adc0a102b510b614b8cf28437086c10c82eb050a19aa1aac4df17490ab615085af18f506163068d6a82731104738410b86ea12ec7b040c38046231446481390c463e040618d53118e1ca447988bd0b2a167445a87b10f8a397c231810b192e14445e78ba28273354c463813909da1c2424c88c90186008c4628d53118e1ca447988bd0b2a134445a8cb101da1f1209ccd53118e008c46288c901861ca469788bd06262144312864b0c8e0d1464484511ff5030e4648d53118e04e444a8a51115612e40618dfb09da0c4c42886250c96354c4638d89067a219209cc4c91aa6231c464831310a2261c45040e381e6013e2688cb08047122c432867313e22944455848b1aa6231c09c8887097618cc3868655009e22f4149865710ca1c3c36d86730e0e1b0c237852f065a1da40718431085a14ac393872b030a1324091812b112a13c4334865b00462764189866a85270ab42df85fa830b10ac1b886330e221a8438686ed1ffa0f144ed839b004615e42ba8659052617d40c28354809f354c463848b14a222ac09c888709762194319870f0db619cc38386c308de14bc2b7804f13e227ec09589dc8ce7294445581a11c59122e6a988c70bde3e6c2d287b1119221941898f6510a104e646485ef1aa6231c09c8f9b0b3e1dc445a4139827222542608c511142141c6b28e13191904e66a988c714a222ac25c86330e0e1c3c34086db02721da4339887709162192339ca511156354c46384b90c661c1c340870f0db604e47498768827329444558d53118e12e40d08f310a5e13b421788a11ab221dc22c8139070a11fc0708d86891f10ac2fe448b9aa6231c52888ab097218cc38786db085e14a445084ed1af50d667ef85931bc23f1a053c50b0085013e053804f117a10ac1b88a511156008c78f90190cb2225446386a50ce612e41ac901b09a2221c80e88c5085e21dc80990030e0a195c366848f0916031c278831301fd407639488f31191406e1b8842b009e0f3280cc4d907993c7e26483ab07891c26443889514a222ac25d862f0e5212641898851018614ac36b86d90d861c243688c2f08de18cc246848b01c20dc407e839b00c204b41e380bf20323df4221843f10ee027478f818b116a3c8c2b25019918a3e6c2cf8629041e351c45a40c394a222ac0d090190ed101de02e8077018540661968864a02f13446645015879a1c2c1e55003a0062312809cdd30c66400c45e501188b23ada807c0f7071a11f2806cc8f0ac93d3e10981cc971b3d3c5c6847a94a32944464500b86f611e2804c4d7026d401e2668bc694a3294427c88a0a00b07ac6e650038b3e373c45a4ff999921b4c6464a519192135c7fc85390a7a26e4394841d14a21ad44634a518e5226e429e853914a2107620e80a89ff336343258ff9118d40061f780a9019129467fc864691f723ec22381a903623224323864d0c0e189414c834711f6111c195809514a2100401a80b11a753ffe26284a89ffb018424c4ff98c4a36225d1c6091ff22e8a7fdc59d0c120b043d84ff9858212627fbc4591b4a1c5a429c853061a0c644854ea790ae3a9a7fac62709593fce28684e709c60644306864e8b77027428585db09ce138c633860d0c22378c3278cdb0b75306e2ea8c7481af035c16e428385060cac60d4ff18a8e1bc27f7c5b90b660a842f54f7b9ef618227f6c25d03993fae182830705460a327f4c2a3043d34a61668d289fcf0c5c3cd49878a0e261a788c11117b638c476e8f1099ef141c67b4fe58a0e117c64f4fe3960218446544fe184e2162a7efc4b51a1d08ae30e85b8844708ac1114d218c260b5c16a8e1895e3151c58085871a4e06f4019827d15e133c631085030bbe191a504ca091a4204546784fdd8162020a13bc277005a08f450b8329182508ee11d82188e031c043254fdb895e2e1c1e24fd9832a0a8c1a34fd7831606cc04683469fab159c2cd4ded81a637b275ac2cd19c63ad27e9c3a30c56115c1c683b51dba3e5475281c500393a7e058807f806201fa61dc46708ca2e125e8cee30c2d0eb6313820f17a23b5c0888f170c2a184c25584ad17ba10940cc83ad013a3bb414c80551c6208fa515c4c9187528462e2883b8c461922117c83b1d3d08ae115822e844708bc11482231421099600d825f04ca0a845154fd187b219f27e7c5c507b2199a7e6c55516013f2e00b800d03f909d613a855c8ad3323c2b44fc9885e17e27bfc5c50c91397e15d8f7e8f8b1f147278c8f1a3e397a6e0c10d05a637022e3c5c90b8d3f1e1ba855a9ce715147394fc58b861e3a7e1c2cd01ea0ba27c1c2cd194613141948f83069138c601b802d026533be1668ea495f30ca45ee4a3b97ba317a51bc3ef068a13fc6774a3380960a94718426f88422be2135c26f147628cc1358a369f7f11042024b3b8be217d459d4e8d83263a327dcc60d0c2a0c1237ec5930bf21bf42ad44539f7e114c04e4f9b917a16644624f4d809630b23a5cc7f0e95)))) (q (q (ReplayFast.packedGroup 6 0x35743978d810431019617583bf076a08e40dd802d008e019411d8d0304323bcc720809b1e820df41c3872f1a3e0f8c06280b716ca2ca45868b43081a02b4078c1811f4902de05b810301fe121c0c08b4e816f1024020867b0cee1abc0578487081e2c44597807f168d02be0208b37162a2d3c03fc0ad1461019603283bf008e15bc10a80af081203c433d86af00fe104c1d0848715ca2ddc05b826e81e319d42be82eb00020efc11c802d0376011c5f58f4101e23e2c243813b158903c609d8a52815f19d42be82150ade0bac0328001077e0ed411c802d0376011c56c8b5f14ce02dc7a0837d070e040409d8ac102b605ec5f5867b0d7e1abc5ab84070b72031c5af804701e21214057415b88460f845ee8aba81e3031c5af80470b722d5c07880af96c610a40ad818d18b202bc0518a4082b72e843948a410bde068a09dc37d1a3e03747764101870e0df431480fd0b622f7468f8eed16ae0c1406e840718a62b040bf8b63090a03c62908100815f01fc5868b4316ae101c7d2407f881203c2032c3bf0002067452e400184720ef40dd802d024e1e1c00082d700ca287c7798fb280cb000406780c5003219e417f81750f0e0bac1df83b5047206ec016804701fe19dc343806516be2b04293829d02b6055c520868b015e01fc09d838703fd019606281750156033c16b8239005a06ec2048a1f1a06019410d4001808e06ec11c802d00020b92078c3a1073e121c5b640018f0e00b411c804703761a3c33c82ff02ea049c1df83b5077a183c31482fb156a340c10c8e41012e0a1468f801d187a07fc1ab8269065603c46678fb30e4a00041a886aa80032d945868b5700022b02392c72516510bfe3c38679069e08e401681bb008e0bfc54c8ef305f60bcc5018a1f81a603ac67081fe85ff011c06682f705fe30b23c3c67904720efc1da83bd0376070c5ef821717c2047414282a5143e2ac45538a9f15321e1c5488a87081a02ac2fa804502ee019c5c74a1f943e2ca41a88b42943f1aac1a88725966a000c59b46ab969a000c5a746798472049c33c8bdf17c2287a33cc3bf0472049c57283b515b2047453e8487077a2b84204802d0376011c33c823b1de6287a33cc2eb0ade18a41d086ab0cf2040c06282e59406347c17281fe8ceb2bac338c23903760a2e0168baa820b121c0824027980e2d4c013834f15d1009e60582df097e340409080b7024e2cfc558812b14e20ca414582ef03022de40638c6f170619d458c867100ce009c5aa83bd070e0ed45fd8b7516ca292c0518724980f12fc11c81bb17c23bcc575cd5d0a8a0ed42b24ab599fa04746724a7981a635822ecc5470bb23fba20ec64b0a7a107429c497192e226cc4cf84b5131129d6105823e94e7155412985b482e705cc0bd817503022ad20b9ca7302e605f453c4a7394ea29ca0a8c151064d2afe5c1820306052aee025801d0432085c2338ce08def108c7208d3f08ce2aea360c6010c06030437b45b188461b021f3c1c31a0618a476e85b1180e0f9c55f8a49829a258623380de864706441918fb49067154c2aa888685e30bc457547879556149c553452594921494419878700da258270fc5210a491ede1788a988057011c0158f6883af1edc0ea81d710313866074816e9c17117c2554dfd913212dc4464dc387ba370a5b9cb730be62cca6fbc9cf13ae164c4e34dc389ee139a6d9c6491daa192a6d0c067050e19a26cfc4470c1210040598c168d2b1a540b24d8984aa1cba23ac37508ea3f1a6c3c60f0c26162a60bc401182e0ff26bec061041e090c13f82449af7135c2268ebf1ef614e26b5c4231a7d359612985551e41358e31284f90c95354602d823e9a6f094c0e64ca59e4e18446524d2b8416090a685c33319d70cac3bd4ccb89a2332a566cacd0656131c675893285070af40f58c7f0c060ccc0f58dc30c12392c1414ceb863233aa64bc42f0bf9034626481110262355464b8061002e118c06884891de9342622b8cad09821a94443835d08f133ae566832f0656217a087c111021d32de76e801d0aaa34aa32dc0e50f250a0e32d82829963062c3804b9d87561a92254c4a9173a3ec207dc019002203ea64bc1110262355401580fa8bb3176463a4c959c963862635cfb9054606125f2cedd17c91dbe420876f01ca234a484c86b0efa0394494476192121d825f8c1db03d200725f2c62b17ca06e204fc09f1a112b8e4eb842f12d92b36199832b098e2ae41978da110d52ae62838d630c46192c1b68ab8958f2b3456385f315c52b362fb85f115992f7630982d71c312f3e1ec8400918b0c646d948739bee232a3d1cf750ff51c4e18c87a28af7229c0d087668aaf0c64439436d8c56117c28387131ac6192c4628343068a138c2118c7106da320c2d5814f196e005c2bd85571f2e179a5e6c45f1ae206cc28484e49747110c60a4ad588be141c6b1862318e212aa3bfc0e50efd2ae60c8870094a3210c70f4a2b9906138a512cbdd036523ce18b87d4918f342c17148c588be141c6b186230c96380c0c88fb4917b367c45b48b58b8a1c4a455c50f19d922565128a350b65221e07680f70039189e0848c9482b705cc0ad441d817e1072244c6271455104e2098488800702ac001475d81561d7243bc3d51f2516fe00b85be8af315e45eb485189a2403a3d8c44f1a6d1da617c8fd88477) (q (ReplayFast.packedGroup 6 0xed4003837d1a3e3b7405581f90afa0ccc0158064815b12dc25d87e881570cc40758065860a04c462985390083062c0d94007837635745d54003837608e414583b5004e0efc0dd8239008e25e47fa8217054a0a1404d809717c22f7c0e1856f000200b42ac8563070e347c05b8589018a188403280a1000601042f88007024e3ca40588067151a2c7457f8a3903020bbc0518fa480cf0d345a08067168901a65508a9d00cf0d6c11985a8808b019c0348b0e808302845a88aad162e2d845b78b3903020104033839f015a194a001c3b5016e02842b185890c421cbc6df838b070e0df42ac83bd0c0a0efc7fa856f00060114063875b0196147c06a80dd16622c8c0558a3c81bb17dc35686bd0d46169c25b898a81ab17c4318890b0622202a065c0a10c0a146c4b885f70be22cc40c18a47165601a450240c781d216fc794851d0a7625c40b58ac6808b18843028ff50ade01142df851d0a7625c406385f70be2148459e40c79b3a264a022c0a10c0a1d6c02285f70be22cc45918a4701572cac549806906b606045fb40458c62267a001c3b5016e02842b185890c421cbc6df838b070e0df42ac83bd0c0a0efc7fa856f033a000c293897118da14742df80ab0089028620480a0815702ac21a86bd0d721a8c2d384b70e861e043a0819f0cc90286206840716b101163f5831111dd001e0038ae715b62b445648ad714f61034034839f015a01144b44007814210340038aa1152e2a74034839f008a3e62003c40d015601040ba8007164e2c2c1f6866c800f05d402080ab018e2c745a28b07000e3682063c0410196031c58740cb82ea01040558067051e05e433786a90d7e0e7c21a8b6b0a3e146a050c0ab16a22ab458b8b6116de05dc0208067081230e2037cac70bee17c40018b3880cb009c03180eb01a9018e0328f28800717dc2f88a9300062caa013c001077e0ed411c83bd037600b402381211396018c013806f03862f7c10b8d6f12f2025c04d82a50c0a23fc2b1838b016e37442c482890c4201fc28d8971158e18c41a78523136901fe50a8c6c80df3d040848d1e804f18ec6698d6e804b06740b98b49154a2b0c0128a45004e01fa012c15901420094065806f06a209a467f8b3280ff0d4459940658376011c11c802d00fe07fc2b1806501aa334c09d82191c82348c24c40d584720efc6b7863b1c0101fe19780658376011c00084bf1a3e03741c38029181600b41be8ee300c60efc11c83bd00ba33fc032813119a60cc40c38d710c120ca40a9853909f235b45c18abb09be176403f8233015e18c45898a4504da1e5a057c80b05661e6a03fcb3300e318c44ea406580ba33fc0dd8047000212fc68f80dd018a0e1c0148c0b005a0df42b18063077e0ed411c83bd0386085c5f08d6f01360a945e880b70c42019458d8a8b16662c94596818105de0412032c2330f3a0d3451f826d1609001654d8a8515162a54554804519be019c0bb84150d520012031c239037600b4023807080030ef4032800100c62a9a038c0d51a3e2eaa031c3bd02422b844e5834f1699009e1408cfe800319c401382a50e7206ec11c8e410afa15bc2c18063015e0ed4000806500fe1024016804706fa0e1c07e8bdd1a3e3b6c55d813b143229345518a9114ee0e7c05686a70cbe01c4511827d005101c6012815d00e103f61be8027054a1ce40dd82391c8215f403180af076a019403f802d008e2f7468f85c11a3e0df4720857d0ade0a94204804515462a445438edb157604ec034839f015a0a1c53b86a90cd205c40bf817d085214743228a98804f018c03283bf04720ef401681bb008e181401386751a063d04669856307161cbc68f8edb02122aac5488ab10bea27444cd84b71305009e03180af076a0efc000806504720ef40dd802d008e070c10b8be11ade25e40468097013618ec2f08e0106520cc419784bf004e01f460b85631a3e374407e812115222a1c511826d104d03f623d86050262150c06a8c4d0a4a25c43de8b3b1c3e26d2063c0691f320e7a057c239037600b405780c70386085c04d8bab016f0d7c05b40c786be08e40dd802d0cea340c10c809b1e8202de1c3872f07c502be1af802d008e06ec77b8239054a1ce476e86f7070e19c2031c239037600b40238cfd17be0a5c7a0867506fa0e1c0ad802d047201940318bdf000206ec7a080b919fe09a467e86750afa0a0414b83b7008e02bc0908a4d14462a8c09d802514ee057411a40af94b228bc56e813b004a1fe411a406397be08e4000802d03763d041c3837d017233fc1348cfd0cea15bc1408277076a0efc032807f081202ac05785ef0b9a295c2e583e3016e1d7421a806315562ddc28f8111021a146a05bc6bd0d761aa432f839f14d2104452140af852e0b2203fca9f0242272c50e8ad880cb00041df83b504720ef40dd804701fa01940e18bdf042e2f846b78979054a3fd403f8b5b14ce2d945948b0d1686031c20680ad03020bbc7d2407f8c0a15bc02080b7081202bc07f848707421aa40808a5f14c601fc53241019f163e145a98b210bea18ec4cf83150fd503fe5378c6f169d02be204867b0cee1abc0578487074102de5368b71169a2dd42438f85082a296a032c001077e0ed411c83bd005a06ec02382eb00ca29b45b88b5b090e3e2c7a0867b06fa0e1c357840f16ce3bdc5ee83e70dee) (ReplayFast.packedGroup 6 0x3fe14f80fe8cd314147dd466788fe0ba210dc21b01fd19964dd86488cbf3dc404e441d883a191a329c0f9195518ee0468b928a1f143c04e45e18a0a192a1fdc3430bc1069630c841d0d69055609b8133034a0462065c20b0039005678a900701e613340d684810a8614f401a83fb02aa0052041c0b30105002e00580ca804b002c0124631801635fa313c00b1b3101fe005807e80cb002c032400580160012022c00b008902de00580b6883b002c20e40038016000a034c00b00d1018e00580628c3b002c41945f7801634222fac00b196d122e005848a8be7002c6d9442d801610b22f8c00b17e1176600588868b8f002c6bd45c180162f922dfc00b0c4d14ae005852a8b77002c64a45b1801640022d5c00b1e2116a600588fa8b4f002c7bd45838016206a115c00b045515c60058fd28adf002c7a14569801615a229dc00b1a41149e0058c3a84df002c1374525801637b2291c00b1a9d14860058a08875b002c1d6451f80162f4225fc00b1d69114e0058452890f002c2e3448580162fca23fc00b14051186005868e8153002c05441b9801606e20dac00b036910e60058eec886b002c647441580162b2a209c00b1ead104600587148523002c148436380160d8a1e8c00b07a1103e0058c88881b002c3e241ab801606aa204c00b1ded101e0058d2887e3002c77143ed801610e21f3c00b1db90efe0058c1c876f002c75743a18016383a1cfc00b19210e560058d1e86d7002c612435b801633ca1abc00b151d0ae600582b886a3002c62c41a78016069a1a7c00b18610d360058c52864b002c62a431580162e1204ec00b01390bfe0058b7e803b002c00e42fd80162df217dc4ed1f390bc6305864685db154c73e42e585a60cf465142c989f2327a081c00b0b8a0f647e88103056a3fcc12782b9178a16ea15ac5c507b23f4450082630c160a7c7bf41038016026c047809902050abe2e2868d0c8e1834305862509ca336c391429d8b8a13e409d81770d1a1834312872319b63892147cc6709cd0a2e7238d968513073c143c0e119550a163078613059e09de7bf8bb70e4509b6107872684370a7c131821b1ea103fe33e80ff0e4508ee21583f08473002c2e286010e5a199c2d98c550c163dfa11ac0171d1508ce7af84af1835086e3068e810146317210bc00b0a8e0f642dc825d042e01141ca8c5a842f0f642a385b903ff0c8465441e7801632a40a68c9f07b20c9411585b718a6112c0d1c0750801067e0428d1b0066161a0c1c00b0e2a1cac4f741819e0a02cc163417f82fa0c94654417d87b22c042db854d05f9051664f81450c2205ea090c0e5024105ee1ec8b011ea6139a0bcc62302b505de27c86110c16138c2d5813a82eb057430b417389da36b20b8c31901850576005861c82b7002c27c841d027505660d88f32827713e432341219f3e11c2082c00b03ba3abc2a9806482070f742dd4101867e177432440ff8aa61d1a049c5d51a59024627c853c8113141c255404d86fe11e2025c2131d8501261788a7f1501011e0f78c7e802b33140b740138b7a39d2005c0ff06260c64048872100160cc438d400b812203fc18983190e42040c398831b0e3a024c044804d0096012402380150016055c39d81010966135c0098b97034204b407084710d921b0c38786d70c663cc429784ed08561ccc1218245078e07bc0f383990e6e0b1c2ca89ff1f9e1d3a080c0ff0626024418c87210636040438e410389a203e471441019c52012c02382e7048502460488d4b0e3d0246312809106521c7a07fcd530e3e0ca439e40fd85de0bb454140f18f6e2bea06eca010c22327a06dc5930ab503562d985b905423d52065ced308ee122a063c54b0376159a062c3451bfd02de3118ebb107618043018647068230ca058c33d1efd02ae2b28f408147136c2108e8080ff18ac25685910c2a000a038c2af056a20f2012cb7d08fd000e73c8dbc8003000411c802d004a000c11c81bb005a011c6b78109201a3d02012c001047206ec0168071004a349403f40a18c52019a038c001047206ec0168d6f1de601c4791856500ff0cbc61e40719e461c62034c88708f9019e166830480cb185c022c4670089018e24484611ba90116232801c805700ac47e831b0f8100ae18983110ff5009e013831106361dca013c75306261d5a012c02d03fe151438c400786d6338a002c3a501b60072001cd2511fd000600083bf076a08e41de802d0376011c0138003047635bc68182191de6390430282eb19a6026c142859b016e0df41c38d1f1dba03140028127060a18940318f29014202c400385f10bee291c5818a931646028c078400781420314302859b0ab2001c0228025005606041a6866b014628e2015c0a116a22c745a0857100cd00965568a9d151a15c403440078c0a166c3978070800b06ec02380010472000c6b78cd3077a390411d86050b36347c062802d06fa3b742b18ef30432026c76d8d03071602dc142809705d6009c02e83bf076a001c0b9802b00ca018c4b08005004a25c4636806f8c921472012cadf004a29aa002cac716e601bc03f835b020a001203fcb690be62cb2037cb250be62d72032c59b0e5e03ac24c402b9db6334c1de8605077e0ed40378d931da6034c312807f12e20a22003c0cf0261000e0018671008e06ec11c83bd077e01740138629005a))) (q (ReplayFast.packedGroup 6 0x172e2ca803d0b960c6419488c289d7011427545cb8b2a00f44a745898632230a2bfcf0f07f915f607c86a906f6350a2a7c03d0afa0ca42a7457d8afa0c6c3e6457d807a16542d187ce8a9f153c33a859d1f79153e2ca85a30e89147600d801103f906de0db812c8a27356421083b887cb098c2db43b988b2355a1d2c7990f51018e0458e84807b1d04314805f00c600f416680f909a20cbc65583291f9615e43ab847b090211fc7a6804b0e9e0c0c0c285cf14750c2e1a283430f89015e22c8616807b018c3a0805f173a015c3e08199007a172c3c3403d83320c2c2bc803c8617134418587c50c0a18a43a7858b06ae283430885510a9e0f3442885bf0bb204ba185c629042a1d5c2c5405780c6134402f8741173a2f5c18583e50b9a173c28e819707723d1c02b82130afa0bf41d2875c87cb2f5c3db821504260e94300403d842a084c1d2860509a218a401e43a589a211343e28513032611642748cc91982214407684088617018c268805f0e822e7418583e5074a04341dc8e1107863d1c1bd82130afa1a4a1d2c05f0e82018c5ce830b07ca17342e784d1013a01741e583cd074a3f041dc838d149e16fa1f2c5c30b9e134422185ff0f8a3fe41f2810d07723d1c109857d00ae0bf4360869280af134402b838d07910ee61d28fc11ede185442883e68617017c300806309a218a42bf805f0e82018c2c4810d0616084c26883a50772176409945898616134431487670c0a00f601e857f8eae162201ec213042a0e941d4857f0bb20ae46118a0d0d2607ec1c6803c861718a42c58d870c220c2c42881090a451d9e3e282150f6d1d761e18e1106f610e2360c37b06dd1a4e17e843880c71d0402f80630eba1a4c3b381990d82172c1a187d28d831d9c0cc86c10f0f17343c346c18ece06643ef86c10e9d1f7e71a851a8ecf0b343148bd700ce0c0c0cb82150a3a173436046938eba017c0318767042a1a4c0cc87df0b96173428e47df80be1d9c10a875d0d2606643e9c7c50c011a4e3b382150eba017c031862917ae1a4c2e685c30a3a19ac4a9469380be39ac02f86010eba017c0318bd70ece085428e818d032e18a479186930b111d9e3ae805f00c61d3c3e981990ece172c3c3c5cf0a391d9e3c387668fa7017c3a7875d00c62f5c3db85cf1da2147628d851d013a135c0d8853c8f6f18a47f0478780be1d3c3ae8063089a11443c38bd70f6d1d7602f80630e8218a469787c10fc21d7410a87df0d8217343e98af906720c6c3eb47d380ce043404e805d0fa51d7602f87e10f8234bc30085cf0eb91f863e0805f0e8234bc226843f08a21fa43f083390d82170c4a947bd8f7a32aa3f4c2cd0c52019c181810d042a1f123f0c331059a18a418386bf032a19fc0d98d8f0b16163429183b901ea04da3efcfc10d811f4e08482cd078e0f2c7a6811f19551f1621f845101391f0602f87410c5e34bc6f947bd800204b203bc1ab013a0ae403b47b78e821e6e3178df28f2f25bc4bb47538fbe12e43f046938772306228cc10d0411018e31483ab022213242808d7309121644231845f0ea6310478d85190d26084c65a818d00c6015c76c83c901de283a3c3ccf503321e061a1809c8ecf180402f433986720cec04e475d859a18a41818307032a0ca41a44325864a18021bfc75b08f611e41bf85d88eb7116c17e85d9072612023abc5510c22153c2ec847a8ea7184424e85888d830cbc3604743835204d2337c44711d2169c337474180be1d043a1474f8b9a0ea42c6474386323ab402f8629041e021c35f806104860edc46446bd88b21af23a0c5cb17ae0d0c74b86af1a5e2f5c0cc809c8e7b044426480610cf61aa433e83a300fd1ce61d5862b022213242448d730b22117c7dc85190b11017e02f85950b3e1ce418c8ecb0652252a39cc05f0b46167c31787390632335c19487d28e7704dc64e847709150166107805904851ce602f859f0c52083c35f8ead00c2090c1db8ec10e6f09b47b2873386322192394c729098604440308d55036206a4399820d04123c5c5f482448e67130c17f809d0e630e9c722472987de0d0c51b4725836202a2390c4c300c206b46aa471d89fe1072280c11109120eac3088d731e36140427e8215013a0bfc02e8f3c8d53018433e867b0d521c7400e471f80c21afc121847f003a0f041e4471d81d6344a38dc3fb19e2197e26b866905fe197a29ec5430a7a13ec17f471986f6176238acd170f611bde314829905363f8235fc2d71e5d1af66d287028cf30c64449405f80be19e418c8329116d1aee18c876680bf017c33c46a38c762e4202fc05f06521a8a35cc045097d1a8e317831919ad017e19485990cea38bc19e8eb880b31abc756820f0c52016402f83e706060c1c1a18c5e8cf3250c2d287cd0cf23ab410786290d561a8a357c3a90bbe3792354c0610cf61aa2356c6290b161ab478d4679928619e44db46ad875217a2355c2cd00c219ec18386a98cfa042400e46a7863222da33cc9430b4a1f344a180610d4619e449f46a38632218a347c20f1ccd1096212809c8d0f039446384708cfb082c0ee82428cf707b47e146798c5215341078ead0bf60edc12146778e4e2e0c7b64675863222ca338c4f51c1519be22385428cdb0f7c2d945d781f2347220fc5d71a82107c63a466b85a6065c0c98aaf0615086e2e2821b1efd) (q (ReplayFast.packedGroup 6 0x127c249449b8aca0f341e38611093620f232cc117013916260888ffe86bb0d0c2e98d3c83df0e2c653856d08b6117406340cf871601842688806809719641ae80cf0b3200f432c804b18fe07bc2c440cf807a19640258c7f03de033c76046598cb21ab42cc89c88d5b033c4e943b58ace03ac21a435d807a012c2a38c5b0c52083c6a3835d0bf60ed2347c565081a04247914663808a138a32cc04b019e00f4314820f1362351c2138f59009600f4314820f1e6917b6315854718fe316c1ff8dcb1c9e0d86063846108fe0d8416980d48b3b158c1e645818a8a1a3a1daca07018f393c0f8801c81430bf4069404b818e012c01e88c303ee079406780a109ae0cc416688b3100a03ac0848d9306521d7409981a91e520ef40a9853909be331c3de85a50b3a2732063c04b007a15142b381f703ca18a4050856509ae22cc1da80eb0cc5012e18d80cf0f9a1db405084d7007a34941be803b07ce151431480cf009619642dd404b9a4a0df401d83e71b9e151431481f9018e012c2f686ad1a8e0c0c77283b10b021c941f084db18d91ab6314821300961ab4153830283e704740c240a1807a1df43b881e503e600b40508805101a22ca3e6c3190f5f1ebc2cc87b28b0b00dc074888683e7033c2c287cd0ee21ffc01e81f3058a089a3ffc03d0f9a1dc40fb80a103ca1ffc4598c5b101b0cc40f288c6900f326c37c47ff819e02843de4771819e02843b887fe8f7b1ef440348058fc215923ffc0a1019e20342cc88048f9b161406780a1007a18bc3cd82cd1faa0ba4661854b060e03341ca856c8f7b16643ff47878ada00f22c2c0a10efa06ec01e8585072a04243cd8329066203ac3e64585814216143bec03d0ada00f4050838f0fc2159c01e45858376086404b85848ee316942ce8319117d161601e85650a92182c2c2879a8ea7023404d8454814300f43b385450c5202841da8566815b02b43a940a1807a1d9c1c7837d07ce033c31480a10ee21e6c35f83148ee318a46a385450b160ea463f8f591bb5028601e80a11eb61e6a050c629007a15143b3838f06fa084c00e81091da61db40fc85850142062c3de476d940e00f23b3cd2500790bde17b81328bdb151431480c70096109c6a34585862a0cc408480eb0652019c512812c842b15b411e83c6819f171c06740d38bb232f2067c03d042a103408480cf007a14ec10a840d00321dc41c58bd309a2034a1ffc5471db5033e067803d042a103429d8061021203a47be812d065a2fd47dc80df028624d2069c5650ada1be43058f2a819f085401e8061019e0af40f58246819f033c01e853b042a10340068e4f01a6151c00187cf0212018400c85ed0ece181412285851c8a04a41ff8a491d550ffe2f68215007a034c0ce8c5b06e21f3c1ff89091d52209c48d8bc30ef917b610a8061007a1034084812d01c2034c62d83710f9e0ffc7548319103222c443d876d03422f0a067c03d042a1034069854718b61f3c0308109087e1fa41dd80cf1da604d45448e2b1d55034e01e8215081a04243e7806111d20ffc3c385ed01a604b22f6c7670bd9034e00c80cf01a623fc38584e9134d23fe7be88ff1e4a18223c3c03d0a760854206878700c23df463d81090f8a24740998135019e062c1938952923b00f410a80611efa1f141dd85650c1637044a94787807a08540308f7d081a0424474856d0ace31fc1238f2305821d9c3c3812d077623fc19c8601085229544d348ff8692026460a48e9807a085438fc40d001a393c29d8d250c52083c6a383b30e3d085601e821511d21e6a47dcd031c8216d2477c08f20290a5613082951b2923a619888c303ee07943f08565072a231e08480eb06521f32461c5671f861f82459c395110f10d42b24865822a1e6241ec53b1fd520ce10c8e411cad1fe62b68f1907291f061c584d10f811f366c987cd0c761fe22f6c5ed0c09206e086833b04111fe66c98bf504111fa622883bd077604dc099863b18851f863cc81090869085601e8545042a34941be8a070c521e6c18a80eb065204246c98bf500cd1f7e48e84b91241085631485cf042a162a1dac3b50002351a3e9c97d097225ca32cc109060e0004769813287ff0ffc32c840c892b2eb424a8f068cb31bc42a4860b088637341c38061193a368c35f84c9046e161430243ff8de215243058611070e110c6e683ff079a000435f865887ff1bc46e68dcf0f321324378854b0a92110c6e783870212049400e8da300663c3c1ff4131826204cc02d8d708f9f0b341b1470b9cde02522f6c63b1dbe1c2c2f647cd8432000431d812c8f8337242b286110a9601a23ccc6130f311ede21a847f0ac91e66305875c873f0c542a48406870315b41c0839e8ecf1d9c7924787848e04d43b3c2c100811d761838305018e3bca3abc44b087602723a7c08f0e1702640d945e18c4a0d142f04015865a0052014cd1b00520f322e5c44d09ae391464e8bd90e15133e78784ce80bf16f469e403d80be172c01e83190e32250419480c28e8b160c6d4809c8d831b0469e47418c4a031433985830c12397c22881b48a9f2eec76d403d8b96189402f854f00c23df401e833d1b8234f43e28e3d081d00f601e805f0b2a252438cc6250b8a3dfc360c30b0c011aa620d86008ceb134466087191991172e33a85cb06320ca445d46758b96251a2e6cde10abd) (ReplayFast.packedGroup 6 0x143a37bc441194e0ff41f48c8484a30bf41288d4487a3026c1e844c38c46130a335c2970ded0cee19d866a8647183c19147f985322e423f4c623115510663ae84188a270b3477a43b987720f8c04c8ccf0a250c8e30a83231c491f8618087d380720e623e7c61508ba116c1db82e88f73047411f46ab8f7218a41078ead0d551f3633e801c8f730ca43dc47c39962192a3dcc31311b51ede17e8cbc8ef3208c4f4877900da24522d2c94b0b2a250a040c1710f6e16642d287b90626001439e80810f851ef631080648e3b1c74074840c8e63132421b87308f33135c22087988e3b01840d69008859727142ca89cc85030a0416544c389861c723a8c01907c502060b887b90ea202042d283290fa102060b887b90ea2020400287c68f731edc2cf87bc8f6f020400289048f5f07c473947ab8c42056a3d2c7ab09761e923ccc387193909863cc826111cd1e6625d84b911c91e1e42584bb10891d9e18c88c88eb3039461746f389761b0625b88908d1f06847d5460587de321c06445a1826e033409a41b79ac206da2b9c1e903b612522a5c3850809128e1c680370901125617e84d108f6134480585d88927065c0ca864a8867144437942b7914e12ec4414261896e23b2119c7d3097626520a3c14b09d102060a38081000a01847628e20842b06a4636414781020cbc119413f812a139a039c073048902a62e8860481030adc040813f01521a3c2e5413f856e02040548e6d089a1a3c3cc84d72029020615b87671cda1a3c0a38261081a397c006821506c60274040813e86c70b047bc4215888637341c386511ce208f410a83cd092a3c3a130c6c1028f0adc3b38e6d06c610cc2068e4f1cbe09841cf82db0682051c19344338eb20d8e3b38433081a0d8c19a4433800a1a3c3b382b708da39b47cb862f004e1e7c24987870946152c17481f703ca02144598019075e10cc02e8f79017a04b463888010ae6057e2d0815f14522aca219c54b094610cc7eb8efd0c12180c33f81b68a9703d407587f90953079445944338f0e39b425486090c06103c219837d0fd203ac18a87f8886715942b686110c16152c0fb87b70c96041c07584328a830c4c3dc44a998120b0c20781b318221924305856507760ef46d744a38c461324254808b08a201747bc80bd094512a62a08efd0c12180c33f8309095115066ff840f1075128e1e58701094604d2054c44d09fe19cc06484c307de26e405485408ecf1d9c19487ae8f7b00146f747af8d1e00144a485951bdd1e5e4c787968f3318246088c091419168e00285a28f0f184c16782d1072a15923bec4c91d991dc636983c88ecf1a3c3b3476d9dbe3a5a3b3c0050ecd133e2218c51070a133c62445a38c5e168a3b3c84d0b2a1d761898319109d1d6600283290f3d124e18d84928b4700ac00285950b46124a356c8a91109163616d8a48856f1ab4317868f000a3a9c2c68595056e1cf6206836385a20d8a2c6c3131205055607984d11d6e11740aa44d38b1a384c271860d09a51b0619882328d5b00143e5468f8af205c419489528b7703e472c45859c62080224dc7c50c0900a6614802889270c4c3e1441f8c16107a191c4f90646192a1b0c5230b1508ce002879e809706ec10c403d812e35da002c04b007a0014249854718fe316c6e58e4f03e2151c312836105ae019430b801902120c146228bb70e5e313c2ed823286c3151c1b04493800a00f43e78170883f184427c8a2b0275044e0898304880f28d4630864685f30d143ac42f3841e15142fd8ead018d02e63978c4f000f176c1f04005807a012c3128005059a001c05c82f30c2e07dc0f288b301b21d72179c1f70ac6201205cc005007a230c003c005059a012c312803d19c202e460d8c7f18b6107c003852704670e1c1f040b9807a0014166804b19c2281c29380b9067a24c205cc03d000a0b340258ce1140e07dc0f28625093622ca002c0b9092600f4347804b080e16ec19e85850e6615142b28e4b0c4a306c7af872708c2001417c82f31da6373c4b082328d1f02e424985850b7607e40dd804b0e4e05c22ddc0b90926161401e803b1a49101e20380b90925126e06c8304880f16143b3803b007a15141be84390936101c2dd449b809616143b3803b007a0df41f38625163e126a2c2c0b90eda124e18c8492893f197c281841c880f03647dc40b98172012c312803d1f4e0d7436085d10b0a0b34744840703ca07dc41987b7093e0d141858609141a0f1c2b185fa893f3e9c31286c10ba23a241ae864b0eba127c0cb8d350f8a29847bc458580961c643178498893f18942b1853b0c2e3e9c3ae80d909373d341814407807a15b42b3838f007a012c7d387e0817300f47d480b90e7a012c203803d093e02e2203c0b90e82012a1cfc5831ef2027205cc319007a161405c849309360e7c4328406893700f43c3838f093604542e0c4350acd126e2c2803d0f32159a249cb4b0f5d02e62c2804b0c4a00f4062867306ba14ec3e2809d0c1202e4249803d00960d742c280c50f8a1824339809d0172189424d45858096189401e854507563b6c6a38213072a39a400084c90791127e08880611b6a132409a8e8f093e0e3c1be81b90b820d5c0d58d19141e158c76d449f899204447478061026a36d439483cd017e11546e6868f0b0a0d140d94493871e1d7408a84351c06))))) (q (q (q (ReplayFast.packedGroup 6 0xd9433642418e560902336ce510e5634622fdcb83176e3c043dc82088b4b05743bb860d1aae0f7c1ee801d0416073412c85a5041204740868583047d16965f68f1d09c915f600e83df045514c60ae866d003910ce098871904ed098e65586251efe17141ae8329059a19ec07c80eb11220db45c18f5104c6006c752855308d109de13b8131107a237c2e284330ce6160c396427784ee04c441e832907b7237c2e2860103ba0f6c29885a5059215f430588ff102a1c8a2d2c5c5088e10ec2d287230c163dfc7b586468b4b08c45db80970a2a1a32298c1dd066214c41ef88fe8a63171430083b701d60abc5448cae87b7171430082f10f1e0b242be860b11fe1c8c1ed8231012e14c45db864c8afb0b245c388da85e317143008e970e5a08e472f8485142e1434178872284ef04c446f883d0b8a0ca413b800f002e006c2aa88910b662e0c12c85530f1e1d1c1f08ddf0c99154e15783dd0a1a160c6a8809c84ef0ca446f85c504ee0ba407a80eb11220a1e780872c84ef183c3098276826316940988287096615f2098c5a502621aac10786290a9a17ec16683031c76065413685531d5a0eda2a9c2cd060632ac1948be90aa504c619487df0262254a29ec09d035214f23efc32902621f7c49848d185fe0f0a3e7c2cd01d61f3c17448218c4a0d0c60247df8b4a0cc40988287096623544c387de82630ca4098423382ba000a098c233026224d2119c5a502620a1c259823305ce077433d83311042230e0ee804511860eda410c1090f9e04cc30580010bc60824153829f0b6908ce2d28131122e0cc433d8287059a32ac075815d0eee18347a583df003a082c0e682590466018448282c7047d1dde032820b17f20732098c2870b4a19ec098877703ba0b9c31284b3059a0db43e7c1090d7e000409947778cf618941668cab01d61ddc677820b06d91dde312866782ba0db430b801b173d154e3dc830686db057400e8d390b6616e42ee825e826319ec198862509660b340bb836d05120774082804501d604240988c3e8513018433d82cd195603ac0ae80650036082c11f818111ce023c06083af078a2f3c1cc4287865216941448287039e001423840258f9e009430b8bbb0ccd054e31282fd004a11fc0848c3f060a0d140a944719a0e24ba143c5bb050d0a262d28653050f0cc41948289126a0a242d280050c661c1c143894712522344145891a85131694144820f0e4e1aaa144c5530b4a00146cb86e30d8624bc2ae828908e1154e2d2867b0aa605de0bb88d48aa7154c2d28775800a1a3e6cb8287800a1b8c4a0855d1246073c14386568aa7169421fc0050c660014386870f0caa1b6c2a988d1122a250c41084ed087e39d22a9c68f0aa6250a347c7070e1e1b6c00282cd0eea195c07082e9039e341448989370d1e1dda3bac9210eea1a3c4874917996a33bc22f820d1e3a326246acd630bc213e41fd834318f20a3a0bec3d903ba235c33d82cd020a01140848f23193e3d440be41778c4a0b342f084f907f605dc14780651ace077479045a586520cc42d2447b88f60ff22d2c5a511aa236626b88df09f2056c56a8fbb0c1a389466e8ccf1a250c8e191809102b60ba4411c60d18d238922d2c331107a0ca446f86770652242446f8823107a23542d28fe50fbe2364468c63307b2341c69881cf06e22ecc6938c27001e00c446888d68fbf1f7c25b84bb1255208e19489090b4a0c4c411490980c224222d2c93f0b49235618988d4922b24dc7988776902b171439686011e02006c5c3421b8b8a188c45a821a88e311c448f42c98b8a086e10d864682f713e40bb82c902f6205246cc31311b1154e48b8939124a1694085454b8886152a21fc5bd01b90dae1ba84731f8d08861c48220820f0b0430085b50b6e224421f836b0c22154c083891507c1109e3958427078d237e6a9832911bd0dae15d836b0bfe12142db49158292037a468c61305d1109e7878a35084e006c1b488d11829242607c8cad09a204dc09981891719241626b8f72920702fc1e140738c762e4403948e79e0a0b1a1cbcee11b5d0e0e1cb83828ea70f045d48e8887af0f1c3a988e700e502ee05d845484cb09941eb48ff8aa62342476c29b058d016e02d813691d3016c0d8813491cf030416348df92ae0c4c46f429780c2346414b824291cb02fc80a48db8c16234246bc5b9115216ca165c2cb1bed231e04b808b118d0a5e14b82c691a33b9c2d948c9812e022c16348c7858e3e1a2ccc3af07890b2e16585990b3e26f22f1c25f0bc5230e1ef8f4a917f027417f83a907950f5e1eb85b891673934272447592d6270c23a898884530dd44c4415f93fa08a40af48ab9ab622422f1c5e30b6922a6150825e912305742da4887823e0c1a442c0bf08a9219614d85e6909f164c23a46718c5613140888670909718940ad44538bc218941ae845287f7189409d41598bc233c41fd83ed02b2027237bc3850ded20f61898f3890770a943244833889a3272413c4411d29208e46988d711b2042c4684819885e2dea406c0f91995022622f86230111201e25d852e900b12dc14540778f8a01da3dec5450f7904e626b8dcf070e04e42208fbf1e1e1a2c1e246f38de621f425c888090030dc465d47ff8646185a23dcf0f07890fc6266847b026e04cc22e81a902310e0e1c183f08a232e9404a450f8a22) (q (ReplayFast.packedGroup 6 0x12d44c244278026109c18d85408a630244411815a8a0b0c6c3dd432381220c8c63485271c49127e2308c5a884f109c3ea447f8fca202c3ed87f510061fec1ac87ec88c712d44754427862223721f6c37118b50f6e05687f50fda12d43f243d79512169a1dbc5c50a8e1cbc32e82311e32097a1a4c4b512b90bee2e284430c0e3bec60485150d1a0a6434442f99f9622aa05dc3c30792105c05d42e99e161472009c32900250b464bd837512bd00965db86488027004c5df801305d20cbc01282d112a10ba646f82cd0c52083c71d8ddb0cf61afc08683490a460a9c2c542d18cee004a127c5d51c1a024c73f824f08c5004e0098cd30026353446f40138652004a167c3ed0801004e198801284c711fc1e4401384c60cbc00941dd8c4a0be2023c5c50f1d004e0098047004a153c15a895082fb14340a48e0880270cbc0098ab90a9d004e009854f02fa0184075804710ee19ec3e6417d8026153c02388770c4a32ac0ee82cd197219ec0238065076e05f45dd41ed8c4a05da0a9c1310ad5004e00980470a9e21dc0a980eb076d054e00981ed03ba073c023854f004a1cf40a982cf12a21dec4a68945124e24b44aa893b07b201142c98d05096a0bec27142cf8b76153a0a9c01303da07742a780451c4a337426b8d128027054c07580f501c2011c406854f0e7a00941678951129a2514412895505a20f640ae85930d8e16cc32a8012859f135c19141538a9e0b3c030815285a3249c4968cd512750b3e02382e9059e0b4422083d7120a305c1c4840887af011c174860f059e3efc10f868b047e02cc4768c630c910ebe7679014808f0cc41948046851325b44c689cf13ae0d644da4047808e0a2466988de85e3135c482853c8513011c131c02512ad0646105820d0bc5011e02380251a9a132456a8932808f3534012804712a10416312882102ed011e197804680e717140c88f7e808f3534039854f075e011c1788262808f189402382cd01d603e407a815d020a0194144820b110d0ebe2a7807301d603d41d785c507b62244298815d0f7e09642a985b2875f153c03980f9004a1cf446c894d125a24644a2895512760d644934285932e25fc66a89aa845308a44b5417789ae127a039cd4d00e600944a84153865e0ba430782cf05a2087c463823f02321c04096850b0c760d6a06ac4230c8d01ce039867b02a632ac02380d50a0a18940bb87cf118505de030867b02ee32ac0ee8625059a0cbc142812d0212230a142c1230e9e0db47448961078e02fc6b84177853a05da0a9cd4d0a9d03562dd8cab03ba19ec166815280e73534213804712120a14030854f01aa07b40398caf1a261414461863b0e9e006462183af120501ce4848047084e0a14030854f01aa07b40ee8045065e1414039812d19ba13a478783d681ab0cbc17486150c1e184c16782d1043e0354463823f07ba04643808f0506b604b22a7c025126514ae4cc8981096a26b2213c8d91212011c19784d700c232bc68981b10352046400b8019188e3f6c295860b084e10742db85030bba197a295c52b0b6617744684285865e0a141ed82e8825716e42d985dd046101ce0958072817302e41af8c4e8a0b07b462388c2899f24bc488836b123d001e44880070b71087e10f8fe9107512c63a8824a88c714141a34433905220dc415884f10690a3e12f8bb7012e026c2ee828e884f097c5db8bb9012e026c147c06f0c9d09de0c9864a804b0cbc012422b803a149406684aa8323315c32340258e7a0092098c3010d35009609880250d5615e446f80878c52083c04340258652009209ec44301bf19441608c16804b04f406f827719de082c1068025051e32ac075822a804b09dc012813d196a04c4339810f06ae194209ec131004a04f4098802504ee06442e584b3066219ec2218061193a19f480a83790e9e16845d443698bc2103a0c8c27701be1dd2012c0df12a609dc312819101be0b3433d80f919560774012428f83ba32d46778111041a00045fa812d0a9e08aa0c8c33101be09dc00281910483307c3bc419181be06444a9423388460a3a115c62b059a19ec65a81111e3a000c292801d06d212c20c8c27702620d740c88673018a19620c8c277059a32ac3128191060e0474121419184ee04c410582cd195603ac312867b0ea61f840308d191cda0f246558625059a047c18283450b0504f619884ce820f0d4c57240df81be10cc13b822b02620ca40f681dd0466041c12081090d7e3ca4104860b027a064466c8237890e16d2119c2370ca1041e075824081bf09dc21980df045607b40ee810701f20bf468840df859a32d4677811104660834075846301be0ca45f64107820e0b9c1154107886608ac0f681dd02620ca408385a50bf6018421382448bf7311c1cc846111fd1696115823704ee04c4304832903ba041c2e4825f03da10cc1668935008a15f43e28149187d041e0988277059a08ac0f683290c06285c0834365970e1802115c27719560b341988329086604c433d80eb0b4a08cc115815d0482082c0e684430c02375c08b8c1684cb110c60b424182ba099400e42338cf60b34677820b046508ae2198329026209dc1668cab066219ec07c80eb0b4a08ac00d820b0aaa0d945c382410b650d963e98365112a39421b2c7d3095e3942115c32904ee32ac33d80eb0bf6224400e822b06be) (ReplayFast.packedGroup 6 0x294037830b078d01be009851d00760e643288bff002601bc404815f0f19029621387190001015e2138625059a000401680a71d120d740ee8057014a34cc057805d08a20f12057c4270c4a0294009800106ba086400d802d014e0b340ee8d331956015c00380f91d120bc43e940a5884e18941668001005a32ac02b80a71d120c1c08e83c9084e32ac31282cd060e0474000802d00ae001c07c80a706021f4c221901480df0c6c2c540578026109c00080070c4a0b3465580f90966047c1838feb1a0618443918106805b001c00084270c4a0b34009802d1f96147402b806f014a11a45d385fb05f607f2052c06f0002015c2138625059a004c1ae81dd01f2022c3238043013a017409b8bbd08221822037c001000e00b402b84270c4a0b34009835d0a3a3f2c0ee808b0c8e17142fd84d108d1015e21384d708a500b6213800106ba0b340ee8625002632ac0528307023e046c08e8ebf0116010c74483c9084e18941668001002607741ae800719560294183811f0236047475f808b00863a2407c83010e2e1f4a003c4270002001c312801306ba012c0fb86bf0951001e000842706ba004c0038427195603ac07c8fc30c4a0b3401683b7157e10d40e68064805b109c31282cd00ad001e78c82188003109c0038001022232d424483ab0c2235cc3228dd080030cbc03784270c4a004c016800102a630f407a803b015e04cc1e487691f821922057c427000e00b45c18f6d015e00144a840af884e189403780bb02a6001c0168b831eda04c425980ae82a701bc0168427000e084c05d82cd03ee1ef2016c01300de109c16681dd0c4a1afc003872706060d0c16287d1044e00b41b085df0cf902be347895080e301c40574131802603e47fb8383197502ee03782e70176001c213806f000204c42ea89308263189469e86470ed204cc09685330cd902ee0038727126101be003842719563f0c075806f0176084c35c40bb884e0cbc65580eb1f861894166830301760b3429184bf039a011205dc2030d36126a037c427059a3f0c65580f901d60cbc31286671261019e1df840480431a2c5f78d54800f004c21380070e9a33bc6818625059a04447f5845f0a260cbc0e38fd5195600841628c6b03ba3a3c699805d1aaa2fbc135881e80431324003c4270026001c39e8007084e0b340ee86251956333c052806700de21dc74880211d120bc4699406f884e004c197806f1956166c7ae877900de109c6558625059a03e43f0800700ce03ac7e180131a06077444882a51f82176c33e83c880cf109c00380a5059a07746558ccf01f2004c0378d030c4a12cc08f806706863bcc17480bb1f9a041e3ba89508177004c19782c501c2166c7ae826b017610fc3bc40bb886611d2052ccab01f2189400980a50ed21924720823503890296166801300ce3fac11a8ef280df001c21382cd03ba189400980a50dfe079402581f700ce390404d81090c9e0c5421a806f08ca185a052c427009f32ac7e183b4804308443444007884e189416680130d7e0c1c00380f5023e0474027859b004202940f0875304c502962138625059a0c1c08d811d023e03d407c8013058a14743808227173e212c1ed81068043004c2cd84270c4a0b34183811d023e03e4181834305d6088c19782c502ee0f6c57b8b3715fa286c0528020809f109c31282cd060e001c08d811d023e03d407c86bf00260cbc162804f064602ec0f2822707b60db43098081020f041c59b40bb800e03d421386250d7e1702027c4270c4a0b341838007023a047c07a80f90d7e02ec0f2804f0ea60f2205dc4270c4a0b3400380f501f21afc02bc43502a5001e21382cd03ba189435f814f06060d0c183801319560cbc02b8131000e02ec1208e911d120274178c05d0e2d09062cd824081770b1409282270fa1001e00984270c4a0b3418181dd0d7e053c655832f000e015c09882f1058a0d0c1188fe3017600b411383db08e102ee0098057084e32ac003832f0a3a1894166830303ba1afc0a7813105e20d0c1188fe315da19ec1628f4105f2070414085b900ba02ec11384b308e310fc23f42f186860ba646a8dc305e104c60098427065e32ac02b851d0b36001c166862506060d0c11881cf0d7e11a438085fb005a00ec33d83c9096611c44994057884e0b3465586250d7e07940fb8057086a0192055c31b07b5015e21382cd0c4a1afc6558007009e32ac0fb81e5002610d4055404f8ac604c2003c427065e32ac31282cd0026001c02b8ff70ac632ea003c4271956001c01d89c0800f24c42138cab009e004c7a081c10c4a0cbc16682e906060d0c11886bf1996001a39ec1bb0dfe390469e4717877e0f2a380c0130e2d06d62ea872e8117022c16181b483fb004c28e81fd15da00b437c408b81162b4a355ce411de634f234dc09309b6306a24dc6251ea23d542ee8d3c884f0ca421340a98b8a126a03bc7c5015201da0b7cbbd02dd1a2607580f5003919ee787867a8cfb017404e467b946a16da336c74f1735196612d809c8c270b1411388088bf72e9c63245a59276249c25a892c850317742ed809c81ff00cc14040738b8a188c508807301fe191a2c5c0130fa1153618889008a830c6c0098540849f093c41e41c38a9a17542da81c30e4d154e26b815a870715141c1805686930d244af454f9e1e0f0a29ec99d135e))) (q (ReplayFast.packedGroup 6 0x40e7e2883c81bb0f645d98d27085602d42fc85bd01ba3fcc2db850b0cb102de2e281031402184430581451efd02ae5d98d27088a2f8a039cd0510be076440f405786521f5a016c62f005a210c18c862f02f20c4c3cf883d000e073c3178d051a0e1bec02b822f0f0e12e41c1806108ae3e54428815d00e6214c2178fc916f616f440881db190217c416e82ed1d4d01ce41e862f00e63a9a02bc007039e18bc1898d07096620f442b8169108213e42ba836c800f013c00380570156004c3ec40ab809e001c2ab80578c5e02ac02b8007009e079c05b8319000a224c453857b097237ec18084ed116e22ec43180c30b8a378a0f3c171009e001c05b8319075622ea02bc0570c5e02ae0008013000e013c18d87fc80af0c640618319000e013c05580b70636015c3d64131857202a205bc04f000e2132055c007009e213418c831b000a220c3d680b7056e02ac0af83711176132412040b78632013c003884d0ce22272039c8b50b8a02dc03940ab914e15ec15b8301116d02161058ea480af1a9422b8db510a20e8c07685f4800f015c00380130c5e000418d87dc80af001c3898057000a02ac042806105f601a431283190ec621c44368875034212e43198dfb0e1a1c4427686ed0d4221641698de306d2079a091c9db024627c2042c00700ae13240428987018b0c6443740ab800e1c4c02b806100d218941dc4085800e01a618c887a800f021402b80050c5e01a400980010ca60cbc06280ab0516001c68340c59956038432983290c5e0004002804f196a33bc1518bed1e3a33442674069810a015c002831900d2031409882110972089c312888f10ba030c22c82d315e621440ba42419a32327418585ff1a79089e25c8898842311ac18c88b10c4a226c1318861018611641c682d315e605d20f3c23f1c460c0a098c131021612e443e41318d822202062c057000a021406284d113f50316002828b06320be444087650c4a0684180863302e2089c058824080d30c6c18c808500ae132406280690f4a115c0f3847880d3015c0428061021e18ec3a7806900ae02142648319000a0be44c3889b021621fa062c0570632001414580c5042237d2062c08500ae0184087863b0e9e0314034c6a5157a079c1d1835b14ea01a2062c10f033a001417c88810602089c062813084232e7410842e994ea0072042c05705d2194c18c831b05e2189404287a900ae0ba4178862500c20ee2178c3190ca618bc6f98653114a194c33a82d50416030c178886a877305dc14dc343041a34f414d823e875718940bb808d061d0ba602b80050c5e0eac18d83b900020ba43f3806f05150ee6002862f1be637d414580f9093203440d8830e8757015c18c83ab076f001400983b5076e135c425887e876f004c002828b096612dc425888e876b22346fe828a8757004c08884c511d219c445285e107de13fc1a185890fd20272187c5e10c4a0a043238d3d0a061e02174ccb505d20a8c677422588b2089433a42978c4a02c2042c459083e1ffa02bc08500ae1e7a042c62f002602140bcc59f0b2a214c3ae85791d4d021618c80130c5e05e41178a51021637ac189876103420a5c429830109720e0c7538623159a18bc009822f14a20c4c3b081a109a20a5c429830109720e0c22b8851085e204404282b300da27944f389e1017a0f4422a42978026346415e8083102201b44f442639102405c44d423b8b8a08e430083cf047505e6131831902f1093e036869482f318bc0098179099a214c5288ea7097a19a45c688e900c20fc46d780e101ee0674187875d049e0a5a187c3130c5e1334334846b107a1d84140849514e6204403681650d061b7406d8371061d05e6009862f10a6167c5288deb051612dc0bc838386320e0a0bcc59f051612cc009862f1d4e05e46f443838626211a127c32b049d0db63d8853905020bfc19f864c861f21146ba884884c718bc009883d04c63a9a0ebc1d71a0d0986187826086d316f47c8416383b2058a191c1d91a0d0c065d88faa85f7083c75842f991622234085887a8483090442d42e985d23e0a178c5551fd90bae26b883281d71544075404d88b60132174c63900010b36375855e83cf15c4352417f8e021c0a0a2c1e702fe0512152c7131c39098e2e28e3484832164085887106ea34c2113c8ad02162222108c4570c56044435288511fd60e8c1f3420387ba02520fec1dd073d07de204866283c30d0c1068ed6839b13dc1ee8c8c838f1e9c25c8db880d3115c26080688313082c69b415f9b2e054e361846e829f0da4064404f98fe013c0b841318b063462092c60509fe1fa42c4411f86322282083c2ab1a3102b618d80ac81f337d425b87a681eb3d8c6608cc906be0ee2075c2d51e9d02be38686550e0e1acc057409f8b8a1cba028c051013d02ee09b813303120462057c6e51f920f3c2de8ca0814b04345f3404f809e015a037c62f0002004c3f384b70fdd015e194854080971cbc650825f013634fa016c00100261f2a003c7e703aa20b2000c331065200042bc8013084e00040038cef0a260b3408886251fd6340c0e3872308be24c2003c0010af20cbc213800106ba0b340ee8625002600b4053805700960c0c003809d0616017480a4007884e000401680070026015c7e58625059a0d740258307060607740a78ff7014e3a2408f81250246) (q (ReplayFast.packedGroup 6 0xe9424c833d065a03747bf81068237110426b847a82070f645d984371fde18446548c9f03263c22062c319023603141d580c2818b046c18c8069018a011c06140c58632030c002805d00de031418c82350c661c1c68380690e1a32fc1b881cf0e0a1b34376811b0c4a01840758103040a227c2bb85bd00e60b4c19e8de3111e05cc1824103839e0bb2075c62500c20f645d98d27088a03ac106820b020604341a28dc11e46235a075c0eb047d046e18c80c500c201bc034811b1bfa001431987070dc6110426b847b06e2156a08dc767000a01bc11a86330e0e01a465f83711d56046c2218bb2823701a40378061018a001402e82350c661c1c68381cf0486083465f83711d560f645d9811b086e182c7f7411b87b22ecc21b83bf0bd637041f240eb816606046318270818b0c6410780c50e4e030a062c05d05f6073c0378069000a156412080ad80c23e8c3358629041e1afc17d84d7088208243378e450442282c16383a906c206f438a8fcd0bd101be034805d00de02b4268854b08860e1471c40ad80d2001431780ad0f4e13446658385009a031437c812713f612e42248db8818b01a42688bd50c1a0dfc16a8ccb01ee0174056855903f6084c0758e3b06060a7c08683bf023d02b602e806f00d215642688ccb1bf20e14030837f009a2f5407b820b0c22293c0c2810d015a023c631807d047e06f46dd85b5054e019a047c08f088a1662056c2cf05f501be7498069800a046c034833100de099a034c11b015a00140e084d700d218940ad82b70189082617580611d2a3e8c227866b058d070631787a7054a20146fa40ad800a07040098331015a099a0e0c00504f2001c18c8005046a3d841788375065a216a08dc62f0382046c00083290bae24d208dc1c10b8e017400a8335000e1334251849503760b4c10a89051d56001402e82d3000e1334251849503760854116855903f601840e78459202e35b41b883390ac20824371811b0df6150c122842b055617f4760422d9a3a3aaa0e0c62f0382000419485bb1269071e09b8133021a08b20e0c4d1038201742ac82f7038e07ec251806104023df400d81bb048a089c19a881b0f8a180451a8e44844f13440798eb7065a04dc0998a4f144239b434041c780ba0014317800701e6278c196838d092a089c75981c685ef08942bc8eaa844f18cc3838d31100201ca0e0c62f00ba00140e0800713c60dc41c68495044e36e43d384b91ec1089e268806104160bdc11f41c189a2128c2ac805d040206f40e0801b002e073c268800502e2341c44885b908460f8466086bd01c2089a17bc0f3178e04dc3fc8a4e859f134431481fb00c2083c7568fa30d7e19ac1638b9101821cea145cc63048908b63a788e50365089e312855d0dd61a64171822711610176197805c80a308b4028427d89020bdc7a641078eaa1ecc3f587590fc502061058bfc80bb0174040850105150206083808100ba1c6c3cd411f870a12541e6821303e502066be805d959a0a2c2e38333023e0a2c00284d70102110402e80f904fa0dc47b0427d8a9e0ff202ec05d0ded020626b87a7000a18bc2ac82a5000e20140408df5094612541f381bb1be60856312817706860c0a0f9c47903e6120208fc28b023e135c03081ed0882209c1d78215202a39141bc809b1e1e0b3c13e8d19144e0d4213ec11f0516110426b8061075e085480a809b1c8a3c3c167882706f207b413e83518cf61d9a08fc00703d2076c24a8069023e0a2a15cc061075e40546768e4485172b3408340d189921cc4068826f1a32094e21683571e59041e083832b0f41047635f801c80bb13441c28ccb17aa01342ec861d0c1a185437c825314e6017408e867b0b720c1463583c30cc20d142424267800e073c68340778c4a39b403b8dc10c12180c0d5810d068a077413381351e4638547dc83e7003e0eec2868e7b06dd041e19981071f120d44002828a820f0d4411a80050516341c19581cf000a041c15c4351866606242b9800680df0c6c03743138c5613140888b81095613fc1d643018c2a403a02ac20f1c7604d402a83e681a7083c4d28a4f05aa034a17cc3450a310bc61968858854701841518f171dae2fa411f426f8026034403082a31dae0d5c11f41ed84de08340f6426f8bc2189422084d700c21afc22488270a7206c41bc85030be20a6c137835108010bb63128013000a08fc15582b905bb0cf46bc42b9846a18cc38686550e0e1b8c2ad817106e20c6442f8867091e2eca15bc319076d01a6009800500d20c641da411f89ae212c1d5811e854718ac0098db50d7e3582145c00704f3073c120cd07046b0c643794189870a405c1c2806109a2332c23c804d01da184430a875b0be2082c0c4823f04f236ea089c09d068a044a0f3c0bd0c4d05e6100823502fd050e308815d028632a206ac26f01a9040e04e83bf1cb5020600d8df0805b156401681790b3e020400985a302061f1a040c1790102167c016862f10a6011c7534179805a18bc1088001048208bc0f384bb097205e46f541e7805a079c108862f000237e46f441e7862618bc10880011bd6079c3178211000220f4016815f06e2011c42986330e1a37a4131c65501b9079e31782110002079a120c02d107a08440bd862f000237a2108c62f0f96004c75341e78ede195c469417998a20e0a0a2c0e505c5) (ReplayFast.packedGroup 6 0x144004812313b1030602b810680a7015c009800b007e02141b8806700be030406980ed00a6008c451886901d62ecc69380f5865a3002029c59300c20dc407a8d831a0a1bac37d8699028a014c412832d0ebd014e1598b7b04ea014c4ee40f5839e076441880eb107103b6460852b1d922534343832d0f15034e4d4810313a90306009888b105626040ec8d830dd61b8c34886fb01da25d202fc057131225c402f805711963af44aa8687065a1e42033c08506e200fc0308d7d1f460bec464866b1abe019a052c8cf0d0e1e4a042ccd3007e002c0098057010a034c07a80a5115e26b42c9893b014203943c240a58026002c01f808500ae034c07a80a5018201a46da80c501c203440e784730abd030602b80c1020f0cac4a640a58026002c02b80f5020e36d407080a51182164c050410780ae041c2c980db01421ba4364846f096a16941968783017d041e764852b01b903d6009888b1302036c37586e30d221bec4938975065620ac076c59303b20acc1398e75130a09242de8fb681a701846be8fa305f619ac5c881cf0e72034c00982cd0d32037425980bf026e038417140dd9a2a157a069c9271eca2632042c03f0016004c02b88cb13120214052cdb501c201a406280130d2e03440e782e2814311cc2ad408580ae26244b8846f0d8e1b9c02b855f00be3af201fc00b19a600fc042805701120dd419589188113015c050408599a6002c01f8d7d0026156404480a500d236d408780c509921d3c04240a580ae028405280c181b61ba4364846f06561692052c05712ca26b44608999085e1a7c3c5832d1299028619589268113015c669805e810b22140308c9d0efa1f4a02fc32b12a900fe005805719a6021404480570026334c02f8f8d04520b44050803f0b2602946828d830df61bac34c82e3018220ac4178359105103065bd842f12b22464196877e814b0764170882b06d620a202fccd300ae017c044c11105ca1324044893280bf334c02b80130142029429589710b26036c37086d50b4a0cf402d820500be15da05fc8af1b0a222a052c0a5017e157c37486e30d921bec237897b105625644c082b3085e164c2fe40bf9d92036c37486c908de0fcc44540a59366267c4b589891d7a17347ef40a199a63d941368950810b002c04280570026334c05080691b6a043c06280e102da0292050c28913410216030855900ae2efc7d182fb1d5a19ac1638aed018202144b68375131902164fc8ae31369016e31282dc8017002c02d84cd00c227b4265844d00e606c47be84251c8901ce086874280b7016c00580730c4a01840bb80cb03d20a6a039c00b00b6018403980f7017e1252039c4cd197a120422e845b071a17c403980a080b7002c02d80f7010a032e08282d509290216005805b01ee018424a820b048a002c02b861f13522324005805b01ee03b40658061010a1334069829918c60bfc47740d380ae002c30f89d50016016c07b8495041609c404281cd1716034c12e85b481a7015c005861f12ad02161898061044a3ab438a8fa318c6034a02dc4cd197a183430a80850bc210744108503013a06c402d40859a3a13342408d0d197a018438a838d0f6e082c1458a4e8017021407b80dd0016021407680610bb217c469540f389a20cac07a40dd80361252065c0690d4a0e8c00e40bf83b634aa042c00b010a35f42688061026604dc084810d0c761d3c51081b3017e032c1bd838d0be20ba2039c20b04a201ca02ac1db1ac9002e02a84d100c2332c1c28c51009a002c37c4055810a037402a801301e603dc19a8625067a35e4105849481e701842688db5038d015603084d1041e1abc7568fa305f219ac2c18cf917220f3409b805508ee0e342df40dd92ce015c042801301ba03847ae80a5814a1e4c4da88cf107e25b40e781a1049d002e07680f700c21344314820f05f63ab47d1852306c21cac00583cc81bb01842688db5026e04cc31d874f14423e8c0e340cb88fa0d9c1e240a58f26233c41f816312d9021619980850c4a03cc0528eb70c2a117441084d100c209f409b8245044e2e42052c0611d6e278c121845d08b60e340654085810a0cb475b845d0c1a03cc268806104fa04dc5278681048902161968eb700e60bf41c689e280e7082c6a28a4f014a0612037c20f1c7500de01b820080bb0c3c092405780ba01cc02b831b00260cc46778cb50c5e0004088800500de0ca46558af91dfe2e0c5f1826b0f3901be2ac81cf00de30f2039c0730c5e0374042805681bb01cc3178db90ab2017402b800700e637d425d80050632075c17287a080e7156402e8057000e037403984c301f3044426288e9021e06a4151820d013a13f41d3858880e703742ac805d00ae001c0348111000a0c640878db5099218ec3a780e104de081410780f919ee041c35682e500e6097c3778e610aee0e6c2de85910b6a030a083c65710fd03e618c888d01f212ec45840f98cae3aa206ec05700d20316088862b1b6a132407480ef003a14941d184ac810b130c6f9406f9a0e12cc718406985aa0212003cc5108ae13045e481110c56001c718817e80af01a418d862f0002004c02b406980de031407c8069000a017418c831b09ae075c312815b0f5101a6062806f0c5e36e4034831b000a017407c8df50c661c1c361831908de0dc438686550c5e339c0eb86250f42)))) (q (q (ReplayFast.packedGroup 6 0x1e001803f00123a8a001c003000e00fc38c8170800f000c052800700d204440f0810f099236d45c88d1903e2149403f8c9907460d3c0638c9d0e123b6a003c0a5000600fc0048813000e01a408881e1021e13246da80c505ca12ec12f8b910b0a008457740a5807e0294037803f0006029403bc0b900ee1cca052c003007e0024409873700121a9c002831911260acc25c86330e1a19545bd8c970856030c2ab80d31d42057c1b88bb31139000e05280af1c9e03442c0800301610346052803f000a034444c84b9018218cc75480dd8e0e1b0c237837118b61d9a057c0a5007e02bc18c88cd0bda008a057c0a5007e00140688899119a12e4057863281a30c6401f40af80461c1c3618c5b06e20e1c1c5846f015e256a037c6291d5a3524107854500de013a052c03f00123ae202cce6d03f900fe6698009007e26ac02c85ed135d016602c8cd3007e00244d580b9135d016666989b5007f00fc02c874100b200fc05285810006393c058c40d0eda003400c81150372010608780c50081029602c8061021e01a408884c9018a16143a78d1904a6090a02cc03f00b218941ae80a50a760d8c2068e6d0225029601f8cd30e3200244df405999a602c406089d518fe073c4d080a512ad00fe01f8cd300b2022e3158061021e01a408884c91b6a031431d8b911a3207c403f8525074632642458a890b3a3b6a02cc00901160b944a2403f807e034431280dd05e6016206ec0d1007e02e4669895100ef189403b40b98c4a316c63f8547071e0e1c0ef840d0a760194084861701723114147403f81a2334c00489c30012334c45c89970c4a03744bf84b5128a0b4c19e805b060a082c08489a3065a1e240d080e502420a144df84ed0d861b5c01f8fab12c500fe01f8bb3071207da06eccd30012251402d820b0cea268a069c4d100c20e141bf847b05aa00fa037c06f0606031c06c82f481a302c438f8cd31342334c4ea80b1018201846698c7f0a8e073c0ef80cf014b263425a832d0149033e2f181911e0a0912060c0cf1f5e3ab43d7854503be1a4a058ccd3011700244e340039c9e151c001808a815b18942e28f7f013e191c6508345067a3d4421084db0a2902a618c8d9a814f0c6c3ca408b9c9e31fc1ff849f1ddd021e18c889c80f33f9c40b40078012001c750407785a60cf4410866480af151c5004051837623ea001c2d30aca159c01d80028013015c669800900020ca44ab400999a6021c00484d71096015c03b88a28013334c00480570ab2014403b8cd70f6a165c4608579010d01de043831700ee0cb403c40778012189403c82d3067a016c045835d0e322f5c03b8e1481170024669805700f20cac2ac81fb1d8e0b1403889f280f3015c0048cd30fa901460048cd300a201e4043849906ba18947bf8345011619cc098408b8c4a3dfc1a2835d0116029c098408b8c4a3dfc1a285c50c8e145420d8c7c81130cb4434407980f20cb402880870012334c03c80570932022445a893281130d742e283e50c4a191c7bf83450112022c07780e907be136c1f3817481130d7431285c51efe191c1f28345015213c4607816e80f30024669805109320cd414b8df280ef2abc10c89910389014602b8cd300f2014403b4087801202166698df280f301dc19580570012334c479407799a6015c2ac800903f601dc46587b5102e0ac40ea82c515e901de66980570ab200240fd8ec7058a01c457a405585aa0152005c38900f2349a004c00900ee0b4c00585e11c2e208428189050139002e009800b001201dc030855900a6019c2e5861f00ae1564165898d09ae021408d8371119e0cb432d80a0810b263404280a101c2233c09b80e5035a1e4a042c37512d901de004800b0ab2014c03b84c30103172c31284d700c201cc15c82ff087a113c1a1820d061e34f4432824480ef002430f805712ad019e39080f880bf232c2c988c080a7004c31483131afa0bec1048b89071202b40ac817880130024005801300a604440348db5021e1324062874f04de094c68c8e3114f20f5c2904053801201847be800b0026014c02f82bd1f12182468c8081048a1cb43e2830b03d204340ee8e1500ee0b5c0c681b680bf002c00480530c4a018402f8067088619443c782c1081e0be40ee8dc11706007c1e3837907120f9a033ccd30026015c03383751f1a20a41a481d912321a1c719406780ae019c05f88791a1e1b1c35b823b0185019e312805700ce037429e80b10b49019e02b81d90e3220e202fc057001600240298cd30c4a249c058898480a70024669800b00ae014c4c689b500be0dd47c4896c80bf0af468c81cf01ba12d44d0405399a6015c4da8057001600240098cd300a6017c0428067119d0216669837106ea0214221857f1ca1021602b896c80cf268441f84b503b2037202fc0570012334c04389d480a7015c4c6403f83ba20841df400999a602141b8803f00160024034810f099203143a7826f04a6014c03480c5002636d407d84c9021e18ac68c8c9d03d22a241154053802601a406284c9022215642c280d08013002c01f808500ce015c029808900120cac49d400986ee0dcc009805f00ae03045cc800900a30cac434400980c2015c00484b50d0e342a004c4b50b2609a41f5805705c2074466a86c70d9619543428293066633ac0d081210d3e05840b284ef0862) (q (ReplayFast.packedGroup 6 0xe8403f40818c2e036405d407f837e035a03bce1b18b60eec0398071082e34fc228854719260ef403b4079942e180a03bcc5b18fe04cc01d835f0a8e3b4c18a801d0916283c0de84e1033608da039c4511c36151c62d8c7f082e34fc038860d00e606f40f281e3046e0504715814b066901ce30684171a7e118427281490cba1f12038c071082e316c69f84df18fe0dc42a380a309da10ac03583b10776324c22684510f8a3c2411b825904b609342308073094a379a039c6b11e520384494893d179624a449e84bb12ad01c620b8c5b1a7e31fc2a380a300d6025c0c681970a120ef41dd80710c06170c001863d0c5a2e9c2308ed3025d01c662d8c7f0076151c2ff85b504f62ebc6d5832903f23c941cb406b80d61a342e2842118b618043018d3f0a1a104a035cddd00d501be00180011c0101ae1f18e6f08461932034cc5b1c25019e001802c809b06f42218067009a0e24019840480cf110c37885470529016602c823880af0cb402b4065800620f202ec003083101662d7836480af06f412f8a17063e3be2026c1bd0402004c6ad4035806a242c02680b7121900d62f78ff1006a01563b9804d865a237201ac05511f2242c1ec88fd121a000460d8fe5006a215448088f108b2164c47580e5014233541b886c704c6237201ac157121601641b88c9f19520f6460d8901009a16f431f8057189e16e447e86fd08562374200814d006a057202bcca9193e064c2d681ff1f6a185a026c00110aa0f6460d8901121601641b880570b6e23f406d86eb11ba1a6412a881d00a2013417140599952327c0c983d91cba2ecc69380b5013a24342ee85b704b6237202ac15702f62432029cc8b02b501460ec81d510aa004c3e4404d81c2039466588ea8083128424e8ba6807f132466e40298782101a010c53304961392004cd4d0001000e0018cd300020ca44ab831b00261f5a002cd930ac9000e00180091c96000c0048005004218a42a28cd3140e14ec0fa8065007e3c4a010c003000a002402080210d5600a2020c005010900a62b28549005100860028cd306fa0e3c01086251be500861f38020805315942b6860b03ea0472010c01d02121afc77983048013001400488c519a6001400487a2800b00145668002800b0084001800503d6013a002c009000a334c0c780210e323922010c003000a0a0c6698009137e00240028cd30e32063a002c003000a07ac6698735081a013c6e581091e46275419e8950800b000c00480050c3e063c6be8080800b002466988bd19a60134020800900420014014402180120082002c009000601440298055000a18cc2ab870d0e1e10bc32a86db192e0d4c40340558012258c45c842f0d3e342a029cea112fd01463cb84b512fd0136001833319a601040018009009a021c4d1404d8cea0154079404180060024669804103da063a020c0030666000c6698009031200a40108041000a1aec11a8ea10c661c1c38786570d861b6c072846f0af60dc4297842b010e2ecc0b8404191721e244bf869f01ca10ac66a86cb0d0a371c03589a308020f644df40298cf2265a010cea31355000e00480210052000c02688c4800700a40888003098a01a447485f70082053c0334041800600a403485f702221314474831300ba019a014c0210052000c26b862f1be6212c01fc3191c8500a6001802909ae01842e58fa300e63df416088be80530084001802900de020402781df1d5605c4040806109ae151c20680cf0b42371429a83ae80530084004800309ae00a442580868053002475c8021800600a431285530042000c30f8f128053000c010861f1be500860148003098600a4001802103de019a014c0210e3e000c04080290006187c46740298006020400180210c3e00fc38e879900c2135c014898d107e1e4c4b680e500da277c07d86f906e2283c5e1819d0b4100fe01081ef000500860018729000600245ca802100a602044e340218012000c5ca89c709ae041418080ca800f1a2c0418c1f048d000e0048cd300060084462804d007e000c0108cd30012231402680a9000e37d40548db90f4e12e400286330e0e1b0c6f9846f06e20c6400488c500461e842a385870082016a003c0210006334c6dc8009118a01343d384b9000a18cc3868655014e001c40c82a4809b13242d5804e8043000c669800900421e8c26485ab0a76281c78c8ef48083349402840218006334c00487a3004200fe6f980ad09310086669800310e60b140388db90042284c01f82a50082022421780090f463bac25a832d13ee27d44a883bb18b501066dc82a500f20b140388e0700da06844f78fdd13c900fe00487a3070e37cc01f808900121e8c3f8832d0932151c2c383d9025500fe1c38a13058a01c401f88a315e2126201fce0701ca27ac3f880ab09310086669800300f20b1403880090f46038c26880071c0e0a94014806d13c9001e26880e3071632946658dcf009a2c7c2518c0d0816001c0f98e0508f5001e2688ccb08f20dfc07b81f3149e06140de8891011e19fc23d4003801200fc0018007004218ac75180690222043c26480c50a7632cc183874f0082094c7bc4021800e000c01f80091d46018429d8f7d00b200fc00180091d46030474c8235000a03743194007800e022c01f800700060304037800500ee08d43b386330e0e316c1b8815312f9) (ReplayFast.packedGroup 6 0x3894273860d014a0354054401189f2000452a801100321f0c298860d0041006600084f9024e15d400c860d0c46138c7128f0f007614e44dc8291067e19341408770807704a40004019800204a40ad40119ac60fec27c8e170bc206b411987248003000c27c807100220064000801900760042000c18b00020a7427c813b0c1a138c7128095068e026c04a85a9035a12c201dc5d10e49006600884f90c96193430685d10ba638940d886268023004427c80191b1a192c32683ef0c1a138c7128f0f19ba061c0d88281146600ec29b86d3008a3a742cd4045808a1bd201dc4f91855006600c82a70c8205da00cc0c9027618347128cdd09f21ad4000801900c2020200ccc2b0a6e04ca008c4f90022135c029401189f2004435a813b0c9a18340c58e2519b61cbc0d88019013a135c6b64019835a000404d833f049600641f1803b066900462e384230022179c0d881a90501004621184f91ad202942ee80010c1a389400883330656092c00c803b07c50046211808d0b6202943068e2509f235a42ee800100e60f8c6018011003215a42068bda80e705ac09c404980922072026c00d0a21010603b885480774014040403380062942018c311016d00be03c872e803f1054040400d865600341968329003e3e5c0fd401f801a0cac00f804d0115007e00f803107d2003419583291f2e02ac1aa83d3008200bc0bf8033007636c2020c1bd1b2100c6195813c803f0cac1948095027900360068217001a007c0a68380803f00340018329027e159c2b68611003e13a43698600803f0c2463b400d8006110c0068041011602e4194809507aa0d54202860106120e24039400d803e010404580b9065202541ea835506560cb41fb868b017e02ec01886070166394c69d800d018100c6195832d0d160c24193807305b601d401880c1823213d45e680e6817f02e41fb804101160ca404a83d506aa0f4c10383390166182205dc32b0082022c196868b0172007c1948095017e02cc729858d025a1a2c1ea8355036614cc78680ba817f0cac020808b065a1a2c05c83f907ee007c194809507aa0d541e98607061201cc03a8031013a173c09681b31e1a046a00fc04101160cac00f8c090ca1028631b808081170f647f18fcd0b6e022c0a585c9090e1d5c0d1401f8656007c19680a11cbe15d43ab80de8143007c1958041065a367c05082c10576305c3ab843b029602fc2738c4b19e90286020801f0c06182405080bf0e7e1d5a05fc14b11c2051a050c44b069a0a9c273814b0ead012602888fc805f025430783270332160c05f80a10c05007e0208329012a137c19683d507a60cac02483d7017e06640cb832700e60b6c00f8393141e00bc096401f88861804202868b078e007c12140bf8e8a160c7bb4049865202541e9804907a62e8a024c50d1cbe1d12020c321065602e41ec8d9104ae072c0e48017176a0f4c05f83e9018a030419482bf088e3c3427d8c21186e18c41ce85a70b0602cc2a184050766163c78d861b0696046441e8041044601243e440c58a1a1d5c584860081830cac05c83d9017e0fa46c881cb03922ed41e98443182a39944598cf5032e3dbc67d883d0c36275205fc329012902e67d6832b065a09940598da8816f000c42a8001121900d601a88f4816b18bc058c00310a502be19e82d302a102ae00d80110401017e7c7805e815302940d340a78c3201ba052c4f902760a9c32540a188521914778404b9ad6012a04bc6f3017d023e0018deb00261412044c003083202240098802811705342be408980061532015c003005502160018dea80ef1dcc07288ea80e313540d2406980062132031c003070636dc44b405f80be22e2022c0fd01e101063fb804103a63b1c40b40418ff6074c41a403f994212bc639400580e237740028dd907c1001603886091bba01140358041156e138403b80051a4a151401d843917be00fc7818a571b8a15ba01fc3e30846134a002c07700821384022806b156e377403880051e0e050418a80c7007e3a1c77d83e30a8e3c1430b8a0d0006018c31684d9202900fe0fa81e30039001603b827f00ee01046ee803f011202140028068810b37740388005010902260a480c7181100166388ccf0009021662d83c707c608f477d4005866a158c6ee80131df60f8c7828bbd000900fe0428077008201140358ab71bba37140a58315018e358404a82030a8e3c145068bbd000a04dc001803e810f000c3cf408580e218046418c928103000c700407780e2159c6418600808301dc2b380770aca377402084e50c1a18542938467018e3d34527860d0c6e380203bcddd0c22151c73784e480c7131c700404189be028c3a5807118221804641806b008a15941af803b008209fc009851f05ce0c541618f29094a018a020c0710c02320c2b284df01461d2c13f82ad06be169c60880410aca00ec039827f01fe30240638e19066901ce1d083268083159401d827f08420114038806b0a3628342c181f9008212441e5404580e218243008c110846320c2b285671a7e00ec03980450b4e30d2039c4df03ce14fa022c27f0a7e13945de81df008901c60018e1b18b60eec1d884171a7e01c403986c5082e386c2a38c7f18b634fc1af803b00e6021403b83bb0c6a0ef404080cd018e3802040cc5b18fe00ec2a38080810b149c28f40818102))) (q (q (ReplayFast.packedGroup 6 0x1f4004801b009a1002023c6470c960d042074017807a31f42bc862506ba0cf41698e17013e0cec3048583008e005c02d8bb5155e0a3426e80ae808f189419e809f007a31f470b833b0c12160c1ae85790432016a01ec003007a15e404380471d76087c16c806f068209dc557406f8af208742f281170085011e01e80870af2183c2368e5f0bca1f141a08aaf032619342ff8d18807b00f42ba803a807b171c3e2809b0ba63aec19f86230c9a145401e85d3067e2f0415d806e807b3aec2e380050ba60cfc15482570ce900560e2821e801b3534037804f011200f4006860b0029003639182870b8a16cc1ee872304b20034346850d073d003639182590b8a16cc00682af0c86028c7aa403d8112013c2e2804704360b2430587230b6600f400d8b870e8e0f84303868d013233a201ec5c704be2edc01e868c808f011c0274089809e028403740878af21efc391860b0aaa087a035c507007500ce0048032805b02ac0164053861a01aa027c0031e7602ac18680530026030a000c001009d00d6000803480c70004031404180020102008c001002101460008050810b00044ab40818002225a03fc00111c501ee000887880eb000443440738002222a038c001101d01ae00088dc80d30004467406780022072032c0010fa90176000881680b300043b5405580021ed2029c001101100b600087e4802b171403a4001800620f400a862f005633340004015802a000c199802c8043138c01d401580aa008403380150003000402940558152000c71b404f800638fa015c02b002601c2025cdf9007500fe2c98090804b0bbc246400b817a06ca000c06500160094317800100f6002401f8019010a02c402e84bb1ba60fb438386c3097611ba01fc04900aa01940da85d50006281c6e78d25037a00fc1c78395038607ac03540258012000c052400b865a0024000800b00d20124001804b066620f42a3804f02560f7c1ee8059018e077c0be8ed300fe01cc454802480e720f439785dd050206ac56740598012021a025c3330002002c0048069000620f4004862f0102012c63f40558002002c02a4057820205da000c001001201ca024c0050047000401d40058c32008c04780090046002c03480090c32188402b8023000a01243838625107a0fb40a940058046002c312883d0c3200240028055801201a2002c0b1013a0012024cdd300b9008e04480230c32189401a40238046029c30c8625011223ac47c88e30092242c21786230c321894478869f00a9012630c862511c6012447e860b00b2241a024c6230c321894478855906ea3f7c36386e70abe2374195804881130c3401140599b960012011c6190c42022400486230062225c4458059008a008c45c835910f2030c451860b0c1a280431f8c9e8047186402c8009008a188c05380570c16008c4458897006221a463f8c5b081a1bc40ef81f106e221e42538153085e0f3c36b88a30a5213b404540598c32002405680b300b222e2059c0090c32222c31188970062182c06185c50b660f3c0238c7d10f23e342158e631fbd02b600480a70186028615e872c806b00d4483407b8b8a00146c4807a813b1864004809c80af186402b86230c32002404b862504c1015e3118009012e1894050830d00ad028630c86230012025c3128e2680ff002403f8496813f192c2148648813b0a0c040408b829a13aa03ac6030c920c94323406b8cee0b6c3de405980120014061405788c623c2021c01f013a103c30182990c9100e60c98326805f0024050401f8ba21aa40214005800a3d246ee85c5013e171c62d83910e9202b402c809f1e9201ac66d829f1ab201d462b40058a8e15942e280091e92377404f8547016a007c01c8c7f00ae304c0638a791b1600bc39680b3019a32a40458583047a04d40c58004803f3d246ee801f0b8a3d242a38c7f0aca1804059802f0e5a031c1fa84170b1a160c0ca8004816b151c2b283bb18f9007e00485c5003d02ce2b285170c0102ae18883171aa60c6c05b407b8b8a00ba01dc03b00f5012e0ef854718b604ac378804a807700246a6803a80f702ac03d88a48157000c00987f3062223da03dc0031ced01e66a6806e80eb027c7a4831d00d5018e43c876b00da205a005c62f000600b441e8053001201e400c800b00c62f24042810b00ea3f9401d400b80a60024043862f00c200640018079107a00b424184b90c661c1c3618155010a11bc085837100ea00ec005832d07b2349c0a1807b0256091c02381808153000c198802c8043014c0548021001218bc0018079005a02ac0428bc900c612e419140ab89760c8a054c62f001201e4001802d004202a403a810b010a404401d40a9800600b4004862f1d260214317800900f2000c016883d004212ec31987070e1a32fc32a8371015200ea03cc0090c5e16542cf80790af202c2054c00904d20cb45d9800d1ece219a010c009004101c60348071117102960168068812b0d5c2f940918b3e0222046c0030ec10136026870a81171084101407980061d72006c00d0569009e001802680ef000c75340758006210a039c0031bd101c60018da680a7000c1084045816a232a01dc00302d100be0178c7e806300846a988ae804318bc00cc003045d004605882df002600c440540018002135c3d540018002135c048400189f2000400881af02ce) (ReplayFast.packedGroup 4 0xb60398013005900be01b83fc80530b7c03b40278652001c0358068803b067c00180b10032003c18680010342007415989e10d46279200dc01b00610036009800c8037006c0224021815601c40098076803b019c036807e800f001c005c02300d1001e00f80590062068403a800700ba01a40618005007200dc0228029005e00841598611004e16e42d982a104ba0a040c181a30039001e018801f00ba01ec03180ab00d201540028045056610bc005800713c900ee00589f51852279201cc03709ce00ea01bc3d9007500be0a5803a8053053401d402788ca00ea00fc32b00e9006e217807a80170014464800900b2018c0d0808300163a0c51640178baa1884049864909da0cdc29684f31e6d005602c8013004d003e186808c801b02ac0324005800a000c0064005800a00f430482bd00f1001600a800f0b8e13440024015801e00f431180150c0215e42e89014802b00f460886010c12174450680611811003e0178061007a007c3048095005e00f430482c10af2005c0078615002a0b6c16c832d0486006c09684930085006e00480370f823582007c02f007a31f40078295003e18241608583008e0d0401c400f80f2393c01e860900f23aec01e85790582011c2878029009a018400d800f078e0e6426883ca809b003c01e8c7d065a)) (q (ReplayFast.packedGroup 3 0xbbc00180511a090066006801f00ea009c040804900ba001c276804f0d3a1b3c79b80030082009404b85030202197a00bc04f00d2003400384ed009201d4013808100ae00c404b8fa0802700240d0802300610036001832d00a60cb40068074800b004c00280768027004c00280ab00e1003e01b8ca10a8e16e4150856b005e100c07a82308003002401c8023065a00f400280090002017402280630062006c159803a8003008c0048019065a0024007803d0002010c019801d005607640d0806d009e10bc1598275002e00fa00ec04f00460cb401e800500120072021c009000a02c201ec009065600e603a800300a5) (ReplayFast.packedGroup 2 0x6a980210006012c0004003800a00440018029000d000e003800100060c3401a4007805a003400a8007001202141948007809e0034002801f000e0174276801700d2000403a80270102004c00c86c3001600dc018809718363cc423786d90dbe0dc436886a1001e123479b802b00be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23295 : (runProg 6 (evenMask 217) (s23295,get4 s23295 0) p23295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h61 h64 h69 h76 h94 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s23295 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z5184,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z915,Z6716,Z915,Z915⟩,(R (R Z1974 u110 110) u118 118),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R Z296 u69 69),Z5375,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1114,Z7206,Z1114,Z1114⟩,(R (R Z2188 u110 110) u122 122),Z3452⟩,⟨⟨(R Z515 u12 12),Z5501,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1388 u92 92),(R Z7641 u116 116),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2434,Z3830⟩,⟨⟨(R u7 Z722 7),Z5781,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1744,Z2656,Z5018⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5229 u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z970,Z6897,Z970,Z970⟩,(R u71 Z2018 71),(R u121 Z3055 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z5393 u45 45) u53 53),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z7279,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2232,Z3619⟩,⟨⟨(R u76 Z577 76),(R Z5544 u29 29),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u94 Z1481 94),(R Z7703 u116 116),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2459,Z4254⟩,⟨⟨(R u32 Z774 32),(R Z5816 u63 63),(R u32 Z774 32),(R u32 Z774 32)⟩,(R Z1790 u36 36),Z2679,(R Z5074 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5313 u29 29),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z7020 u116 116),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u100 Z2067 100),Z3255⟩,⟨⟨(R u71 Z370 71),Z5410,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1227,(R Z7381 u116 116),Z1227,Z1227⟩,(R u76 Z2272 76),Z3707⟩,⟨⟨Z629,(R (R Z5573 u29 29) u53 53),Z629,Z629⟩,⟨Z1595,Z7778,Z1595,Z1595⟩,(R Z2505 u128 128),Z4577⟩,⟨⟨(R u65 Z847 65),(R (R Z5859 u53 53) u63 63),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u100 Z1862 100),(R Z2850 u63 63),Z5096⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R Z5333 u29 29),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R Z1072 u69 69),Z7124,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u121 Z2123 121),Z3375⟩,⟨⟨Z440,(R Z5460 u53 53),Z440,Z440⟩,⟨(R u28 Z1302 28),(R Z7481 u116 116),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2339,Z3775⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5737 u63 63),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z7829,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2586 u54 54) u58 58),Z4937⟩,⟨⟨Z895,(R u61 Z6043 61),Z895,Z895⟩,(R Z1919 u69 69),Z2869,Z5150⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5188 u53 53),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,Z6744,Z938,Z938⟩,(R u7 Z1984 7),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z319 71),Z5379,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z7239,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2207,Z3498⟩,⟨⟨(R u76 Z522 76),(R (R Z5505 u53 53) u63 63),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1392 u92 92),Z7663,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2440,Z3860⟩,⟨⟨(R u71 Z736 71),Z5786,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z1751 100),(R Z2660 u116 116),Z5045⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5266,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z978 28),Z6933,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u71 Z2023 71),(R u121 Z3059 121)⟩,⟨⟨(R u7 Z342 7),Z5398,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,Z7286,Z1177,Z1177⟩,Z2237,Z3645⟩,⟨⟨(R u76 Z585 76),(R (R Z5550 u29 29) u63 63),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z7716 u116 116),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R (R Z2475 u46 46) u64 64),(R Z4298 u53 53)⟩,⟨⟨(R u76 Z791 76),(R (R Z5837 u45 45) u63 63),(R u76 Z791 76),(R u76 Z791 76)⟩,(R u100 Z1797 100),(R Z2689 u36 36),(R Z5080 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5319 u45 45),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z7032 u116 116),Z1023,Z1023⟩,Z2071,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z5414 u53 53) u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1233 u96 96),Z7440,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u100 (R u76 Z2277 76) 100),Z3713⟩,⟨⟨Z638,(R (R Z5577 u29 29) u53 53),Z638,Z638⟩,⟨(R Z1603 u96 96),Z7787,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u121 Z2541 121),Z4654⟩,⟨⟨(R u65 Z854 65),(R (R Z5865 u53 53) u63 63),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R u100 Z1868 100) u116 116),Z2855,Z5100⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5338 u29 29),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z7161 u116 116),Z1076,Z1076⟩,Z2131,Z3385⟩,⟨⟨(R u76 Z467 76),(R Z5469 u53 53),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z7488 u116 116),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R (R Z2346 u110 110) u125 125),Z3782⟩,⟨⟨Z680,(R (R Z5749 u53 53) u63 63),Z680,Z680⟩,⟨(R u65 Z1701 65),Z7836,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2610 u116 116) u122 122),(R Z4948 u53 53)⟩,⟨⟨Z902,(R (R u61 Z6095 61) u116 116),Z902,Z902⟩,(R Z1923 u69 69),Z2875,Z5158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5193,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,(R Z6804 u116 116),Z954,Z954⟩,(R u7 Z1993 7),(R u121 Z2961 121)⟩,⟨⟨(R u71 Z327 71),Z5383,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z7246 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2216,Z3534⟩,⟨⟨(R u76 Z529 76),(R (R Z5534 u29 29) u45 45),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z7676 u116 116),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2446,Z3864⟩,⟨⟨(R u71 Z745 71),Z5799,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1755,(R Z2664 u116 116),Z5054⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5290 u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z987 28),Z6955,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2050,(R u28 Z3091 28)⟩,⟨⟨(R u71 Z362 71),(R Z5402 u63 63),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1195,(R Z7292 u116 116),Z1195,Z1195⟩,Z2241,Z3670⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R (R Z5562 u29 29) u45 45) u53 53),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7722,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2485,Z4330⟩,⟨⟨(R u76 Z802 76),(R (R Z5849 u53 53) u63 63),(R u76 Z802 76),(R u76 Z802 76)⟩,(R u100 Z1845 100),Z2764,(R Z5084 u53 53)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5323 u53 53),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1054,Z7061,Z1054,Z1054⟩,(R u100 Z2075 100),Z3319⟩,⟨⟨(R u65 Z421 65),(R Z5420 u29 29),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z7457,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u100 (R u76 Z2283 76) 100),Z3719⟩,⟨⟨(R Z647 u69 69),(R (R Z5582 u29 29) u53 53),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u32 Z1614 32),Z7793,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u121 Z2548 121),(R Z4730 u63 63)⟩,⟨⟨Z873,(R Z5869 u53 53),Z873,Z873⟩,(R (R Z1897 u45 45) u53 53),Z2859,(R (R Z5111 u29 29) u53 53)⟩⟩,⟨⟨⟨Z269,Z5366,Z269,Z269⟩,⟨Z1088,(R Z7172 u116 116),Z1088,Z1088⟩,(R (R (R Z2159 u41 41) u46 46) u58 58),Z3413⟩,⟨⟨(R u76 Z478 76),Z5479,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1349 28),(R Z7510 u116 116),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2408,Z3789⟩,⟨⟨Z705,Z5758,Z705,Z705⟩,⟨Z1712,(R Z7844 u116 116),Z1712,Z1712⟩,Z2619,(R Z4962 u53 53)⟩,⟨⟨Z906,(R (R u61 Z6343 61) u116 116),Z906,Z906⟩,(R (R Z1945 u46 46) u54 54),Z2884,(R Z5170 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5207 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,Z6852,Z966,Z966⟩,(R u71 Z2010 71),(R u121 Z3045 121)⟩,⟨⟨(R u71 Z331 71),(R Z5389 u63 63),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z7263 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2222,Z3570⟩,⟨⟨Z545,(R Z5540 u29 29),Z545,Z545⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z7687 u116 116),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2451,Z3881⟩,⟨⟨(R u71 Z751 71),Z5809,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1763,Z2671,(R Z5065 u45 45)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5308 u53 53),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,Z6988,Z999,Z999⟩,Z2058,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z366 71),Z5406,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,(R Z7305 u116 116),Z1212,Z1212⟩,Z2248,Z3689⟩,⟨⟨Z599,(R Z5569 u29 29),Z599,Z599⟩,⟨Z1590,Z7729,Z1590,Z1590⟩,(R (R Z2501 u110 110) u128 128),Z4362⟩,⟨⟨(R u1 Z817 1),Z5854,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u100 Z1851 100),(R (R Z2770 u118 118) u125 125),(R Z5088 u29 29)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5329 u29 29),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1062,(R Z7080 u116 116),Z1062,Z1062⟩,(R u121 Z2115 121),Z3351⟩,⟨⟨(R u65 Z428 65),(R Z5425 u29 29),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z7472 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u100 (R u76 Z2288 76) 100),Z3760⟩,⟨⟨Z653,Z5715,Z653,Z653⟩,⟨(R u1 Z1663 1),Z7822,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2560,Z4926⟩,⟨⟨Z882,(R u61 Z5963 61),Z882,Z882⟩,Z1905,Z2864,Z5142⟩⟩,⟨⟨⟨Z291,Z5371,Z291,Z291⟩,⟨Z1105,Z7193,Z1105,Z1105⟩,(R (R Z2183 u110 110) u122 122),Z3427⟩,⟨⟨(R u76 Z482 76),Z5492,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1384,(R Z7586 u116 116),Z1384,Z1384⟩,Z2430,Z3824⟩,⟨⟨(R u7 Z714 7),Z5771,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1739 100),(R Z7851 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R Z2637 u49 49) u59 59),(R (R Z4975 u29 29) u53 53)⟩,⟨⟨Z911,(R u61 Z6611 61),Z911,Z911⟩,Z1957,(R (R Z2899 u54 54) u64 64),Z5180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5185,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z916,Z6727,Z916,Z916⟩,(R (R Z1975 u110 110) u118 118),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R Z297 u69 69),Z5376,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1125 u118 118),(R Z7225 u116 116),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2189,Z3454⟩,⟨⟨(R Z517 u12 12),(R Z5502 u63 63),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1389 u92 92),Z7642,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2435,Z3854⟩,⟨⟨(R u7 Z723 7),(R Z5783 u53 53),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1746,Z2657,Z5027⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5231 u29 29) u53 53),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z972 28),(R Z6915 u116 116),(R u28 Z972 28),(R u28 Z972 28)⟩,(R u71 Z2019 71),(R u121 Z3056 121)⟩,⟨⟨(R u7 Z338 7),(R Z5395 u45 45),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z7281 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2233,Z3620⟩,⟨⟨(R u76 Z579 76),(R (R Z5547 u29 29) u53 53),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1485,Z7704,Z1485,Z1485⟩,Z2461,(R Z4258 u29 29)⟩,⟨⟨(R Z780 u12 12),(R Z5826 u45 45),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u100 Z1793 100),Z2681,Z5077⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5316,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z7025 u116 116),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R u100 Z2068 100),Z3256⟩,⟨⟨Z386,(R Z5411 u63 63),Z386,Z386⟩,⟨(R Z1229 u96 96),Z7388,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u100 Z2273 100),Z3708⟩,⟨⟨Z632,(R Z5574 u29 29),Z632,Z632⟩,⟨Z1597,(R Z7780 u116 116),Z1597,Z1597⟩,(R (R Z2506 u110 110) u128 128),Z4579⟩,⟨⟨(R u65 Z849 65),Z5860,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R u100 Z1865 100) u116 116),Z2852,Z5097⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5334 u29 29),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1073 u69 69),(R Z7126 u116 116),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u121 Z2125 121),Z3380⟩,⟨⟨Z447,Z5462,Z447,Z447⟩,⟨(R (R (R Z1313 u25 25) u30 30) u58 58),Z7482,(R (R (R Z1313 u25 25) u30 30) u58 58),(R (R (R Z1313 u25 25) u30 30) u58 58)⟩,(R (R Z2342 u110 110) u125 125),Z3776⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5741,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z7830 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2596,Z4941⟩,⟨⟨Z897,(R u61 Z6047 61),Z897,Z897⟩,(R Z1920 u69 69),Z2872,Z5154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5190,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z945,Z6764,Z945,Z945⟩,(R u7 Z1986 7),(R u121 Z2955 121)⟩,⟨⟨(R u71 Z320 71),Z5380,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),Z7243,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2210 u41 41) u59 59),Z3519⟩,⟨⟨(R u76 Z523 76),Z5506,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1393,Z7669,Z1393,Z1393⟩,Z2441,Z3861⟩,⟨⟨(R u71 Z739 71),(R Z5787 u63 63),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u100 Z1752 100),(R Z2661 u116 116),Z5049⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5275,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z979 28),Z6939,(R u28 Z979 28),(R u28 Z979 28)⟩,Z2030,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z343 7),(R Z5399 u53 53),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R Z7288 u116 116),Z1182,Z1182⟩,Z2238,Z3647⟩,⟨⟨(R u76 Z590 76),(R Z5552 u29 29),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7717,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R (R Z2477 u46 46) u64 64),(R Z4299 u53 53)⟩,⟨⟨(R u76 Z795 76),Z5841,(R u76 Z795 76),(R u76 Z795 76)⟩,(R u100 Z1799 100),Z2757,Z5081⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5320,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1044 u29 29),(R Z7036 u116 116),(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2072,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u1 Z398 1),Z5415,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1234 u96 96),(R Z7442 u116 116),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u100 Z2279 100),Z3715⟩,⟨⟨Z641,(R Z5578 u29 29),Z641,Z641⟩,⟨(R Z1604 u96 96),Z7788,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u121 Z2542 121),Z4666⟩,⟨⟨(R u65 Z856 65),Z5866,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R u100 Z1869 100) u116 116),Z2856,(R Z5101 u63 63)⟩⟩,⟨⟨⟨Z247,(R (R Z5339 u29 29) u63 63),Z247,Z247⟩,⟨Z1077,Z7163,Z1077,Z1077⟩,Z2136,Z3386⟩,⟨⟨(R u76 Z469 76),Z5471,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1341,Z7492,Z1341,Z1341⟩,(R Z2347 u125 125),Z3783⟩,⟨⟨(R u94 Z681 94),Z5750,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u65 Z1703 65),Z7837,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2611 u118 118) u122 122),Z4950⟩,⟨⟨Z903,(R u61 Z6127 61),Z903,Z903⟩,Z1924,Z2876,Z5162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5202,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,Z6807,Z958,Z958⟩,(R u7 Z1995 7),(R u121 Z2962 121)⟩,⟨⟨(R u71 Z328 71),Z5384,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z7247,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2219,Z3546⟩,⟨⟨Z531,(R Z5536 u29 29),Z531,Z531⟩,⟨(R u32 (R u28 Z1401 28) 32),Z7678,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2448,Z3866⟩,⟨⟨(R u71 Z746 71),Z5800,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1756,Z2667,(R Z5056 u63 63)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5297 u63 63),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z988 28),(R Z6957 u116 116),(R u28 Z988 28),(R u28 Z988 28)⟩,(R Z2053 u36 36),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z363 71),Z5403,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1197 32),Z7294,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2242,Z3672⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5564 u29 29) u45 45),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7723,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2487,(R Z4338 u45 45)⟩,⟨⟨(R Z808 u96 96),Z5850,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u100 Z1846 100),(R (R Z2766 u118 118) u125 125),Z5085⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5324,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1056,(R Z7066 u116 116),Z1056,Z1056⟩,Z2076,Z3328⟩,⟨⟨(R u65 Z422 65),(R Z5421 u29 29),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z7458,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u76 Z2284 76),Z3756⟩,⟨⟨(R Z649 u69 69),(R (R (R Z5583 u29 29) u53 53) u63 63),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z7796 u116 116),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u121 Z2550 121),Z4906⟩,⟨⟨Z875,(R (R Z5870 u53 53) u63 63),Z875,Z875⟩,Z1899,Z2860,(R Z5112 u29 29)⟩⟩,⟨⟨⟨Z270,Z5367,Z270,Z270⟩,⟨(R (R Z1098 u30 30) u54 54),Z7173,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R (R Z2161 u41 41) u46 46) u58 58),Z3422⟩,⟨⟨(R u76 Z479 76),(R (R Z5484 u45 45) u53 53),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1378,Z7518,Z1378,Z1378⟩,(R Z2423 u45 45),Z3795⟩,⟨⟨(R u7 Z707 7),(R Z5760 u63 63),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,Z7845,Z1720,Z1720⟩,Z2623,Z4964⟩,⟨⟨Z908,(R u61 Z6359 61),Z908,Z908⟩,(R (R Z1949 u46 46) u54 54),Z2885,(R (R Z5171 u45 45) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5218 u53 53),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z967,(R Z6879 u116 116),Z967,Z967⟩,(R u71 Z2012 71),(R u121 Z3046 121)⟩,⟨⟨(R u71 Z332 71),(R Z5390 u45 45),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z7273,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2224,Z3613⟩,⟨⟨(R u76 Z573 76),(R (R Z5541 u29 29) u63 63),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7700,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2452,Z4062⟩,⟨⟨Z754,(R Z5811 u53 53),Z754,Z754⟩,Z1765,Z2673,Z5071⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5309 u53 53) u63 63),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,(R Z6990 u116 116),Z1002,Z1002⟩,Z2059,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨(R u71 Z367 71),(R Z5407 u63 63),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1215,Z7339,Z1215,Z1215⟩,Z2254,Z3690⟩,⟨⟨(R Z620 u29 29),(R Z5570 u29 29),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1591,(R Z7730 u116 116),Z1591,Z1591⟩,(R Z2502 u110 110),(R Z4366 u63 63)⟩,⟨⟨(R u65 Z840 65),Z5855,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u100 Z1855 100),(R Z2771 u125 125),Z5092⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5330 u29 29),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1064,Z7091,Z1064,Z1064⟩,(R u121 Z2117 121),Z3353⟩,⟨⟨(R u65 Z430 65),(R (R Z5427 u29 29) u53 53),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z7475,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2332,Z3762⟩,⟨⟨Z654,(R Z5716 u63 63),Z654,Z654⟩,⟨(R u1 Z1672 1),(R Z7825 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2581 u49 49) u54 54) u58 58),Z4927⟩,⟨⟨Z891,(R u61 Z6015 61),Z891,Z891⟩,Z1909,Z2865,Z5146⟩⟩,⟨⟨⟨Z293,(R Z5372 u63 63),Z293,Z293⟩,⟨(R u94 Z1107 94),Z7198,(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R (R Z2185 u110 110) u122 122),Z3430⟩,⟨⟨Z491,(R Z5495 u53 53),Z491,Z491⟩,⟨Z1385,(R Z7603 u116 116),Z1385,Z1385⟩,Z2431,Z3827⟩,⟨⟨(R u7 Z716 7),Z5772,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1740 100),Z2651,(R Z4977 u29 29)⟩,⟨⟨Z912,(R (R u61 Z6695 61) u116 116),Z912,Z912⟩,Z1963,(R (R Z2900 u54 54) u64 64),Z5181⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5186 u63 63),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z6732,Z917,Z917⟩,(R (R Z1976 u110 110) u118 118),(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R Z298 u69 69),Z5377,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1129,Z7233,Z1129,Z1129⟩,Z2196,Z3458⟩,⟨⟨Z519,(R Z5503 u53 53),Z519,Z519⟩,⟨(R Z1390 u92 92),Z7655,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2437,Z3858⟩,⟨⟨(R u7 Z725 7),(R Z5784 u53 53),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u100 Z1749 100),Z2658,Z5040⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5233 u29 29),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,Z6919,Z973,Z973⟩,(R u71 Z2021 71),(R u121 Z3057 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z5396 u45 45) u63 63),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z7283,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2234,Z3642⟩,⟨⟨(R u76 Z581 76),(R Z5548 u29 29),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1487,Z7713,Z1487,Z1487⟩,Z2463,Z4286⟩,⟨⟨(R u76 Z785 76),(R (R Z5833 u45 45) u53 53),(R u76 Z785 76),(R u76 Z785 76)⟩,(R u100 Z1794 100),Z2684,Z5078⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5317,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z7027,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u100 Z2069 100),Z3257⟩,⟨⟨Z387,(R Z5412 u53 53),Z387,Z387⟩,⟨(R Z1230 u96 96),(R Z7393 u116 116),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u76 Z2275 76),Z3710⟩,⟨⟨Z635,(R Z5575 u29 29),Z635,Z635⟩,⟨Z1598,Z7783,Z1598,Z1598⟩,(R u121 Z2535 121),Z4594⟩,⟨⟨(R u65 Z851 65),(R Z5861 u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u100 Z1866 100),Z2853,(R Z5098 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5336 u29 29) u53 53),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1074 u69 69),(R Z7143 u116 116),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u121 Z2126 121),Z3382⟩,⟨⟨Z459,Z5464,Z459,Z459⟩,⟨Z1322,(R Z7484 u116 116),Z1322,Z1322⟩,(R (R Z2344 u110 110) u125 125),Z3778⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5745,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z7832 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z4942⟩,⟨⟨Z899,(R u61 Z6059 61),Z899,Z899⟩,(R Z1921 u69 69),Z2873,Z5155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5191 u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,Z6775,Z948,Z948⟩,(R u7 Z1987 7),(R u121 Z2956 121)⟩,⟨⟨(R u71 Z321 71),(R Z5381 u63 63),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z7244,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2212 u41 41) u59 59),Z3522⟩,⟨⟨(R u76 Z525 76),(R Z5508 u63 63),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z7671 u116 116),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2443,Z3862⟩,⟨⟨(R u71 Z740 71),(R Z5788 u63 63),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u100 Z1753 100),(R Z2662 u116 116),(R Z5052 u53 53)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5276 u63 63),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z984 28),Z6941,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2038,Z3069⟩,⟨⟨(R u7 Z344 7),Z5400,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 Z1191 32),Z7289,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2239,Z3649⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5557 u29 29),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7718,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R (R Z2478 u46 46) u64 64),Z4306⟩,⟨⟨(R u76 Z797 76),Z5845,(R u76 Z797 76),(R u76 Z797 76)⟩,Z1805,Z2758,Z5082⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5321,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z7051 u116 116),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,(R u100 Z2073 100),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z5416 u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),Z7443,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u76 Z2281 76),Z3716⟩,⟨⟨Z644,(R Z5579 u29 29),Z644,Z644⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z7789 u116 116),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u121 Z2544 121),(R Z4670 u63 63)⟩,⟨⟨Z859,(R Z5867 u63 63),Z859,Z859⟩,(R (R u100 Z1870 100) u116 116),Z2857,(R Z5109 u29 29)⟩⟩,⟨⟨⟨Z267,Z5364,Z267,Z267⟩,⟨Z1079,(R Z7165 u116 116),Z1079,Z1079⟩,Z2151,Z3388⟩,⟨⟨(R u76 Z470 76),Z5474,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1346 28),(R Z7499 u116 116),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2401,Z3784⟩,⟨⟨Z689,(R Z5752 u63 63),Z689,Z689⟩,⟨(R u65 Z1704 65),(R Z7838 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4951 u63 63)⟩,⟨⟨Z904,(R u61 Z6183 61),Z904,Z904⟩,Z1928,Z2877,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5204 u53 53),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R Z6816 u116 116),Z961,Z961⟩,(R u7 Z1996 7),(R u121 Z2963 121)⟩,⟨⟨(R u71 Z329 71),(R Z5386 u53 53),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z7260,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2220,Z3566⟩,⟨⟨Z535,(R (R Z5538 u29 29) u53 53),Z535,Z535⟩,⟨(R u28 Z1403 28),(R Z7683 u116 116),(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2449,Z3868⟩,⟨⟨(R u71 Z748 71),(R Z5801 u63 63),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1757,Z2668,Z5057⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5301,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z990 28),Z6978,(R u28 Z990 28),(R u28 Z990 28)⟩,(R Z2055 u36 36),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z364 71),(R Z5404 u53 53),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1200 32),Z7298,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2243,Z3674⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R (R Z5565 u29 29) u45 45) u63 63),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z7725 u116 116),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2489,Z4342⟩,⟨⟨Z811,(R Z5852 u63 63),Z811,Z811⟩,(R u100 Z1848 100),(R (R Z2767 u118 118) u125 125),Z5086⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5325,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1058,Z7069,Z1058,Z1058⟩,Z2080,Z3335⟩,⟨⟨(R u65 Z424 65),(R (R Z5423 u29 29) u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z7459 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u100 Z2285 100),Z3757⟩,⟨⟨(R Z651 u69 69),(R Z5584 u29 29),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z7817 u116 116),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u121 Z2551 121),Z4918⟩,⟨⟨Z877,(R (R Z5871 u53 53) u63 63),Z877,Z877⟩,Z1902,Z2862,(R Z5113 u29 29)⟩⟩,⟨⟨⟨Z286,Z5368,Z286,Z286⟩,⟨(R (R Z1102 u30 30) u54 54),Z7179,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R (R Z2162 u46 46) u58 58),Z3424⟩,⟨⟨(R u76 Z480 76),(R Z5486 u45 45),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1379,(R Z7520 u116 116),Z1379,Z1379⟩,Z2428,Z3799⟩,⟨⟨(R u7 Z710 7),(R Z5766 u45 45),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R Z7848 u116 116),Z1729,Z1729⟩,(R (R Z2634 u49 49) u59 59),(R Z4969 u29 29)⟩,⟨⟨Z909,(R u61 Z6515 61),Z909,Z909⟩,Z1951,Z2888,Z5176⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5220,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z968,Z6888,Z968,Z968⟩,(R u71 Z2013 71),(R u121 Z3047 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5391 u45 45),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1167 71),Z7274,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2226,Z3615⟩,⟨⟨(R u76 Z574 76),(R Z5542 u29 29),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u94 Z1475 94),Z7701,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2453,Z4130⟩,⟨⟨Z758,(R Z5812 u53 53),Z758,Z758⟩,(R Z1787 u36 36),Z2675,(R Z5072 u63 63)⟩⟩,⟨⟨⟨Z87,Z5310,Z87,Z87⟩,⟨Z1008,Z6991,Z1008,Z1008⟩,(R u100 Z2061 100),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z368 71),(R Z5408 u53 53),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1221,(R Z7341 u116 116),Z1221,Z1221⟩,Z2269,Z3691⟩,⟨⟨(R Z621 u45 45),(R (R Z5571 u29 29) u63 63),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1592,Z7731,Z1592,Z1592⟩,(R (R Z2503 u110 110) u128 128),(R Z4414 u29 29)⟩,⟨⟨(R u65 Z843 65),(R Z5856 u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u100 Z1857 100),Z2825,Z5093⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z5331 u29 29),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1067,Z7114,Z1067,Z1067⟩,(R u121 Z2119 121),Z3372⟩,⟨⟨(R u65 Z431 65),(R Z5429 u29 29),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,(R Z7477 u116 116),Z1282,Z1282⟩,Z2334,Z3763⟩,⟨⟨Z657,Z5723,Z657,Z657⟩,⟨(R u65 Z1689 65),Z7826,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2582 u49 49) u54 54) u58 58),Z4931⟩,⟨⟨Z892,(R (R u61 Z6023 61) u116 116),Z892,Z892⟩,Z1911,Z2866,(R Z5147 u63 63)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5373,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1108,(R Z7200 u116 116),Z1108,Z1108⟩,(R Z2186 u122 122),Z3441⟩,⟨⟨Z493,Z5497,Z493,Z493⟩,⟨Z1386,(R Z7628 u116 116),Z1386,Z1386⟩,Z2432,Z3828⟩,⟨⟨(R u7 Z719 7),(R Z5773 u63 63),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1741 100),Z2652,(R (R Z4978 u29 29) u63 63)⟩,⟨⟨Z913,Z6713,Z913,Z913⟩,(R (R Z1971 u110 110) u118 118),(R (R Z2904 u54 54) u64 64),(R Z5182 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5187 u53 53),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z6733,Z926,Z926⟩,(R u7 Z1981 7),(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u7 Z317 7),(R Z5378 u53 53),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z7236 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2198,Z3471⟩,⟨⟨(R u76 Z520 76),(R Z5504 u53 53),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1391 u92 92),Z7656,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2439,Z3859⟩,⟨⟨(R u71 Z733 71),(R (R Z5785 u53 53) u63 63),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u100 Z1750 100),Z2659,(R Z5041 u63 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5234 u29 29) u63 63),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z975 28),Z6925,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u71 Z2022 71),(R u121 Z3058 121)⟩,⟨⟨(R u7 Z341 7),Z5397,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z7285 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2236,Z3644⟩,⟨⟨(R u76 Z583 76),(R Z5549 u29 29),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1499 u125 125),Z7714,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2472,(R Z4297 u53 53)⟩,⟨⟨Z788,(R (R (R Z5834 u45 45) u53 53) u63 63),Z788,Z788⟩,(R u100 Z1796 100),(R Z2687 u36 36),Z5079⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5318,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1022 u92 92) u116 116),Z7030,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z2070,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z5413 u53 53),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1232 u96 96),Z7439,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u100 Z2276 100),Z3712⟩,⟨⟨Z637,(R (R Z5576 u29 29) u63 63),Z637,Z637⟩,⟨(R Z1600 u96 96),(R Z7785 u116 116),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u121 Z2538 121),Z4650⟩,⟨⟨(R u65 Z853 65),(R Z5862 u63 63),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R u100 Z1867 100) u116 116),Z2854,Z5099⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5337 u29 29),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1075 u69 69),(R Z7156 u116 116),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u121 Z2128 121),Z3384⟩,⟨⟨(R Z464 u12 12),Z5466,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u94 Z1331 94),Z7485,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R (R Z2345 u110 110) u125 125),Z3780⟩,⟨⟨Z679,(R Z5748 u53 53),Z679,Z679⟩,⟨(R u65 Z1700 65),(R Z7835 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4946⟩,⟨⟨Z901,(R u61 Z6083 61),Z901,Z901⟩,(R Z1922 u69 69),Z2874,(R Z5156 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5192 u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z952,Z6793,Z952,Z952⟩,(R u7 Z1990 7),(R u121 Z2957 121)⟩,⟨⟨(R u71 Z322 71),(R Z5382 u45 45),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),Z7245,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2213 u41 41) u59 59),Z3525⟩,⟨⟨(R u76 Z526 76),(R Z5532 u29 29),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1398 28),Z7674,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2444,Z3863⟩,⟨⟨(R u71 Z742 71),Z5796,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z1754 100),(R Z2663 u116 116),(R (R Z5053 u53 53) u63 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5283,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z985 28),(R Z6944 u116 116),(R u28 Z985 28),(R u28 Z985 28)⟩,Z2044,Z3071⟩,⟨⟨(R u71 Z361 71),Z5401,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 Z1193 32),(R Z7290 u116 116),(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2240,Z3651⟩,⟨⟨(R u76 Z594 76),(R (R Z5560 u29 29) u45 45),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z7721 u116 116),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R (R Z2480 u46 46) u64 64),(R Z4310 u63 63)⟩,⟨⟨Z799,(R Z5848 u53 53),Z799,Z799⟩,Z1817,Z2761,Z5083⟩⟩,⟨⟨⟨Z141,Z5322,Z141,Z141⟩,⟨Z1053,Z7055,Z1053,Z1053⟩,(R u100 Z2074 100),(R Z3263 u125 125)⟩,⟨⟨(R u65 Z418 65),(R Z5417 u63 63),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z7456,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u100 Z2282 100),Z3718⟩,⟨⟨(R Z646 u69 69),(R (R Z5580 u29 29) u63 63),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z7792 u116 116),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u121 Z2547 121),(R Z4694 u53 53)⟩,⟨⟨Z864,(R Z5868 u63 63),Z864,Z864⟩,Z1871,Z2858,(R Z5110 u29 29)⟩⟩,⟨⟨⟨Z268,(R Z5365 u45 45),Z268,Z268⟩,⟨Z1082,(R Z7168 u116 116),Z1082,Z1082⟩,(R (R (R Z2157 u41 41) u46 46) u58 58),Z3390⟩,⟨⟨(R u76 Z477 76),Z5478,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1347 28),Z7508,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2406,Z3786⟩,⟨⟨(R Z700 u110 110),Z5755,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1706,Z7839,Z1706,Z1706⟩,Z2613,(R Z4952 u29 29)⟩,⟨⟨Z905,(R u61 Z6307 61),Z905,Z905⟩,Z1937,Z2878,(R Z5164 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,(R Z6837 u116 116),Z964,Z964⟩,(R u71 Z2007 71),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z330 71),Z5388,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z7261,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2221,Z3569⟩,⟨⟨Z538,(R Z5539 u29 29),Z538,Z538⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7684,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2450,Z3875⟩,⟨⟨(R u71 Z749 71),Z5805,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1758,Z2670,(R Z5059 u29 29)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5305,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z997,(R Z6980 u116 116),Z997,Z997⟩,(R u100 Z2057 100),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z365 71),Z5405,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1205,Z7300,Z1205,Z1205⟩,Z2245,Z3675⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5566 u29 29),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1553,(R Z7728 u116 116),Z1553,Z1553⟩,Z2498,Z4346⟩,⟨⟨(R u1 Z814 1),(R Z5853 u53 53),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u100 Z1849 100),(R (R Z2769 u118 118) u125 125),(R Z5087 u63 63)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z5326 u63 63),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1060,Z7075,Z1060,Z1060⟩,(R u121 Z2112 121),Z3337⟩,⟨⟨(R u65 Z427 65),(R Z5424 u29 29),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z7470,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u100 (R u76 Z2286 76) 100),Z3759⟩,⟨⟨Z652,(R (R Z5586 u29 29) u63 63),Z652,Z652⟩,⟨Z1659,(R Z7821 u116 116),Z1659,Z1659⟩,Z2556,Z4919⟩,⟨⟨Z879,(R Z5872 u63 63),Z879,Z879⟩,Z1903,Z2863,(R (R Z5114 u29 29) u63 63)⟩⟩,⟨⟨⟨Z287,(R Z5369 u53 53),Z287,Z287⟩,⟨Z1103,(R Z7186 u116 116),Z1103,Z1103⟩,Z2171,Z3425⟩,⟨⟨(R u76 Z481 76),(R (R Z5487 u45 45) u63 63),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1381,(R Z7562 u116 116),Z1381,Z1381⟩,Z2429,Z3823⟩,⟨⟨(R u7 Z713 7),Z5768,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1732,(R Z7849 u116 116),Z1732,Z1732⟩,(R (R Z2635 u49 49) u59 59),(R Z4973 u29 29)⟩,⟨⟨Z910,(R u61 Z6519 61),Z910,Z910⟩,Z1954,Z2897,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5227 u29 29) u45 45),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z6894,Z969,Z969⟩,(R u71 Z2016 71),(R u121 Z3048 121)⟩,⟨⟨(R u7 Z335 7),(R Z5392 u45 45),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z7276 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2230,Z3618⟩,⟨⟨(R u76 Z576 76),(R (R Z5543 u29 29) u45 45),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u94 Z1476 94),Z7702,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2454,Z4162⟩,⟨⟨(R u32 Z761 32),Z5814,(R u32 Z761 32),(R u32 Z761 32)⟩,(R Z1788 u36 36),Z2677,Z5073⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5312 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1017 u92 92),Z7004,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u100 Z2062 100),Z3254⟩,⟨⟨(R u71 Z369 71),Z5409,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1224,Z7349,Z1224,Z1224⟩,(R u100 Z2270 100),Z3696⟩,⟨⟨Z626,(R Z5572 u29 29),Z626,Z626⟩,⟨Z1594,(R Z7732 u116 116),Z1594,Z1594⟩,(R (R Z2504 u110 110) u128 128),Z4562⟩,⟨⟨(R u65 Z845 65),(R Z5858 u53 53),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u100 Z1859 100),Z2832,Z5095⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z5332 u29 29) u45 45),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1070 u69 69),(R Z7116 u116 116),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u121 Z2121 121),Z3373⟩,⟨⟨Z436,(R (R Z5430 u29 29) u63 63),Z436,Z436⟩,⟨Z1288,Z7479,Z1288,Z1288⟩,Z2336,Z3764⟩,⟨⟨Z663,Z5736,Z663,Z663⟩,⟨(R u65 Z1692 65),(R Z7828 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),Z4935⟩,⟨⟨Z894,(R u61 Z6031 61),Z894,Z894⟩,Z1914,Z2868,Z5148⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z5374 u45 45),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u94 Z1113 94),Z7202,(R u94 Z1113 94),(R u94 Z1113 94)⟩,(R (R Z2187 u110 110) u122 122),Z3446⟩,⟨⟨(R Z514 u12 12),(R Z5498 u63 63),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1387,Z7639,Z1387,Z1387⟩,Z2433,Z3829⟩,⟨⟨(R u7 Z720 7),Z5777,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1743,Z2655,Z5010⟩,⟨⟨Z914,Z6715,Z914,Z914⟩,(R Z1973 u118 118),Z2914,(R Z5183 u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23295 ok23295)
