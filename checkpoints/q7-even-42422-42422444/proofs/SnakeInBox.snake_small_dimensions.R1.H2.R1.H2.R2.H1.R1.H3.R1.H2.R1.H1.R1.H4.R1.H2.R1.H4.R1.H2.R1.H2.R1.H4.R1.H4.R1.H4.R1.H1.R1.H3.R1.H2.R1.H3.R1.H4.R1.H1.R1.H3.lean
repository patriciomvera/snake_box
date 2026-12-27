import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s34348 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 7453376409769309945894) (lf 90117)) (node (lf 6644129827) (lf 125355869110316) (lf 6644129827) (lf 6644129827)) (node (lf 1630279) (lf 8412634131997808754742) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 7231952413996934955016) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 900799099506311300) (lf 13691347020) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 128657491050586) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 8412616123096857378880) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726117) (lf 7231871351402665394188) (lf 15906726117) (lf 15906726117))) (node (node (lf 10805715085) (lf 900819990092513334) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930791) (lf 1008900880973791272) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307415701) (lf 8265123241897275113548) (lf 119311307415701) (lf 119311307415701)) (node (lf 1933532) (lf 693636811356061718) (lf 1933532) (lf 1933532))) (node (node (lf 18143888236557) (lf 1117010364392734806) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325111) (lf 7896044227642150830124) (lf 12819325111) (lf 12819325111)) (node (lf 14832853203) (lf 5682263782215928414216) (lf 14832853203) (lf 14832853203)) (node (lf 3326247) (lf 7969786161343779700768) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1138823) (lf 3539303) (lf 7969822198936891752496) (lf 1138823)) (node (lf 15369281699) (lf 109963645616186) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489704943750) (lf 9150593966940080570422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012121219110) (lf 8781541966586139164680) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 80999653353768227677749252) (lf 819740903416971292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 1116978477548240924) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 8486466149786613104704) (lf 7449731147) (lf 7449731147)) (node (lf 16040943823) (lf 7453313345080875483148) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161207443) (lf 918839886428602432) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 1116994970222805032) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384967) (lf 9150566961834990714964) (lf 14564384967) (lf 14564384967)) (node (lf 3449251) (lf 7305703369191469744150) (lf 3449251) (lf 3449251))) (node (node (lf 990879889489084564) (lf 1035953267949748324) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115288670369) (lf 8043699245025388494892) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832804045) (lf 6124994647185017716744) (lf 14832804045) (lf 14832804045)) (node (lf 3408183) (lf 7969741127546529169444) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3473779) (lf 909828285167910968) (lf 1409392645)) (node (lf 1035923583015338118) (lf 136352327729216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125705) (lf 8633977048683239768122) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143297191) (lf 7453151215494289850380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253963) (lf 100059182333963) (lf 253963) (lf 253963)) (node (lf 11879702695) (lf 8486367050803601473564) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 8486421118188385828936) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 7231817312605183361044) (lf 811091) (lf 811091))) (node (node (lf 47832447049751) (lf 1035937874518523976) (lf 47832447049751) (lf 47832447049751)) (node (lf 136902151184567) (lf 981896874993221672) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882133) (lf 8486529212276024311894) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 6789122479731647971354) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 112160655638556) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 9150548925446248644652) (lf 14161584323) (lf 14161584323)) (node (lf 1008926177661403294) (lf 6789122469836043321352) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3178821) (lf 828752496758816804) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 117656804573195) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 117661971955796) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410282221763) (lf 8412697184591615311930) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098570) (lf 7453178237092054122508) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433759) (lf 128651921014824) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 9150548916650155622428) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 8412697192288196706376) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 747678907372978196) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590957988797898440714) (lf 963886877818667092) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564735) (lf 1053962166686400552) (lf 1564735) (lf 1564735)) (node (lf 136904298930389) (lf 9150639026026098540640) (lf 136904298930389) (lf 136904298930389)) (node (lf 3391773) (lf 765696604417376282) (lf 3391773) (lf 3391773))) (node (node (lf 106113677893777) (lf 14362001448) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111478853827) (lf 9150422830154240180278) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913024067) (lf 7453232278088559411208) (lf 6913024067) (lf 6913024067)) (node (lf 3211601) (lf 8781415882289246978086) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 7231916403891613597738) (lf 155659)) (node (lf 11476983971) (lf 102266795671606) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 8412670160794827784246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789637) (lf 8781478916191355863048) (lf 15369789637) (lf 15369789637))) (node (node (lf 106507) (lf 14630871130) (lf 106507) (lf 106507)) (node (lf 1351106279510458380) (lf 128657893703776) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886822541) (lf 7822338327135587500096) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941709) (lf 6494019602851450667020) (lf 1941709) (lf 1941709))) (node (node (lf 11879587985) (lf 1008906381149601846) (lf 11879587985) (lf 11879587985)) (node (lf 30239992635415) (lf 918834384642424872) (lf 30239992635415) (lf 30239992635415)) (node (lf 972894631594852500) (lf 9150593979034708475980) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1958079) (lf 6272631657866327261206) (lf 1958079) (lf 1958079))) (node (node (lf 1279039888305635340) (lf 1026940571136852058) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819292319) (lf 8633913990591875072044) (lf 12819292319) (lf 12819292319)) (node (lf 14698569931) (lf 6493920521460625080328) (lf 14698569931) (lf 14698569931)) (node (lf 3244331) (lf 7305766425083811184672) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3457387) (lf 882802289357127728) (lf 1204363)) (node (lf 1026915284114751620) (lf 123157785346106) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 9150620988537844842550) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007335) (lf 8781623031379431981064) (lf 15504007335) (lf 15504007335))) (node (node (lf 95118293082253) (lf 918820095219302428) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 9150359765465805717532) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 8412724209487914467392) (lf 16040714443) (lf 16040714443)) (node (lf 1958095) (lf 7969876222341210996748) (lf 1958095) (lf 1958095))) (node (node (lf 46731190509587) (lf 1035933474257109003) (lf 46731190509587) (lf 46731190509587)) (node (lf 855785096552431766) (lf 981890277923356712) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441649815) (lf 9150593983432754987092) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 828744800177422358) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 1117018061242564708) (lf 1302559) (lf 1302559)) (node (lf 869299194036617376) (lf 9150503889449974857772) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101288663) (lf 7231799291609604079624) (lf 15101288663) (lf 15101288663)) (node (lf 3391803) (lf 7453250307880231714852) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 7969876249829001691198) (lf 4630814725)) (node (lf 26940786663461) (lf 119860189937736) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490495625) (lf 8633995063081749282874) (lf 13490495625) (lf 13490495625)) (node (lf 15504023753) (lf 5682272791614206427148) (lf 15504023753) (lf 15504023753))) (node (node (lf 81605370723245044590002182) (lf 109955994943499) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 7896107269240841109532) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 8043735289215570313288) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 6125039689778361270292) (lf 2023651) (lf 2023651))) (node (node (lf 10256777044239291965446) (lf 954875280248963148) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638576050203) (lf 963886874261880872) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 8412724223781565628506) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195157) (lf 7969714100451206758426) (lf 3195157) (lf 3195157))) (node (node (lf 1564831) (lf 123155772080156) (lf 1564831) (lf 1564831)) (node (lf 15235342531) (lf 9150566939844758159404) (lf 15235342531) (lf 15235342531)) (node (lf 6510288929) (lf 7969714090555602108424) (lf 6510288929) (lf 6510288929)) (node (lf 3162439) (lf 882795692287361060) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 10470121500) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 126458065109076) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478226456714) (lf 8634085135074296856634) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407546245291) (lf 6789122472035066576908) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187857) (lf 900814492802809900) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 9150593952646429409308) (lf 12953460909) (lf 12953460909)) (node (lf 1531272257522516036) (lf 8412724213885960978504) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023607) (lf 855765298430066708) (lf 2023607) (lf 2023607))) (node (node (lf 102814874558611) (lf 1026937272333533268) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893935505438) (lf 1053965465221333032) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1008925627905638600) (lf 5460866824533992112136) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3522845) (lf 7305793443383040573466) (lf 3522845) (lf 3522845))) (node (node (lf 864779649745649808) (lf 15435874344) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377215173) (lf 8265006136212335362102) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772459235) (lf 6494019600652427411464) (lf 15772459235) (lf 15772459235)) (node (lf 3375445) (lf 7453277330577507614758) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3391845) (lf 7453313361573549899818) (lf 548883)) (node (lf 1351717) (lf 116560447045686) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 8486466144289054965814) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 7305793433487435923464) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155211) (lf 15301959780) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 136354743648356) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097464460) (lf 7896161332227578953792) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906480301) (lf 7453250294686092181516) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 1035927978913873974) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 864793387331960872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 9150621000632472748108) (lf 48934106488855) (lf 48934106488855)) (node (lf 794689) (lf 7231862349700968775702) (lf 794689) (lf 794689))) (node (node (lf 121506840682651) (lf 1026943869403299936) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356228129) (lf 9150449846254446313516) (lf 35738356228129) (lf 35738356228129)) (node (lf 990912328639266970) (lf 7305577260705321746440) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457325) (lf 891800692518862880) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3244399) (lf 972874282441506864) (lf 1597587)) (node (lf 56628540153895) (lf 112163071557696) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852101) (lf 9150449853951027707962) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 6051198665889813790732) (lf 16577781959) (lf 16577781959))) (node (node (lf 6346382602072256233604) (lf 1008892087498440732) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 9150404801462079504412) (lf 7449485359) (lf 7449485359)) (node (lf 44535523156041) (lf 9150611986836148224064) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943791) (lf 972854491232206860) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312403) (lf 918844284206678088) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220062870) (lf 918844280247222312) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 118211661586583) (lf 9150639019429028773972) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 7969876227838769135638) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 1117019159478976523) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 8412670155297269645356) (lf 5033730115) (lf 5033730115)) (node (lf 1843407) (lf 5903651732698609958920) (lf 1843407) (lf 1843407)) (node (lf 3522875) (lf 7010555471708161441828) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 909834882237677636) (lf 13221568645)) (node (lf 26940786663433) (lf 128656283091016) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829174317131) (lf 8486457139288823463994) (lf 58829174317131) (lf 58829174317131)) (node (lf 2040037) (lf 6051225687487578062860) (lf 2040037) (lf 2040037))) (node (node (lf 1433745) (lf 116557561364520) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 9150485866255372320796) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 8634031099575349706824) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 7231844334202947633172) (lf 2023543) (lf 2023543))) (node (node (lf 963857191810515078) (lf 981896878281670732) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1414164371814563866) (lf 1053958868151468072) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12691792317210438565960) (lf 9150612001129799385178) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227927) (lf 6272640667264605274138) (lf 3227927) (lf 3227927))) (node (node (lf 10625612834976808796176) (lf 136349911810076) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1613893) (lf 9150593961442522431532) (lf 1613893) (lf 1613893)) (node (lf 15101304993) (lf 7231862342004387381256) (lf 15101304993) (lf 15101304993)) (node (lf 3293511) (lf 972867685371740196) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630343) (lf 11543863340) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 123159664394326) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 9150611983537613340730) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411765419) (lf 7453205258689818394636) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957261) (lf 963864887317676076) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 9150638988642703196188) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237843) (lf 8486529204579442917448) (lf 121510599237843) (lf 121510599237843)) (node (lf 2039929) (lf 891794095449096212) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 1117009264881107028) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405487) (lf 1117019159478976552) (lf 106115691405487) (lf 106115691405487)) (node (lf 1117015867454554312) (lf 6051162634893771505672) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277089) (lf 7305649331493499338784) (lf 3277089) (lf 3277089))) (node (node (lf 1008911880453079184) (lf 102266124582956) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311429) (lf 7896107283534492270646) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 7305676339897124077576) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 7453313359374526644262) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 891806190077001770) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 126456051843126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 9150566945342316298294) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 56631493189671) (lf 8781532959386884407304) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155085) (lf 16644104312) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 864776894657396764) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 8634031095177303195712) (lf 5436465227) (lf 5436465227)) (node (lf 1648378493358686254) (lf 7305703363693911605260) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10134659219) (lf 963872583899070522) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 963872580610506792) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104419557713788950) (lf 8634040113371674230868) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227907) (lf 7231871356900223533078) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 1053965467436007520) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362477601) (lf 8265042159511796252716) (lf 4362477601) (lf 4362477601)) (node (lf 14832853149) (lf 8781316786604770230280) (lf 14832853149) (lf 14832853149)) (node (lf 3244337) (lf 7010510435711887654948) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3482023) (lf 882806687403638840) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 123158187999296) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119310502125765) (lf 8043681238323460374586) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143526567) (lf 6789068428839538032652) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980775231620) (lf 1035913685531148316) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 7527136358968959959068) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 7896125307828606435400) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941681) (lf 6125012668180596998164) (lf 1941681) (lf 1941681))) (node (node (lf 14295408773) (lf 981894679258415176) (lf 14295408773) (lf 14295408773)) (node (lf 66524279136297) (lf 1026930672914726952) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076770979996205891734) (lf 8412724221582542372950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293453) (lf 909809593470238742) (lf 3293453) (lf 3293453))) (node (node (lf 10805829783) (lf 100066027552796) (lf 10805829783) (lf 10805829783)) (node (lf 6644359235) (lf 8043744281021662281772) (lf 6644359235) (lf 6644359235)) (node (lf 1794255) (lf 7305604282303086018568) (lf 1794255) (lf 1794255)) (node (lf 3309887) (lf 7969786163542802956324) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 909835981749305414) (lf 11074183301)) (node (lf 31338833158153) (lf 123158993305676) (lf 31338833158153) (lf 31338833158153)) (node (lf 99739700883462732043010058) (lf 8265105217603160948794) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136354878750920) (lf 6789095450437302304780) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1695883) (lf 123154631229480) (lf 1695883) (lf 1695883)) (node (lf 26941055115281) (lf 8265096193911231774748) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134467) (lf 8412679177889687191624) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 7969714097152671875092) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 1035940071326973963) (lf 1269787) (lf 1269787)) (node (lf 12752216218) (lf 1053959967663112232) (lf 12752216218) (lf 12752216218)) (node (lf 123709622509769) (lf 8634103170363527299168) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195163) (lf 6494019610548032061466) (lf 3195163) (lf 3195163))) (node (node (lf 10625756967207516209168) (lf 12885426216) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 55531042054213) (lf 9150620983040286703660) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 6272640657369000624136) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 7231889380094826070054) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760605864921497911300) (lf 12886007872) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 136353804124246) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920104516) (lf 7822320312737077985344) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071986469458493610) (lf 7453223273088327909388) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288604689) (lf 1035922479140667403) (lf 3288604689) (lf 3288604689)) (node (lf 12349374612) (lf 900814488306286632) (lf 12349374612) (lf 12349374612)) (node (lf 121510330785941) (lf 9150620998433449492552) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130745) (lf 1071938082557263892) (lf 16712130745) (lf 16712130745))) (node (node (lf 8043618171440365453450) (lf 1026938371845161046) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575607) (lf 8043600165833586163756) (lf 12953575607) (lf 12953575607)) (node (lf 190221619183642) (lf 630578719991365640) (lf 190221619183642) (lf 190221619183642)) (node (lf 3211559) (lf 7969741125347505913888) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 116559775957036) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 8633977046484216512566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8634112179769926238370) (lf 7305703361494888349704) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490135) (lf 7305793449980110340134) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 891803991053746214) (lf 155653)) (node (lf 11208532131) (lf 126455380754476) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 9150503894947532996662) (lf 47834058006599) (lf 47834058006599)) (node (lf 1603336999258325028) (lf 7305739390291907379208) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 109960357789828) (lf 14228185172) (lf 109960357789828) (lf 109960357789828)) (node (lf 24741897609229) (lf 136354072559706) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 8486403099391829803072) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 7305658327697637818380) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879456909) (lf 918834388870463542) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930775) (lf 1035922479140667432) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510330671253) (lf 9150566957436944203852) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023663) (lf 7305631311597431685142) (lf 2023663) (lf 2023663))) (node (node (lf 15944730714125) (lf 1008926172627337306) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 8043618180232095678508) (lf 12819325103) (lf 12819325103)) (node (lf 14832853195) (lf 5903624711100845686792) (lf 14832853195) (lf 14832853195)) (node (lf 3424553) (lf 7305739403486046912544) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1204359) (lf 3359083) (lf 7305766433879904206896) (lf 1204359)) (node (lf 11611185285) (lf 112162668904506) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 8486529194683838267446) (lf 1646665) (lf 1646665)) (node (lf 13208400238163494748198) (lf 909801896888844296) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 81000833945388945089052676) (lf 864776899690758172) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 7379472334386467536924) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 9150548936441364922432) (lf 7449731143) (lf 7449731143)) (node (lf 16040943791) (lf 7969822179145682452492) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 981890281211904064) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 900825483422728232) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577667287) (lf 8412724220483030745172) (lf 16577667287) (lf 16577667287)) (node (lf 3547567) (lf 792716003158392854) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489084556) (lf 1053967666190827620) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115624272048) (lf 8265060173910305767468) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832803997) (lf 6272568599774962565128) (lf 14832803997) (lf 14832803997)) (node (lf 3424567) (lf 6494019616045590200356) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3506547) (lf 7969903268128231079992) (lf 2483134469)) (node (lf 1035927981061849222) (lf 112163608428616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512009) (lf 9150485882748046737466) (lf 13490512009) (lf 13490512009)) (node (lf 135805189808295) (lf 666609716033650700) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385055) (lf 100064886702120) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 8633941003393546321948) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 8633995070778330677320) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 7305604288900155785236) (lf 811059) (lf 811059))) (node (node (lf 10256632915856606773254) (lf 1035937872303685643) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 1008918473160097832) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348809) (lf 9150611998930776129622) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293455) (lf 7010483408616565243930) (lf 3293455) (lf 3293455))) (node (node (lf 1302683) (lf 116558702215196) (lf 1302683) (lf 1302683)) (node (lf 15235326147) (lf 8265123224305089069100) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 7231844327605877866504) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 7969822192339821985828) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73735) (lf 123154362793995) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 119860995244116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314784459) (lf 9150566947541339553850) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545429098538) (lf 7969687071156861091852) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695903) (lf 128652189450280) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 9150566931048665137180) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 8486484168583169130568) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 6494019607249497178132) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897410068490) (lf 981901276328181844) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 1117012562409111592) (lf 35738356244535) (lf 35738356244535)) (node (lf 136903762026697) (lf 9150621013826612281444) (lf 136903762026697) (lf 136903762026697)) (node (lf 3440925) (lf 7453313352777456877594) (lf 3440925) (lf 3440925))) (node (node (lf 123705863938193) (lf 14630469672) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311491) (lf 7379562420672666271798) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913024035) (lf 747672310303211528) (lf 6913024035) (lf 6913024035)) (node (lf 3244369) (lf 6789194543922755797030) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3490145) (lf 7305703380186586021930) (lf 286731)) (node (lf 15235080355) (lf 105565330604086) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 9150539923744552026166) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789605) (lf 7231979435594699227144) (lf 15369789605) (lf 15369789605))) (node (node (lf 221195) (lf 15033491552) (lf 221195) (lf 221195)) (node (lf 1351104630041640972) (lf 136354475212896) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062970472097464516) (lf 8043699256020504772672) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941677) (lf 6789167508031340363788) (lf 1941677) (lf 1941677))) (node (node (lf 792721505079361672) (lf 1008906381418037302) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 34638307581975) (lf 963870381587218472) (lf 34638307581975) (lf 34638307581975)) (node (lf 990909030104334484) (lf 8486529206778466173004) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16510730430) (lf 6493992586751244533782) (lf 16510730430) (lf 16510730430))) (node (node (lf 1279038238836817932) (lf 1035947767908483083) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7084410014100092207262) (lf 9150422824656682041388) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14698569883) (lf 6789068426640514777096) (lf 14698569883) (lf 14698569883)) (node (lf 3260715) (lf 7305793446681575456800) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3506539) (lf 7969876242132420296752) (lf 1335435)) (node (lf 30239321546787) (lf 125356808634426) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933703852103) (lf 9150639002936354357302) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 5534689831825006821388) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479126669) (lf 954848892238331932) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 7379517370382741323804) (lf 3288719403) (lf 3288719403)) (node (lf 1695943) (lf 8486511185782886891584) (lf 1695943) (lf 1695943)) (node (lf 1958063) (lf 891789697402585100) (lf 1958063) (lf 1958063))) (node (node (lf 1243008891726479364) (lf 1053947875249963072) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1107989974287311014) (lf 1008911876090232872) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415255) (lf 8486529211176512684116) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227913) (lf 7969822184643240591382) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 1053968763756265483) (lf 2214846491) (lf 2214846491)) (node (lf 106115221553312) (lf 7896161321232462676012) (lf 106115221553312) (lf 106115221553312)) (node (lf 1843419) (lf 7305586267904576503816) (lf 1843419) (lf 1843419)) (node (lf 3440955) (lf 7969759141945038684196) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 891817185193279550) (lf 9463472261)) (node (lf 31338833174565) (lf 123158724870216) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564270217) (lf 9150503897146556252218) (lf 14564270217) (lf 14564270217)) (node (lf 2040039) (lf 7231799293808627335180) (lf 2040039) (lf 2040039))) (node (node (lf 1187979) (lf 112159246352424) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 8265042150715703230492) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 8265096218100487585864) (lf 5839151171) (lf 5839151171)) (node (lf 2023635) (lf 6272613642368306118676) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279781031942) (lf 954875280517398604) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 981901273039798312) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769429) (lf 8486511200076538052698) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227925) (lf 6272631660065350516762) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 125354795368476) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 8412724198492798189612) (lf 14161633475) (lf 14161633475)) (node (lf 6510223393) (lf 6272631650169745866760) (lf 6510223393) (lf 6510223393)) (node (lf 3211591) (lf 7969876235535350530084) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 1105960) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 128657088397396) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058123378647646346) (lf 9150593969139103825978) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 130307900334283) (lf 7010483400919983849484) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1140957193) (lf 918828891312324652) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 8634103132980131954716) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522515988) (lf 8486511190180933402696) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577781975) (lf 7305793440084505690132) (lf 16577781975) (lf 16577781975))) (node (node (lf 120407060603027) (lf 1026937272601968724) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732417495893667069982) (lf 1117015860944044072) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1117015867454570708) (lf 5534653800828964536328) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178785) (lf 7969876230037792391194) (lf 3178785) (lf 3178785))) (node (node (lf 1008894837821505680) (lf 15704342568) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111478853765) (lf 9150449851752004452406) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 6789167505832317108232) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 7969786164642314584102) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 7969822195638356869162) (lf 548899)) (node (lf 24741763391493) (lf 117659958689846) (lf 24741763391493) (lf 24741763391493)) (node (lf 127007486173379) (lf 9150548930943806783542) (lf 127007486173379) (lf 127007486173379)) (node (lf 15369543845) (lf 7453367386077380771848) (lf 15369543845) (lf 15369543845))) (node (node (lf 1269899) (lf 15436144742) (lf 1269899) (lf 1269899)) (node (lf 130304007577771) (lf 128658296356966) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 8043735284817523802176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 7969759128750899150860) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 1053942377691824182) (lf 1812127763) (lf 1812127763)) (node (lf 93696104703966975552176150) (lf 900822184887795752) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 47834326425623) (lf 9150639015030982262860) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 7305649325995941199894) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 1026943869671735392) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 7527172396562072010796) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305051) (lf 7453151213295266594824) (lf 15101305051) (lf 15101305051)) (node (lf 3522861) (lf 6272640672762163413028) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3285391) (lf 8781623053369664536624) (lf 1597603)) (node (lf 56628540203047) (lf 116561118134336) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 7527172404258653405242) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 6124985642184786214924) (lf 16577781927) (lf 16577781927))) (node (node (lf 7526974222789667537028) (lf 1008892087766876188) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 8264979100320919928860) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 9150620994035402981440) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911023) (lf 8781623033578455236620) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408787) (lf 918844284475113544) (lf 14295408787) (lf 14295408787)) (node (lf 1515577) (lf 954873077803057192) (lf 1515577) (lf 1515577)) (node (lf 16577650887) (lf 8265123247394833252438) (lf 16577650887) (lf 16577650887)) (node (lf 3178765) (lf 7453376400973216923670) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 1117021359777448042) (lf 4228112411) (lf 4228112411)) (node (lf 6644342851) (lf 8486457131592242069548) (lf 6644342851) (lf 6644342851)) (node (lf 1843359) (lf 6272586614173472079880) (lf 1843359) (lf 1843359)) (node (lf 3162431) (lf 7231916400593078714404) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 972885277557784644) (lf 10000375941)) (node (lf 31338833174537) (lf 136352864600136) (lf 31338833174537) (lf 31338833174537)) (node (lf 58829040083011) (lf 8634031091878768312378) (lf 58829040083011) (lf 58829040083011)) (node (lf 1876169) (lf 6125012663782550487052) (lf 1876169) (lf 1876169))) (node (node (lf 1695889) (lf 119855827861544) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 8265060165114212745244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 9150539933640156676168) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 7305631310497920057364) (lf 8121147495) (lf 8121147495))) (node (node (lf 963870385950048390) (lf 1008918476045942860) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414162721943142426) (lf 1117009263874179112) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709622509781) (lf 9150621008329054142554) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277079) (lf 7453232287984164061210) (lf 3277079) (lf 3277079))) (node (node (lf 10625756950164884652048) (lf 11543085096) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 42336097181763) (lf 8634103141776224976940) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101272225) (lf 7305649318299359805448) (lf 15101272225) (lf 15101272225)) (node (lf 3342663) (lf 6494019617145101828134) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134926016521) (lf 12214919222) (lf 40134926016521) (lf 40134926016521)) (node (lf 6862972516324592599178) (lf 125358687682646) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 9150620990736868098106) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207851638955) (lf 7969714092754625363980) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214731785) (lf 963864887586111532) (lf 2214731785) (lf 2214731785)) (node (lf 12416491669) (lf 819749693805658152) (lf 12416491669) (lf 12416491669)) (node (lf 119311307530437) (lf 8634103157169387765832) (lf 119311307530437) (lf 119311307530437)) (node (lf 8120901689) (lf 7969885233938512265236) (lf 8120901689) (lf 8120901689))) (node (node (lf 6862900449933387776138) (lf 1117009265149542484) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405471) (lf 1117021358502264872) (lf 106115691405471) (lf 106115691405471)) (node (lf 1794139) (lf 6272523563778688778248) (lf 1794139) (lf 1794139)) (node (lf 3293473) (lf 7969732118148251156512) (lf 3293473) (lf 3293473))) (node (node (lf 1008911880453062800) (lf 105564659515436) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377182341) (lf 8043681236124437119030) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 7969759126551875895304) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 828753596270444582) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 7305739412282139934768) (lf 1204357)) (node (lf 10773348921001831055364) (lf 128655075131446) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486430125394151096454) (lf 8412724203990356328502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 7453376393276635529224) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42334217707533) (lf 16644137080) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577765) (lf 900805692213231644) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 9150539929242110165056) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 792710505600253964) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403094675) (lf 1035930175722176523) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 981886979388424232) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384979) (lf 9150548947436481200212) (lf 14564384979) (lf 14564384979)) (node (lf 3252619) (lf 7305658333195195957270) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682645) (lf 1117015861950873696) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691389105) (lf 8412616112101741101100) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305045) (lf 5682272789415183171592) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 7231871364596804927524) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 7969876246530466807864) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 125357211287616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 8265042167208377647162) (lf 13490512069) (lf 13490512069)) (node (lf 127008828350631) (lf 7010429357724455305228) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 1053928084040663068) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 7896071240443822080028) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 8043699260418551283784) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15973843120) (lf 6272586620770541846548) (lf 15973843120) (lf 15973843120))) (node (node (lf 954848892909928580) (lf 1008916277022687304) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023593) (lf 1053952271081603112) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777753) (lf 8486511197877514797142) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 972859988790345750) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 102265050841116) (lf 12819112095) (lf 12819112095)) (node (lf 97322144410151951708749891) (lf 8265105209906579554348) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1794207) (lf 693629114774667272) (lf 1794207) (lf 1794207)) (node (lf 3350935) (lf 8781442902787499622436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 1105931) (lf 7969903275824812474438) (lf 13221666949)) (node (lf 31339370061833) (lf 125358016593996) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291179273090748661770) (lf 8412679170193105797178) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 7010456379322219577356) (lf 1925227) (lf 1925227))) (node (node (lf 1302663) (lf 125353654517800) (lf 1302663) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 8412670146501176623132) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430134419) (lf 8634040106774604464200) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 7305649324896429572116) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738724379) (lf 1053954472319729740) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155389082) (lf 1117010363385823272) (lf 104466155389082) (lf 104466155389082)) (node (lf 136904298930391) (lf 9150612004428334268512) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277083) (lf 6789167515727921758234) (lf 3277083) (lf 3277083))) (node (node (lf 106113677910173) (lf 13422362664) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042086981) (lf 9150638997438796218412) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 6789149491433807593480) (lf 6913040483) (lf 6913040483)) (node (lf 3457357) (lf 7453250308979743342630) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205152083120300038) (lf 13422878792) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8633913991695749628042) (lf 123159932829786) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495239061920104460) (lf 7896107289032050409536) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1062978719843958954) (lf 7969732107153134878732) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5436088337) (lf 1053936879865249836) (lf 5436088337) (lf 5436088337)) (node (lf 1343636) (lf 918828887084204072) (lf 1343636) (lf 1343636)) (node (lf 117112149942421) (lf 9150639012831959007304) (lf 117112149942421) (lf 117112149942421)) (node (lf 16711884985) (lf 5903651740395191353366) (lf 16711884985) (lf 16711884985))) (node (node (lf 8043618172539877081226) (lf 1035945571099918422) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575599) (lf 8264961094718503436332) (lf 12953575599) (lf 12953575599)) (node (lf 190221619118106) (lf 7969624018563054534664) (lf 190221619118106) (lf 190221619118106)) (node (lf 3227943) (lf 7305676353091263610912) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 117659287601196) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 9150485880549023481910) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 792708306576998408) (lf 1876069) (lf 1876069)) (node (lf 3178841) (lf 7453367402570055188518) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 7969885243834116915238) (lf 286725)) (node (lf 11476967587) (lf 128654404042796) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 7896161326730020814902) (lf 56630687899719) (lf 56630687899719)) (node (lf 195719848296484) (lf 828737103596027912) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 109960827576454) (lf 14362402902) (lf 109960827576454) (lf 109960827576454)) (node (lf 26941055082509) (lf 125359358771296) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 8633977051981774651456) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 7453232280287582666764) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715081) (lf 954863185621057590) (lf 10805715081) (lf 10805715081)) (node (lf 31339772698647) (lf 1053936877918584872) (lf 31339772698647) (lf 31339772698647)) (node (lf 990910679573217476) (lf 8412724216084984234060) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16577847487) (lf 720658409120333846) (lf 16577847487) (lf 16577847487))) (node (node (lf 18143888187405) (lf 1026940570868416602) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325087) (lf 8264979109117012951084) (lf 12819325087) (lf 12819325087)) (node (lf 14832853147) (lf 6051198663690790535176) (lf 14832853147) (lf 14832853147)) (node (lf 3162411) (lf 7453313356075991760928) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335431) (lf 3391851) (lf 7969849220534656024624) (lf 1335431)) (node (lf 15369347237) (lf 116560715481146) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453701) (lf 8634103147273783115830) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911075) (lf 7969903241739952013320) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000834017446539126980612) (lf 900805696709787676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 7895981168451274506268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893198023) (lf 8265123235300205346880) (lf 13893198023) (lf 13893198023)) (node (lf 1958119) (lf 7305766414088694906892) (lf 1958119) (lf 1958119))) (node (node (lf 945840594210685075) (lf 1008911878707740736) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 135802505322647) (lf 918839882200645672) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384919) (lf 8486511196778003169364) (lf 14564384919) (lf 14564384919)) (node (lf 3383707) (lf 7969786155846221561878) (lf 3383707) (lf 3383707))) (node (node (lf 990878240020267148) (lf 1053967666459263076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624272032) (lf 8412634126500250615852) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832738461) (lf 6493929528659879837704) (lf 14832738461) (lf 14832738461)) (node (lf 3522871) (lf 7010528450110397169700) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3539315) (lf 972878680488017976) (lf 2483200005)) (node (lf 1035927981531652230) (lf 116561655005256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564270277) (lf 8265060181606887161914) (lf 14564270277) (lf 14564270277)) (node (lf 9076870067985174806694) (lf 7969660049559096819724) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647199) (lf 102263909990440) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 9150449837458353291292) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 9150503904843137646664) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 693635711844433940) (lf 679987) (lf 679987))) (node (node (lf 10256777031044682629126) (lf 1053952273296474184) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136352328261814) (lf 1026932871938015272) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769431) (lf 9150621006130030886998) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326223) (lf 7231844337501482516506) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 117658213859356) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 8412697176895033917484) (lf 13624729795) (lf 13624729795)) (node (lf 6510288977) (lf 7305631303900850290696) (lf 6510288977) (lf 6510288977)) (node (lf 3227973) (lf 7305766427282834440228) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 126452897726475) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 123159530176596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 8412724206189379584058) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545428901930) (lf 6125039685380314759180) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695919) (lf 136348770959400) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 8412724189696705167388) (lf 12953460911) (lf 12953460911)) (node (lf 48933972369477) (lf 8634058121173113978952) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023655) (lf 7305739396888977145876) (lf 2023655) (lf 2023655))) (node (node (lf 87421711769747) (lf 1008922873824018516) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576148527) (lf 1026943867054456872) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904298930377) (lf 9150639028225121796196) (lf 136904298930377) (lf 136904298930377)) (node (lf 3473693) (lf 828746999200677914) (lf 3473693) (lf 3473693))) (node (node (lf 123708011454621) (lf 15033172008) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182403) (lf 7822284278442500816950) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181459523) (lf 7969741112153366380552) (lf 7181459523) (lf 7181459523)) (node (lf 3293521) (lf 7231916401692590342182) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 7969786166841337839658) (lf 548875)) (node (lf 15235113123) (lf 109963377180726) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 8265105215404137693238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909316706469) (lf 7305766411889671651336) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 352267) (lf 15033524320) (lf 352267) (lf 352267)) (node (lf 1351106279510409228) (lf 126459138850916) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 990904631520952460) (lf 8265060184905422045248) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906676941) (lf 7231889365801174908940) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 1026920779659116598) (lf 1204243) (lf 1204243)) (node (lf 65425170161703) (lf 1008906378532012072) (lf 65425170161703) (lf 65425170161703)) (node (lf 990910679573102740) (lf 9150611993433217990732) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 991329) (lf 6789140491931134230550) (lf 991329) (lf 991329))) (node (node (lf 1279039888305586188) (lf 1053962168901124186) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581121) (lf 7379562415175108132908) (lf 1581121) (lf 1581121)) (node (lf 14698504347) (lf 7010429355525432049672) (lf 14698504347) (lf 14698504347)) (node (lf 3309867) (lf 882793493264105504) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3539307) (lf 891809488611885104) (lf 1597579)) (node (lf 30239724216359) (lf 136351925076026) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 7379562422871689527354) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 5682263784414951669772) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552868493) (lf 963856091493089308) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 8264961085922410414108) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 8634085138372831739968) (lf 16040714439) (lf 16040714439)) (node (lf 16040943847) (lf 7969885229540465754124) (lf 16040943847) (lf 16040943847))) (node (node (lf 10182981046450943836164) (lf 1116998270033264704) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107989974287310998) (lf 1053947873035026472) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14430134471) (lf 9150611997831264501844) (lf 14430134471) (lf 14430134471)) (node (lf 3260681) (lf 7305793441184017317910) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 1053968765970890854) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 8043735273822407524396) (lf 1597507) (lf 1597507)) (node (lf 15101255887) (lf 675614716265152520) (lf 15101255887) (lf 15101255887)) (node (lf 3473723) (lf 8781415881189735350308) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 891820483728162884) (lf 10000343173)) (node (lf 22542605918217) (lf 125357748158536) (lf 22542605918217) (lf 22542605918217)) (node (lf 972888033719779464) (lf 7896161328929044070458) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1892553) (lf 7305586270103599759372) (lf 1892553) (lf 1892553))) (node (node (lf 1187975) (lf 112159514787880) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 8412616103305648078876) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 8412670170690432434248) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 6789122476433113088020) (lf 1859795) (lf 1859795))) (node (node (lf 118209782145171) (lf 963882479503720524) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629418) (lf 1008922871206674472) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865737) (lf 9150593986731289870426) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162391) (lf 6493992588950267789338) (lf 3162391) (lf 3162391))) (node (node (lf 35736342749213) (lf 126454307012636) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235375299) (lf 8486511174787770613804) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401054597152) (lf 6493992579054663139336) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227975) (lf 891802891542118436) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 327691) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 136353669906516) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478159274122) (lf 8486529196882861523002) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962059) (lf 7231844329804901122060) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731789) (lf 954857688062918700) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 9150611967044938924060) (lf 12953460881) (lf 12953460881)) (node (lf 1531270608053633044) (lf 8634085142770878251080) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 882786896194338836) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073885339) (lf 1035944471588290644) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732412989545260630046) (lf 1035953265466703912) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1117012018962530504) (lf 5682227753418909384712) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3211553) (lf 891797393983979546) (lf 3211553) (lf 3211553))) (node (node (lf 1008911880453079196) (lf 16643981352) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125908377247941) (lf 7527172402059630149686) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 7010528434717234380808) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 7231952430489609371686) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 7453340383171314171946) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 123157516910646) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023044291) (lf 8265123229802647207990) (lf 127008023044291) (lf 127008023044291)) (node (lf 1062975421309026468) (lf 882780299124572168) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1400971) (lf 15704580202) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 136354877866086) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097415308) (lf 8265096213702441074752) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503516619794991923246) (lf 6789194529629104635916) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3422740499) (lf 864793392365174842) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091751) (lf 918836583665713192) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 8265105231896812109908) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 738672807629848598) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 1035951068658057312) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592289) (lf 7822320301741961707564) (lf 4362592289) (lf 4362592289)) (node (lf 14832853205) (lf 666607517010395144) (lf 14832853205) (lf 14832853205)) (node (lf 3178801) (lf 6494001601647080685604) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7305766438277950718008) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 117660629778496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 7822320309438543102010) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 6272559594774731063308) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046280383705464964) (lf 1026906486276390940) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 9150422815860589019164) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 9150639008433912496192) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958125) (lf 5682272796012252938260) (lf 1958125) (lf 1958125))) (node (node (lf 10537312389) (lf 954873081494143048) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558569) (lf 981894675969933352) (lf 35737953558569) (lf 35737953558569)) (node (lf 14430036119) (lf 8412697199984778100822) (lf 14430036119) (lf 14430036119)) (node (lf 3195149) (lf 891795194960723990) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 10469310492) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 8634031084182186917932) (lf 5033746499) (lf 5033746499)) (node (lf 1794263) (lf 6789095448238279049224) (lf 1794263) (lf 1794263)) (node (lf 3244351) (lf 7305703376888051138596) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 1071964470836330564) (lf 11074117765)) (node (lf 31339370061861) (lf 116561923440716) (lf 31339370061861) (lf 31339370061861)) (node (lf 58829979623499) (lf 9150539925943575281722) (lf 58829979623499) (lf 58829979623499)) (node (lf 16711983305) (lf 6272586616372495335436) (lf 16711983305) (lf 16711983305))) (node (node (lf 1302667) (lf 119856096297000) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 8633995046589074866204) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 8043744296414825070664) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 7453205263087864905748) (lf 8121147479) (lf 8121147479))) (node (node (lf 963870386419851398) (lf 1026932874287022156) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015911211163) (lf 981902372551442472) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441764553) (lf 9150639022727563657306) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293463) (lf 747682205907861530) (lf 3293463) (lf 3293463))) (node (node (lf 87046201075363972919820304) (lf 12214255656) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734412161093) (lf 9150611975841031946284) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961569) (lf 738665111048454152) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195211) (lf 6789167522324991524902) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740061023700435124228) (lf 12214951990) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633859947400709554314) (lf 126458199326806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 9150639005135377612858) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458690250) (lf 6272631652368769122316) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3288473609) (lf 981879286095626284) (lf 3288473609) (lf 3288473609)) (node (lf 1507492) (lf 837764092583575592) (lf 1507492) (lf 1507492)) (node (lf 119311307530389) (lf 9150611991234194735176) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693419988264353848) (lf 909808493958610964) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 8043492070650799079562) (lf 981902375571374166) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575611) (lf 7379517379178834346028) (lf 12953575611) (lf 12953575611)) (node (lf 50033349713947) (lf 6493884492663606050824) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 6272640670563140157472) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 109962706092076) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 8265042165009354391606) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772442819) (lf 6789194527430081380360) (lf 15772442819) (lf 15772442819)) (node (lf 3408215) (lf 7969822193439333613606) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 7453313364872084783152) (lf 1335429)) (node (lf 11611185315) (lf 136351656640566) (lf 11611185315) (lf 11611185315)) (node (lf 8486466154191170060422) (lf 8486511180285328752694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 65427854647335) (lf 891787498379329544) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 42334217674757) (lf 85771235426332) (lf 42334217674757) (lf 42334217674757)) (node (lf 130304007577741) (lf 963856087935942684) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 8043744292016778559552) (lf 7449747535) (lf 7449747535)) (node (lf 16040943847) (lf 7969786150348663422988) (lf 16040943847) (lf 16040943847))) (node (node (lf 14161191059) (lf 1053944576715079738) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 1008908577555300392) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 8412697198885266473044) (lf 119311441748167) (lf 119311441748167)) (node (lf 3318163) (lf 747680006884605974) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 1117015862219309152) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389089) (lf 8633977040986658373676) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305037) (lf 5903633718300100444168) (lf 15101305037) (lf 15101305037)) (node (lf 3326257) (lf 7305658340891777351716) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 891813886658396216) (lf 2483101701)) (node (lf 127005875298467) (lf 126456722931776) (lf 127005875298467) (lf 127005875298467)) (node (lf 110514274869385) (lf 8412616119798322495546) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805726941383) (lf 7231790286609372577804) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385041) (lf 1116978478823964700) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 8043645193033766928412) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502259728) (lf 8265060189303468556360) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974947) (lf 6789095454835348815892) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 1026930675263766600) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 954875276826345512) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 8634085150467459645526) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 6125039693076896153626) (lf 3211535) (lf 3211535))) (node (node (lf 1319071) (lf 105563585773596) (lf 1319071) (lf 1319071)) (node (lf 13356277955) (lf 8412679162496524402732) (lf 13356277955) (lf 13356277955)) (node (lf 1761487) (lf 7969687068957837836296) (lf 1761487) (lf 1761487)) (node (lf 3547567) (lf 7010591500505180471332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 85771235328007) (lf 972886377069412422) (lf 13221798021)) (node (lf 10920724719606218145828) (lf 128656551526476) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 99740291233317385788735498) (lf 9150548933142830039098) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801099) (lf 7231817308207136849932) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433735) (lf 126452897726504) (lf 1433735) (lf 1433735)) (node (lf 11215841098488869093392) (lf 8634031075386093895708) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 9150548940839411433544) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 738671708118220820) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738740763) (lf 1117004867103031372) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550750362) (lf 1008926169741606952) (lf 12550750362) (lf 12550750362)) (node (lf 136903762043081) (lf 8634112177562782056544) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293467) (lf 7010528444612839030810) (lf 3293467) (lf 3293467))) (node (node (lf 123705863954589) (lf 13690830888) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926090784102505085681668) (lf 7379535399074901999670) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 7231871349203642138632) (lf 7181475939) (lf 7181475939)) (node (lf 3490125) (lf 765703201487142950) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79174032212100) (lf 13422911560) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (node (lf 1495237412451287052) (lf 8043681241621995257920) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071985919098699946) (lf 6272640659568023879692) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5436219409) (lf 1053936880133685292) (lf 5436219409) (lf 5436219409)) (node (lf 12349374612) (lf 954857684640038952) (lf 12349374612) (lf 12349374612)) (node (lf 121510599237829) (lf 9150539935839179931724) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905708208312) (lf 6051225692985136201750) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1286173) (lf 1035945568885194763) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 9150404810258172526636) (lf 12953575583) (lf 12953575583)) (node (lf 1558295504352788506) (lf 8781280757807751200776) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 7969759139746015428640) (lf 3260711) (lf 3260711))) (node (node (lf 3422871587) (lf 119858310889516) (lf 3422871587) (lf 3422871587)) (node (lf 8412670172895966150788) (lf 8043699250522946633782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 195719848542276) (lf 7969786148149640167432) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359067) (lf 882796791798988838) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3539291) (lf 972868784883367974) (lf 548869)) (node (lf 15235063971) (lf 136350985551916) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 8265096208204882935862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676963) (lf 7969822176946659196936) (lf 15906676963) (lf 15906676963))) (node (node (lf 1138699) (lf 14630838362) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458404) (lf 126458870415456) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121509793800333) (lf 9150485886046581620800) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941733) (lf 7969741114352389636108) (lf 1941733) (lf 1941733))) (node (node (lf 11879456905) (lf 981884783653765174) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680295) (lf 1116987273641295912) (lf 34638307680295) (lf 34638307680295)) (node (lf 990910679573217428) (lf 8486511192379956658252) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023615) (lf 6125057705276382412822) (lf 2023615) (lf 2023615))) (node (node (lf 1279039888305635348) (lf 1026940568519524363) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819292335) (lf 8412553061706957799468) (lf 12819292335) (lf 12819292335)) (node (lf 121510733373595) (lf 6124985639985762959368) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195179) (lf 7969822190140798730272) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 3441003) (lf 7305793455477668479024) (lf 1597575)) (node (lf 15369281669) (lf 117660227125306) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964805) (lf 9150611981338590085174) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007367) (lf 972852292208951304) (lf 15504007367) (lf 15504007367))) (node (node (lf 95117487743109) (lf 918820094950866972) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693858444) (lf 8264916049926136627228) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695947) (lf 9150566950839874437184) (lf 1695947) (lf 1695947)) (node (lf 16040911055) (lf 7305793435686459179020) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 1008911878976176192) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 963875879145439272) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 8634085149367948017748) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 7305739397988488773654) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489035404) (lf 1117018060974129252) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115624206496) (lf 8633995055385167888428) (lf 106115624206496) (lf 106115624206496)) (node (lf 8265136760400524181660) (lf 6789077433839769534472) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3359035) (lf 7305676355290286866468) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 8781623057767711047736) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 117661166649416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502109321) (lf 8412634134196832010298) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892581) (lf 8781316788803793485836) (lf 1892581) (lf 1892581))) (node (node (lf 647215) (lf 109960223064104) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 7527172387765978988572) (lf 11745452199) (lf 11745452199)) (node (lf 5704933443) (lf 7896161336625625464904) (lf 5704933443) (lf 5704933443)) (node (lf 1666396739890462770) (lf 7969687075554907602964) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256777044238822162438) (lf 1117002668079775816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1531963) (lf 1117004865827602472) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 9150639020528540401750) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178773) (lf 7305631313796454940698) (lf 3178773) (lf 3178773))) (node (node (lf 1302679) (lf 119857237147676) (lf 1302679) (lf 1302679)) (node (lf 14161600707) (lf 8634058105779951190060) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 720650712538939400) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293509) (lf 7305793448880598712356) (lf 3293509) (lf 3293509)))) (node (node (node (lf 319495) (lf 10470088732) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 125358553464916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 8486511182484352008250) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630361895557480490) (lf 6272613637970259607564) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7600842271574581133446) (lf 864785695783780396) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 8486511165991677591580) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972254741) (lf 9150566955237920948296) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023639) (lf 828743700665794580) (lf 2023639) (lf 2023639))) (node (node (lf 102815008792731) (lf 1008922874092453972) (lf 102815008792731) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 1035951066443415592) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9150593986187843240136) (lf 9150639029324633423974) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3490077) (lf 7969822186842263846938) (lf 3490077) (lf 3490077))) (node (node (lf 123708011454609) (lf 15301640232) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747322053) (lf 7896071254737473241142) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023779) (lf 8781397851398063046664) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 7305703377987562766374) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3375461) (lf 7231952432688632627242) (lf 286739)) (node (lf 1017906985415508131) (lf 112162400469046) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 127007486189767) (lf 8412679167994082541622) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676933) (lf 7969849198544423469064) (lf 15906676933) (lf 15906676933))) (node (node (lf 614411) (lf 15301927012) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 128658162139236) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 9150503900445091135552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676909) (lf 7305676342096147333132) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 1026920779927552054) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 1116992771199516712) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 8634112166567665778764) (lf 1761367) (lf 1761367)) (node (lf 991297) (lf 7010501420816051503126) (lf 991297) (lf 991297))) (node (node (lf 88521223397525) (lf 1117012563684425818) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356228145) (lf 8265006130714777223212) (lf 35738356228145) (lf 35738356228145)) (node (lf 120410684874907) (lf 7231790284410349322248) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326251) (lf 7969876233336327274528) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3162479) (lf 7969885249331675054128) (lf 1335443)) (node (lf 56628003282983) (lf 109964048269376) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964745) (lf 8265006138411358617658) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 5903624713299868942348) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 981870490002604060) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 8412535038512355262492) (lf 4228259887) (lf 4228259887)) (node (lf 1958095) (lf 9150593972437638709312) (lf 1958095) (lf 1958095)) (node (lf 16040943823) (lf 7969903243938975268876) (lf 16040943823) (lf 16040943823))) (node (node (lf 1243039678052057092) (lf 918844280247222279) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1107986675685179542) (lf 1116998268757737512) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14430134423) (lf 9150621005030519259220) (lf 14430134423) (lf 14430134423)) (node (lf 3293449) (lf 882787995705966614) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 1117019160485757030) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 8265096202707324796972) (lf 4765294659) (lf 4765294659)) (node (lf 1843415) (lf 7969669054559328321544) (lf 1843415) (lf 1843415)) (node (lf 3506491) (lf 6789194542823244169252) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 7969885260326791331908) (lf 11074084997)) (node (lf 31339370061863) (lf 126457259802696) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663051) (lf 8265096210403906191418) (lf 1663051) (lf 1663051)) (node (lf 16711999689) (lf 675616915288408076) (lf 16711999689) (lf 16711999689))) (node (node (lf 1302673) (lf 116557292929064) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 8633977032190565351452) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 8486457146985404858440) (lf 14430150867) (lf 14430150867)) (node (lf 16510632146) (lf 7010483405318030360596) (lf 16510632146) (lf 16510632146))) (node (node (lf 819742003734659206) (lf 963882479772155980) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414164371814629402) (lf 1026937269984591912) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769417) (lf 8486529214475047567450) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211543) (lf 7305649328194964455450) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293661) (lf 128653330300956) (lf 53330676293661) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 8634085127377715462188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305049) (lf 6789140484234552836104) (lf 15101305049) (lf 15101305049)) (node (lf 3260743) (lf 7969885242734605287460) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 1138728) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 119861129461846) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 8634103149472806371386) (lf 1679437) (lf 1679437)) (node (lf 131407411962027) (lf 7305631306099873546252) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473613) (lf 954857688331354156) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 9150620974244193681436) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522401300) (lf 9150593976835685220424) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577650871) (lf 7969876226739257507860) (lf 16577650871) (lf 16577650871))) (node (node (lf 120409073901723) (lf 1035944469373550603) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405495) (lf 1117018059967332392) (lf 106115691405495) (lf 106115691405495)) (node (lf 1117015867454570696) (lf 5903588682303826657288) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3244321) (lf 6272631663363885400096) (lf 3244321) (lf 3244321))) (node (node (lf 8265006124671624773776) (lf 100067101294636) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111747289221) (lf 7822320307239519846454) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772475619) (lf 7231889363602151653384) (lf 15772475619) (lf 15772475619)) (node (lf 3473749) (lf 7305739406784581795878) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 882798990822244394) (lf 1106053)) (node (lf 10773096719422698307588) (lf 125356540198966) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127008023109831) (lf 8412697182392592056374) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 7969876220142187741192) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 15704612970) (lf 1663115) (lf 1663115)) (node (lf 130303739125925) (lf 136355146301546) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 8486457142587358347328) (lf 1695823) (lf 1695823)) (node (lf 1648378493627121710) (lf 7010555458514021908492) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 5570224147) (lf 900822189384204346) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091735) (lf 954865381221548072) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104419557713788998) (lf 8412679184486756958292) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3195139) (lf 6272640665065582018582) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 1035951066443415563) (lf 121506572230797) (lf 121506572230797)) (node (lf 35737953509409) (lf 7896107278036934131756) (lf 35737953509409) (lf 35737953509409)) (node (lf 14832853197) (lf 7969660047360073564168) (lf 14832853197) (lf 14832853197)) (node (lf 3211569) (lf 6789149506826970382372) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3342703) (lf 7305793459875714990136) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 119859653066816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852041) (lf 7896107285733515526202) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526599) (lf 6493920523659648335884) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980976582794) (lf 1035913683047514123) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 7379562406379015110684) (lf 7449468971) (lf 7449468971)) (node (lf 53331750363153) (lf 7822338331533634011208) (lf 53331750363153) (lf 53331750363153)) (node (lf 1958065) (lf 675621313334919188) (lf 1958065) (lf 1958065))) (node (node (lf 14295474325) (lf 963880280748900424) (lf 14295474325) (lf 14295474325)) (node (lf 66524816023607) (lf 1008916274136809512) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577650839) (lf 9150566962934502342742) (lf 16577650839) (lf 16577650839)) (node (lf 3244301) (lf 7969885235038023893014) (lf 3244301) (lf 3244301))) (node (node (lf 10805829787) (lf 94568469331996) (lf 10805829787) (lf 10805829787)) (node (lf 5570617411) (lf 9150539918246993887276) (lf 5570617411) (lf 5570617411)) (node (lf 14698602655) (lf 7231817306008113594376) (lf 14698602655) (lf 14698602655)) (node (lf 3277119) (lf 7453277329477995986980) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 8781623064364780814404) (lf 13221601413)) (node (lf 26940786647049) (lf 119860458373196) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829174300739) (lf 8043744288718243676218) (lf 58829174300739) (lf 58829174300739)) (node (lf 2040009) (lf 6493947545257412608012) (lf 2040009) (lf 2040009))) (node (node (lf 1433739) (lf 123154362794024) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 9150503880653881835548) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698602707) (lf 8265105225299742343240) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 720657309608706068) (lf 8121147447) (lf 8121147447))) (node (node (lf 7896026205551422750854) (lf 1026932874555457612) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12752216234) (lf 1008923970718318632) (lf 12752216234) (lf 12752216234)) (node (lf 136903762043093) (lf 8486529217773582450784) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326231) (lf 7969741122048971030554) (lf 3326231) (lf 3326231))) (node (node (lf 10625756967207516225552) (lf 12482723880) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55530505183301) (lf 8634112148975479734316) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709823844512) (lf 7969732104954111623176) (lf 123709823844512) (lf 123709823844512)) (node (lf 3244363) (lf 7010528451209908797478) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205138888510980100) (lf 12483387450) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913991695816810634) (lf 128657222615126) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 7527172407557188288576) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458690218) (lf 7010501415318493364236) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5435957257) (lf 1035922481355735084) (lf 5435957257) (lf 5435957257)) (node (lf 1507476) (lf 864785690750451752) (lf 1507476) (lf 1507476)) (node (lf 121510330785989) (lf 8634112164368642523208) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130777) (lf 972858889278717972) (lf 16712130777) (lf 16712130777))) (node (node (lf 8043618172539944263818) (lf 981902375839809622) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691372703) (lf 7822239236948668891180) (lf 106115691372703) (lf 106115691372703)) (node (lf 190221619183690) (lf 7305541231908302716936) (lf 190221619183690) (lf 190221619183690)) (node (lf 3162407) (lf 7305658338692754096160) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 112161729380396) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 8412616117599299239990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772442787) (lf 7231916385199915925512) (lf 15772442787) (lf 15772442787)) (node (lf 3424599) (lf 7305766428382346068006) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 828759093828583472) (lf 1597573)) (node (lf 125905692565667) (lf 105565599039546) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489772093574) (lf 8634085132875273601078) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13208400242012121219142) (lf 7969885227341442498568) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 42334217805837) (lf 774704907143184412) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 1008892084880736284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 8265105220901695832128) (lf 5302214727) (lf 5302214727)) (node (lf 1958123) (lf 7231952416195958210572) (lf 1958123) (lf 1958123))) (node (node (lf 10403111059) (lf 1116994971498381370) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669463) (lf 1026922976333217832) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 8634058127770183745620) (lf 119311441748119) (lf 119311441748119)) (node (lf 3350935) (lf 7453250300183650320406) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 1035953265466703883) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691323553) (lf 9150485875051465343020) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101304989) (lf 6051207670890045292552) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 7453232293481722200100) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 7969885253729721565240) (lf 4630585349)) (node (lf 819750800901554310) (lf 128655746220096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270279) (lf 8486403096093294919738) (lf 14564270279) (lf 14564270279)) (node (lf 135805726941351) (lf 7305577262904345001996) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647185) (lf 94567328481320) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 8265006121918684200988) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632368042000) (lf 8412634141893413404744) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974899) (lf 7010456383720266088468) (lf 974899) (lf 974899))) (node (node (lf 47830836371475) (lf 1026930675532202056) (lf 47830836371475) (lf 47830836371475)) (node (lf 16711622839) (lf 963882476215304232) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603593) (lf 9150593984532266614870) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244303) (lf 6272613645666841002010) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 109961632350236) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 8634040091381441675308) (lf 13624713411) (lf 13624713411)) (node (lf 1761439) (lf 6272613635771236352008) (lf 1761439) (lf 1761439)) (node (lf 3457347) (lf 7231952429390097743908) (lf 3457347) (lf 3457347)))) (node (node (node (lf 7231862348606289805445) (lf 9060024331) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 136353133035596) (lf 1400875) (lf 1400875)) (node (lf 113813212455107) (lf 8265123232001670463546) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 7305604284502109274124) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695879) (lf 126453166161960) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681310224) (lf 9150539909450900865052) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698569875) (lf 8265123239698251857992) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 7305658332095684329492) (lf 2040055) (lf 2040055))) (node (node (lf 85231410240267290920763402) (lf 963886877550231636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155389082) (lf 1026940568519524392) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709622493385) (lf 9150621011627589025888) (lf 123709622493385) (lf 123709622493385)) (node (lf 3375389) (lf 7453250302382673575962) (lf 3375389) (lf 3375389))) (node (node (lf 123708011454623) (lf 14227767336) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 8264979114614571089974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 7305658325498614562824) (lf 7181492323) (lf 7181492323)) (node (lf 3178833) (lf 7969759143044550311974) (lf 3178833) (lf 3178833)))) (node (node (node (lf 900799099506311300) (lf 13691314252) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131685) (lf 126458467762266) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920055308) (lf 8265042170506912530496) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1941739) (lf 6789149493632830849036) (lf 1941739) (lf 1941739))) (node (node (lf 9731940489) (lf 1116987274916986924) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 963864884028997672) (lf 1499191) (lf 1499191)) (node (lf 121510599237781) (lf 9150548943038434689100) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941725) (lf 6272586621870053474326) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236565) (lf 1053959969609433174) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309471) (lf 7822257251347178405932) (lf 105015911309471) (lf 105015911309471)) (node (lf 1558295504352788506) (lf 5534689829625983565832) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309863) (lf 7305703374689027883040) (lf 3309863) (lf 3309863))) (node (node (lf 6644097059) (lf 123156845821996) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172896167501956) (lf 8265060179407863906358) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 195719848542244) (lf 7010591485112017682440) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391835) (lf 7969876236634862157862) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p34348 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5443a8c01b22011cfe03180c900c61cfc42387512326050a8e1c42d097547062e98538a37f18bc12051bd811a456a897c7c90e4d1cee064912f0e751c76031808f0e3a46728ddc83d103911761da845ca3730e840f85141a2820322888c2b322211f5642a87d4a36f025415f80e688d3025c23451b580c6032439d88530e4e01e4002918aa3670bac07351b1821207aa8a1c0c9228605123e6c0c90e761cfc42988470e4e1f3403b8007080d11b604b846ca35f01bc16080e6a35b01ec8af81d6a35306cc04591a8a3570c2c3bf51a982260c2c8ad51a78c361d0a8d2c03901491d0e06487432347202441a8698a34345743c4519d8932018c1da919ca33f018c8cec42d0811466e8cd80c88f3720243cd82dea237446c064519b8e7e457403c47458e8a03228ccc8470e31465e2808570a32b018c0a2445d8cbe11728c9c2ff047d464638e840aa31f1cec064518d84fa0b728c5d115046d462685382de907b215c41e86c6a30f018c126803d00e9461617483a6a30745743cc510da21a01ea8c0c0f304a20ab43bf512387260b7a3bfc063229620243bf8235001e0014891514b80c61cbc3aa914aa283450411c47b790661eda8bfc27d05dd44ae00a80c922561c5a3c6c8090f1945f603681c70a4a05423e2c8470f8944b608c91168fa71eec3e9471f8e3e032239ec73d01911d261a480c9225a057a095c749025545ee8af81d0a26b080c89a5105823201b48825179a2ba1cda131c34904c545de2648578a20f01bc8835175811a098a3d4c8570f5145ce03180f3035a07440a191450edd45c6035804d220145a60359168a2df1e344048738a2af0244081829922ad45b6160823ea28f033c06d9146a20f0b0488347ff90ae1ffa426c84f109945ae3a180c88fd7215c3f55169820e451a8b3c1e5074d45961d5910b8202442a3a4c74910aa1ca288bc06d038a445a3c3c0c922561e1a3c2c8530f0942be02790aea2c707ec30d823aa2c3211c3bd515f8ede4576423872aa2b3019c1289158a2b70194064914302951e9e42c87a68f2f1e1c3cb82dca2b300ec03a473590aa1cd23cac79505b9435636390d5101d455e02a80b0a2ab21543c35141a2821dea8a6c1e5075544ee033914c8eef06ac0c080c901461c7e39d88530e651c763e980c90e3e1d1238ac7770efe1c5438e87270fa244ea8a9c73f019144ee89d8078a2a3211c3e6514f8efe20243e8514d83f608da38dc06501ea096c064873b0e7e1c5438d87270ea2452e03a80030285452605082db0e6a1e5e42a8796a28f013403e513fa27e03228a2c8470ea1450e3a89141908e1cfa89fc7412142050a89ec71d0f3544ee0038408a21702440cc910a8e9b214c3a6513980ca00f4079913780ea4436064910d0e4d44d6166806f062a08fa3adc8330eb5447e88f8776a26706c40a1513190a61dda3acc8550eb144be38a87df09751f2642987c8a25b1d64895c8550e79446e88d8742a2530744064910d0ed505de0498176a24f033c177512581fe01f23bec119029d1d4e3a988330ef9448e0a1807522431d3488fc8530e4d1db6095876d223b21543a450d590b220ea833d06721aa209a889c0952225425604b9094a23708d488cc71d0efd209642b8824a22f0c5c0a751158efe032438e8742a2270b2413b4447888e020a888c1fb0469443e16d879581921e54886c8530e75442e02980b0a21301bc1669107840608fa882c1c5029d020e0358082a20701bc166820304814406082807c82f7024c0bd50ff8d4a1c2a3d2c3e70b421412391c7230f4943f62ab86fca1f7082c36740ab8b4a02aa87cc15b030d43de36c84050a2d43d637183410df943ce84c8034a1e3133c2ab81370a0d1e7e42c879ea1df131427550ed8b2e1c0241fc83f0d8d1fb642787eca1d71b7c38550e98dbe439e354870a8ffb1adc1d147258e4a1ff42bb50e58af20d3c871c805101a1eba870c4e90aee437e3f490dd90b21ff286dc6f50ffa216442450d982120bba3fbc1e50bad1c8628b84550fee15dc3908800a1af15e4363880121ab213c41f50d38fd21fce42c87f2a1a30e9c867c2ed05ca039a866c6b50e01432e01780310bf1432610682cb04e902ae0f080ab0345431e1648272a18b0b1c13a50c38b421a341f6848aa18314fc85fc4c309d142f600d803107ed42ee7548285205542e6102835ca16f0d641ae8095040a0b2413a50b586ea0d62859c5350a5a0492858c06b020e01f2856c59b215942be035844b010542b60f681eb03760e8a83dc3c520f542ae04b84a5078a11b2854c6270d9d429e3bb88530f29429606780d30b821b9c29c47b390a61eca851c0d301c607aa850c8330ea5427e20d909d8c4e18c4367509b81b2037c01a5099840e1b3a84bc071094a106284ac4a708d9424e37d8570a12312bc073508f823a1382846c59d0921422e0de85c0a1130414843c06b00f901fe082806b088e01fa842c119027507ce2ce849483db07cc06781eca1071a4438050818dbe1bf283fc06b020e020283ec06b0892020283dc097094a11922e8c1bd03d617443805079844e088401a50778b4a1c0283ac2cb04ed41ce1048272a0e31154332506f9096204642b8810a0db1a44835c59d0e0141a622a857ca0cf17743635065824605d2831c4d309aa00d2830c2f106c60d3282fc4c90aed0976118833504b9) (ReplayFast.packedGroup 6 0x3dc07580f51d3544be204912f00f149f625581b70a5a49a42c581e30b8149ee157839306cd49e62f78674a4ef0abc1c9916b0f720d9a93ac59f034d49ce01f8429081249c68978076a4df164c2ce8175003602ca936c0930b6216ac073802302e949ae3488492a4d3162c83252678dce1c2a932c10720fb014483e5263837e053a930c1b50616050a263c251056607ec031808d0076456408787270e521c4c8988785223a444489d82670db60c2418585e1069e04bc3d584c7105d497e30983f907fa11142ca8506a4bb013c22580808f2f09fc3cb51db8116019c15c81b3223518f62fb91da8c6f18dc31e86cea4b717e436752598122069292bc5a30e010f261e483c70d9d49563e984068e93023415a87488f0f023415a83490f0d122e2ce848aa4a7447c11b525187820fda927c82f100215da926c1f7042d492e0fb9187223e08d2924c6b70cf1491e2558420a48b10ec20d52438052053a920c5030e0148fe21b80770e621f9c25e523d833648ee35c8700a473071c0a752378d0619ea91ac68320ed48ce33f8700a3cb19fc8f25231a22e48be00d9086a45b0064843522b838a0b0c1cd8317071548a633f92278d3e19e2912c0e103d10a6e14d8700a44707241c55221869206cc0af521f8d160a9290ec68920ed42460e490908f4b155426787a4a437171c25c52198d121c0290bc11902ad48563c092138f761a52908c3c107f50c9619286ce87770eec3df509185a24242907c4ab0a6a107a8f2c5e90cf5416682891e520b1457e8af81d2a41b12ac20c520b8c161b3a904c6fb0689481e1fd868d2119481621d8418a40700cc1fc51f9901a1d1439387d323f148063058228a3ff10dc03d51fda13208a28fdc6fb0ad947e603c8007080d47de0a2874d0e8d47d63d886c6a3e7143c2e051f18a4a05528f7c3bd084147b613e80b4a3d7143c30b8420a3d3168438051e7a2ba01e28f2c3bd0835472e2cf87008257456401d812aa3870ebc20451ad877a10ec1fd51a9833a1c028d2c61307f51fe63fc883aa33f0d1c1c6838aa32b1c8c36351938e6e457403a4797855607e43cb8264878716740f743c187860f04367518f80ea4484899518b89121c028c0c04d210d42b6156824901de010c14290aca28345040a851638e5601d28a7c04f210d45263db836aa2831bbc1955139a29e102239fc06f0e7d448e03191aca15b02248a4471f81121c7a84fc06723152166033914090af01c484f485581fa470a38ec49f0e391c56034871490a706b489c4263811a098a427c2af22451176047845c908f0ae48d4484580d2458a421c5a3215921060d691ca907f01c48c94839835a465241bc1ad230120d624d919e906702248d2407980c601e203ac06300e901de031807680f7018c03d415f8116057a11ac0670469029604480a484cb023413241638116058a204c0690811028604480a088b7023c22d440780d2101a206c0690819102e034840a8477019c11d423780ce08da11cc0670471052e032814a828b01940a2414780ca051a0a4c0650291050e032814288b3023c22c40a38112028a133c08d04cd05860458160905f213c41f47a3909e1e8a3c1c84f0f05204e42788128ec3215c3b04015908e00523a5c8470e952036429918e8e27214c38947bd90a620ba3d8c7bd0f611e4e3de87928ed31ef43b4480b901a202a402c80d10091fe640687f88fe320343f847dd901a1f723b3c80d0ecd0eee41c83ba905320e4414481f9072207a3edc8390fb5205641c88148e33216438c482390b2208a40dc85910351eee3dd88368fcf1eec3f34809901220d23b8c8330ee11c5e42a87168f8721543e1477590aa1dd2363c8450d8d20ee42186c68f7f2104363471990761b1a1ddc7bf0775005638c80148e2f1c5c00a47138e2600528bdc0f300c645ea8f1c34903660ad41b351e180c606ac07a8251007605fc8bd51df85921a7c1ba827aa223019c888513382260194899516d80de45b2878c5a321e143f637090fca193025486450c5812a4312863c095218d119604b84648173024405c40b5812202d211fc06f047d119e04b846688d7025c235424780de091a121c06f048509060378240848b01bc122427b812a09ea139c09504e509d604a827484ef025413b5073812a41ca13cc09504f1106e038841a829f01b40a7415580da05520abc06d02ad021603580848167024405940b1812202c205bc091016d054e036815282a301b40a8408180d60202832c09320c905d6049817482e7024c0b94179812605e220ec0710839107e038841e883301c420c5097878a425a83fc04f20fd01fe028807ea2f745ec03a51dd83721df6036877ca35b171c21b91aca3b717d401a51d98d061c02395c72b108e1e6416f479190721e428acc0f522b13b5603681b9029d39c6738818102fe3902738ce7103063b528ebc2af01f20e4c16d475180da06e43a851d58c260fe28e9c1bd0ba607aa8e8c5d303d910860388420a39f1bec2b747b990121ee28e6c3050efd1dee3bd88470f691f663dd87d8a397043c0a151c980620ff28dfc06f237d41d610182288f0f1e1c1334741812a41d2064c74101914496025806b2249471e0279088a38b013c8585199802a4664050477788e603c43bb5199a3321cda03ec025003a01f238fc71f0149464e22180808ea31d440a7510180da)) (q (ReplayFast.packedGroup 6 0x3d743448f61061611cc481534185e64cf673388689caf0244049828304fe395a73bce7705023ec2765c09701221242728d2430686226c99b827d003200ac3808e511d9615cc99e8e6704c219fc3438689045226949a0895aa67b035c015823f11424cf433f88baa67b0bc444e8261267a0d841a687ab10261a1c45a9343842a4c2299ec097012a405434488a89d97490c1a1889b266e1c0472892330b563aee457898d04c2399e04a8ebb1cce06040c18eca9ccf3aec04880951c6a05fc733532b8122025473a81811edd394699893290196460401582f301ae08fc0488093267a2284461890702b61a24481809f2656394299ed3312652032c8c082f30d121ebc35c867f012e0254049933d113a235446688e3264b056c99253418122024c45d88e3244e4cfe04f82151ca11ebe17980cb23024cc49948689024e025c04a87af07361a1c33f8957131240544d247af8d120e9c1b0867f0122024c3d782611176238c4ad9227013e3d34995ce53049a35b23d7c2f1069a1ebc3b38687116a262404a809302b6062c9958f4ca67b025410a8f4d244e09847d18dcb04a23e4a913d22711754cde0488093266e4cee2cf81e503454ce604b8019012a00ac8f2822905f54cde386888ca66b3e94784830b1f254cce22a8576a653025c049859526514cc60148019027540561308455202a3c7c1858fdaa65f1a1c344867f135225744d9932d8bba098422a8666a6570a147ac4f4d812202540498e511e960a047a6532989a21642993c6ff03454c96130932388aa3d7a990cdb3049a3d4277ec4c920d1366e1858d9b049a3bf298fd31b06163ad477d81851c91490e06a9242a63b1894367531b8122024c79e8eb9030a394a98cc68b05454c5e40a85fc9e7f08549514ebb812202540498e551e7e061475d53098bba17fa913c15b13193b3e04b8095244d39ae38689989cb702440498e6b1cb538861ea8e209cd74c2476781831cd53d0e3d487a09cb7396c7a153158122024c7a08e59030a3af2989c33911b14c4619c889ca61f1c3445949278e1a249a986c0970126135c2c8492d925a1c444ce530b8dc21bf275fc69f0d75396e75f81851cb54c260bf81811c754c1e0c18e72a60b0b1c1048240a60744840a15301a5fe080c3238228a5ff0b0497952fd80ae02d25a7cb4f167a0f5c59946bd8d7a1b0428b52fb8956215a97cc20d0d9d4bde367820d06b94bd604682ab22d54bce1018240a5e3019c0fb8712a48b0ef492252ef82120e8417752ed89420ed430d840c8817186c205524d849a4932975c1c106aa05ca974c1090376039a973c59d09061c02972c109037a039a971d03b08664112970c4ad083d4b7e15f82750cfe19d296ec2bf051e4b6e1028272a5b30e841ce9022a5af00c495d9063027549c62ee8602a3334b1c073893d81260d72498c93d12620f644aa493d87b60f5449e505188e611c471e4e2188aa41426f3c5db0bbe30926bed271080d03be032808f0cbe35f47108de71b3203bc0208281076a07ec0879198a5ab19f43418464a5a706ec2d781f0a5a3040472152cf885a102a966c43708663cc2730c4551cc14b2e161838aa593197c34b52c7812a0b2407352c5821e044c71652c38e2e1ca28a1c065228546868d09174a5830a0495fc1fb22e94af602e8034a57717c495cc6ed0d9d4ade1738691015a0a8a95ac2ab03f209fc13252b3837e047c0ab52b18a424abe255841ea523129494852ad83820d54164838aa5570d5486347658dc60cfc37e447f813e11fc3b2818aa553040c05a52a786de0d5a952c5a5015e069a951c5db0bfd4a86261853d09d54a7e40d880ea53b166c38052998b36141294bc4d10a094a461e2841a87ff204c41343f587ea007c1ff51b38b2a134428349b18fd620442fe86c109d126ae268850a933f089417d49978dde0cb24c5c3e912fb133c284496f899e141a494c3ed0c29246e136835c91f31fb43d548658bd219d2332c8010fda13aa144c5ed0bd600d20c4c6650311078e17191b2831306244cb85b10b66246c401882925221e4443280870112023435d82d5219e24a40f1870b0586039c175828911f1078e36f81e28ccb246c40188290cc9246e0c4891b132d256635580e683c71c3c4d841dd83c607740734943826e0bea48dc08b011e16ac2d7898b12fa15fe264857e916f09b433b48058fb6200a1a8c2e90d7506264a1929710ca021c045808f011a1c44494818913561a7c385836103920dd448d83510f5e20142bd898b0b7211ee86786ba8313250c380899f10562014045808f08f625bc945898b0b32165c45b818912b1267e38689b1253219444cf447b8e2224a494b808b011e02342ca85a10b46262c4ac88b703121994333870b0d821b0c1b0837521ca246a0c4c08b011e0224416882b0ed21f740c485cb08f5250e047808925221a2441589590fba11ec25a89430e1a195c4d8529b840a09d294cc08f011a4a3a94bc6df0e1a26c294ac70706b14a4e0e781888ccb023c04686930d3e1992948c08f011a1a1c33f899f13564a3e2ee8666a51b1a2c38046658cca26aa945c4c50af91d963ed8764a513019c3e8915122324a1e8a9800b046d4a16048810101cd02ae2d280ab01ce02440d152838b2e164221cc3bd087210628ddd1bb0c414a0602b80b286db0d241b6527f88d211b41df81f29d37) (ReplayFast.packedGroup 6 0x24c0488da326364c54182885d1d69244e06a80cb0052006447a897721fa07ac09d8eba8abb1574985490b9216393c2388e4a921711cc23a8f2e8cab143c04380d901aa1b7c32a85c0920f169446646558dfa006401593290ad20bd432a82289207035c46ac02b047d233604b8091119a111424648cd812e024401680190ca20fec24648bb824e0bda45cc6df0dfa195c2b448af8ac24202450c55b26151146438870d1b361144450890b115e16ac48348af82b6024404a80931b66244c1308e55013e225c4814451a486021c438870d08a2366c45c88b30b3622ba45cd3291b3622e438085a1119922e6994867f0d1222ea3d7cecf12b51146921808710e21c346cd84511172258c3d78db3133209843808091005a006404a86870d12264c1fe895307b6027c74647af810e490c2d587af119b36cc45dc8cd1176489c13088d4919b0254049933f119a256c1308f5a9177035c048802b0126027c45d496381ae0244015809312ce1ebc2d5894b12c6027c0ad88bb847e368a45cc087116622be3d785ab115222bc45c88bb1b6719fc76748b9812e02541308dbe88a3021c438870d1b36025c04a84510b26167445c82611b6622bc4548dbf88aa4c448084db384c2025404988d5267e3d6c466c3391199235604b8091012a027c7488e8b08aa0ce446a48b990e21c346cd84510b3a164c37f88b89b47396472483051ca522e645c8ecf244d22e60438ecf12b622e419c88e288a31bfc04388b308a2165c4c1815b1b463b3c4cc4da3812a024c13093131eb5114604393131166254c04f8967012e02440168019012a024c7458e5904c211448f2899307fa0f6c74f4d9b88a622324d6c3db134320ec4c4c7f109d1243e3f8883a91b71a1c38048d98122024c2d181370349230e7668ebd030238e245cc0970122024c72c8f6308e63d9244bc59d0f5d021e043865d10e11ebe3448eca8f47399c72d8349112d1dde2af85048cbb024404a82e92631021e043887688a70244049933a8427166c2a9896e813b12843a1409b901245aa043c3431136490c048809501264cdc04d809d0cba021c44e82131cce4cc499485a111aa23340ad809f1ca9084e44e801907420e74844845302b626b446a4087812e02548f280d7005608fc06a80cb0122021c17988c3267a0e841ce81eb08a6164c2ce8451267e084c04f87af1ae6094473e4213812e02544509015115d021e04380d7005608fc13e80cb003202547c982131f4609443d18dca8427024c04a8f4b01ae00ac11f839b25de4d1a043c0d7005608fc13e80970122021c04a82131172230c46c8f171bb23f6c73e806504ae3f4c35b839b25de3f847eb8f751fba128415e877691b3035c0488095049a39d46d18d7307364bbc6f68dbf0616060445048c3819648b245cc0cb003202540498f51049a36cc3d1c6530101197604e809b24860d0c44d933701ae00ac11f827d0196006404a809304521e8c32e88db116a243c45c9087135a26240ad93208cbb09f401580190452197443748b9812a024c7a5932b073a4cd232ec095012e1bfc33c8093042a3d2c7d48fad08a219742ff88190f260a1c16a86ba8f47027404d92430686226c99b86931186236413e802b003208a406b823f0666025404987a3042a3d2c7d28f93073a4cac45086a5046222e23d1c90f0dae0bc41a687ab0f460c4411886a51341236613e802b003208a406b823f01960254049836111b2085445a890f210e26b44c4815b1b363d424d6c0d5019616542c9933103d6399a46cc0d7005608fc00c809501263d2c99a88a10d6e4cac8448e50918709f401580190452035c11f80951186236c17888d9069a0d849a2933491b31bfc3d688290e1a23642c9859d1d9e2354466907111c5027604d86ff24860d0c44d933701ae00ac11f827d012e0254130809d07364bbc92489131176114444b93310b3639aa44bc09101264c7c72d485d830a3bea04ec26101360d0c44d933701ae00ac11f827d012e006404a809d10ba395c7a6822905e6479448988e311764c6c11886471359217699b82610dfe3b3c228d2270b2639aa04ec26104fa03540658091073a02741a484511cee0bcc99c92270457164c0f5409d84fa395c7a682f32672225a04dd24304fa006404d83a1073a422404e84531cae08ac7a6445381ae00ac11f809501263bfc7a88f591eba36cc185885c813b0064844839d0742035c015823f012a114c04e8e5110de39d46ec82571fa539d612682491bd1394606b802b047e02547c98fa3266a372c42ec251118502763808019005609f404e47af8122025474481831dc5114e1ce83a104fa02441a48451045639da228c28304fe3a5a115c701003200ac04ec6870451026e921834311364cdc728934101360bcc733930e81374d247b092332682035c015823f012e024404380950e021a243438e6b0f5e4d147d1932b1f5239d47c98f6f1e120ab4450885d113a22a42288453013602740d68113045644aa9a4cf612682035c015823f012a0e6c38086870f5e4d149a3d335265622829a2c21510dd1ebe06b802b047e243c45a87af1ccd4d0691982611cd54cfe454815b12a13d867b0826104fa024400c802b01261c04344867f0d0e256c45d88e304524cfc4d24f6181ae00ac11f8097012202540498e551dfe3d447af93411e960a147ac839b0e02))) (q (q (ReplayFast.packedGroup 6 0x6046c04d6d9ada35bc0c18db09adb06140bf8d6c9e1313f477fc7011df7009c00b86890c1e0fe2766c6890cfe119a765c4fd0e01399e7718e029283130c4a090f6918f004c002912e8ac7399c37d8e67118e3b342b1888b10f612d476591e910fd3bae2ed85fc9d9f0ba41d54ecd9d9e3b32771c42d086640da767c8c70cae21ac038806f004e005c43d842d086619441fd8ff904a640da766c65710f601c4037806b004e005c441864b0ca221ac44983fb111e0f647008e111bba093c30d8df70d6e3862765c88b096a1a2443f4d8f80e2363c21684331dd5363e038806b1b2210946c74ebd87ee41dc740c027002e183c1fd491186162442733ce670cae21ea733ce81118e420419f806f00d63af47338de49d7b01c4037842d1cce401275dd1870e4e08cc4064eb586864202486c6e3067e2432740c6df0cae3a0274fc3af24e53a5e038806f00d6377c7ce82571fcd3a36038806f00d610ac21b8dde9d1309241268dfc9c4301c40358e290c36387a463c8c71c413a064458e7510f639ac2a48882918f0d0c4634e778db6435273ac88b10f6150c4424e6b80e201b426785389ccf192c72dc86b1cb621ca3a9c23b0ea6052a710ce211115396e11888929caf168c2d283f69ca30dd41d34e4b8b321c02724c06f00da0e041984e218e2221e24a0d0d309d1231e32b88c70dbe243487e886b10e6192c038806f112624141189002920b224c43d84051109231e48288c6920309441268fae918f1b7c0138017121a192c32883fb00e201bc035903d1fe6381481c8429118e240411889409bdb094443549058ca224126ecc22505e92436037806d065d241636f806f00da0cbc013801707f601bc482886b111e21ec441825307b23ff2482c027002e0fec037806d00d636b46f18e15060a240448283d912191fe636c87f921ed36fe037806d06f20ca26d1c44b0109366e843801d047d342e39687cf085a101c0038076935306bc93d49a5855a427a4cec715046d26661ac827a93270ebc2138406931b07dc4c1c2bb046d1f168f387e2888f014422343dd893211c422c83dd0f8a1f5a4bbd09b083525ae256841a92c717bc33e49618c6a4bca4adc0e301a607c24abc48512a70efc2324951835e0e44894494f8dd21c2a4a5c58b02f5251e87d823e92770e741ab491389b2242e1e686ce920f163483d4903856608ea47ec1210a62055a16cc0690c36023c32f81fb05b223d690a823685b30b643c7c26524261e3a16cc2d90137026c34a48ef9052200a475c06f048200ac07348e985e2056c86b48e58bba177c68548d18d6a43aa466c4cf116b1bbc36748b3809a020a456c5070a1a22a626983f8913f0f6444bc5dd0bf922261eb85fc91031bfc0d181a100a602d2438c5db0bfa11e43ee881690bb04cc17d47ad8bba203c41186608cab006c8e4456580ae02e2239c091012a1a3c11282a488a319740554303a4a601e2123c3031f3102ae43b88750156091c438845310d2021c4818453248611440ad9081012602446d1809f005200642b08565027621742ea8881012e02440168019240e1232228c5ab1111091e055845310ea114404388ff117a225c92180d7012e024404a802b0126257404f847304c226cc2d5898f02b6368c12385ef0d5a19f2239c091012a024c72a815b0b56263a055c87505e211440439243012e024404a80ab11fe11cc994898f092225746d989b304c2115478f8e9120220c0c04f834d117a1eb42d1870110524cba248c5a1243111ce22880ab12e611cc32a88ff10ea021c921809701221a2424885970b4a263c45e815b113e36cc4d9489f85e2025404982611eb63bfc18190e48f5f1b9487f4655812e024c26084c52506263a239d243010e114443a80ab08e6240c32988e512ba25cc47f802d003200ac4d483fd04520f6c10a87ae88e725744b9899d01ae00b400c802b128e0fdc11f88ac815721d40439243012200b400c89030caa236444f930b0b6a157429d890707ee02ac4b3893b1306254c26283d509d2256c3f490dd0aee11cc48588a91ff922b625a83d51ffa3cbc454c305207102ae043889f0aba195446c802d00324c2c48383f7005602ac4778935129612d4328896b045223441eb89128157021c44f855d248621d4481865511b200b400c930b120e0fdc0558871115a24cc32888a907b624fa456c65111520f541ec8956915302444ad8019012a00ac32882290f5e0a141419009247a0bf23d7cfbf1e220c147cd40ab810e227c985853b0aba16d443a865511b20bc406c80d701aa008404b8091005a006404a8093033e068c05583a5024e1bfc1fb836111521ebc47a88fd11d223ac25a8e2091531c2433c47af9152131427587ef0fd220543d3834d04c21ebc4a2865107aa269447188ab842a1812454c095127225444c684b507aa098480b489f810e195446c88b88cab021c32a889da65243f449b46558caa021c46688b3115a157445488a51156227c01680190056194445a83fb045222741ec8913842a3f22454c8a5012e02440168019096a22a4328868907f6123a466c655010e240c43a924301aa032c0148019119a07ac09d885d02b636cc489493781b223ce06a85c0919b021c4819243012200b400c85b50dbe23cc4b086fd0cae24dc466894f013e0f541fb895a919b165c466495b9c963a7c1828e8090bb) (ReplayFast.packedGroup 6 0x4540ff81170fe601c4266871f086e40f41798f5d1f991c7e038842320ba10cc38f904e92930acc89d4931849a492a453c86301ea01c40378f9d1d0600f414291931065218e16a82511d2d1fce08b81ff022a108c038806b0fe6387c70e84310e3e38423f9c06b08461fcc71384250e3e385a3f9c06b084610ac2138e150e3f3bfc303c027002e140c300c59d07ed145e038806b1c06381c2158e048a2709244d242d985021c7a08bc11503fe045c28984230ba6173c28b842505b201bc0358027002e18046ee42d98e02126c036806b0c0e36a46e181ad0fe637bc15986b51d9a1ae470c8e1305b237da3f9c0dd004a1a2c33f82748c0f1404740451783fe173c380868903fe16ac28b452382da0d6228bc11700d604540ff8e050a2e140470a85d31b8e037c01384651c4604dc06e80db019a01ac00b926d016636ec6bc818108ea229a28bc06b0df6173c211856d0e02148c28d8e810d9e38543038689126225241eb89688a27218c289811700d601c470186fb0a76226436a86f510921fcc28b84c9110d218e0ff86bd8b5e2212289c5ab03fd045e29d81ff022a3d9408b84290a26154c2b08899110a1b5437a88490fe6145c26485ab110d144e214843307a201c4037806d0046005c7a390031e6a174c09d8f9105e605f407981ad10c63f3208bc115084601c40138017022e18047719038822f04540ff8f650ba626042e7853b134e154c2b08501110a045c38041fd8e1e21e208bc8990daa216c079807100de01b403086bd209a3cbc7fe84050806144c37a8849022e07f415d86b520a91af636a842d0dea212c42488110fe61af42fe8687111d269e079842300e201bc0368023002e04ec179817d0e023a046bf842d1e5a3fe44d38fc69aff03cc037806d1e5e3ff47e489a7835a218a4c0c42300e2009c00b860112af3e2c2168f8c8c0314043004863a2be461a430c68d20ed1f5e35286448c030fec1fb868d1ec11456185904a899b01c403790051d1a400a109cfcf086e3f3208ac11503ff3d944454115822a01c40358d911de210dc21980f71b1e108c0ff806b00e236447798ee50df601bc76f8899042616bc2b6421390b6018410983ed110a223c36a86f51096212440887f30d7a145c30084cb099a00f40fb92c3230d07fe038806b1b22363c0378edf0846009c00b83f90c263d7476d4115822a3d940ff85148c3b094446b4515884610a4217842d1dda3bdc0138017004a145476e8f170c2608a427e908307f114560378ee1049a235a0ffc423022a10a4217842d1eca07fc7738ef70df6174c76b80f300de3b84773806d1d6e0184442885b11321014289851508061bd4424811703fa0aec15c8ef90e123ba20ffc2130a1e01bc0368027002e16a475b8ee11dda3bdc78b8e8107ee174c76e8e211dae3b140798113230e448441c411580d604540ff85630ab63e8a0ffc1151eca01ac7cc850f00d6108c6cb851b0a4607fc10985cf1b2a363c30cce810e0107fe035806f1b0e01b46bf8d8b08460184431899b1b2a363c24d86190c3a3efc6cc81ff0c2e1adc6c4806b00de361c46b86590492184c6c241ff90c607fc4ca461d81b6033403580fb01fa360c8dc8d888c3301b40358d7f01b603340da81ad1b1a1f5c6c141ff80d601bc6c3806d1afe01847df931d1b3104560358f65084604542b18e750ade365a08ac06b00de361c0368d7f1b16037c0308fa51b0606b47d68d971b2a363c24d842501f61bec08a84050a2614540ff861903fa0224047808b1ad2364c6c0858d12ad1866035806f1b0e0aec1568d990d6e36220fec1ad019245ac3b8911903f907fe0358d971b161bec0378d8703ee07fc08b8d85101e212430986010dea269a0fec1ad04760bfc1a2838d03ad045e0ff81fd0e310456035806f1b0e01b46bf806110c226047df8f7505720c2c8a9915b22a2004408a8117081a187430c8fae9eeb01ac7ba8d989f7f186c15d915322a2103400883b9076e456c18783091f5f1bd438c88489f5b14444424fa58ba63e8e6cb8f99885636527bac7091b1926461e885d90c1217f44c84f6f8f9e45448509153001205127b2c5c3135d3d8e36686c90a713d86011801720ee04ea7aec24d10d53d6e15c91aa9eb33f4412690069ea316844b74f4d81b63d2e06681f09e8f40f478fc42920713c5e01380172349397e72f8f47030639ba72fc18502fe397a788c74d028536de380868907f136c62318674935f158c423c70d11311f5e1ce81f0896f1094216842b096612d425b84230ac6037c06d806b004626bc70b8db10fae170428784cf108e36dc0ba8e0b8b4604dc285484780d601b46d4806f1bba018404581b1108e382c3848e190576469a3ebc56309a216542b7850f0fae16443808ecd81be009c76647d78ae601ac0378ddd0b1a384c1da84590fae454497690cd1c3136c60358425085a10ac70b84230ae126be21185631b6215c44d74e2181b6008c83b8174935f009c00b84231b620fec3098647085a10ac25984b70ac601ac6eb806b00de37944888f110e12388438689ae9e2301bc0358de503ee01b46d780611c1e1c2c0da830b05721adc6fe824910be446a6d8c4231df6037c06d8db11cd63c242e0491180de01ac6f2806d1b5e1ba438186e50e0e38844888e0e9cd71b9c7354f098b2a1c026d8c4231e1135be6b68d831ad2)) (q (ReplayFast.packedGroup 6 0x3ac0368f03021e01bc7bb803b01ba036c066802302fa397c0b9834706d63e240da82b9061649848d58755049a1ee47b88367071a0bbc13e828f06123dea1b5c02301b605cc1a380dd019a01c41cd92eb1ef645fc184c06f00e23ddc0fd82b301d602242118061004e005c8ba87890f1a457400a8739230e20cc7b8846f07a647547c5412b822a01c403681cd1e06043c0378f770082036c0119159055a1c9c3c2874d24c23e24095817d061239bc72f92eb02e63dec1a392c08613045402081cd00e204ac0be806f1eee4564397913d055a094407a80cd002e4634058412b80e201b4781810f00de04ac7bb41cd822a0104038806f00da03cc0e6836b061206b478d8f211eca4564396877107320762184c041022a03cc01d842300e201bc036845720063cd4816810f22b209443938d810e9a170c41c8d910612417222bc041022a03cc01d842300e201bc03684331eca074c3b7915d0e9601d407784b322b23c6c22b8ff8896701c403690271e42115e78b810f0777138c096436b87763d94020843306d6073408a80f30076108c22b810f035a1db40e9445780e201b401380171e5a395c91d43bb86d60734020811500e201bc036903d20063cd408783bb071a0e6c28a91728777049c1dd842301ba0334177868b0df61c042cf85a30ae10eee038842301ba0334013801720ba1ae421a82ef0e02413495285a307ed0dae0e68866861306b408780f300761c9c394872d0e9a44743b88839025a074c28784e30b8612ca0e6c041022a03cc06d80cd00e201bc0368023002e05f40c2817f039a400c79a8eab1eda06b4058817304fa0d1c184915705223f3480c918703ee0acc8d043098046036c0b9834700da01c479a806f200640b43a3915904a246ac393904b0f0a4bac95f9018839b04540c2817d008203cc03880cd00de01b40308017086618641848f1b1c9a3cb405980b1090e121413e923b1e663c843a3808f0932456412887270e5e203489e81cd05b50c26011817d01b6045402084330c3205d40c28071084603340378017061213347418ff90166122447d8700861306b408a810f01b605f40118041086618640ba843702fe0614079803b00e2108c03088631d4e3ab447d923b1d321d1c8ac8251106e46ac3938729061e0c24752874d25d620e4747808d098e0dac40684cb08ae17941dd48fb804e005c2cb88b189fa0fda431c0cd002e02cc058869101b6008c87681748e8f01c401182ad05720acc81192eb201518660bf817d00e2033400b8e5f1ed22604059459d935e22c2273d17922b112ce2b1856681df218c0388e97049a3ed2020c07100d6045470180ef008237142598e1d0b8601ac038806d1b5606b40878145228a1dbc06d80cd002e03ec0e9817d030a05fc6bb8db9016602c49379082896701ac038806d1b56045470180ef008237140d6810f028a45143b78e1d01f626bc0e9817d030a35dc035807100da36ac0d6810f028a1d5489e80cd002e02c413e84b309ce37c2259c0fb00d601c40368dab035a043c0a291450ede1d3c8aa806f1bbe036c011808d056607ec8a1917509660d1c0e9817302fe36e2273c0cd002e02c413e806f00e201ac6ef84e70522374c6fc8249055a03e416e40ed830a03b2273c0cd002e0a54058436b811a07ec38b40ed81da028a020c07100d601b46d5810f00823d341c6806b00e201b46d5839d1c1a06d40378ddf074237e4156830b02961d543dc836a808301ac03880410ba6387a020c06b00e2108c06d80cd004e005c02084e30a92139c70883f70e8e23ec30c859d03d523ee035807101b6008c4af8885111636e42d481748e8f108c02084e3004e005c038806b09ce3af4708404180d601c409388fb008235dc06680170e8e02cc05886910e0201c403584871c3a10c4708495f80d601c46e2817f10cd1d1e29d81271106221416cc5a312dd0106035807100da36ac08780411b7206c48fb82d880830104035807100da36ac087806f1bbe037406d802302ea05ec0be812d0e8e1d2c3a6873724c2051470680bb035a0d540508dc51be209f414092ef1bf123ee29d91b312be16a42b188ad92ca153c4b840ef822a01ac03884231b1e38746ca8e1f086203bc70842d98082060c09640ef8c0201bc038806b1bbe01b46d5812701ba036c0668017004a1c0435c8e810c1e37e445682ad20da1a0c973848905b209d470d8d77036a06c46f88e0d1b720a04384926d11f605f40774601804e005c2cd860085b301ac0388e1d024e03740308017004a1c0435c8e810c1e37e445680fd20da11bc34192e7091209d470d8d771be2126402082d89b2b01ac0388d8f0a1e380c6ca859b00d601c470e84230e021a2443f8efb1d9a38442388e1a9b2b108c8fd4d8f80d601c46c78e029b271b342854d918a86151c2b1899a9b1f143c0358071084639d48e78e1e9b1b133c2854d8b9b86371c2128dc49b134bac6da4d8780da01ac6d48d85884a36b26c1cddf1bba10946f14d81a2be01d26bfc285014935e61fc860f1d960fda4c0c48723151fce13090608e3f03d412882ad101a450c393800300e9181e2118e748a2f01c428b8117822e10bc2169044822f40fc21b903c822b108c08a81ff022e1fcc38f842d085210bc4c0860720a526063f9871f022e26024d3c1fb213d26062178429085a108c77f90528e3f) (q (ReplayFast.packedGroup 6 0x22478e8e4f247603b42738f2281131bfc2cb8e210b4211bc211806f00da029478e8e4f1e02120478b808901da044479c82131e29037e08784230432037c0524219a3160292087c42301e610b401d806d019a01bc0138017014a3c741fb83f909fa17ec309923b1e2a3c8c12681f7230e1ca439a8775021e08648f68e4e822f072c077806100820454093842300da01ac0138017022e35ac0c2829b014a0fdc2ce84fd034d0a6e08a806100da01ac08b8d6b030a072c07781270b3a07362d281a6822f01ac030806d01de010421180a501be3d9491d8da5231601ac036806f1b42108c013801707f2184c6cf824911ad043e0c281cc81df01840208423014a3bec0208061053602960368d87085210b47974061808201c4052811701de10a41cc80610ba6255a030c399014a01040778429085a045c0378ffd022a018408790290d72173c38043bb8b42142a077c117014a01cc08a8423077603bc849812701b603340358023002e133c28585a30b4216540f5886702ea02cc6b643bb814a01cc1dd86fb11310eee08b80a500820454093842300e201bc37885af120a15b42cd850b0d961b343eb4117814a01cc37d8117061d0e6603980a50df60c3a18cc4c509d10c3e423888a861307dc289429b8846028a109c733076a4bc20ffc58d02e907f617f92ac821f06b4079810f22b20944156872722ba1d348988839080a100c94341d389c21b3a052c42303fe0104052842d085e10a4829860103a648ec81841d380de37b4803412f830a05fc73140a580820454093806b014a10ac2138e15025e04b63038423004e005c0968e6b07ed04be02080a50a221af2096cf510ac622b42a4854d13350296052806b0082108c71384251eca385c44586010bad02960208115084601ac71384250936385c097812d0c02074c10980a5036a07f470740a5821e01ac0308143227e1d3c044808f000244746bd8e25090a0292109c06b01fa48ec6fe41fd80e607f418c812d00d6036c01181b11b7a39242d5817a83fb21cc0e9c11500d6389c020806f1bca0c2c707812d0846109470b86010b5e2444384812700e2241438086451d021b34283412d81b601ac08a8073021e0104713849b025a3d2a097c06f00d6379415682bb1bfa1adc714412d80de01ac6f2806107420e746fe8e0f055a03f418581b510b644fa08bc4230c023bfa039c11700e601ac0208e05084a380428b853b00de01b42e984b7025a24241948707065d04b62b1899b00d601b46d3806f1bb601c4185830f1bfe1bd442587090e0e2044704861b132a2644322411780e601ac7028041093604540368da701ba036c06680611b82216c0d680fb1eca222c08b9145108204b4064877103a605f40bf926d1b6904b6035806f1bb608b4435411780d601b46d381ad00de376c03080230ede454c0e982b9056605f40bf8dff1b1237aa077c5630add028e300870080e7028c039886a81bf009c00b84871161028e020842d022a108c038806f002e009405185171e8e3fcc8c391591f82407c78b861309fa0a6c11440a38146037c28b8423004e005c6bc848301d7120438040df822a0104216806d1e52043c0378ff30e524474393803b0846410404783b525e204bc7e040a3808210a42169038808301c402080a301be3b8c81e40df884603ac06f80ef0baa3bfa077c0a300e203ac0368f2700de3fbc2b189af133603bc08b836106160ca4484411780e2406c81a839f0e1e2492077c04100e2028c4d7806f0c3a3fba06fc04100e2045c051c0eb0082045403880df01de028c81784372059028e0778423025a0454020803b0612043c05184cd22b21ca488e8981014b0334013801701660fdc0be83ba81470c2408780f50076108c03884cd04a2456439387290e9a1cd488e8775025e084c0518eab086e3ab2051c1f7004e005c051828508de08642fd83f8814701c401280a3014a060c6bf827d050207f47a792ab1f4d04be78b84e3025d0c26038806d1e6e10dc79a429d89120fe20e6c285014103be020811501d6037c2118071025a0dac077803b00da073407b80750e4e1d341848ded1e42043c93092d905390c26211807106d6037c01d806f06123f9a1b5c027002e3c5c30984fd1b6d0c26036807100de3c6c07b885b00c203bc03a872706123fdc15781b5101a12c424c887f114e12148004309873a0a762e98f4c83fb01c40368f131f8a043c93041cd822a0104075807101be01bc8018ded205904b60758041022a049c21180db019a01c409686fb039a424c0f5856f0b4636320e6c04100e203ac2e9812c825707f444c40df8d72049c09583a10d6e037c7a685d52475037e21180df00e2009c00b84cd025a0f441fb83f92366184c323860908ca084c33a824d11c2232c469845520b210dc82d412d825a10dc21a904c825b413c219905c82570e8438080db019a16941e140eb80820454038806f039a3e0c7bb812b1efe03ac096829d06120a647b8824d019a005c05980710e02232c2cf88d7096a3e42184c12d053a01c4380848706d504b60668017016202d42d2923a81d701c401d8e6f01d60c240968737014209f4038806d1e0601bc7bb80dd019a0bbc19e839b10e60c2c7c4412d861201c473780eb00da3c0c087806f1eee00ec211915d0e96461c0968f7109c63c5c1b5cf8b08663e42184c0711cde) (ReplayFast.packedGroup 6 0x3dfe09081529ef71b943854f7589b236527b8c4d90d9d3db629f8a709ed3150c5304f49a1ba3d227b2c1351ec3089c17d4f5d9e96015c0d24f5188aa15ea7a7c59911b53bc6253846692230d741ac82c912211f061028ef08e271c4c3e083de9e9b13142bc4f4b8342069408080b49e9313148344911922209d47a3c01d00660fda39aced710563b340b386e90702253c35487350b823ce629786ce9e6f179c95c4f338a961534525477b8ef60d9a78ecf1d19293ca66a684c51a513c9e2768d289e3b153c63c4d159516294c2a48a6c8083010443d48a79a2a229c78b8a6c9a2b34547938f1c9a2b3454694854719953c9e2a0854d19ad3c8e049802b0fb93c76677853f1a7d3c6e25384689de73bcc1ac81bb03410d6e049809506b53c5e2a2854f148d3c562678d949e0b3b5c0b48f049e27292c2a38a709e0b3b5c415816702a13c0606985c09dff2f248bb8bc09df7024c92c4ef983e2068a77bc37507493bce0d081a5020207c2778c2bf04e93bb636a86d7181920ae1c086e910560cc2774d0e70b813b9e07285c09dcb0d5c39a86ce9dc3168c46d4edf83c20e9a76ec15920d13b6e25684189daf0e041ac4ecd87020d5a765c6e505393b165978ebd8e222daa75bcd4d1d4f1c446534ea58dda3a662f986ce905b19342b7482b84320d5a3b4c6cd0d961da23eec35d06b20b2413a4769847a191223ec82d10561da43ee847c9d2f41bc37a4e8f80b60fe2746c71115d13a0e3438f089d031bac367447d813e11f40c583d1024e142a73ac59509a2017402c850a9cdf348c5d78f3f1699244648882749cd713245d543518d160d42731c7111a5126261ec889f1312205a72bc4c51c9f130c69b4e4d9ab61c446584ca98e1a1c3c6544deb87b626523edc7db105212146f5847c9c9308fc3224e2587b60f6466149118bda2442711c05d07f538862628e189c37056412f835c93630f6c4d84e1987b6377e6ef87ef09d1384e06980e505dd383604f818c9c13097c9474309861238ca701c4c30e3136b66d688169bff0f6c44b4df187b617f26f7c6db0e3137b6376832e8b1f163c3674deb85064a3a6efc815112d371e02a80b892170f2c4854dc58c96195c6784dc38a82152c69c4dc1813e0a2a6ddc4c109d536e630a865307ed36de6d38db58e1a1c3c55f4dad8fe213ba6c4c3cd0bf123ee6c4870d11f5369e57487111589368e64787111a1136862c98700908b12d44224d9f9ab614f46a14d9d87b642fa6ccc3c5094a119a6cbc4c5098634d269ec5411a79365637386ce9b231bac3224d8fa1c60d4a6c6c8d31201362665a87111ac1361e414928e9b03136401a4d7f879a11b26bcc1e30d7535de3f888169adb23bc2be4d6b8dca1912685c32d166306fc08f8174935f244c236499da11e1b3a4cdc4db0d9d257e2ee895f113d2656262928b21be13a24c8c0fd0e75260e9718e06930312a435d495f87fe199a4a5c5df23e9249641788270ccd2446102861492130f648604903836e039a361c6c306a52406694870f192923ee3878cac91c31ec41a948d78cce0ffc2ff48d38e221c3464d48cb8a9214f463d48b184120b1c13d48ad8e2228ca453c5490a9614f466e48718a9214f452348678a8a2982432c1b703dd2136426876290c7017492f474983661d223c3c1b30f0d216e07b912290ab03dc685484f820a0212423c25323990f761d883dc908b0f5c438484181fa0b7a1b6c2b506d920de0e1926c9067127442a471d81ee1c7208ac1b70229037e34280de8faf094c48047cd807a4932205c4a308151e2616192e884c70ad4131477781f2213a22ec49f08b91dbe15b88448edb166c3bb439980ba0e62115c499045507fe0e181fe8e9f047c931474b820e48c23a3c107107d1ce634088648787070c1e140db8c52036a39bc1c324d11cd633790c88e670b1c83947298bbe199a35ec61b096d187606880d304ea00cc23346198956148421c46078abe175a300c203047d17962b086fc8bab1a4c2cec379129d145e16082448a2b1f34000800d1af9144e101824289cf4b5433b44cd873a4b4a265c3a10221131e13f91d6896f231c4ce44b383ee092c11a44b183f6240a242c3db24e104be09793071e91120e2cd850688b30d7414790b688af1bbc29a832e88070f6c1ec8b3087a734bc1ed8d108787048c4a54399851e184c1b5c20504510a7636783c1053717cc01a422b876211c422c421b8c5a25aa10cc2092189084e15c830110b104b6091858f02f5045e0828da2822b06441158174822304240f481f105de043e2cf928c81df025c036832721f61b3c1e6803481db03b464a8541195d03b629e85451935037e13682a081b71b2436690fb014b0b0412040a383ee08d410d87750ef102260458113036244aa039c1071b45018630d8982808301b4039806100820454044842f085a3cea044c06d00d6049c2118daf084e36a477d80a3025901ce036806b00c201cc020842301b603340378027002e03bc04480df1b4236747a681eb014a0e341d0817d1b4a424c1b584fd1b3e1c04856860f053a35aa06fc423004e005c06f8d790149037e21680ed0432037a076c0db019a01b42d281eb1e09037e211842d00da036c066806f014a3c747828e4f06d63d340f5923b1e2a0e340be90ad1e4502260368061008204540378117007610b4087846f01be))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc52a84830d963f3432b882a94ab04dc17b80ed0ac220aa4b8ca5512e12f1e2618b5494ab03b422981e51ea22f1a4b8c97114a926561c087ae92e31c3c0768f051dba25c451f80ed243a3b745f2899514612f9690e8c8b07b6377c2d78c9c92e348746498c9919122f9436b89712012402e42586f4a01311543ff8825251e097c2d7835d1922056477e4c9d898a130c64e4f0581da16bc7824e2587b6389252aca550b5e03b2402c80506313f9e85d8fca9fc3130c6ef428d9fc20a327eec33305e92f1e1ba83a706ae0afc13a80250b62433a52aca550dbe48745e38eff0dca3f747f38bdb1a26359c1ed84e90fde205479f8b729fcf1b7c4ca8a5e9fbb1b7c5364bc78dbe2f1a7ccc4c31c313d461c2816706b1295690e8a55178e3bfc76e8a6d1ea2056452f83db1fb938961ec8cc4978f3b746aa8d21179234dc68185dd09860f6c27487ef102a180c10a8b6294ab2f1c52a84c50992298252ac6571dba3d440ac8a551f3238947eec4e91f5b1fa486e85789f33195c76e8f5102b226542bc88010fda0c641ec8a4294ab27e432b85791002204c52a8a4513be0f5c4554bc79dba2f1c53184c314dd2f1e32b8a631e4613a43f788151bbe2f1c4558b609e470f6c7914f2787061aac3854f2387b232ea735c4c51cd53bfe26284c91a353b762d580ec91df23bc8344e038a8a29ca680c5451a2d32b686783aa8af71984477857a97571bac367829b8be20a6a4b7c4cf12de142c2aa890180ba0fe4422c033045103b642280ed026e0bec85b816d02ce0bdc480882b90560d1214ec6eb0539259e2a2854b1755259602e850a92033e64469c375040a0d5a415c5a310563c14292896e8fb7113c2bb47359c06203a242c4d90be23a0223cc3db1b5a1212076c0ed1a021c340768735108a2a42076c0ed08f216f485a816701260dd493385b51fb911e646987db01da16d423c884511f61c3c2ee921d194a3eb426283db09da17f4093880f05f6437476e90b691a703b423c86e712ca259c77f8479108a24023edc0ed0b6a11e437388451ac234a46a687db195a21146b085dd06b20564385921d0d263f4c7d647db86ea11e44228d610bba34a407685b51a9a2f4490e8fad08aa0f6c46981592516200440188130fb5234e7948d6106ba42dc12f82fb0cce049c41387ed1e4d11e607688d30b6a1b9c7918479216a0dd40b3870b0b7a3f767cc8025192d11e638684789e933d244074f9d8e222e4223cc5b5108a23ec3888eb7243a1314647899508aa0f6c2e284790aed234e38688d292e703f4158879492e30cdc51948d381da1b9c422897312e2234c77fd0b506ea059c38585bd192d32b685a837502b21c2c1ab86931dca097c260866311de15e2076c0ed1e0a32b47ee8eed1dfe42d40b3816d06ea0d5c7cc8205041a29c417a82fb0666049c37a884b0fd63e727eeccad108a2a2a7cec4eb098a3e7277fca65195b21143868cad0e1a29b2656c0ed216a059c0b4816d02b20dd442283571f3200cc10284e105f64be409386e514f24a843f787e9102a437477f917716c63cfc6a940ed908a3f747f3921d120203b43878a8a81db32b464f80ed201129c62a08a709fef20443f593091fee13aa7f3cfdd108a234c3868711243a329c6518cb5191e03b44ca4fdd908a05b485b8ed71f8f0d1417a4d339f8249c2422c845216a0dd4049816721d643a42b18c978d56433c76f80e6908b211464b8d018e6a2a1264bc8450e6a1c4451d495f87b63f9a422cd0121e216d490e88451512195c53d8a6514b2292c22a889f12be325c4074d019a0204dc17b921d0e6a1b7c32b8fdc9a0321145448845243a405c4ff8a652016340426289950cae3f9c6ef4d019a6634045ae84c307b63f1a80bd21d108a05b42cc86571de60d743ee86df024e4be42608a651eda13b470c8fe787b232f27e3c21509d220166bb927088f3201423c48459f8e211439a86df0cae04dc17b8fdd8df63f327e3c8450b4648627d3c725101d386e36e8fa6908b3f1c422921d0e2228fc38886571fba28dc2628e1a9f8f487436f85b502da21143888fe70982195c4388a3f1c371c447e38e1918ed2116388921d1912326470d8c9308aa195c32588449c37487438885730cae386a7e9c4551fa5402e32b8f6ca01332944ca8c8ca00305640d04ff7824e084417d4ff380b241d27f7c21105e90f7602483dc8cc717743314fe7a5ee1f727f0c79310313f762a48a2e8c4308c43104fd7894e17027e9d28b1ed323bc3304ee180661382276c4ed1aee225a70dcee11912386c6454ee19dc20f5c25a8a3702da16642da87dd1de60074019813707ee3da42b490529dc331e463e8e1b8b2a04dc0b68ef29c1308544884c979c363b824cac45507b60c644ca87ef02b220a4704835c908b31e44228c969f9b168c09b850d05f601747e4c3c107f13f1e2a489889f8b17f42ed8bd69ea31f741ae802f1ea13f0686e880e9f4b0f242104f518066138497c4ee1a1ba3d42488c3db063235dc3024861824e14ec27547358e6a42d41ba816d02ce3e9239ac65110c23b8446d89110b32065439a8fbf868a0bda7d6cda30e1e32327d3c4c313413e967cc8357040a0bec0ca88da9f473da45224f6d9eda292a7cec4c1098636546994f9986ea0d5c7c5827492231a1c32989109f1b136483c4f8b81ca0b2c7c4d2670b81) (ReplayFast.packedGroup 6 0x4d263878a38a68f10cc81553459e3a00d28f3c4af23cd4d0625784a724f140360e1900ca67f135c85d533d84620bc4188533b87fa157c1fc533980c601940348daaa3073c9412b918281ff1bfc151404b809603fa7d3c4c50bba0f6c2fe84551f4d4cce02d8504a05f1324999458f8b1e0d7272cc5ef205d06160c28e5903063d0299bc5a30a15394e34e9278830b061472c417f830a05fc729533584060c84998c2cd047d1af625186bca49b06bc07d8744a44f0b2c13d4f458db608c49264e6d8b42143272ece5d030605fc7364e5d9cba06147a24ec39d8638fa75cceb91c653b2600f80809d8f391476381811db13b0e76981811d853ae675c81811d9139a671e8e331c7e128c0fb83af084e489a72cce6902fe39624a2c65f1289235646a80e6a62b0bcc1d54f25807a4c52790c03d00ed39e622a8e789b4b3c946d2842f1e414cbe01683f8a6574be41394953894e254a990c209237d4c7e97c90c6a307460c16d531b8c521b3a98ac25700e94c4e36b86d517e14c4600d92f69d2f3a5c2fe434f85e20d3a985c1c302e54c1e0e381549d5712742518eaaa5ef00c41fc510f811a0aac13f910ea5e30aac16f4f079e1a0c0478352ef84120b1c11f5127823e449a976c10503e14ba625283c508414b9e83a92e3867a016417b52d9a512102484fc00d0026427a90dc42b243549ae340926a862701940338312a5af1a2c15052d588c64a0a969c11902a54b0e1678244a58307140aa52bf893212ea1e6c6cd0b220f347784f2f894e11924fcc9ff0a9627e24c0cf2f140d1a864c086a10ce94a9626d8538a52f0cf417b5293867a0bd2924c5dd102a20a492485fe8ebf0bc494983630ebe1e9c1a7529580ba4392871d0e30af109be137826901d94a2e07e84baa337018c8cd5287a1f6090a45fc09501220a7c45f527f8c6a491293dc4211f4a00cc18e8242a4ef126c2888992a4e7025416380e6a4df127c1da8406841b09dc139820d0ce949b608f81fea4d717a433b526981ea01e2931c72d00ed497e0b69294a2ef056c8bb5259a51a03b2929d29f0c45493617883630621492e408882525464926331821104be0a82921c69f0e7148f636784f505f548e62c18674916f1a1445b50f78c82405a420c2b110810db60d9836ca05f19fc87b40af815e40ba699c5991a6524a63468928a463165494b522d80664b5a75dc0671d750276047809ca27f019489f4f6f835e49da247c0651edd123624786ff0919489e30d913900c135f6219803f00ed215603a8005046d20e642a842d214220e400880031af9485602790f2a427472c07642e185ce0b84073520780b642f409d46b38dca1acc38543f780b60fda8fdc1e723c125663548958a3ef478438583a523db0e8c8f3c2c525c947861be837b01cd475e0f383a69df3024c0488ef8a3ab024404b8492a39f05347b151cd829a0cba8e4c6cb024903fe07f80b4a3731b2419651a58c7e1b3a8d0c1e524e9464e26884d502f5462e0db817aa1bf17b486f4f718dde3dc289dc2a5054e0b8c13d4fa98672282a796c1a7034604c47d446a38d4644ec35d428784c20a1a2a6cf2d0a82153463d429d899e0a728bcc4691c2642328b9c6872395457e1f284d30a1543de34e867693371bac4cd4fa9812600d273cce791f6e0a047d450df8d0e437a749c6870c2a016c7494ef98196035477c50e5812e43da806c1c906b13a4e34390e51b7139ee73d900d1d3a0a0c7dc4e7b9cf609fc1428e929cf739ec1408faaa2b3032c06b82eea2830afc13b513b857e0b1433b512f857e09ca895c261069944a60288082a24f06fc0a8512381c2449a88ec20504f1446e34385e90d6e19da87fc1c102f543de1df8034a1cf0efc4c08464a0df41bc61d854d189d41be2a5906ea1cb0efc30a50df803a00cc6dc50d7969a08c46924f8f828a00244064f6b85d20a9a777cf8f1ffe385c8158eef23c23daa869c2e905420e9c864c2c904f5431632f8264a1770f2c23250ad865e0cac0e281509f1b22d478e8f8ca043381c81082511fe9424e1668240a05b12ac20d416582ca06840dc8124a05309841454329a2820ca26fdcdfb205210a48164e4f9dfe393c690508d930211a2839d0791e2f04c417b4ddb835a450a6e7cddb1b9e1f5c7cb4f139e2e3c4a837c54f18694186197905b82421b3a82cc67b0d4609ca82ac131006937d6071841a8a5714ac28f86ce9bb7376c6fa5017859e09027f1ca450a96292a38fc0670e3d376e12b82491bb53e8e80b8a409e3b1bbc4cd45499e3a321c64d8549195d3c7678e854d0a9631fa438c8711f4537d67f187d71be914560348514a097016c9285041948240e650e833513d940de19b833b13a9315e2618c56a06b0474367502f8b4a49aa811c1f1033d1e1e0fd8786896b12d41ea854920a5407e05482a2a0371a7c33b50198e0a1b3a80bca330a8228d2804ca630a8229ba7e6c017004e01ac03883fd089929de535854114ed3c167828a6c88bf423493f845f212929862a68a609e5f27e42a089fa9a3334642a6854119b5346666885471a313cb663c854719213c16529853f14f136a67978da9085a3cb276ed2390a7134ce0b68590991745c42264be59a6641a24b8c5d70b620772469c3bd083920ae4b880ed0b3e04dc17d882b03ca069c02a88d3045129561ba8356905725c4076921d026e)) (q (ReplayFast.packedGroup 6 0x264c72187cb22a203f48aa87e3097611bc23a81bd094e3bc493992b58cb64ad471a538f84924e1430d87d122322632880ce431c8e041483e8e3d075e44040dc938d0946100441884070fa244649c78e3700e6471484487511c8a38c400c82ff0dde4e440728111073e0e8471d8e39057a12cc71980db1e714e4603591af236e38cc73481d91c694e3e72384a3271a041483e8e3d075e20c420391510fc606e407e8751097a170c2ce81f0a71b143c08b8e450a224e3203fc50f095e01fc9c6ce2b220306e4880407f8a1e04142888e4500fe112c2e991d3211615a42d189aaa5e303dc03c4831885a10ac2128d691c8a01fc71e479d84fe092416e476f8fca38cc10180fd0f761e7441891511012128c03486970c2e4c149798e35059a4bd471d81b51c561dbc121831b1c711dbe12d838f25e11a5e2168835233a1a5c3b78e408f1f0adc3c7538b894e480a1b7d1331c5904b617f8377073e0dbc717812d035a4b140a149a7811a269a9c4c2ff24db38d49568e2ca4bb09247188e430fcb0aec30d84a301fa3bcc6b490af238e3914717936f08561f8c3f291511012102434a83ad076a1a5c32d8e41094e073423351ab8c36128c8a891610812004c03051398846020a779c0fd05760944755c42d0d7935ce24d8e4292a7163485548fd8d2a11bc32d846691eb38bc08581af212238ea181c00100160c0a431c8fd0c6d1ef68d58e2a8f2f41dc0ff41cd839606b40d58e2b1c5a0734936476f89361e5c41887bd22a21f7c204928b075a004c1d7846f0ede38f23cbc2b109361a623b7c4a7012e0ac424d89531de216342c4865b1c5a218c0d981ab036238c471d8e2f1c561dbc719861b049223d23b7c06d03520ac407e849b059a0c840738161020a38e46b4825b0f2e1cee9778e348d2f003415880fd093601a43a2873b0f761dbc34b492ba60a38d2419c2571c611dbe23783b51c820eb432d8ef08e970e4c71d44cd838a05542928e450856390a0b0c1a90ede38bc76a8031021a047c3a581551c5a38dc28781b31c7642cc292839d099a38fc722870901a2034c08292d10856391c1c58d690b5e16d41a381ed02fa3bcc2d284651c8249bc3e587d122a21d6440487e302c21a5c22a88328edf06ac3a78e2c8e971d3c71681a9035606cc0aa8e2f1c76042426641d99256108c9328e3d088638fc755861b075e44e49328e3d020e023415d80670c361dbc25183af05fe1d4471781d91c721d2c71d8085084610246b98e4283b30bfc3a88e2f24ca38f41d7810700ce092c19a8e3120fe49742118e431c8a10242e380fb0f9e45443b887e322a6076490d81ab02fa11d49368e2ca70f14d420c53858c360ebc251840c842f07e413f8216a63b18ac98e50538876086a7f1c0a9034d220634488809e67256435d4d159a2a385c21690529a2b10942148e268a9f34547f18f330a9e29929c1c9c31392152c4e8538185ea0bdc9bfc05902754df69a4937b95164de63888a40a6931c349a44f9d99523932461cf9d17a106160c288c28a4f26f438789d08a3b149c28e86cea6ef14b429990fa9deb176c31141d181e607424fcc9f9140d32266498c89205e324223ad3771dea11d4721537788ee11c4720537593924dce38689d08f8b03dc3e292bea1ef12b487b8641006610829b8c6450cb10f4e1e98d62a6df126c2e3842b097948fe24e923ea6db0f6c26184eca6d71c345b2536980ba0ff29b3c3b10fc311c495f865f08b71f843ea845aa57f11c495f523f81ee48fa98ccc810e1e33d2926d30525fe0a920b7c16f06b1487e8a1848f0022101a8eac35d03820d5a763c1c30b0a05da748ca0b142a073c4dc4665898a19942bb4e8193ca27640e789b49257041c04249278902160c4a948e7899e3a02451c8a311cd248e261854109d5248634691d4922b1c3c49348a3914624ac4918921122a3956130809701220254049809f1d22395422a815b123904be0978ec6a3ab16841f691d49ed3024404a921e9d87157c2414e65867a0de41964021a6520084048802d00520064015813b0b323cb272fc4551ed215da6e6c69120ed258e04b809512c535d60488095263135c60488093033e035406581f10b3e3bea0c1c1831cc90a1672f8ec285030a141408d7104fe35d2140c281050637326f4c0d701aa02ac1c54dcba2a210226b9c7d3249924f604a893c850b35cc6e582851bd1364e2d083ed1b2624a274cc6e51d314a0e01884dd26164a0a9b2d36504d60d5a9b2c03502e20d6206fc26d01be4d8e15281030165087e2f6821f12514d8617a82f700b247b29afc70d17d14d763888c20a6b71c344f253598b1a422a410c72310414d5e1a880eca6ab43542fe4a878a962a1a9a9c7111abd4d4661090718e222faa3bdc2b906161dec11c4d6d8af6115483886c11ad915ee22a857aa3db09b413882288c431b6c31050e986860dd487491ed21d53b9639b8ee4a3db47b477b534f81520a9a9a6d10905e94d2e2909096a4070f2c2c4846ca2570dd41d1488d803a480a444c053017111ee23d864b151511ee3238a8508f619fc54485dd0d1229649a589ff0d4a1ebc89587ab102622243268a4a88f74d2c4ff87af03921a943238a85111a222c4f2934d15124d04387847b14714d3610a9309101e1e9c895c3610e1e28e42ce8375142a28a4178912aa697192c54586a506a2) (q (ReplayFast.packedGroup 6 0x72471d5101819e0384880507d8946391a0dcc1a901c235a40dc92f304824c141228e3124f638d417f939d04b2391c04682b71c5638e418a907d1c8638bc9d980f7036e4b1489f41b99ad2018c0d486170c5e18d47238e3f09464e3471581c5037e06e471d8e2d1c5e0af404580f30e854e360e481bd20fa38ba9c3c0e1237d131e2639386a4f738c412b9386a4ef166c28551a385fe4bbc71a82b7011a038411f82031c62007412280cf210e35a442984a30c6a38fa83ecd6901e638ec0d480e100c641f417f860125de09147188e350c6a18bc71f8e4709464e7c8ae8f21229310b4721507d9ad203cc71d80e301c2044c718825704b238dc71c86b71c8e3bc471f863504824ddc93d4ef183520af425181c31c5a4b14734c08b227d044e6b480f31c760384101896125e638fc3178e47057a128c089884f838638b239fd2ef011a38d2089c113011606a4070873e8ea30bfc11f437fa20e0dfc96e413f841238d404682031c6238ac3a882cd039207d430b8709109e39a4720813f1c8539a606982090be600cc74c89938b12139c901484f9c6238ac0fa802b004a007407384a71c86390409f8717a10e35a209fc3b500d200f48ce871d0f9604fc38b4751841238d41018e310056009415b8e47042e4242224c4ad0841085e15b8e47055638dc31793ae8093390c9328e3d063638e403f8e2f064238ec1c893b105fe085c31a8049084a38fa10bc10705824402024c6170c6a18bc71f8e4709360ebc15e840922921f3a00ac07f1c5e03ec2008423089611247228e3d1cd24dbc02483af01f6126c03487e30fce454493b8993081238ac2878617260a071c71a808d03f20adc00a8745021a4ec40ab412d803a0902082c0db06461b3c9328e3d075e0bfc1668d73020e01fc71793a7035a01ac11584251c8210243e790a1028604b496282ef0386129c0f1407f909e38fc7788e47270e045c7228d73020a41f471e938d1c663bc4723932100fe264c10b87d11c5644643a882ff2345213e221884ea347468c0fb823504924e1e35b8e36a347471c71850a78c2e0b1c71a82c11c6e0b3c72380650552429a8c8c7bb0d3110561a4816281fb391c24e80fd0c2e0aa4072850f082210547158065036a1d4c71982c71c6a429e8d192f48ea706d4032830b0ea6454c8ad9161001e08ea3a9c00900161d4a3cec0fd05520b341648e331c6a1f9492e8e311292429c3ce49919c8e097c9dc80fd0a1e185c04682a901ca464420a8e3f00d226443a2846f0fa61eec2068695075a0ed432d84671c81105620a938693230aa40688069132210942168e3d20fa35a28c8c50f0c2e108c2088e3f00d246429dcce470946128471f8e411cb216d485553b78dd6039429c841510ad4ed61c9880d0ed645ac3dc82ff063626a48f18e2b068e38b489f81d1021a4e8a9d8c1ad035e447e71583211c753b6e0fc82b3049a08da431c1071ad200f472180e9019e031c24c849b093a390471f8e47078a14d476d92e90846218c32082ff273a38cc11a911f00f14ebe0838d69021238bc72180e901a24ec471993af276609029d7c0e9020e35a472181091c5e4ec471980d1275e38fc9da8240a75f042471781071ad206b404680631c8603a42168f210e4e4574406939f056e4eba9dac0e9020e35a472181091c5e4ec4719803301a64ddc21053b38932126c7208e3f26ee4ba29d8c08d035a0acc12688531eb612749d7ce3b275b1c24723519f829e38aa8bac2ab04fe460c8cf9174a75712747214f8f8fc61f7c8a28f8ea753110c04253a78032025c0658e410102390c221822b1c7d4e96035810701cd4e8e0be817292a30e440d7808d056a03244a887b702fa478c1b393a19c5a0d1c0b9539f811a0ad48a9539d84b2093471c831b1c654af61e092bca73701bc79280751c6200dc101803f006a0f0471e5139871e06d471c831b1c5508ae89c822aa43706a40d681ab1c5638b4292811f02a108ae07d80690932023c90d8e37264208ac3f19153035a06ac7158e2d023e4dbc9ccd17d1c89486e93290511c7a041c07d849900e6421c722801b24361f8c8a8926f24ee143c7159397838e0542115d15124de143c11581ad035638ac8938e2c84574c84034808f093203ec39e87d5101a1f7c8a8822b01f61264722921b20a247ce224912884571264047844b215e38c41848e3f272e170c22380851c7a033c0698425045649bc2b991f286134ac430b863506114e5e24c87df088e38f4828842509714c8615482ab055a0ac471a8e332642391a89cc4251c7a014489c53959c6e095c07e82b1260a0b7413f8e34a72704149688d691062095c01e92f0a71f055c7155089893a391a03ec07d01a6110c01986350835085e9c68e33055a0414034811720fa391471e83af271e38e48e390891c6200dc0fb82491c86126c07e927701121f2c3e88e2d0eea446411a82ff061638ec10b839d255a38d29c7c2ad049e0c1472192770f9e1f448509119028e003c11a538d9de2391c08282cf0c5e440603e82409de31a4c8808e2b271a3bc471b538da4ca38f4251938d022e39144c987d1223204148e28085210e38c400e938f05821934120538f880238cc73482bb0c3607dc125823b1c720c2c1d08e3b058606ec0884ef1820a421c082907d1c7a4e34251806b003e013c718938f1c66045c0428e450846) (ReplayFast.packedGroup 6 0x3902829c11f1c5a022c09080bd009243dc17f832706420c6c3678e3b1c7206cc8628e3f00d2041431c85ef1c8e414c45884a31c6a44048b587b923c60e341c783911c6e044471751018372390a862d0f702420c9c367802f0c760902321c63b0c861b3a778c04902aa1bac98d40bd817a3bc47234105805e090205ecec9055200bc11f82b71c6a0ac471b82bd1c76431471f8ec9018e030c05e82a9021a00bc17f83211c56090430b91011ad2041472151019d3e050c71e90a107321cb47218e31085a3c82862d101218a45ec71d50c5a18a3b2401882bd056a391c71a86410cde3c74224517ba2023b24899c31505ed440676482a921ef00bc11f50c59d920aa4017823f1d923bc472382b71c6a22c415e83811c75414e08f832106b13bc676482a9005e46fa31cc63923493b2671982b9857238ec15d93ac9d4b12bc7234e698092054225cc1511c55116e9bb8e688763127472084750972197c1d8845a9cd300cc9234dcb8cbe38d23b4c7691d49366e0d6810d00064b149d1917a9b3306d48ae806503724e7c71a87270012203415c892b9c6618bc9824011836a01940dc89930a3a1c9c8ae87c90e9a05240a1850f001200444b98e4721ee38fc24d8835273e185c495451d837235f471e83c100ee108c21684371c7e391406d86350a3a10724c9c1b500ca06e40008007000600f40a18e310eae451497f87d30c2e20d471f86411c8e25ce24e82bd22a516a671d81af1c5e04242d4492f80ce07ec0dc82530602476c8888e2d22c24e7c0da8e2b023e45f447ad1ff1c89213e0338e35011a38ec3939131101a16a471c8253060244422d4ce3b036a38ac0d98e2d023e06bc7178049074205440f883570b5205ea3efc25124d11d2e12c8e3080bf38f471f83af093601a404b84230372012425386b71c8e1d2c717805f00d6041c9d291af236e0b0c7198e351c76186c0d78dcb273d017e04b84a70d6e391c71f8e3d009235a43ef86170c3638cc97f82c1235e036c718805f260a145c1208e35005e00cc9d7899301de38aa3efc49b03723a7a3a5ce3f0936108c0dc804900fe04246b4844d235e174c719861b057612dc12981f1074238e23a3c1b90e8e4dbc71f47479c7a171c22187471ad2391c01f923e8e8f108c2e381cb037212b403882d5088618b49228d69021638f46be872d0e621dc43f384b9012e23d4848874b03ad12e60dc8e4108ea126425c44bf895a012416293a500321d1a096c44b0259123e079807686130adc862412d80fe38bc1158e41094e025c024812d1c6e041c8d786b71c66186c723412d8c2e0c248578e31049238cc042808301a204b2184c07f1c5e486c25f932105aa185c03f8e2f0456390424d81b900d201ac108848f061238d42db8e470c361e569828e328b6f034425386b50ce2480c38192f9054e09d2247c4a7012e126c0dc80690092039c2478e330c36391c84882cb1c7638d41c9910e891f012493982cf1c6a391c046827f12e50c26046827f0f2906a6247840681f306a400f87471c6e4c8403f8e2f01f20f14720808f077a38f41e380310092390c246847509320c2472285c7086212e449787df101a06b4715920f0a6a4aec0ab430980fe38bc07c921b061212fe8578e30835312ac20c852d10ad01260d48d690092108c77841a98092390c7348e3f022710dc2198e450c3238f2024ce43037239a471f80491c66044c24e84991c8e39040e381c903860f147158e3b1c5a0c2c0d48d6922664284396836fa0a608ce6be8e3c8353390c08984991c8239a471f81a91c8a11049a541a9809238cc7218113039238ec0e38e2b037a38bc0e192c51cd238fc24c8e41078a127472381b90b8e49843ab87e7097e11bc6cc907b0d3a16dc2244113a4f6390c0dc81132202012471980671c8606e411981a90572454c8b0830b0476003c89f42338116213a0dfc6b71c8d06e607b80fb0371044e30b8e691c7e044c6b48443037d08be102828f04e906fe7348e3f01c6033c764841a822706fc0248e33057208cc1178e3b1b36044a0dfc6171cd238fc07181bf248a38f20dfce43009238cc03381a9007e35f41b7872704621d34406808b001238b40a181bf1c5539a67349101838e38aa734ce430936012471981a9037a38bc07d81c9038638ec71692c505720c2c7344ef1819e02126cdd12100f50dbe0248e3300ce06a489b808b1c5a06fc0e0836e898f4be413d436f8f7a38ea0e2c0f901ea06e6717807f1ad1044e0e281c106de38aa03ec0f5071e0abc8c1836704fa09fc71a83470e6501260e38113037201247238e2b1de2038403e837f8c6a0902089ce2b02260dfa024d387019e00748438049022638aa024c203041238d40248e2f036e06ec716835f1c760d2435b829f9c6a38c471b829f04fe2bd21bfc1bd1c5d044e6b4804901e6044c7239387040608247188e35007a01d4397913d0e12131c71d41139ad203cc02481a92756468c6cd8001000600f489f8e3105620adc0898e3706fe38d26cdc049234603cc0d48d9b00ea00249814d9b80c601240d480f32346463c89b8e2d057a070471d41b9819e03846cd4049819e03840dc8d9b0372440471580cf063638e4843804f1c6209540248e36a2034e3488081b8a71b038411f801d019e421c0dc5101a20218bc31a8e471de338fc17f807f1c5e390c07d8ef124f7)))) (q (q (ReplayFast.packedGroup 6 0x19405e810d00620a7c16082c3057e38cc71d8e35036a0234090910122a50a7e0338e2b017a043401880230052012407393a501d204246b48e2f035a050c89f90a1011600043968e2d00ee048c20a42678052008c02480e700ce38ac01781ad036238bc716927d0c8609020d9d3ab1c8e1904120414b858200bc3a84121a28a45840a591eb096103268ad808185fe090a033c0310192391c1b48067077238fa033c0810192391c1678e33060e0b2c71a801b01a20b1471b838f22220bfc024806702a9047e0f88e2e80cf02040648e47059e38cc1658e3503f6006c06882c51c6e0e3c08f8e2d05a238ec1a4835f03660484086802f053e019c0b1875d0f1a098c13e82290a6e482a033c0810192391c1678e33058a38dc05e8067038a06cc08f8e2d0116099c6b9873c84cf15cc04080c91c8e0b14168811f05960d7c7168e3b1c6a0d2400d80d11c6e0b3c719838f053e07ec05e90871ad20394018802f22aa1f0c131826704fa196c114846d0bf6184c7208e3d076a1154214803f07bd0e3e1288716860f02040648e47059e38cc033811f1c5a0b4471d82cb1c6a0d240fd82c51c6e07140d980e5011602f408680310ef245848aa875922a6099c0b1849f0cb60c1a1b4c0c91c8e048498e40c98366020408f8e2d0116048405e80c91c6e0b041b4866f071e427471f438f9c66019c251838e8cdf02040648e37058238cc03381b3023e38b404580bd06d242ac1c7d1010e790da608f8e2d0102032471b82c31c760afc71a8349058238cc0fd81b301ca02f4086803122aa1d6413381630cb6197c183c57308da3902064c08101ca0484018802f060e38cc0648e3f0c8610840a682428193047c7168081060e38cc1668e3b058e38d41a481b3038a022c05e866f1ad2018c25180c90f6e1d6c71c838f06d11d6e090802f06363bc4121466f8102034491743078102034400d830704a249746b4883f1c7d1336221841a882b108c42b4307a756019c0e281b30102047c716808b024202f4018916b227a44641838e3b082a35a403f87771c5d10560d98067023e38b404580bd22a6020407280310092105471f861b2356216421782ff23e2391220ac5350842106430b842323690c1e07282c91c6a07ec03084148367020407280d1023e38b40908031004600a40d581b31c5e38ec848807f0f120b347238d691c6e38cc1838e3f04273bcc7214081824200c40408213082b38fc183c5350cdd084e1838e47082a00a401180490102039c07482131c76414c719811f1c5a02f430d84a30eb638bc0d584cc8eb703a403f92d10e9320c435e8d688cdf427421044cd8116216496c82ff0999105601480230092020407380e9042638ec8298e3300ce047c716808b024202f401884151c7e215c211843b088638f47218d69007e094471b87891c5e06ac2478727101a1c2484444158052008c024808101ce03a41098e3b20a638cc033811f1c5a022c05e810d00620c1c723861b24ba128c71b93a50f1235a47178e4304a606ac71c80c922d61c74915875b101239041a381630ae61a6c32d846c860f084c0ecc7091c7502061098e3b20a638cc08f9101060e02042558e3f1d4a38d492e8e3703b235a41298e3906ba48aa040c081076f12ac71f40819c86414c7199101060e38d475281fb0036018430d87810fa602041da8395894e3902183c497042638ec8298e33023e38b405e8307035638bc25784ab00fe391c71f8e431ad2186c41884b704a638e4186c31702c10c1e24b90531c66019c08f8e2d011602f400d80c922d6454c3ad880922a212bc7238307094a38fc721861b01020ebc71e830d06db196c34a430d821a00c4017827b04ea0d1c0b1857308d61a440754081892e034c204883501010c1e08f8e2d011602f424b90531c66019c2578e4722a64544069801b1c8212ac71f8e430c360ed48ce8409010335a421180808427084c090931d076e1d6c1099101023e38b40d9836120a638cc0868031005e1e2c1838e412166266484a8e350ae61052183c0310426440408f8e2d017a06cc8298e3300ce04843c583b70f6e1d6c1b0810d005e19bc4cc8e350e060d243a4836d0d9e058c1b4830d060e17642ba882f0ec60e540c6466f80ce196c38186cf0cde1e1a859c0670cb619c43c3c7871c691e2e1dc84b39ae638fa1dcc53508910ede1099101023e38b40d990531c66019c0458121017a0324721849b093238fc72085350c6e4ba218fc7030d9d084e8808e47023e38b40d990531c66019c04580bd0f1642ac8b5915322324544109850f0a6a38fc30d93850816103471e842300260ee41db823b06020c3418391291c721c646b48849085e1bd472286fb1529084e8298e3300ce047c716808b017a06cc855915322a245ac88c8031248e38fc30d831f1c720c04109823b0966497412980131c6238dc6b48409084641fa18fd30720a638cc30d8067023e38b404580bd036645ac88c83610242006c01782ff063e12c411d88590d9e38d40fb925d133238c471b85e923da4b72855c11f0946128471f8e4121664ba23c5c0490f161bac37681548f17391c08f8e2d03660d848298e3300ce022c09080bd021a00c401786cf0bde266471a81fb06921e2c133865f1c824eac064875b02c615cc84a478b811602f4086878b22aa1d6c39e8163094612842b98e3f2156) (ReplayFast.packedGroup 6 0x38f2011c0a51c8e032471980230052019c717807f23ce35a41288e3680cf051c0528e47017e440409080671c5602f40868dda814b440409080bb1c7e019c715801b029638dc72180a51c5e20e48588d68814b02940a38023029638dc721812100ce38ac0648e33220202f405d8e3f0c361d4c71d802900fe4b941cf88311ad2129c709840b049a39043e88e3110120a3c6e58694814b390c05d8e3f019238cc30d91010242019c71580bd014a06b4717807f0e91052e05d8e3f019238cc30d91010242019c71580bd24ba02940d68e2f00fe084c6b441478242032471980bb1c7e019c71580bd2202051c723861b0ea638ec1618e370f3a390a0a3c121019238cc0338e2b017a043416882cb1c7638d40da830b2379048688080bb1c7e019c71585111c8a143c0648e33010238b40118029024206b40da8e2f1c7601fc2e987091ad2391c0a38e431de638dc972839f12b5051e2e980d101ca422c1bd816b10c904860648e33017638fc0908e3b028e0b0c16482d11c6e38d4723808d03f6186c92e89a4828f052c05f81471c8d052e0338e2b019238cc0908e3b017638fc03280bd0e8a1eec0a587090d32391a0a5c61b275904860338e2b019238cc05e810d061604840a58e47017e44fa0a5c0c91c6602ec71f80671c56019405e861b028e454c42c915122c2497411d8e37002607dc2048e311c8610b48e28d68828f02ec71f80c91c66186c34980811c5a00c4046808f031238d472084a70b1a11b43398d6a8243032471980811c5a02ec71f803101ca0484046808f1c6a3904165858d08da391c339861b1ad60622090c1211c6e03440648e3300ce38ac03280bd0036454c8b081471c8e0b2c71a838f2221051e05d8e3f017a186c92e82388243032471980bb1c7e019c7158065017a0b1415f8e471c6a186c04691150961032606480671c56051c1608e37038a0b3471d81b5214d03260a382c71c6a0b3c723808d017a0b0471b81c500ce38ac03282cd1c7606d43a287d9029620343b580e5021a00bc02481211c5e0e4c06481b50a1e17042e181d68297020471680bb1c7e15cc2c6845d1c8104860a382c71c6a023405e82c11c6e07140338e2b00ca0b3471d81b50e8a1f641678e4701ca020471680bb1c7e052c28785111c8a174c090908b1c8215cc22e414b828e0b0471b81c500ce38ac1668e3b036a0b1c71a808d017a043401780c8828f02047168123005e08fc1208629257104862539358820b185c12040bf810238b4018802f011a023c71a8e41095219c413d817108d90296944909f081902060528e47010238cc0338e2b0362022c05d8e3f017a04348808e43093644fc18581d8814b44040338e2b010238cc05d8e3f094606c405e808b00ca469a040c02f017e02040e280a51c6d020605f8147005e041416382cd058238d471d8e3701020482082c0bf0209051e05d84b2817f02ec71f802f017e0b34880823f05fe051c25193ac828f019c71581b1011602f4086913e817f440430b8e3b0c5218bc05f80bb1c7e391c251806702b2472471581b10116019405e810d0036008c014802f0e8a456c3e9850f0a2239140a38e3722da01cc72192b9065a35a483186fb233a15b4720844500bd051e0338e2b0c2e38ec3178e470c5202fc03280bb1c7e128c0d880bd011645ac40481211c6a051c1a3836d1161051e05d8e3f00ce38ac04581b1021a02f48ad85111c8a01948b587b90e7a1d647b7836702be38bc1c6817d23a1048605d8e3f00ce38ac04581b1021a02f48ad85111c8a01948b587b90e7a1d64910834923c605f47b7838d23a238ba05fc0bb1c7e391c25180671c5606c40458065017a0434018802f05fe052c71b81c5047e4bbc39e916b01ca38d43ac88090692058c2b984e708da390432f869a8177099c6b481210c2e02fc17f80671c5602f4018802300520a7c719830b060a38ec71c8147017606b40d88e2f1c5a12ac1ce8123255a1e2471a8e3703f6094411b91310e4e105403d414780ce38ac0a381210c2e019405e8e4303721b94313862d0d9e391c0918e2d01161d0a14fc6350241099e221801b0105051e0908e43093a18b472341219c8600c4255841b0846019c71581b9028e35a409080c5036238b421d8e3d1afa1cc43f384bb08de241c23a4233807e06e43e284bb1c8211bc4834121806212ac2108067028e35a40dc850f1c5604340a2812121421274396836f1c8d051e01884ab0999048601884ab0836108c210850f00ce38ac05e810d028a450c850800124c502fe2558e43006202fc20d8617083202f40dc85211c8a03e46b48233028e10dc71b87552142048488c872d1c6601dc002823a846700c405f84190a42391405e81470eaa428488c84370e5a06cc14f8e32817f099c850872d060e35a405f8e33024238dc72181b3838a35f493f8e3c824300bc09082c1036502fe1838d6904ce428439687552232108c05e829f046638dc05f8120860f099c3ab87e700fe10f42208e2f1c8639143a38e37024212fc8444233887608cc721429f84a21f7c002823484cf019c715829f1c760c1c06281ad036204847178e2d1c6e01fc0918d6904ce38cc1288369028f019c715810d0a1e051a1b4c0bd0062108430b86370472391c8c8878084cf0b34133430780ce38ac0868142853f019c715810d036a050a090c0671c56)) (q (ReplayFast.packedGroup 6 0x35a415d82531c720e841cd8e2f1c7606bc38e839483534bfc88381578c8e4b9a096c78f0cbe0e5207cc42d25e101fe72186b71c8e01fc719861b1c7e01c402480f9023f12ac8db40f983721adc723807f1c66186c71f861701f24a44720800d1ad238d40838e3d077a40b2083c4a108664d9a07cc42300fe38cc07c86b71c8e0aec21f843b1c7a12ac0248071236e38d40068d69007e390c0dc8e4500fe38cc24e8107012e039c161884f00ed041e72180490762170c2e3811e81f301fc7198617001a35a402486b705ca391c72182bb0c3638fc03880f9084610fc21d8e451c7a00fc25591b701ce38d4083809707620e7c2e38e2e81f3012425580f8820f38d471d800d1ad2108c72181b9093a213c497848f1c720e8471740f980e2039c016841a80ff185c02482c111d61ae403f924d1c2501fe97f92930a2d01ce87d824080bf14d4715401584fe0b72006c0731c8e003471f84430436007c041400d80e6391c02f8e372642390c0dc807f1c5e005471581ad00ca126c0068e45089644a48578e3d1c62109407c915322a204b414f40f9811a232471a82491255003624d81ad08561444083800d243d01ce02f8e372642390c0dc807f1c5e005471581ad00ca127407c8e3f00e639149b785111f1d01ce71f8e4300e638cc92e8266820f10ac0ab40f9888603e202fc107010a4994721807f1c5e110c71f822b00be390200ace4303aa01fc7178015035638b429a85371c7e08ac72084a7039a16344898464802b075403f8e2f0092005471b9265020e4e9c0d481d71c8e149425385351c8a017c9c8907f1c6106a603f8e2f1c8208ac0d48e3e83af12a416293a483ab008c73441a9802a38dc08393a8802b0054077ce3f00d3008c024853502a1005600a91f31c790056011917d075e109403f8e2f09364c840dc8e450b8e01a471c8397002a075c7198773049e1e6a034c06900fe38bc011804902a2053c88b850f05fe38ec20383930f9e45443b887b722a607544d4808b02fa4e8200ad32100fe38bc722822b1c820ebc212849b00d206e41cb82b502ae38ac0778e3104aa0054723862f25864c149d8910f1c69055e0d68511035103be011806b012e013c1018035079601fc7178049266a03bc71d85130c024bbc0ab81af0c5e264471a42b580fe38bc1cb833305aa0ad412a8e31057f013c04142b587562c8a14fc49b084a470a039c44b00fe38bc1158e41093601cc042844701060a7c71b80d101a638f400e801f0fa245441588425048220243f1928b0c2e23f2133ce3f04ce38cc3f282fa84cf112c133879922a20a7e24d8085088e020c0688e3d003a10941d782410c2e1022133c07f1c5e21043bb838d072e38ec71c8315241106ce71f80d31c6606cc71884af1c8e3bcc6b48015010906ce3f28ea48313116c1bf4149809212ac0a482c102c623aa0a4c4ab1c6e0624210850f0a6a4ddc71581b30e4e1d340a4421383720b3416382cf1c7638d472381b5011a25ca0a4c24304820bfc1668149036a38ea0c4c1891c8a10dc0dc8033075a0ef41e28e3d1c82126498290171c6a1f847234189887e4ac2079d3b101e60bfc03180230092062471b82131c720e444a893ab1c8e390c11c885b093612647228e3f1c82190429092e884730964718862f25fd084e0c48e3702be390a0c4c2b504be02349d880f305fe01bc031802300920b541098257031238c49da8203092e08e415f807704ce38f402e829e857f125c0378023006e00fc71e829fa1ca49fc720849f1c7d08e61c9872704721ecc1a389a884cf108c21484351c7e391431a92b08473008c02487270e5a1ecc3b891e303a24e8c7164213a7620bfc71b81c50046012411c8e3b0726099c109829f06360c74715939b1b364c0a14fce370472062471d42679c7638d40498e2d06be0d244624239a76207140118321062a0c8c7158e39072e08e4437939a84730bfc02487270e9a050c1c08d9a84274ec417f81c500460d1c4d487b50f7245748a5939b064e38aa0c4ce371c720e5c12d81cb06c20ea44ec41638a2e4bfc718803d021238bc721806301d203449d8815f1c72096403a915d04824c149d98e35273e4ebc88f415f85fe0c6c18a831d1c56004471d4147885e03449798e3102961c9c3e48147085e03449798e3102961cc43f387270f0a390c24d926f080e39041d686b71c6e38c407480d3097611bc23385b72569052e01e80e9091e01e47178257021238da0a3c0230092143c28884b8828b09440e2915d00f5048e17f814e824338f401f843704a21f1472087310fce1c9c3a6843704a2008c25292e9248a143c71e85350a5a38ac0908145258a365448389530cd61e5a090c0c5036208cc716410d9c5606d43de40bf8946391415881c5085e02fc71a808d01d638cc92e86bc81d7391421791350a2638ec18d8e2b0a2206d490f40bf8562071405f930524ba38ca064c5e90c2902fe21786bd0f2902f6295815081774bac71640a5859e18bc47540818582020471f82410c2e18bc72393ab22023a7a040c2c106fd019e34282a6804700c405d8e3f010238b40918023092e128c24f8e471c821634236866d063d008e721802300ce38ba011c023220202ec71f807f106235a405287d30e6201ea052c0bb1c7e20c40528e4702421ad425780811c5a00c493784071c820ebc2c6846501d6) (q (ReplayFast.packedGroup 6 0x108c84b40ef80da38fc0478e41094a491206dc0eb1c6a0254721806d1c7e01c4030804901b603bc20d92c701ce106471d82cb01f903be03683b681d7390c03f806d1c7e018403c8e33055a00346b48251038a018c04689a725ea454c30b880922ba02fc71e83bd01b64a444b58e412592391a06dc00d1ad2018403c8e330846051205fc03f08664bc204dc1ad1c5d01fe721806100f238cc15681c5001a35a4128807f021a38ec0368e3f00e2127424c8e471c82025c848407f81de01b6721840100c201e471982ad001a35a412881c500923bcc0d9842d0936391c03f8e35012a0b2c073806d1c5602fc42f809a80ff01e4719800d1ad201847798e4700fe076205fc023009206c40d68e2d1c5e1ad43808191014b16140ba409b80c6443203fc0791c6607ec046849b001a35a42168061055a09440e280630046012403f915323f2458428781af046901fe24d800d1ad210b403080791c660ab41288023009206d4715807f046a1e0489887270fbe001c0a8850f24a901fe0da8e2b00c201e471982ad05fe0c0406d407980c207140068d6900fe0aa416782c71c8e38d4721849d014a38fc21680791c621dbc04d86170d31026e0068d6900c2071403f82a9059e391c1638e35059a38ec72180a51c7e10b403c8e3105aa026c24e808d02ba144c71e803f017a096c71c80eb0df6196434386ba817b00346b4842d093a071405f40a58136390c03f82c71c6a0b3c72380e500c207140068d6924fe18d471e9291020e390204dc07f059e391c0308e43058e38d404682cd1c760aa40e2800d1ad2108c03c8e31013602940b08e3e814b108c24e81c5001a35a405286170a2602f405fc0f923361cbc89c913d108102f60068d69007e38f422280bf05ed0296052811e813700346b48061038a01fc1638e35084601e471882031c86035c037802302c238fc05e809b0c664af20b0c00d1ad218d40a440bd9c7a00346b4806104b638e40e2807f059e0b1c71a82cd084601e47188e4308020ebc22680bd0a260c7438540bd801a35a403180230092185c3148835017a45441098e2a80f300f412b80790e5e44f400a415d8c26144c32c812d867e0bda04dc06f001a35a4011825704b638c471c82030a260c7495e407f9c8601840068d69013638fc24d807f0c2e18bc72382b1014a047c12b8e310ede1a6208fc1c5001a35a407c8037000e00fc01e88351c7a38c43e88613040644f48c68228814b00346b487270f921a5a03fc09b1c7e018416a800d1ad201249798e31007a095c07c872f227a4e5475288ea802b0aac00a40619c6e018403f8e330582026e31a818880ff390c71b806100e201240ae807f093a12647238e41058a025c073407f9c6e06fc71b807f023e38d41598e43037200346b48063014a02348a9916109620bfc0ae806100e2008c024809b1c82025c07382c3018b38ec185919e813738dc03f811f1c6a0acc72181b9001a35a4031809b014b057408f8e3503f600346b480a504a638e471b806100e201fc02480c50b520b0c1cd80e70d6e0bbc04b8e4704fa390432f878e8137197c046809a823f38dc03080710092047a052ce3700c201c4024811f014a38e47218e3700c201c403f80491c6a25248b0812d02c212ac07341619c6a025c46f81611c8104b671a808d037200346b48063058a0b0c7238e3b0b5225ca052ce431c6e0184038807f001a35a402480a51c6204b471a894922621c9c0ae81a91c82025c07382c50586391c71d849d125d06a60528e31025a38d471b807f129244c4393815d1c860184038800d1ad201242278499125e38ec16180e711be0586313862d0cfa391c32f88e282bb38dc2558060825b390c71b806100e200346b48049236e0e642528e3d1c8200fc21987c4814b390c71b806100e201fc0068d690092029439391311db6263471a8e47095a46da052c00d1ad206e48c3406180c238fc03f800d1ad2012472181b9085a126c0968e41233a45443f180a51c6a02548d78e330d6e12ec7239051057606ac1cc824d1c61029671f807f001a35a4721812d1c8246743e89119093607340528e33056612c44a481a90e3a0bfc1298e2b01b7058471c40a5839a097c71f807f001a35a4721812d1c8246743e587d500c2012403780db0582235405291af0cfa4a9c7238093056e197c22e8e2d0e3a057448e41cd84be04b47208e3f001a35a4721842d00c201240e68e3301b60b0447580a5235e19f432689451c8d073612f807f001a35a48ce87d122321f2c8aa81fb0566252438e82530d6e38e472385a906120b0c8bf41af85fe0c2c9c741a9893600346b4842d0372018c12f82b3096e094c71c839b1c7616a4185939f22c212c2096ce3f1c861ae4380800d1ad2126c0dc807f124e3a7c71e40619c7e01fc24b923b0dfe01840d486b71c8e390c0968e33249a19343238395001a35a421681b9009246748a887e3097a4afc25d85c31c7a11bc1fa84fd0b4639140f7936f1c5d04b613e8497001a35a415d81ab049a38c41478e3503f604b20d5c00d1ad206e475541a985d2018603f8497001a35a435b8e131c8e390c0dc842d03561c5446380611c6606a4718803d01f21c9c3e4919d072906ae0068d691c8610b40dc8e13092e018c0d58e33035238c412c8e3907420e6c7178e3b02be06bc9778e351e4245749cf41ab801a) (ReplayFast.packedGroup 6 0x40024077801e38dc0038009002638ac02f800d1ad200dc00281ad1c5e4b4403687270e6244c43f380771c7e3bcc9d6407780be004c71581ad1c5e4b440d88e2d000e034c06680cb001a35a4011927d00ee01e41198e3c80f301741de803503ea426411b85330c2e47ba03bc05f002638ac0d68e2f25a200340898d6880db017c0098e2b035a38bc96880e9001a35a46be807b1c7a20c421b8e3f0c323912002c00f1c6e001c0098e2b00be03a4069800d1ad2018c4069153226e1c7c3939161000a143c03d82370846101430b841f1c7d00de0098e2b00be03a40068d69011a022c0608e351c5a07f43bf400f800e00240098e2b00be03a40068d69021238bc0d688470efe38e417f839b00160234045926c8017004c715805f021238bc0d68e4301d2034c0068d6900c6203489b8727000600fc03d91ff228638f42168e450a1e10e471f40078012004c715805f01d2034c0068d6900c6094412682531c6e38c471c81090736390c71781ad001e20348a9872722a235f40058e3d000e000c89f91430462143c41a8e3f077a4812007c0131c56017c0848e2f035a02340459389006d002e02f80e901a60334065800d1ad2008c6be80771c7a10dc216861300ba391471f91ad248a0a7421c4009802638ac02f80e901a600346b480631c7606d40058e371c860024719830b1262003c7184009801638dc0048e3b00d300346b491071c6200f402f8163002638ac72181b501d2018c9778e350c664e7c8ae851c801700240068d690016095c128806d1c62080c719400b80be03a40068d69002638ac71d81b500163d6c719400b801200346b4800b007a38c4008c20300be034411f400b802638ac71d81b5001a35a4031805f01d244dc0048e3b002638ac02f80d1011a00040058e35002238c4102806d00d21c9c89880790c0238ca03cc30b046901b602f80d1001a35a4128823f1c6501a602f80e9001a01d46b440118012004c7158e3b001a35a412b80111c660c2c46040118e7e002671d80691c6600440368e3d1c86008c0468e350412023c720805f019a4a54718800905fe004c71581b501d200346b480791c6e050c8908f2480f300346b4815f1c720964436406d8022002400082ff002638ac0da805f01d200346b48e4308664c0c03b4011802638ac0da805f01d203440068d6900c620348a9872722a2390c008806d1c6e38f405f82571c6225849798e3f0c2e0a7a036c0131c5606d40068d6900c6017c074880d0e4e0bfc06980cd0196008c0088e3702161c6c71c831d00c238c49c9927f1c7d004602f800d1ad2004c71582ff02c61bb4008406985fe004c7158e3b036a017c07480d3001a35a40318f5b126209447188e371c86003e01b880d22a644fc39391610006003c6be8077047638f42168617248a38fa01bc05f1c86004c71580e9001a35a404680091c6a050c1cc90a11c7a1cb46be4013802601b4719401380d20bfc01b87b300be004c0848e2f001a35a40b1832106364ec471d8e39072201e41a38367057a18bc7234079801a35a402f8013021238bc03483211c7603cc71a831b1c720e440b1823d225e4b741738e31273a2762034c01303aa017c0068d6900da38cc0b186eb00d101b60ea80c5006e1f240098e4303aa143c0068d69085a102c0df4069806e1f2402f80131c86075428780d1001a35a40b191070c2e38c44a3916d0a6207d471f8863259d00de0ea80370a4a391201bc1d500be00346b48013006e38cc0b186eb0e4e390c07480cd0196008c21b814b1afa38c471e806184064af201bc7fb0e4e017c00981091c5e390c0ea850f01d200346b48061049a094c7188e3900d2391421b85c7091e35f42a880371c7a138c1cc86131c6a46b41598e3f0936145418685a880d314940ea406180be390c0ea80e9001a35a48ff8e450a5238fc216807a8027075406281d50a1e01a439387c900da38dc0308e33055a00346b482512262008c0248e430936101c0098123046901b600691491ad101a60068d691c6e0184719825103aa017c07485251c8a10bc03d40619c6e075402f80e9019600346b480230092053c377831b1c72096c0308727273501860348e3f1c6e0124011814f03aa1bbc03086291e7101863d980490046053c18d8e39064238ec02f80d125e638c49cc800d1ad200f412d82af05fe017c0a3807d1c8e03049d880bd25a238ba02fc06d1c7e12ac0368e3f001a35a403080791c66094403f80eb1c5606d471d804900e24b1c71a805f01b61c9c898911102822782075c05f03a9036e02f8e4300da38fc0068d6900c201e47198251038a02fc03d8e3d08460ef420c405f9c8601b471f8071001a35a403080791c6609440e2804900be38ec9638e3501b6185c4a491310e4e03ac29488f481d701240368e3f00e2036c208807f1c5606c471680930a5a14849db80e681b7390c0368e3f001a35a403080791c6609440e285211c8a10dc03d92450241031629a8e3e80bf01fc0368e3f036a017a03fce4300fe01b471f807100c201e471982ad001a35a412881c5004601240758e3501b638f401f8433017e466c393808f001644c47208235094a0bfc96380c481b703ac71a80951c8601fc0368e3f00e2018403c8e33055a00346b48251038a018c02483bd01b6454c0478e41094a4b1c0738e3b059603bc30b80fd0606)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1314871834e80c3018416682548693133c94c4327824a0a6a191c363069d0c8635684e6863f4c2c2c8431d89921c820e2c5ef038908d691a823486370d0c6b8430d88c24a0a184c6e91cc90c1e49e90e886071b4c77a4301866a3d12173c67f0d410b762fd882a853f038414f42d182723d82167c69121d90b2e344848a858f0ba496b42c58cfe406a160c555131506663458f6a81b7066406d40eb831e03aa15cc67f1ca50ade016922c856b01ac90a42b18d16434a157c67f20b10aae345913a81131a1c6dc406580ca022214fc37b1f150a7633f86a2836706cc782428da06e40e2133c3bd078e142a033c58d00cd096602c90f2814b070c08d819501490956365832e807b00f468a842f0856109c70a403d807a095421a84311c39095682684371c2100f601e904e8477399c81e41d78bb615040eb42398d16495a11acdcd01d908ce2c590b48457176c2f1871284371b6c99e42178d4a16720ebc1d7217d084e11e820e84131ba476b83811a1507f62cf87f683eb13148778579024e40020f7c5db0c4107661ed8d9d03af4c5c3f7403d807a41720eac4d11cea47f20e8c6eb0a7107362dc80e6838b1ab493c867d0d0a1cca0dfc6e9215906e699f86ce836f17bc2f9827a836706cc2a38a60836729142a08a46836321c47b68a64835f14e408c8edc835b05b43ee4073865a0cbc16680728293052412282cd21d5055e391815683570fe437c83c083530d0c17a4191971a1c445cc418988aa23bc330417d86f201d2064c6810191058e178883c8013002436692d482c314f46ce415f9f2e3ef41858f0c82bb149498341578bb61b64363414b8b7e25620a4c62f258504fe1d283a323ce1c2a08fc11f027e2d120a3c3c90831051600e802f0275050e166922282830344912413f969e047c1ea8b38824704d4098829a8243016c908411f88062d3a08ec101016d044e24a859708da1232086c69f0b39042683d844c820f016402a81a4820b04746c040fda67a208431040f98d163c22079c289044a0052077c11b02e903ae08d81b702e9036e08080530165031e1188e7c818b0f2420e40c389be137483c40c18d3e499a05fc6831b6102f637286df0cb102ee231922881371a2c440408f805e006c114408d851a17fa045c68504da0a92040c68920d501b609a806c80ff1a7c385407d87de0eea03dd2e3252501e63878ca480ef0bd44cb8223029a00d203ad293067a4a5c1d1832b00b24c02036c22305f501a65438a6880c7018c5458a6d0a7a29e2033c1c31fad018e0318a7114c9018e2a5886680c31b2c196405f81c20902024c2e9074500f668a84331c3d00de28182fa80470f9c73640158d1e1852009c5411b3900462b78506801f006c0988f4a801b1a14136867a801704e473a82fa8013118c91b4007844604e417d40058582441c97f815705dd000e2cb84948003000c17f80051c66004c715800100be001c8838e31042e1cea003c00d00120042001c00d0012017c08580051c6600040098e2b00be0334065800d1ad2008c0b180031c6a085c15b8e311c8e080c31f80068007003c71d80051c66000c0098e2b001a35a4004805f01d2008c0248209001638b48c7803d1c6244d417b400f80be390c0028e330006004c715800d1ad2000406380c301d20af44c98e4700ea1c9c6cc8f1080170d5497592ab02f616647f1400585720002001c0011d920004063800d1ad2000c71d82af057a38dc7218e4700d2057c11c8e3880070004063800d1ad2001418a80030e9638e2004c00100be04249908e368003004c02f80e9001a35a40008009002a4b4424e800b1c8e38cc08681d88013003c71b800d1ad209440048e32802b003400780118216017a004c00f1c6e00040068d69001220ca007c001275606fa005cd731c7e00346b4849d1c8e19040a440098406017c068824112c218bc83e8e3e8007017c068820304821bb406680cb001a35a401183151c724af412d8e3d010238da000c05f019a032c0068d69004600240008e330006001418a83231c72096c12c8e371c62080c003c061010238f2002c0131c56017c07480d1001a35a411f8245221238c412b8e37021218d47218e2f1c7e04fc41c4003802638ac001809b000601b4397913d0e4e1f240098e2b036238b400480011c6600140058e37000e0c8c0078e3f002238c400a8e3504120d5495580671161005602f80e90029004602f92d101a2033406580230406018471e8105053d003e02f92d1002638ac0d88e2d001a35a40a4927d0c85001e02f800300da1c9c3c280131c5606c47168009000238cc002800b1c6e03a4068800d1ad2008c024800f1c6a001c8848e30801f4bac0f092ac800f07e48ba4003801200047198005002638ac02f80e9001a35a40319137000600f489f8e3105fe0042002c02300920234047808b1c6a3904716820906aa4aac458817b0d0a161c38040018012004c715805f01d203440068d690046012400380051c6207dc00087270e5a1e148988771046a0bfc1828e39001e38dc8ba8e35006e0e341ce8e2f035a0744429817d011602ea01bc00d1ad201240028e3103ee017c07480d10012001c0008727226208d417f8785001e38dc8ba8e35046e004c7158037255a3aec0d88e2c800b001c02f80e9001e38dc03b838d0e560006003805f01d200346b4807500da) (ReplayFast.packedGroup 6 0x97c164838b0b52139c40788170f4e1fc41a687650d8a14ec27444e79be2176427386748b5330e461f858d9dd6205c3f883190b1314ec3b2450f8c96005c61e8c8119c2131449f8cf10a1e33cc22a85df0b1243ac0e485770e22200c67488290b62199c1308b9b0d1635e22c4c6931cbd143e6788c8119c207e4982850f0db233642d785358e2233a2287c6df00fe0724262850f098a1d9419f853b065e04f42928cd90a321fd43f588bb09d507e691481f90589143e1b08c3d17ee0e2c17882c9097e1764162434b869632ec6628c33196e32fc262850f18ee153429a86a50f5e14742ce836119862fb42ee86d7249e158e2ee882f0f56162429b45358a9a131465f8cc51982176c3698535198620bc41d87190a6e1eac3f888490d26158c3858361249e162632f834c8ac71b9c65c854112461bd4093855186660bda2a6c93305e20f1c5f64537905e1c64413880f0cc64c2412f826104220b1c5c94535998a33043698cbf0bb6131433f810d17da23a456391cb0e1a32f2287c70f198912fe417924f0f56113c1a6825f24510d2e25f834b149a196437286a50f5e16741bd850f0a6a33946648ce71e462fcc2ee82f10dae1c349aa8cdf098616bc66a45358d4a167429a8cd119a62fbc22a85dd05e21b5c92784c9198e16bc29945358a6e14d22a4c2f10dae20ba29bc6a51f4e1c3467685af1a320d444888b9d042a2cea287c67f0bde0ae49a0907b0a1e119229acfa719f514ce3868cca8a63176c17886db26a9143e0198e4886970d2c673870f18f90d2e98c850f0a6213141ed8533190e32146ef85490b5e153207dc5dd08aa13141ed80fb1b3a26843f7834b1b0d14ce7d3870f19f5143e287853199a61c3c63c450f8a1e147637285ef09ce0ae2287d31907b6143c6438c8303ae31ec38685af18fd1456364807e8a1f0f6c388870f19de33e42d78eeb102e1fc40d98318897f30f461a8c3918860f6c262850f1882115425f90e08a1f30d426284bf06321fa486e870d187616bc61b81d7187e1f6c15c44e788821b3a1e3c0170dd20f1a266c02f1dc112fe61a906f0a8216bc61b418b813e062a25eccf509771c3467444b98e1a30ea25bcdf105e239da254c6d90bb647d21f3ccd31c4a33d21b2c0170c79098e2cb91d880cf019c33a41f98bea3cba0f9d18b034d028634481f28087010c14181f9014245bc1314311802e04d482a430f82320542123d05b02a108b62148ffc82bf057c1238f071e1d04ae11282a681bb1a3483540cd8b26236a059d23301d901c6178822d06ca0c42037c13b05f500966d7830b1c1d005e43580170cae22640958025066636fc19c8872804f10a47c84017802e158c0134041a51a066c7674027861e005e43d80250082005c44c833910d5005e17f833300e201bc01380171142020432883f9111e21fc1eb864b120a396c7fc4041804a0ccc0958dbf10e50096012804080d70e6c3d74025897212dc44c870d11161934035849d0b5612a444286d50ca61bd442588110fd61ffc44380b312d2233c4b692a30422009479f88ec804b04ac01282c706a2477c8c240b3895242fc1e880b30952223c6ce887e81670b2c227905e80d7193425b88990e1a222c25c812b01ba0334038806b03ca194c059853b089a0f44254859b07ce16ac41b84bb12f625e44ba894d0e023bac345867f101e23c485a897f10464cb448c44bb896e2264386888b097212a42cd8893111e21fc44387011dd619fc407889521ba40ba254c8850a82220a059c4b711321c34059888b02560794066807100d612a48e9844c8953194c4458017004e11141fe84a920d502ce09584b711321c3444581e50c9a12e406e80cd00e201ac00b80250b36157c329844d0b560f441f380b309761c04345867f0d7223c411482751cf512ee00b812b096e2264386888b03ca033405986d50dea212c40887ff097625544c28701205e19fc4d144bb82563bac30288dd042208540cc88f6897312dc44c870d0b5e222a25bc657008112ce409876289531a2425444b18b2648ca257c595135512a63298fcc825712a409544ad826e0bda254c90d0cae21e4439886b066a0102252d1ed06ad128e1ed81d68457178411544a18a8242fa24fc2571bc912762cd86068937168c286449781a602d2247c15b179e08c422a8f52871f1b9c1c785388297052c8f0926689170e0403f447592ce2eec2a08bae88c335641308c6488bb024c481445b8f260a1a0cfc19f01da05ea223c54d194614fc64d44418b1210fe25390ba887b3d8c21b40fb88aa37aa078c0f101f639ca21cd0630a1510de7b89344866f10dc19b8ca306722c9a19bc337066a2d6a21bcb0b18260cec5f34435a02e253a218c4c9192510be367842b89be137401a43278d9a0c9a213c5410a962d5a20ac1bd0bad104664585d6881b121c940440b862a253a204d3970661091e1828246880f2c043868b068807284450e854114250fbe7898a5287970e8c8fd83aa878f0de419e813e811b0b5c10a808c878b0f6c6d68df0831313240ad81888773051c32243b78a8613243fc43b582b63d321d8c15b06450ebe1918f4306010ea60e18176872b1c4463543938e222a2a1c8c71119bd0e3e1de85bd08350dfe3878c2e81330264249436f80324cba1b6c5df0c410da61b1825486cf1b340a6812486bf40b47b1425582b6)) (q (ReplayFast.packedGroup 6 0x4fa061c017018503ce00b80f280ef005c03b4105802e041214dc017053519b600b8baa8247005c091466b802e43420a5c0170295198600b92bc8cbf005c94a465b802e3cca310c01726c90a2600b8288860f005c18342e1802e0b8230cc01723c1178e00b91fa8b8f005c4ac45c3802e3cb22ddc01720e5160600b8f8c8a67005c64b4531802e32b2288c0171d950ade00b82b68a1f005c8cc41e3802e078a25cc0172509077600b81dc8723005c86742dd802e41e2073c01701cd00d600b80348517005c831420d8d260d8493342098b0e48a204cca2f149a004c0c8809901020fd42d78a470dbe16c4793900d028e192c04085ab041a0cfc104420d848a055452183db141a276c527833504623fb478c8ff90df614447ff41cd903a188204cc6df1e4e167c52681cd0a7624f404c4191832228ba0e6c59f021e48cc16e41918e1e294a09ec5f51ee904b61b288b68133005c4b84013825a16d40968013041a026463c850f0259026609685b5025a02642c98a4d027a004c0c883910a6604b409e8013149a02642c98597032212e41c84191802e1bfc36f85b90d3e36cc03f85bb0b02160c9148d79263d026609685b5149a04f40968013032216ac1c881cd0c9614cc29e84c30d121c446428b23190617746ef83d1059e2e3413082151e7e203c40c88230f26199c145844f01310736096813d002629340c885ab039a0e4225cc53d09861c4425c8c76872331fc67685310c9633ac59b8589072114c632585308323293409e812d002616ac05f864b0a620644299c71118f5064694681910e2231dc5918c8302c235dc79f453199ae32f44af8ceb09863bac298881717ea1fc43b2853b1b39143e2d5850e898f130c231c53d1c3108362d584c6839b1c4463b8c7b190a232c7cc401380261a24876812c817f005c344869f1b66073405d85bb1af102ee344869f08c602ec05f820d0d9212f6164807e802704b40098cd30b5614ca009c12d0b6a178c30c85c7027a229c25e8013198a33747cc8cfa80271c3465e895f19ae33b40eb84c300261b542ee85c30fd20bc438c46198c32171c1fa812d0d3e19fc2da85ab114e159c25e86430cb619843868cc507ce2e7c32f8ad08cc332f44af8acb1732197e04f8ea88cb702dc08186ba8c871a7c1a8463d9ca617bc84b86448c3304b42da812d0b8e18dc2d5813d114e18f4321834b0cb6337467d861917f6130c2ee87f105e21b7441d465b8e1a257c66b8ced17ea3bb426185dd05e22682321c12d0c831664946463d8b5612f231bc5992465073600b80e501a6038c0e64619998a33740b08cee8bc716ac09645c7825a16ac29b4535862e4b02263c5691d6912e670c8c8487230b3c5cc434f9362402a09ec12d027a05f62cb9218827b04f40be812d0b7230d461e83f518660f6c00b86df1626245c1a19081078e04fc8fb864b17ba0df41768c3f046232b49a68fe5022e3fb412d8ddc82fb04b461685ab0c3104f60968c430b5612e2096ca45144204f42f1817d02590d061a083790ffa16720bec6df068629341a78379009205f21a7c01706861b7c228813f06c229243258a4f098a176c1c8815b069e28321c8c68920ee26fa1a7c2f10db60d3a096ca450b8e14d42f18637098e0e44517863d02b613147d6812c8c7b1c4456544c78c960e4426284c70c7a320c5f18ab70bb61b6c474463d8c7a1c44675463d898a176c320815b0c7a0bc436d8323a3ea0c8a320ca9b15560bc436d9195060118fe0ad83ae87230e4463e463d8e222fd231bcc2d0c331c4461d45e38a6a17862bb8a528bab081416245c7a43a04f22e1cceb042e2fd22dbc7090d7516a617486891d7d15de3868a4a8ac7177c487454d84f6489c164870a8a6f14dc643871119dd14de387870d18fd14d6040813c869f20bc3d5834e8a3323e41a7445b88b64c22263c535190104b63b2886102590d2e374817c827b005c1a586df027a170c2638cc3197624cc6198cb7197e14642ea8bec8a3313142bb854d0bba146436d85370d2643ac1b08562898f291400b834b027a170c78d86df07ea171c2d485b71272131c2eac34106f204fa263c0170b5216dc67285dd0dbe2cd449c83db17e6192c671853104623bac26084c3101e4a1c66a881b1ff616f40a5862101a2197c2638fd88b6f0f6c7d38b3b0b6e2fe41a090f506f214ec0248911042a2e722dbc4c50a6216da2e3cce1187a33cc26284551b8a177c28c8e5f0baa2fda28cc5df0a31170e36f858d8d3e19fc03f81f906a212fa09ec13d1485162679f821505ae116e22d88188aef192c66044e7802e16c46bc44bf85920834220931e827b0d2c2738cc9199a04f46688c79097e15dc3258cce8aef005c2ee8455126a2ccc2bb87111002200c6658813105216c42d98f3f2612199c5ca821104be1a2c0f182a08a330bc436d924e827b30d463c8cc90dbe147403f8ccf039207e41649305071604f425fc4c90b1104f62ed86df00fe0d8425f86bf0eca0cfc29d832f027a149466385190fea20447f792a2897f12fc36c8589998e16bc287c7111995139e1a5850f09ce16a42c685890c96338a2c4c4e70b52163467285890986335463e85af072116261ed853117e6162470c458d87b63e9c2c685b78c9633da2c6c4c50a6216345fc45a998723e9c62044e787b61b7c34f867f0a3a01fc1b081c903f2) (q (ReplayFast.packedGroup 6 0x3f206fc68501bd1dee3c48a948c4303d48c14473836a1dea079c47301e50d6e1ad86208b7716ec17a42d9826e0b62430ca250a82289a3bec7770efa119a42fc3c110b7016c1fe476f8dca1dba42cc0071f9120fe1f5885d05f613ec288476d907e1db22a3c5471469214e26182f11f5d1dbe14d876e909f4c3426b866c908f14ec2eb806290871b941ac8ee50e1510c62188c90907f0fac1f0872f05163b0a30cd2670b7a186241ecdbb0d9d20ee8778d349073380c54248378dca10ba41ac2210d351f5e09b8943266e089c3eb48338abe07f434c483185324aa2415c7370d9d1ace0f386b2904f28542a58a10903b209c40e8c06904f152c2a28c0490431bc4137c70f1f45059e1ac835702ce09bc073481d8a823032053c223014e0a9a406c1e3051e47520e1c0cf03b6070c04d41e18b7a052c06781e10a61202677b912b037a46c23fec09f02b639820c1cc89193105fe75c817f03063cf23fdc5df08aa1d1a3adcdc30eb51fe6102869a8d431c2435047df8da61f7a3fbc4c50e4101be0198031003e08a403747f5988e316c8178c608fcf0c4417d47e586220bda3f1c2f505ee023c9bf47e18e1e4d7a3a3c2f10e8d1f7e36a86d718211f6e3868d5c8fb30ba433747d784420a2a3eac3f307ca00d23e9c5a3026e457c4a1850709aa0b723e8c77723651f3e34891e88f971c3c4ec47c98e1a306a3e2c4db05b91f0e28480170b3615ba3cdc60d0f35069e893833080974bb402581a68f7b1c3c3868b8e8d5f49ac8f286af08c91d4e37483811d9a4c143a947bba06a04ea3dcc2e123ad1ede02a8059034d1ed654c8b1102b62ca2355d2f306610e1e1c386ab129d1e4614585048d1f046c85b412b8d1e04aa3acc5eb0bda1cba213c4270eb10a1e14387910fdd1ece2ef81888f3b31342a28c4e8f3713cc367479785ba17ac2c047958bd60d7a3c7d0cb2069148e2918a728f17272c52d809f14011e26534854114e91e1e8658f1c8f0b00cc00f82288f034c1497982a08eff35046ab92a11a551df6253877789a216542c8c31f023616423b9d2e70e9b1d34197477181a6421a3b7c28b0d9d1dae0f081a08ecb1344367475d8e1a2c723adcd011a451d665a4854516991d5600e87548eaf023c270475584460bec02982aa856f007c15b475386621d4689383588e9b0c5c0a8811905ed1cbe09c872e8e970c440d34743a666141a081c10301cd1cfe08d8178887b4e040a2814d08791cbe09980348a47150453344d98702148a24dc119065d0d2683090ac868313643364307823604ea096c06d123605a409640998aa60d22046c21508b5004e04c808d06820264046830700250a0617882610e7d045e33f91e880271cbc04684510936026436f80130686420409f849106fa4d343a491130e8616e40ea83910a62045c08e89f5050229344ed8dcf042a1f5c12d8f948e870264009808d0686420424d856108a21b7c09f837d21fa1d2c3a187008e971ae41d590a30b811d26919874389fe0bda397c08d0132004c345928d05d20d0c8408ecf09fe210c17e810106a20874151869f244d126e009808d01320d0c256443996620cc2046c4390132004c248872f0ac2192c24d89bf13ea28bc5268a4f148602344ed472f80264a342cd8439887228ba25fc69f0cfe12fc03f471b8e361eba396c07f03920e2c395c2c903f11b1e2cd928c80cf1a7c33f80c100fe1b2403383588d2b0bb435d4577899223a204cca5303221a5404c44bb90464cb204cc0990aed11f61308f5e813312ec04c8a21002606442cd85af010248cc23e85ab149111f6946834b26261d0c39586c7159232e466d815b265a1cbc22a84c108f91b1e17884c90e5a056c52885dd04c21b1a396cac70e5a2b3a3a3c26112491cae3958bf117da2fe43a2c15b09921cba3a1caa3172e2e4c5ce8b7502b6132483485dd0a92200204cc01301320642396d067265912ee0c884bb187a1cb417880130b3616bc0409233251a336465f8cf31736098404c8acd0e7e16ac670473f88aa13240ad8d8f0af902662cd928d010216ac0f281370132068426a81f28e6308e4398473d8956051a39dc05d05151cc62d180b28e5f23bc99646c791c21b1a25fc4bf03f11cb649f83c717ed1cae45283c715551c9e40788230cc51c8e267866c8e43056c834471f8dca0a6c367471d84c24a3a38dc1c91dce0e2a38bc50b05f613542698223043a00d238ac5bd01cd1ace35980e68e270de46f4861883e716cc0bd41a583e6069235fc5bf02f502668d0933725fa16ac06880cf01a6026224dc1371286126c241805d11511af635687408d4737d43be4699826e3efa244c24706610ee636683b88133168c3808efb013207748c981a08133168c283850b0ba649d40d0848900ae4bdc0bd40138026026418386988d4316cc33891d70b8d1a6e0a282fa8d33004c34a80988d2f05d4077808f05f51a561ba87af0cb119be1ba835b1dbe19bc0a5c5bd029519be1ba835b074e3b7c33781db24be171c385466f86ea0d6c1d38edf03b6171c3378f890d920b9c9ab46718b620e42337c3751dd1040e0f385d68133026452240b7820602da046c5db013e023204cca2f013210e63888a4a802f005c21c445d802e117221ec017087910be00b842e8857005c2154327802e0c9a21bc017086d096600b82588797005c1e5413f802e) (ReplayFast.packedGroup 6 0x1417d8115068615b40d9806b11b60bb40029293019a1a6c13c86870c8e1adc1cd841f081a182446983d104860ccc093805b240e1eec06e90ed0da20a0c52986f510961fac277870d14c90a0e487850f05060ede4f489d713c227ac4f289d513c6177c17883b686e30dc458285df16050a0e14184868a1f375c7e8842d1f9d121e501823113dd107e30a86c90e150a0e20f824d1af60a0c6f9441f9f423a1c1418fde80d704541a180cd0cb2004c03583a7083e0fd434487010d76121c353810b0e25107e1a1856d007a18c439e406b822a0d0c035865886e32c1c57f8af515e62bf43ef8852856339ec4db428780b60fea08ac00505e90336002869b058e0664066810105ea0e749468351244e0bec1ac811b02290336002869b05620dd48c24005857e0012037c64725c100161b8850f000a1a1c344806f07ea48342c94005850e1aec42a92e106e2107c28780cd0cb2184c01e8087000a23b40ef85e091db1aec970803d0bc2079c2e34855850e1aec1b8850f0c8e18b498e808f00de138487680130c570fd401e441f8a1e107c34387e2883f0dc428780cd03660a1c1d186bb0c564a5c481825b0d521a944ed841f0cb2184c01e462b80b20514114860b0e0a1eea066c3430199143e1b882250446143c32c83510c5618b49088593807a004a287ceb506e3001414ac5d30ad10a1e00282ed0d721742066c6510fc5001600283a706ea033201cc03901c60ab448640e3a68e40c2066c005074e0a1c49483430ada06cc89a838d019a006c00f805d00aa089c009803d212e106424680e302e623e2066c28712520d0c2b681b3000a0e9c89a8295071a21141b88081017223e40e0817302ee03340474371850e24a41a1856d000a0a5442283710cb21a1c35d92e106e700f42f04371908a15b4323892b002602c405c803d0c5a1a5214ac3a7044a087432c822f06e20e9c1b98223043a0d44353862b0c4a4c74287885520ca042c14a835c845f004c86488ed007a18b41a8400592520d0c2b681b3050e4a5c17482ed0736455c17280050d7208bc3808357123a02042c993071d8e3c6c09789cf137226ec4db89c1202a271a48ec56d036624cc00d801f00ba089c009803d123a1062499c8450ada24ac498c5e1125f4abc01e492b908a15b40d986470026023c01e8631028e24760718173123924a614382f6923b04bc9ba4287824e0bcc02c93151d9e04ec3f18031106a0b5410888450ca2191c2b6841d007a29445238a4513ea294c1438a20923317740c449139226379248bc05921321b3c12c85eb04510a1e143892292273ffc2199006908b184c422425ba042096c12782531bf9096e6f2825b1fd5243e6f29005085a401a486c0f504a2458a01dc03b1b05241e5358a8f1502244452e490595e234c463a82551aa9211642283fa9207441c88483a291fb00c400f813a907b049c41e48f9825e3bbc4df89c307aa270247bc0d101c207aa42ac93d085d0b6e07a82ad05b61e648ae916110a91d3620c803c8ddb1bb419583770dda1d3247ac62d007923c61e4909b028d23be6e98dd5084a37423d6c7ad261123b61fa9083090e03fa116c253007700ec219842d1ff100ee1169002807300ec01c800091d737dc2128df8918f10cc2148f3485fb016c02e82fc9083389c6fe88411c51021e19e893d010d08ee11d88c71e3e3812471c50105ed150e545854314f11f46385837d06ea1f42470c8b3057e0bf23e8d09709561f442e048df91660afc17d4773a5260ddc3b948dd8be217cc46ac72f05ed233e5a3845516c522de45b903a913f0f646d6889e919709845db48c995da31c461382551aa1231e77184251c01158e95084c30dba0bc42b148c58956106418685c091830bd417b8059210918ee31d832e8d6716c42eb8415073a1aca45dc6e50b6204fc2f185d6916f381c214903e916318a484944958bb60f121f6d0950595087e6c9892107da1684346915f092a015400b821f0162034c23690c28dab1b4c36a8ca0915332341ed8c94914b11c423b8eae9133442c2eb489585ae116a449c70d17bd223e9518d5c910f1bd47fb884a91033da40f1934f01cd21ee19c834e906f248c69c48218bce20da218cc9d08611bce2ee93548d330fb4257454784d60a361ae91d501dd050643d870f02820a34378888082831c3c9a485af02821bcc1464141851a151c5179349104227cc3788699137a12742d985b10b56050404084b908d228dc5188455013e0d147504821910e0a349a485af1041222e519854b1471221e3639348910b27242a289c4910708941f480f2910328cc7d1854b0b5e28e2146c28d10f71c3c51f428d851a1c3c50548678ae23b72311c9df069e2772146c70f10f6219c36b828d0dea214440f934913b228bc3238a3d0bbe08c431184050b5e28d241ac83505ea0bdc3ee8227060d21ae343929c851b1bc4146886a90ff0674155487b8ca6219a43cc2311fe1219e43388738e1e28ea438d10925de0d5a436c5932519219e387886710d70ce44ec48678de21b5c37a884b10224c241088fc690cb2ddc8778b7890c7432c6ca478f8f1e04ea38acc6f069e31220b2c5bf0e2905560a9816502a91d6649489210eb2364a079c85d000e03ca3cac5e70f291a563448694825b24f4096471386ea1c4a3ebc8d90fad1f4e46c87d28f130d5477240fd8db6)))) (q (q (ReplayFast.packedGroup 6 0x223409b89430e76141a0d4c131026a051c47880e504ee083a05ec0bd035208dc32880bd000a06a411b824f243a0fd2127c34311c508de002856d0ade12442d188db1286043c48041a9817a001411b81a9077a483211fc5a30b4a0fd211bc3430ca2487417b813707e906a605e80050352236c11b813712860d1c283423791b602f490c83f4835302f400286ff0b4616642d2859f1e8e0fd40d4822505d20b1c873866f053e490c13d41a9800a168c05e85a507ea184c00285a3017a16941fa834b1e8e191c12181b30b3e166437f860903520bb435b92fd124e19d496f9213050617820d4c6ff0b4616642cf81b30b4a3d1c1fa86470c12090c87386bb0cde127c15783b7046d02f605e81a9049e08fc84b80050ada15bc46c81371286099c0f282cb0e2e46843db84970831093e0d480bd000a093c1a184ad0ad248ec8a6424f800a15b42b788db11b204dc4a1933703ca1c5c36586cd0f6e1c0483a841e847f192c95741a9847e02f40d4928d11b61e14906423f817a236c2c941a9817a00141c68943035206cc46d87010d721ad4344801301eb00f432c86170c6a127c489811f1f96385c82b902b131a0aec07a9188817b00142d1859f0ad2001405e86510c8e24bc11bc59f0bc104362d285a30dfe437c17a8615010e17ac3f340bd846e0bdc11b810d000a16642d18131026a066c76787850452138405e9098846f043400285990b460d0c32c8013007a189c318862d0d9e0f241a88756824b0e743d7410d85ea0bec0d48659010e00142d185990262048c009803d0c620f240e9400591be0012037c535024900de03788f7047d001608680870686001401b82f3049e08da1a3c4d300ba0b7e24883f8849f08843098227049d08de0868037010e0d0c002823705be4a340028037046e124448042df80ba19642d084f72622144211bc005021a00dc17983430cb208dc285850d0d9615bc38086b50f5e16c489a83b8846f043401b82f3000a0d0c2cd856f0a121b2c3668236855304bc4e842378f5e1a943e891351ad500de154800510ba0434043803707e60f9411b803485530434002808703ee00de01b801283ef17b422f4037800a21740868087068613d401b82fb027213ec1cc859b11b6144432c403789ea001401b850105f500de27a8005046e07dc01b928c846f124444682fb0a06236a0fbc4f5000a217408680870faa001408680870972124427a8565067a21740a98343071a196430b864524661d0c38080350d721ad41de83c10a1e18cc24f890f03ee08dc3bc91610eea1e644208e9b0f9a39ec13c8275068e0aa416482df1b4a11cc8124645800a00dc27ac645000a043417d86ed068617b432c84f51d3117b634385ed0c291bb63228033241a00f2322c10d06860014043845f0cb2217417d81390edd117e34386150bd6117a11bc98d046e0ab481944b989a6117e39782fa849f0a2c3e1410d91c20bd4002824f0cfe4a7422f82f7027204cc321810d0d4e0d9414e84b904420b144048272897319641b58e5888bf001412787492101093e12782f4883f1ad49b8424f883e1bb4353800509721914471824f0b36240417b889908bd191625c86ed120600142cd86f725321b2c36684d30dfa4a7446d86b50cb2483432246f78972107c00282f702661bb435384f50b36236c05e89168a870c146d488c70a851bb600284b9083e4a5c2c386ed08be184c480445f8d123c2422f46ed800a12e42cd88db0972107c00286ed25321b2c3b980748ddb001425c8561083e4b9c37686588d4f24f40554587a2ae459225cc4b905e9150e6c28daa897312e42b785430c26191c4984543800a124420f87850a8601741fc45438972196420f80050ade48c417b81390452150c21283aa8a871ae438084f9213218c42c944b9a102107c00286f70972426427a82f689731944114813905ed1096851908a87df24f4228439987320fba127c22107ca2352116c03b049e08b46fc8dfb084a37da20fc41f05e911de11688ee883f0014363821d00930ba43458ecf009206ec47b90a309720a8c8ef86ba87333c4c2a141ff9c2e35ec23b8e26800b237c002869f000a0e6400281ff0d360bd41a1923305d21adc1cd862b225e0bec052c0a506b107fe00281ff083e0e84277c69f0731107e17b80050cfe3afc174841e83ff001434f800503fe0e6633f86ba83ff00142778343036615b419e833324660ba435b839b0c564b741cc835902b207fc39c844f212e161c01e8a4914a62914262857d2626436a0ffc3590cb2023c0ff82b88c573964935865889df3b3c1d582f7083f051402c82290276446c08d90b525b90dc61b580cc852b425c3168738822b14d43a840cd8cee19e404b836480af08c40bf4005800a015c035c8b305f5015e002869b019a01ac02b82f505f61f7449d80eb04ea16ac47b405780d60334002869b252609e414a81a90366045419983a1083e127c02b864706e239ec88582fa80af06cc00989d31cf6040408e80b10102007c02b90a30e99107e121823f0c6a191c47b8013010218aa14ac29500d70334002869b022a01ac72882e585ca0e6c13a835680df45b499883a680d704541a1856d0366001434d929300d61a1c3238243083e0e9c35d806f0e0a13bc4ed849f893e3a246eb82511f71127e7f5849f1f4113be01e860905f6121e02d87ba883f) (ReplayFast.packedGroup 6 0x1b241e741f7a3520a920f5c23b0a8600ea0efc15b0ebd076e9b182a08383070469683d507b234320e0c3d707b233f20ddc28b0ed906be5038a5f08fe27420c2c74f220a0d620bfca9713a229e45418a2d1522297c3a28a0682cf108422640bd98422ba412a8d4c80f72324696404988aa1eb200ac8df002901061e48538802b01ec94b8049002a01041a5407b8092005405e807b0cba078208ec2f5043a1f9204ccd5d16d208c460f407b8d4e012400a81e1017901d65eb8bb5092a2e9a024c049002a02f408e9293252e01ec03a83ab02fe1bbc836822501324e0446084db2382059c039409990b202620bfc049002a01d41d180bd023a1bbc03d9297252605fc1978203030a424c2f388e70f75061608e9293017a1bbc00a804902fe4b9c197417f817a4a4c377807b1182133c04c88cd213218341144075817a04743779293009200540bf839f03be061403a809920da089442c417f823a012400a80bd074a0ddc0bf81858dde01ec94b929327021eec4608029065e4bfc2f387e30b5a0b8208ec049002a02f408e81850756079c0a5417f8aa6166c2eb4049802a02f402486e121fa05fc94b807b030f05143dd88c1237222c419740498092005405e817f25264a5c03d81af044a197424886590dde059c0c341af817a05fc03d92972526012400a86ef035e133c0999099122e24841144185927a35d4055417f8092005405e83ef023a0e8c38486950c3104ae095818482cf1eec460863a825735bc129817e823308b411d4049802a0bdc00a8119017a194487e814500921f8a08cc015017a0464174812b25264a5c03d86ef02ce06be2b888c10fc61e543dd41878ae210f20b3c6ef099e233484c92008257046408ec2ed017a0ba4353814a823300541d183ab037602f40f580cb023215c4267811d25264a5c03d86ef119a426409984ff11ba0a241b285f9251a1e1208ec01507464d3405e8015074604642b883ab03761b9c0f580cb0a420472092c70d17fd047638486bb0d0e107c46e8658823300541d183ab037607ac06583c7002a0e8c1d581bb03d6032c05e811d02320bf417b9207099e04cc336838e823302f400a83a307560474092854f269a0462092c4cf0a0a1bfc2db411984b6046208ed1dd05ed04664ed89d5049e244c1828982806f205c3b38186802b00dc90e8014821b0a2436740378232043401b8613021a00dc00a8087017a0bec4a190bd026a0fdc1448f74821b005401b8087017a236c071810c806f005401b823f07ea4c4405e82370aa604dc0438731251a047476f814a823b3d742da90fe806f005401b8343017a03d42d7857081eb133c7054037817a005416c834303fa153c043838d0cb200dc08e8edf074e076c2c98635082e18b4073816706a20b4c009911d01e904761a18659006e02f400a82d903fa153c1c6839d0b2618b435d83510dfe03b400980f505e6023c3db81a1109e43fa00ac01502330e6c05e86b724cd03c64678b72808736f47078e271af637cc6eb8dc901e2060402140258dd642a40d74015817a021c00a802501c7182c6ca8f750f8900961a18659024a009434485b7074d00e64f3862313d9009608c8015068602f409588f7038215c42a780250c1618440ff8700804b00540e082f3010e0d0c19e80bd0cb2009410e822306a2189413d402587ea18041ce838d011e047476a80250026244c01c825101c5070605e84cf0382182c6ca41c1817a133c17983430cb21bac0fb896f10b2142a095c015017a04ac30581c111b607fe2d384d71b29070600a812b0c163c5405e412b825600541798343067a02f41c686590dd60e9c0ff85710a9e070410e8375045d07061fa9109011e1e146e388f9038205d426b92fb1db907fe05e83430cb21bac00a808703fe4c44446866083ff02f4267801506861964179850b03ef1bfc98e86ba83734dcc23d4001850a35bc2148e5d000207dc0c08ec0804b37940ff8025141d00e6489803903fe0094584412b82560d0c05e81b90d021c04141c5b50b4d09ee4cd8341006906e632c86eb057217bc17381b8825702f4267812b0bd23652133c433085a409a0fbced108523b4a095c0bd023e0d0c32c411f8bde239a08cc5af017900de33f869d0d75005605e85af002a00dc3ac869b0d1a0d0c3ac8571010e0cf405e8647023e18541f183f1006a0bec26d8119071d047e36686c90bd61e5417d86a3035d00de17d811f00b600dc09d803107f5047e1a180370ae200543448659002623d435d40378922005617d8087068602f400a8571232e04e40fb885d04cd005600a80db067a477447b839d068609ec2a7869b240e00dc24f811f0256032413a8e7b15fa2c0457d84b515f1047e24f811f20923cc47ff830b161a1c34587427b810e02f4267885d027209ec14482830c1e02f4267827b10ba021c09c828924820a0e28286ff0c2909ee09c885d017a021c1a182678e46196200ac343002a15c409c885d017a133c0438266802b0e9c8968343067a02f41c6827b0a9e1a6c9038037093e0a0c02980b904fa0ab408f879500290ab670b8fff20563f2c156862085070d0c2a79207225a02f41c682830f2a1a1c30a4283893e196408f86171c2e3ffc8158fe705b509ee09c885d017a133c043834304cf19b432c88db0a0607da05ec8df0179093e79d92cd1b5d08de11f83f506de)) (q (ReplayFast.packedGroup 6 0x1b241628675094e3cbc2e0803301c209ca1b4c31f1d1a0e543888d4d184218fc6af428196c62dcc5508b5b161e2c841408b4685971a1c30a8d7f05950ad615a8c74863f2d8c5a98aa1161e0da459042b59aaa18fc6b340b798e62f846318c4b18ea08c422a809f1fd202dc74241679a42302c6978b530c7e315200bc01705ed040e04783708163194c2b640178162005c1a2801505f6040c250878502ce16ac2b5817d26d20ad497484670b22113215acdc702060d142d580630ad6059c250808f04220ccc1bd831f056a2b5c5768af115c23e6456f431f87ee0c7c365870b073a0f0c09743f78dfe0fdc763812e87ef0e8435d437b8f0a4da46e3808f0422005419984490d6e11348e3804f074e08a41be870502e6426409784c1056a2b5c5768af11c322b7a15ac7df0dea212c40882b526120c663868ae4856b185c56e4167896248cc1b7812ba5b64b741bd811391ee0e9a081c345002a46cc22284ae8163024c01580190122032c06a8451048607a4843834510de04ac434401785ee0bec19983450422005400b81670c02023c3c284e107ee040c2b580630aa6486415a8a97150629b418c83d101621a24089431986322014282c7e918e2437428245538422154c2d243f78102154c0bf4167868a005410883330fbe1804047878509c215d4081856b00c6164c90c8689056a1bd442588110fd60fdc1e880b10227044c253848c8163449402a816701610fde1fb83190c0a1c3469142b5858a48a436492e909020ad422645938422154c2c945758fbe084404085530c06260420185230ef640244308a7705e217749518261101e1e9c411871906a615d494746038fbe1bd442588110c06183c26289072612296c5468a1714021fec515461795d60d3c56a460f94d64c2453346038dea212c4088603120e29f46ff8a568c07347c9848d1c8c030d14250c65300290fde53784a114c5045e1fb8a90802f0bdc1a2801505f608441998017022e124432985a50bdb16b40bf45e182b63d4a2eac5a117a116b641c870d15124c244078823145227fc52c932d14f516962c9817e8b4334fc6358d4d1ac22ba43a28d088b271f7c37a884b0e1a20443ff83ef2612223a1f7cd051a7235646a48c6515ca056c77e411785f60bdc1a28015002e040c08b83ef097d1646069914e87d32dac6108d5f00ae2ba2081c29f25b5005e2cd8ec30abe1b2c2d885b302060dec350870a80230884113801705160fa40084553897e0d0c36485d48a8734a41ed8d0882df0e140b7453988aa3e1228ccc5d1c362f8207dcbeb191e328c6188ca7196a3e8c64d86dd01f5145699491b3095e20fc2b7426784ce07ac5054397994a199464a426784ce009c1cb823a84cf37ec13388ea8a23398c64d437791fa05141bb4497996231c46b18d2d184e125c6b28e570db60bc44a544b9897232c2287c1d30c29141e5778d4522ee354a282caed1aa245dc6a144f795be2b849508ae8897b34dc9508d4c896b346c8bb8d20882f315462e92a118d501ee65884b900f510565be8b8b15522e445cf8bb717822f241b190c102b614621f3c3d5097a13d2117c417082a395c27587ef0fd220543d38497096a08ba0e0c1c107cd13d6911807e89b735146978d1102c2357a26bcd431a5a4a846ad43b198e62bbc6a983b1185112e66388363184d095612a8d64896b0f6c1fc4497892e309a254cd0d1aca31c45768c271aa22f541408d42892f359463887f317a911fe6a28d2f0a7a357a0efcd0d18e22bb46138d5b1aa22f5404f81de88f71df4485877688e71ba49cb832c88bf26cc45e891f11fe257472a898e87270e4c1f2443d90ea21a43d1887688670514156442d89b6218a214c59924be05b41ae83cd04d610ba1fbc3f71439107e5f08c2716fa30649968c2a87ef28b417883f6882b302c6908d1b1a5e34b462a84151dfe0bc425444198b3e211a20bcb9117d632cc6478c310862329c65a86db0ff510566058d31176e1fcc62a43fb9b460f6c6c643f98c0649c42ed8d6687ef287452f8a9514f229b436d83f38bb6130c4d643f187b62f921f7c6c905890f965c88ac517d6323c6518c31194e0a0465a43e3a6a632ca153d28d0d16067415343d791fa481c20e803c87ab1d04889870a879f356c6b08d291e5238621dec4af236611142b740df807a294a045c0df00a6022a0b3c0d302cd0ede7598e9d1af63ac47568ef31d0d074e1e081d287571c0c7978674874b0e7c378870d0e1e23ec6c68f9d191a17741e243a3800221a21cfc70f1115075e378870d0e1e36347ce8c9f1152075c655438f8dd206fc8658348871b049c47d8d8d113e3e721bbc5f913390dbe2c19228868f145416243438cfe1a7c25f86bb0d9244bc1624341924620ea157d329055d0cf660b830ba2ee303a16dc79d0a82152c62c42d989a2165409b859085a71b9c2da84be858f176c0b142bb8d0641aa15cc70d15090a862af859b05410ab63ee82ad01dd0abe1b28764804f362c4ab8433004d0ab6070827523a90a961f0872e850f23f414342a1882a07a42eb41bb827206ea142c1390f2109ee44b8eeb15250956638826117a908be1178c4a84a70f2484d8fa4849f069405a80cf02f508fe1ac8357032a19a4380423795262ecc1308c50845f323c6018ba90fe6344a116c5db0c3e4a7c2ff41ff9a62232c62a41fd8d96) (q (ReplayFast.packedGroup 6 0x11e427584c319fd07fe5db81ff1b8233f2063c2551a1a2bb46b18c2717aa027c06342819a62359c24a8d1283bf2d1c5b78b5308f22dca092c7df024a109c3ad881d08ea0b6c19c82f10e1a077c2ee930904c2203c7ea900f0e32139486b41258fbe1c3414082850672049460f8c0708f2306a142c70d0dea212c40887eb050a101c9848bce85032d0c5b48b4d08f22d920efcd3d1a4d04ae05b8039002e0bd402c8015008604ac32987850452081c162877d03be05fa13dc41f07fe3cfa0efc039016e0bd400a801700b2194c3c28043025608a410382c50efa08442d680b7008600e417a812b002e016400a86530452081c16287850efa154c081c70d01bb279419c8a148177351c6b0853d1a6102de06e8103008602dc05d937a82bf32c45978619193502ee0a080bb03ad040e06e80b7008600e400b8127020605042ba816702be0c34329841d0c3e159c4538167028240fc38885371abe101469f4167828232bc5f58cb3194630c464d85631969057e0a085750c3e050444485751d1a057c16b8da30e22027c6108d5f1d2a08c428b8e7e82bf05044614103817612c206ec04326f6005c01c8043016e3a0c96981390266050434f86170cfe0abc08187070e1e1c346548b2b171e2fa410a815e816f010c05b80dd04f6077a06ec0b70086005c09380dd0282194c4538eb71b1a43bc3f490dd06d22b141da8c30822305046158cb5056a2bc206ec5e9058a0a740a28272816f010c248837102820e4a021c039008602ac2d985b107220f2a021c5ab008600e400b80b70f0a1f8c94e80810cfe22240a0846b0cb2410452f8a0707ca0a0415085b3093a2a5c16b80d102220b3205bc03905e9010e2508042810f059c56f404381ba00e400b888900861a1c6d081412082297c1f28281140e45e454b82d7059a145c8a0808704c202dc55a40879d16021c80842cda03a3a54043c4550965010e00b86810b56164c797929d11f900e600b860100720d1400a804302fa0b3404382d90a76018c91883e10ef90b66179812705b205142b5827913da2a441738bb717522f049b68bda85cf08545168fab04c22a5a16cc2d9089e27b45488a07042a2a5c2ee8a2d04c2235a043c345008605f41668333024e1f7c04380630dea212c40887eb0c060a141cd83d2850b1dfc38688371cdd021e1a28087008605f416687df0666165416c877d089e00cc1df82850a761bd4425882505ce0d1c1e984078dea212c40882151e7e0fe698487da868f1c346ab8bcb08c21ca46ac42e78dea212c412840726d61c345b4871d16390b3633f8f09028a0b32021c34505e60ccc093804309221a240a2856b00c60b341738a0713da2a4410a8fd11516172c2128f7285cf018c3ef86f5109620443f582e7068e0e6c3868bc321de2eba1cdc2151e7e4c2454943478efe0d043868e6e85cf1f7c37a884b0fd61c345a6892316ad0b3634f86bb073644bc1a34043868a0914179833305ce05142b580630b4e0d0c38084a90fbe010c166804d0d72127a173c345002a021c179885d02720fe40bf923309fe0b9a254ca0709520a0410a85a487f304e41a282f310ba091400a808706661f7c1fc82e7059a010c2a0c5ad107208541d0c9ff0a8a27ea021c3330fbe0b34444873f0b4a1bd442587ff073a08542a083a1073645a48a080431e363d6431888a513ed150624f9087228e3c02166c2cd0a4727942a289e085cf19fc34f923306ca19d433b8503053e09cc0198465021245a417343f98fbe0ccc29d84ff2466169437a884b0ffe0b341ce83ef842a0f4e38689fe873b1c341f742cd8dea212c412840726d61c345b48b43163a4cb45ae42458a2e0914166811284f70dec31042519f663e6c1288dd08073180400b82f30666049c04085ab11121cfc13d88fd028a090c1a1837708d609e4368803902fd01d610a83d307f100e601c89810806148c3bd886114ee098403a821504623e4a03ac6250a82277a01cc6f5109620443f58039073a152403a88650bba183c73590ef02c62dfa307cba1069e2eb22a4c21511563cfc984860f07b6343a1cec34114cd09ee1a28087002a16ac04081270b3606ec2af849d0c4648cc01986a1248e072c1ce870b089a1b441e8827b02fd12ce571809f1a0509ee13d8549140212cc4fe8a0513e227bc26482f10de512ce5528bbf17722e0487c84b3112d18c640887ff0c62225c7e2463197a62e945e2902f177915262a488ab101e205c41187670c6218cc4e789c1265a26ea319d0f9031a027c5114631938e383452b4549945629cc3c58a8d142e29f454789cb031a177c26485490ec509ee4e989e713ba275c4f189eb04f618b61ff932c8c4b2d5454e8b59167e1ff458c43d39e7e0f4a311d1710bad18860a08d8d0aea3e741b486198c322e4230fc33526b90a061408b06863f0c7c597461997d632cc6518c3105e21b6c2ed87351e7d0f0e3888bd1078635822c1c5832465185e12192ef04160b12213c42716d62d6c29e8b528c071c342eacb6516860d3c5a645938d3e19fc91486750d920f9a2c8c03d0a6d12c634f85e924d60a7425843af9842357c1d78c6a8aeb050476244b1a5b6437c13944678a7a33fa224c79f04350da60a0836887ef116c1ca43c39abe16246ad437b8d121a7c35d8e13224617020efc37102820f940ef87110ba90dc633f869f097e) (ReplayFast.packedGroup 6 0x5e0028043002e00143d7864703921b940a1838b01ca0b0c03c85c103aa0d1482089ed1b9e0ef432688b280f30014372859b0f5e07241c582c301ca03440a18de90c8e1a9400b834520820a841dc808513da373c3c2808f213209644b28034808f18e43854017800a005c0a080438c9a005200bc005002e1b942f786ad00860054385837d0eca170420784a7038a35aa021c0050dca0f9c72c40178b36005c0a080150156157c35988ba802f1ab47bd85b3002e0e2c32682c90c55005e35689631ef6166c2d880150bc6181a002c01700f20014043868b05d212841a88693008e0c040318043016e2a440ab817d06a628720abc21f02ae302c6098c2b1f32300a0abc2f102ae49240e687ef09b5055e6988d471ace130c0ab4043843e2dbc0218b0f16420b3c178834082af08c42ed91ba816f0d1c6384047810e005c17483510d26128434580150846001403c87df0602055c03181670206212c42887ff040205f402382652492305c1858aae808f080423787df02062124428881f10961ffc13e82f1008e492405b8394808f0ce402381ef152508063ef810310a2080413292490f91040e08186f484cb1c3460f42018fbe0ce437a8851103e0804924836d151908063ef83390dea214440f8a6b05b62a3a0b3c7df05d20d4434984a10d160994100816702fa0da41bf8887067228220b3c167112509963868c6882af0c0403c87df002e021c25082e90d16001419182cd0eba0c4c18c817d02ae0d44349826505e2275218cc31926d50c8e3868b688603005c04384510d420d4216dc1ef069e343a166c5dd0bbe2db2132c7bf2492279a0b3c3390dea214440f816324920db463641638e2a314a0abc4c5178d021e0028079002e021c0ab814126a1055e00b8079000a021c0a08163059e0ad40b38a91050a0bc40ab4167802e01e400280870282058c16782b5133e049c388816682c705040948111066e0d8c25c8c9b191e32bc65184c71969044662e8c7518e231ac62a84c71895021e0a0821f20da21b40438e4f04ca0444094833d02c62f845588c031832056c7a48dfe82c7177410f82cd05b60bc40b1882f19661eac1d842db9f4e318a0b1c2f10bbe058c41787a110020c0465387f715890b366258ad71a22323c31f8d0284cb05045b98b71161e2c845508b2f16c6177c178815b0645001603c8017000a0994946868b0922165416d82e906a22a4434982cd068e0d4c6098c29156230ac6018c191bce06221a9c347152e073492488030a0d0d1e6398be1039a31d2166c2cd16410b6e00b928d0b2a1a2c94e8265000a0b6c19ec34718e10abe28982f484cb005c002807902821f7c3e786c70d1603e417483510d260994157833d06a61c3460a8c1f181a2ab448c8bfe86a70bc43868353151217743df81cd1a96132469d41cd8bba492c0e64353903e49240f78d5c867b1f7c19e8c25182e30045578c230f66303a19ec83906721bd442587ff07390abe4f3870d16ba2da454f8b4312322d5a132c70d145104a61a28dd880f3005c3428079055e3684946869f017e04a4132836106a20cf41429351066f087c1788f9d068214441a9839b07b611fc2ed8eeb101e1e7c10d833726a90e6e2338d0886a7087c17883410a22368c1fd89b10f420f8c17885db0436268419bc4c3066d0d065b88b5b16a6109c1f98b46867b005c34f8685055e0d4403c80bf025236840eb43198e1a2d0c5ab84a316cd0c4e3868b4c84cb1a7c03f86c9247108ae58e887b188908063868c4e82531a7c11285e90e723a4c4cf40719b3e34b2023c75b0fbe1bd49b5884b10921fac3ff879f072a0d0418c87eb1b2e13a402387ff02520cf4178807106260bc43f587a909d2058c1d983df0f8e1e34115815b06a60804132422b9a9e261c11543959a3a2b6c8bb8d16855f0abc03c80170d0a4a3434f85a70b521aec17184f50d920b141478fc687271c34559437f898a315a1b4c70d18c9021e0438c9a855f005c321801700f21a7c15d86850d760b8c27a86c9058a19d41478f2f11fa0bea0abc2cd1d6e055c10f82ae859b087c58782cd16c50d1e6a88b6f15da358c613863f19610ad615a8c6a80f3005c3428f0900f10b9e17a821d11a901e600b80050d0a4a7403c8a910c860b6e14282b520e2087c1788eb7059a0b6c0abcac515c22bbc264815706010b6e10f82b51d6e0abe3888cb3055e328a16cc1cf14810b365b88b5b055e2a8215accaf1a9a2dac574815b075d0a161ca8c3080f3005c14286430d0a4a743f0870d0fbe0dfc03c870f19562afc64f82af8bb615da14ec70d0e1e2caa142c017000a1a1494e86431f3900164418225000a3f1a10fc21f18261b64614421f8db61b746a2411780c6045a0efcbb717522df45ec8bc117b60f6c36d84c30de504ae0958bc8831b040c203412b976e2ea47d38bda816f29f42628719151e177c54640398d32087a00bc039016e005400b84910ca61f8a092c80f102e43743f884f7082e12d487784bc818f141426b404396e22c3c5908b5b16a62a845b98b630bbe130c4744017816e00e400b82f50b0e016410889030086049c09584a10f0a0dac114885b040e0b1409281df084e031c05d9309102e20643b387f10f2613dc0ff82850b924a840c68bc1013e33fa142cd3f26da34220efc1df018e0a04984881710321fc43c984f703fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac05b8a85028601a42ed80d1043603f43d0869310220d4479f89f881a3034462741438dae040c0ab815b0892212206ec0f702ce04ac05b87df00c6040c42587eb02860ce406e8a13142e28440b08a0e82871f7c38681431509059e05b935a82c71c3406e85d4829f3074369814e82b734941a78d0682af1b5c1158c4e829f301c1a78bfe828729941a78a58825703dc00f8005026e168c92b868b038603940d2817b023b3d2c07dc05512850396047885c816f007c00a864d000a043c002801f01ee040405b84530b5e1f7c2cf91cb03ca070c91988470b6214c4335833306c21bd4425884910221fac3ff879f01ca03ec0fa81111436305c6ff8bfc8223086c53f40fb8f52204407d811116ed03ee07d8a1b2686302207dc2f1043608dc1a640e581f607d45b08b411bfe2d7a05bc5af0fbe167c91980b710c2058c37a884b10221ffc08e87f52686039208ecb1f162e2c547d38b1a82232ec45d68bb31cd60b1a080c833002903ee5a48b51167a40bc5a540f78942007a068c54b1451004600a81371286168c3e98555002103062ed84c5096d02f66258c5518c631c47d38c74807f250c3e9879b0fad007e0028345007e007c3d7871b0b7e0e2c06882c303e202f404d8f1702f502f635286ba803f02f40028141243a007c01f8345095a41041578a41022e16f42348ebd11f6368c75b871108aa308443c8d5e80cb0f0c088403f800a0d1425680bd028216bc4f6803f0f5e16cc1c581430586193447081b30ada096a01fc03f000a007c08787851f8d00fe05e800502820d14256921d003e03040878497010a0abc82082f508d6084408082f7024e08bc4c0877b0b122a5a00fc005068a12b490e80bd02821a1c46d91cb125a191c2dd82af006600c400f83ad0ca6153c2b888e1007e267c112887e807f41041a28e071fea45e404282792086096c126901322463f0c82281fb056605ec0a7884501ee12647b38f2b207600fc03240c181f632c205ec005017a1b9c90e80c10e5613d205ec345000a48749198db30cfe1a7c2cf8371023a00c400f8fc7019a0a3c35d409986763ea200bc15b1ad9001600285b50132010c00280990b5e005c3d785bf07160b2472c814106c20a146c681570179026604c84510132005400b80050dce052c2d7865305da13bc086812b256e1a543498167152a2a444f68a071e7e203c40d81ef1439059e9ad870d150a059c4138c1d16f61b4c0c64167950a27fc36b818d042a01a4951929f03dd04ae04c800502960bb400a84ef002e194c2d782450b7a11a42d3928d02ce07240428a951522176c0958075042a203c40c88230f26073c0ff8ad7265a2bc20ffc1ff143a13141788dee839f355425990288393026400280150ca6005c2d781c927061c3406e8ad915a62b9c57286d3069d07263868005013216bc12280150296194c17684ef0b7a11a43738017021a169c9468167054a10041d480dd054209f416086d705e2072429d806913f20b342ed8f3f098243520e4c4070c1e2e8c5e78fa7175d059e0b3870d03922aca04cc005013205042d782b5145a055e0a09041068a0ea40ab410d8ff21532080cc4b18e62c845f08c6318ea08c422a8ff081330014373867f09ea030434f82c30d75005e00280990b6a005a04ccdb308a2050444d4017800a005c0218345013103c65b58caf1ac2085416b83f6813323744734017800a1b9c1d484cf0b5e4a1c0868015002e1e942aa858d1e36071408082cd080202640b380f115422bbc5588af115522bb42ef82d881e303c40e782011852300c613827b16f90806078820104aa2ea45ed8bd9041a2f2212ac2550bba098416c8d111aa6056c99142d98db608c49298f3e84ab359c6aa823102b63d5c2e28f54840334346b18d511aca095411884551fb5073e6108d5f1a1235346b08bd1046211541308fda81e303c45b18b7304022c1a0b3cc4b18e62c845f08ab518c631d463881671715026678d85af039e0a943868a9f154e2b9455682f101310a961d4870d04fa0a8415282c0859b1b9c2168edc85832ffc60a8c1f264a2dea152c2f101322f345d1848f1785083611884550bc1026610a809904c24c2440787a710460d341068662813302646ae8303253e3cfa150cd051a922f2c6ac845502b611847af427d96862d745b49325160108060ad847c8203052c176928d06a203fc0808709074d073e1c98f1b0e1a07266338b1d188a317c6328bdf170a31a40b3c09f08aa08c410a8e851b8e3e7a086c491000a16bc0f68345075204340a08f1b20820ad40ab8166838b4be42a641679862312c55a8c6318ea073c29c41579b4e07b416c8f4102b63a9a086c6e70e5903965c48b83170e2dfc2628886816f282419c89d6810f216c9b482fa810b2dc45878b2116e62d4c5b180f1160e1b6c2ef84c50e8d005e00a84cf058204e4099810c800b001400b87af0d4a072404283510715021634582e30d7501ee7278d551a6e353469084631a0501e69949231054a46ca00bc0050086005c00286e507ce396432380791b1a19340a08f9d114e004c1ec88fb112e17744c4880f0d8a130c3d3851918262f043f98ca280f31ebc37283e71cb2050432383610b5601ec18f80790c9a393c0098085010e085416b930908b6205c62e8c550fe22422043cbb707b21052042cc9b088e262203cc9051435) (ReplayFast.packedGroup 6 0x2a7c0c58b42802342d42d5800da01a03ba005c005127a00340058fc702da166492f835d2172041c217842b0b5634cc3398235085206b2005c00d00160b3c03d807100ae0504008834505ee022c372864d10be229c2b381c1208240ea045c00b0d1600141a282f700f63f1c11180570022003447e83070f1e0d6c22c80fa80f7002c07c800c80e3002c436800c8017004400583450fc5002e002800d00223f1c00581d506d60302032c10b0b8d015e008800d000a015c48d868502e2098c038822300c901c604582fa80af0034131867f000a00340088fc7011e371c4388da11e12019402c923300ce0e0c0388ebf21b2075c762805704120d7202bc35500ae0fa2038c69f0dca193431e4065800a24f48f6836506ae19ec06687050b1d00463438005001a3f1c11280111e120d1441a4011801a098c002893d001a3f1c06185e90d9e004411382210d023c242d58821044a21c405c869f00ce1ce41aa92e91f7e0bcc2b5806300ca410404c87ca80cb07b47fa8f871d46411c81f8f670302186c4e6401186ae1c14935400d80223f1c108806501ee03f40068141243a1a2c11c8071051e42341a2856b00c6410482182f70222049c52f8a9708f229b2038c01101fa08e4345928d000a48747e38065001a087403680f710e208447a8893d06ba05640b48197006a0a8c16a82eb101a171c038829b082635aa038c1411c9e02ac08b8101021202ec038839b07e201ea08bce4f022201ec2bc880110261fb495184da822334346a884551ac904260a08e4f0202044403d89110afa300c64781091a2104466588d431aa2309c6b1905f021309743c18800820334c46968d2126123f042be400d843a0014036893d123604b425281690e0a00d41b2890b001903f607b8005002203b47a8867f0d3e1aec70985c081ef019400280111f8e24f408787851f7e04dc09a8311211e0dac84c80c18e0e0d5a055cb73168e2dbc5a983f116c5019600280111f8e089490e88db0d0e167c2d192130d3e1ce4329861320f6229c2b38fbf05e623849a49041116e294a008c00500223efc14680810d12124406080f700ca1b94352900d0c9a04842e086bb094e0a4424640659f7e0014008849101820a3405580f70d123f1c02c828f00ca0dda07dc7050d7503de008800509223efc14680c1015610ca072cd8d11f613b47ce40c18252001400884911f7e10cc32380110d121c0424880810d3e1ce4329848125d2159c35d80c920fe00f40c840ab800a0d149b040699a6202ac69640578e22015a008c005127a01a40088fbf0a8e02dc94687af201a02942d340b7927a001c099876e81571c9c98440a58d161c2427340858d0e1aec305901880af2b14659805717d501a6002834505ee0a34008826d0282087c17a828f052e0894946820525a6016449e865900d20ddc17381bb051613fc1e480a5070a429432d406985ea089417b828d04da0a5c147908d251a0164108893d00d2169c173850303fa100435d8693152a08b45484069a53a019618386bb0e0a0d62008c005068a0bd417b828d040a0ab402c836b0bd21a7c39c84410d9e1a1c9be929d11fa0eaa002c005243a0042021d09924b5007e0838f4a801f16640b5800e802300140088641002216d400f8011010a02dc03285ab0ad6018c0218345028241042888e4d1b46230c76283db042a40ec7e1878526d101960088005095a0194080834480cb1b9409b81d50a29007e0028011003e01a403285b50156045a05ecd291ab6358469f85431fc102de0028637002101a60028011003e019431b85b50fbe02f40318103109620440608069016e0ce4132934313dd01a63ef81031096204438680688183018c3ef8162817b001400885b5003e02ae09b83bc80d31f7c4ff8a851e7e056a032c4a1003e00140088599068a12b40348085246616d4762806502bd02160028f4f002101a600280110b3248cc0a0401f8b560046002921d003e00543268005003e01a400880ab094208e4042868b05d229b405e8d111806343468981cd0d260d4205eca8315223e9c54b40ab803e190c0084085961e2c845a38b5316c62dbc0608b70802301a407e801f000a02ac00880e501ee02145d48bb717922f6c4fc8e2117a9021607b80e5000a007c07e80ab002201a400a864d010a02f454b80fb1a22300c6818cfd1a1a239479f86db05e2131486a40fb952e0984541845500ea309c6b18d2d05e2177c36d84c5124901d6316807481cb001400f80fd0156004400a92330dfe128425f82d30d3e1b242b586750cee0a7c139801d0066021c23287710211004609b85a3002203940d280fb019e05ec3b540fb81f602d207ec0fd021e001207ec01f000a04042d7859f03ca01a407e8be11806302c60c8b7d1826100c0888c2b04c2115481786651006201c09388290f62068433381590d8504460348b7d1832001400f810118162c3c8e586811c12309a07ec005003e00542d985b100d2114c2d781012396167c0f289ed145a0bc446d866b0a6219fc548884706c20ccc32681df14da01d4407881721ba1e7c3f881f5022101a6002921d003e0054326806881bb015441840b7942e0ce44f34069816e03dc00f800508a204ac06e81e1066601a441387c90e1a053a034c70d00d10346345888080d3001400f845101ba052c1768edf06c2078419980f702ce)) (q (ReplayFast.packedGroup 6 0x2c94b82fb2132028417b82230d22029416780412196010c12983c1019901062fa8db30d3e010401a40a18f0a08a42fc805500ba028402740a380c607b424f8e8101463dcc7be827f1f01013e05f837a8023003400286e90d9e4a5c00882fb0166013c0f680630f5e037417b8223251a14d47638327012203a6097886881bb001400887af0712011c00682fb0166013c031929703da371c0478173025e06e2027c00500224aec02382fb0016003405993690b62013c34580a501b5013e00885b1000a4aec02382fb001a02cc9b48e990452013c06dc64d016f1d3400940b3a5763a6417b91b30906142402e80b2814f02642e082ef01b2196a008c00d008e001437486cf0016004417d9099014e02dc946868b0b4e02942dc8fa506de0074066c44d0cb102de3c280b70bf202ee2c19228814f001437482fb2132003402386cf001646cc28483c1014e17e2052d125017500761e083fd003a17e2008c047000a1ba4367800b0b5616cc17d9099016e029c865804302a200b41c3868b0b62078c3c080a506610036066800d000a00442b580470dd21b3c83680db0bde3a642d882fb045201542d58d7f0919036e83680050dd20bec15d87850085033600880cd019f19342b640cd800a1ba417d9099002215ac36785ab008e02dc060c5cf251902ee8e282a2816f1e141a185f8801b004400640a395ee1c3c5834099819e3c02024c00508160be2008c099000a1ba417d9099014612bc28583bb0dfe0bdc008800700924aec059d31d01571ba438580410712426c2e04049800a1ba484c8211252e07b402386cf0bb2002c0538d8900921a4c35d80dd269223ec6d18eb71f3a4c2422a880f13a229e473890dd0afd02a6374917d0661012605488fb1b463adc0248f9c81531c3438788fb1b6a30bc64f8c8d03123292053c5f51e5e48a2008c005014612bc17d80990ade011c94b864d000a1ba43c280110085028e00286e905f6426404c856f008e13f41f5809fa51a08a204cc047000a1ba493b83c101320bea04ec639202d026684c805d04521f3c99d404583da3a0476c8f731ef201147be408b8a12183417d407ba1261c2a03cc4cb0bad01161598045014501c648a845e80df2aec5618abd156e2b0455c86d5080a0c72033c70f15ed011e00286e90d9e182c17d400b800a002c76b8737000a002c1c086e905ee045419880470ea5002e00282fb040a1ba42a6800b05f60a5c1478ebe80831c2c1d4806e80170014374800b0ea60e0476b9127066208642f7882a8017002c00286e907a9002e39980050dd2002c36682fb040a4b6c86380e10911004600286e90cb2157c1bd84be801b11142b6400b8dd24c7c99586b1129d0016002801100e2002c1ae8195251a0014008800b00e20d740ca800d0165002e00280111ea2002c49e806704d216f40b2804106ea0b8476f404180ce0044002893d001609a43738071026a09ac082818506220f240b280a9026204dc2d7886700823d447e3828f052e4a340cd86bb08960192033c0710022002c373800500ce0d142d7837501da08fc9334071801600140088f51127a0bdc1a2837524ce16f429940258a3614b42264011801616d4002802514aa0042012c079000a01c4134826b04da003400586e7127a06142df85bd251a1a2c07781e301ce42d40538345020a0bd4112807b0c9a02dc2b8802480f71e3c02184ff008101e6038800505ee267c136800b068a42d41ba85bf02ea4194933931d085901c600586e7000a24f40388a5506ba0d1417a82f700b20a3408d830709a2245a038c00b0dce00140338345216a0dd43c4926680cf24f417a82f700b20814082836b0d9e245c2f4868e80230a347df400d8b5e002e002800b14aa0dd400680110fb2472c149916680230014005800d06ea004403380ec80230014005800d06ea3d4449e867122cd0036002800b216a0dd40068011059e01c4075918480e341b452a82cf06ea0bec1478425074d00461ba8a55092202040be8067053e10cc94d82fa801b001400590b514aa0dd449e800d00220a5c1478701074e06f41a886a90b8e1ee403885850b4d01c6002893d001600340088a55051e0dd41d381bd06a2171c35487b901f2422a01bc52313d90046006800500160dd417d918501b60662006c00d001600141ba8a5500221f0403380050016004449e900d0ce10046002800d001629541028375074e004447b806704e900460de90b50b56079c34b86110ba10036002800b06ea295417a82fb0022019c006869b05ca044c13a400d800a002c2508375002a0bec0088889024e42d40ac8a5525de24f4006816f04663c2403d83a700e2072c8b8923100f20f4421d92f90d6a1b4401b8057151617140d74057893e0edc5508b47013e2c1a01bc0571072148c1d08885006e22aa02bc49f0206213402b407b8b720e42038c00505f6140429d800b09420034119857309c60dd400a801100ce049c42190b52566056452a92ef04be108c1d381cb214623dc8b8845d04ea03a430e803325f21084368870300e227b45038a91042a094454b9309101e205c411880b251e297c54584710b9901c699c8103109620443b0805700e201ec7858fb11f6a3eec7db8f95057a06d430d809c80f70fbc15c407180e20ae495183f8801b003485a40718492095c6f08ddd07ba378a02bc70d1602) (q (ReplayFast.packedGroup 6 0x45a422683d10102031c09285fc81031c3c36a8e97147501fe001800b002200dc0278005251a15ac0a292930dd2194c02288b3018a0aac056840d0b21013e345928d000a4a4c0f686e90b4e16e4010802300fe0e240f18ebe80471a2c086875503b5000e01b800b0022051400292930dd2008c04086890142194c027878f06ee016c029800281431a2400292930ad60e1c00588b30146448c050921881030014374800b002205140118037010202ac00588fd10b615ac00286e90f1e0ddc02685b91f4a0332055c0bb097d02060088037000a002c949856b0ca622cc1eb853680f3182424340378016004447e85b1006e191c040885b019e014632688b3016d00de002801100161ba42d980810b5616c41c3803706ee36cc33f8ebf097e0bac0734037800a00440059293010202c432988b307ae0642008c491000a00dc3d78065000a00dc3d7800b0dd2012423d813902664a4c020829b0172004201bc00b000a1ba41c38037048243ec27c805100cb0c5417a40578d6e0192028d0cd129d00de00286e90016012423d81332526015c05980b900f20e6401b80510ca615047ce93790b4101e600286e90016012409990ad016602e402b833308f64a4c03c80aa817304e4946868b03b613e497c90c881671ba42044079800a1ba4024847b027204cc94988db09f2140c36780f300cf01c41444057801604cc00286e9215a012423d9293070e16cc2d8929d0b363e9423486870d16222413b80b30d9a176403380570a764a641e8807902fe02e43878a37146227cc05e8e79147d02f610a8a3a8173279c2fe870f101e28dc5188af7165a12ec5884067a2e2127445940578d16222400292930d161a1c32c86b90d6a157c73d8057093e019a059d29d0d0e166c00286e90d9e48f427d84110cb1012609c81331b6619fc1b2870109f21b3a011c273218e008c19840458bd2121c064402381c20c3a008c8a30e1e117a006c02b005a17e2005c00500163b3400292970dd2003436680b30022008c17b869105f641ac0f680bd09220b3c031806f075201141c386e925e60cc41c480b900731a4414c80ad0cb5008e008800d0d9a002c00292970dd20e1c16280810d12008c3d786a500824e2c1c4864d047a01240538765061a165c32382291c46015424940238022003401c802305f61e14047817d09c1008e01c80110166008c32c4039800a004405980810dd2194c0628039057e184c1b940bd8dd2071c1234039801a1b3400582c50022001404080390ca64a5c344861507a24d242a78a9514a629b44a08a7880df00a401684e08023003436680050dd2004417b80458f5e0c54020c6a51ad6193439e40118166003400580050dd201044cf82fb044608740088045251a1a2c2d380a509be137412983fd0199011610e822309a6134426a828b213623ca008c00500820bec4cf80b3001a1b3400586e90b561b1c00885b10d163e9405280cc8083001494b806f008a010400686cd00160b1403181d726f202f2020c04500de001494b80b3001a1b3400586e909a213541c382c505f608446e392f306920ccc2f6817903da04bc0208da680a30e84503404580de001494b800d008a01440618089922a226a028c687000a0e1c037800d0d9a1ba4022876500c6137426f929703da02cc00590df0112185412080510aca028c8918173017304bc293404580de01142d388da808b001494b806f03da02cc006800b09a6135416886af02f202e43298399025e011403882dc808b0b443668653010617ec002929705fe03041078045093e456414540c180921adc158406f801a16ac075806f01ba0bea037c0eb000a1ba400686cd0b66091c2d580ef0442018400280c101d64a5c137806e81830014374800d0d9a02cc2d580eb01de089c2d88fa50ca6001437492510106037a037c0050dd2003436685b3048e0e1c05985ab01d603bc6e3800b01820ea494b80f709961c3c329812f00dd03de00286e9001a1b342d580eb01de16cc123838725e60cc434385b681df1a1c28786150ca642f2075c0b3000a16ac00686e900161b342d9824701824a5c260859b0a1a0f4443582fb042205fc4398605101e43743878a37146228fc4de8721143d03763c2875681831b3437484410cfa1ac417d87090d5502ce059882d0166033c060800d09e24a32060c0b305f600340608785011e037407787850b621b3400584d109e60c841f640dd85f603040478785001a03bc17d8dc7000a16cc060808f02e61e14374800d0d9a02cc2d8821100164a5c26884f30abe0c8415f81470026174c00089b5137626dc4e789cb112a26f2060c64701670034060856b09e24a3400680c10ad61354268856f05f6001494b865301ba1244374838701664bcc19990ac81bb002c00686cd0589030606082fb001a03740758785011e03be2d584e081d70bec06e80b080c31b341a48061048103762af86590c224a7205fc94f202e02a2059c53b015701040bf4047975234446898b47191e162462540418f7a1c343878ca90daa101c59540118caa074a006c0050dd21b3c0238011001a17bc74c92bb05f6010405982f704461a9416780aa816700140238011001a1ba436785ef1d324aec17d8041252e0e1c3d7868924320e24050c597014d01062d585b120da11b4114805500ba1232006c00d0022011c00286e90d9e) (ReplayFast.packedGroup 6 0x11c02485991c9616d41e6856b00c6230c0c986b91cf501260058d8d098a3ada023c0050dd21b3c2608011008a008c0018943243a005c17d81272526002a011c003243a001417d81350262250c94986e9004624b41444045800a000c90e801105f6049c4a19293008a011c2ec839f0e1a32a46c6870f078a3232023c0050dd21b3c2608003243a005c022801105f6049c4a192930e1a32a438788a901c9011600286e90006487400882fb026a04c44a192930046245414440238d0e194c8258614802f000c00286e9243a48cc2cc84be8023000c00289430dd2167c0089233002e16ac00686cf0b5e01ba00bc0110006001417d86e9128648742cf9233070e16c409382f506664a4c2d781dd0b56106402685d90d82005c0118045107a1fbc3f4881521ba01240238dff0501013600b8e4f0046011427587e921ba01241e280468093350c6a88d65205e3432022cd211a5a2edc67e8c5500ea34c2011cb4716de2dcc70c8b52802f1c3c21886d50dea212c3f587ff09d6060a008d1730005002e7ce83fb01c90026048849f002d001e144842e800700143748003000e0e0476b8ecd0f5e4c142da8438800f000c00286e90012001c3d78315008a004417a8223001618a43dd401180120014001800700221ccc72c80450b5e18a432688cd0a9e008a022c0050012001c89987ae80231674184852f0c71002e31488cc800f000c0028009000e002c112928d0c9a0afc009801105e637b422b88c10a4a140c01e4011800e002c112800300121a943268013057e4a347638005007216d410b85af03da088c10e84850dd2004404880450a9e15c40744045812207b424888590c4e0e8a005c0070006001400486e9069616fc2d786a503da16d401c864d02ee1b342f382bf23fa015402c805d0016153c2b893490551002e00981ed12fa14840008db6800f001c0058009008a19347ee800500061a9401c86cd0b5e1ebc009854f0ae222cc1438049225a42747b1404988ae22da022c007000a002400182f90b5e1ebc35283170c9a15c401c86271ec500e645a852d1b21001e00280090006233408f85f30072001c42e876f01220aaa01cc0052526000c2d78009119a17cc08f848505f61cbc2da849100e1005e73d88be8017191c004c0050012002c10191030869002e002800b00120e1c34d82408017002400180050dd22334267820b013a01ea004c003000a1ba400485bf0b7a002c179832b065e23044668049002e1a2c1128037801a078c2db4017840e0164900400b8012005c0a288fd0016001400186e9006e1e3c2fc804d00b622d4012c0250cb100de00480170016001494980030b7a1ba434380370ca643b4459803903da15c417a85bd11fa106c34385bf0dd201e430a835f239e44b409d92670032014c02b403980f20b2a01bc017000601f414188da802f002c0048003000a1ba42678139038a005c34587cf03b5005e0028003001600dc00b82d5252616bc9bd870f0f7a011414e40178016001400188cd006e0034248800911120bd494985af03da005c89685bf070e16f407386590aaa3d8c221810a802f001400192670d26002c01b8491252616bc2da88cd0bb24dec01c87bd002e1c3c022c70d195223ec0468c2e802f0b5c38688fb1b6a32346178ca504c2005a01cc70f164a2cb459487b50af500de0029293000616bc00585b5001204e409988cd0eb2019a005c0052526000c2de83870b7e002409386e9027a36cc33f85b501ce16bc0058145008a3afc175912f24520b1422785d9006e27e41cf8a91152a3b1403f8f3e806f00dc5488081140e085476240378e1e1c341cb400b919a17dc39740098006001437492970016002417d8223043a01f42df85bd251a00dc2da85a7135e00e40448010807300b41e08039091900de09e8db30b6a004601a8011086d00260058005252e0bec004807d006e4d245488a410e2203c45034037800a000c2da807d252e0e1c96d82112452113c9a48a91152a01fc9514009800600142df80090b6a05dc17d9297001600dc06581e90b5e226c048930f00a204ba004c005070e0bec96d8211000616fc00586e9009e023c3c2817300ca002428d80428013000c002929705a6002491482c5089e17649a48a91010317fc03fcd8d1d6e203c2628724809f002c027807d8b5e000a032c5590cb10146329854e809f194c2b840378f2e00442c0400b8006001437488cd0b6a133c005899f05f6081c008803712fa0f0432f86610086025491440378aaa1962008c6e906ce05340bb83890661002e00184cf0b6a001446686e90b7e05dc1b382fb040e002c1148785008601f4169400b899e0014466929701161e5c05491590109000e00286e900061d4c1c08ed7224e0cc439b931a8007002c00286e900060164179818705e601641c386e902661244856847300924bcc101838908f60adc84d85c10b36191c04f4003800a0e1c0058011028a000c12080650f5d008e323864d071a004a001c00b0022051400283870dd200dc2b580030f5e191c02085ef036e0e24027928d0556008c89280ad081a193400988c50079013e005800525260e1c02780d3013205f4323856b11fa216c028404f8ad60bbc8c080a28007004401b80630ad6002c47e80052526049c37480030d160bd4199804f059e423c36785d900fe0ddc32c8ebf248e)))) (q (q (ReplayFast.packedGroup 6 0x3e4ec800d8e222792003c007001719440014007800e003444840078016191c005800d000e192c007400b8666007401282f505ee0164110800b0b01007601286ef001a0ccc2a883c7001e228432b90fd0dfa0074020802506661bbc197851f00623f743c28258803b0094199800d0aa20f1c00790fd260a00d4345928d003a0bd40ce92ff054500d67f98fdc804b00943258002804b000c01a83330dc60bdc012822105e900d6003800d066600b4007c00f152100b6371802d05ee04cc01c82f48067424c80b90ea80171b342f5800a8043008423b400b8dde002c01a40318dde4732011c6e30bc90086125803a801b000c01880910052006404986e30bf60ccc01b82f7027600342cf86fd0ba6068a006c0370052006401582f504520bdc09d803301aa032c04b8091012a024c37181f11df24c9c01080ff0dfa192c49b86b725fe19e4194832f001a008a01bc6e30bca2272019c03f252d00c637185fb066600c445086fd0ac2192c016c02d05ee009410e82f480630ccc01980310dc60bdc17a821d006d00ce19980310066010617a821d04460bdc37190810ad2041421b8041003a01cc098917c80831b8c38f8629239900fe3718015006f15743278024806700c419982f705ce00cc37190fd0c960092018c657006100b601b802d05f2023c01cd0ad22064bcc19680e102a100de17a82f7026a04c483a90ac80630ccc01885fb0dc61bf42b487e30dc60bd417b8785026a0c4483a82070a560cba018c3330bf643f4325838705ea023c97981be805f1c444ec402d828a00960129093093642b2012c32d0656017c18740238a3e0c9200fc3d91281006e374801a800f0ccc003401d8dde0bd410e82f711fa230403b9103065d006e1c0832a802f0bdc9b0828c802324f4406400b829a01ca003c3790dd204fa002c6f10007001400589950006487400180070c82001c008800b000a000c3748017070e085c2de868b0a3a16fc440821d0a9a022434585bd02ca078c80f4017800e0044005800500061ba43d782390a3a0e2404c85c10ad61d5484384ab0c9a191c00992510079003e4f3833b1475001e008800b000a000c374834b002e16640078ef9003616d42b580070f5e0e2400e878526d2007c09a812320ea010200fc7850b3216e402580da803b1ebc37482f505f60c540918040800f1ba47b28f370bce001c061823d05f6084c35e87690c920a540d4401b928600fc0ea4017802e0044002834b0111005e0058003000a006c24286a5002e048c188823d0071005e005801b0d4a16f43d78005090a1ba4001801700220bdc18b831500721934366857110ae074200dc005069600440058003070e1ebc35283890132029c2e081f10dfe12ac04d876902f6006c01880b50b85005e09b85a3128600fc04780228023002c00286e900220e0476b85af1ef618bc0d340118006043c00280030016004490e859f0dd200743c2808f002e16bc2d584e103e6041c8fe401d8b62167c37482f512860bec09a885f0f5e16bc18a80410be6048c2f880910196170c8c0864d0ba602da008c6470017001400186e900220844022800b127a0e0476b84d91d9a1d4c1e3815902d2097c10285af0f2e198407680f500da10dc2ec8d89015e499c349801d073e014200ec01d00d2007c3888cb1194e2444647401f879e342200ec70d195236343878c8d12223292005c003243a0114008800500061ba41c392f3003a04c4179832b065e42b41c485bd003e002c10e928d0a9a067407f81e3005a14bc021400b803a000c09b80050dd2007c008838725e60bcc1958379026a049c022804d23fa13041d2800a803f0014008801d05e6000c09a8131008e001406590870dd200441c392f3005a0884856832f0c26182c329852b12ee00f443e401d800a000c0088045009a1ba4024801d005e00c43c3808f0a9a08e434580a50caa15ac32c9247089900760028003003e1bfc00880250dd2011410e854d014a088c2d1859900924a5c0268659009e16fc35f8037003a1b3421b80910196408a00ec6cf008600741e4844c806f16fc37480bf0a3616f401b86ce809f1ba42b58253009e074c226404f8dd2007422640258006007c2d185990092001494b8011008a013437487850086021c27085bf004a4494976819e803f0124002800300220114374928d003e008c3c2858b0085012600280110092013c3058f1c80a329b45418a5f1fa62a5a027c003000a1ba401f8011008a01342b592970c26194c02740498006236c2cc8011044a001494b8045009a014406a804880a3001494b8011008a000c11086e9007e013433086530f2e15b4027c2bf018a1642026c38725e61ba42cf810f11b61e140478043009a0bcc2d7838e809b167c00f858b0045011e1798221044a1ba43cb8917037e017c02340498122032c0f8819e808f0c3c0304045800a1ba4245801100064874919867f0b323afc96e81f88047007c0d28055049d005e047859f026e07540d281f302390046002800305f6004476b8ecd0ea606540c781930b5e496449e8271027a1d2a008c003000a0bec4a186e90022005c1c382a71ed24a3434581f705d616642a681c502ca133200bc0110006001417d813502621ba4342921d1ed21a7c72583650cea10fc36740118006001417d812712864a4c3748011002e48741ea80450046) (ReplayFast.packedGroup 5 0x12b41fa864b0032000c84092b10029003e00284ad001e22e4001400f800a487400186570ca212b41fa864b2102006401b88a10b3e472c01692af0d72052401d85d304cd001600186df0cae194400780030c96420432b92b1002e000c36f8f270c960bd4979801b201a0bdc00f90810cae006401b8005242e07ac0118003115e284200bc0030c96420400c8037004e08ec00381490042057413385d30476001c840815d03da099a002c0030c96006411d8007029242042ad8557002e0012013c01f0006192c8408657006e4abc2ad8557115a299200fc0032102192c32b92b10006194432b86df001e007a010c6b721d60b0c018401f8006192c00c823b000e05242718651210214ec32b8005002e228498381eb0056286400f8a16800b08ec0108004802f000c32580190476001c0a486512102195c01b81ed0ad2009c2de8e8102321adc87585b50b7e4b2c00b80110069008e2b4804103da3a44013401582320012007c2f505fa0f0401c400d8dc20f0409084911d1d001602186df000a00342cf86570016279c91989eb0bba003c90c89dc801f003c2d78028801f002c4f386fd114214ec2b089e103b2277a006c9e5006e00ba002c0050c96010a002c04313d2195c012801513b200144ef800b13ce1c444f285af13c214fc00f4005800a011400a89d913da003c02380230019011e4f689d5001e011400a802521fa192c4f089e9080a22bc0a49307255e07b47408f031f060c147bb400f808a00a400a85af001d011632b8043800a27b2016c33f0059006632b8018808343c400484ac807f038c009403ba5a63dfc0aa403585ea0bdc85b811b006900e616f8e22806f195c00a40358276016417a40318dbe488c385402b800e284c4f08335002a28d2014c33f001100960058012803b195c00140198ca2004a004c015068a192c00a83450df6007400a8345004a0c6c17988d901aa24f406b838b0032020c015824301b202540689159001206c446891ca804b007406a893d002a035c1c5802902a600ac12180cb03d210f400a83450df600541a28651002a0d1400e893d0056090c00c8083004a00dc43e4025819603540f480d7071600a40a98019027610f200ec015068a1bec0188015068a009401c8491006a007201cc031004a00541a2801d00ba1be4908401d80620afc0128015068a00740094035a622223437c8660806301ac00a83450df6005401a8031068a009417d80378272007424881aa806b009401a8015068a48741fa806b006e00c201ac03505f500de37d892e806b00541a286fb002a0d140188025050e22cc00e40318026009600a86510689007601e86f90189)) (q (ReplayFast.packedGroup 3 0x17432880388003001c000912501220074008c00500060cfc01b8009001e0042003c00500060cfc01b91c70016195c009800f000d0006000801d0006001419f874f0dbe00dc004800f0b6a0ea4806817524124a92008c007007d00060018657000a0bcc001833f006e002415f85af001e009400089bd0e222722007c003000a0cfc00485bd0dbe0f24325841a800f482401e40058006195c47080030c960014019820305e90016002921d0006195c32884ad07ea192c84080190dbe003c003832f047614a4016400f8006194484086df006e003c2de801500420bdc17a80110a3601648fe4015800a487400186570ca2) (q (ReplayFast.packedGroup 1 0x1bec000800705f6003c006803c800f000c32b88de8003000c0008005003a0afc00382f306360042003c0030dbe001a000c0030dbe0004003c3c10cae) (ReplayFast.packedGroup 0 0x580030cae004c002833f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34348 : (runProg 6 (evenMask 217) (s34348,get4 s34348 0) p34348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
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
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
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
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h89 h90 h94 h104 h111 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u47 := (R u111 Z2401 111)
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
  have good : Claims4 f s34348 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,Z7612,(R u1 Z4 1)⟩,⟨(R u1 Z830 1),(R (R Z4778 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1765,Z5458,Z1765,Z1765⟩,⟨(R (R Z2584 u52 52) u58 58),Z6840,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4008 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,(R (R Z4879 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1955,Z5592,Z1955,Z1955⟩,⟨(R u126 Z2803 126),Z6963,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4322,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1346,(R Z5066 u84 84),Z1346,Z1346⟩,⟨Z2177,Z5725,Z2177,Z2177⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7183 u104 104),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z654,Z4614,Z654,Z654⟩,⟨(R u127 Z1592 127),Z5226,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u111 Z2322 111),Z6732,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3506,Z7440,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3792,Z7693,(R u65 Z24 65)⟩,⟨(R u90 Z899 90),(R (R Z4814 u12 12) u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1817,Z5492,Z1817,Z1817⟩,⟨(R Z2635 u52 52),Z6868,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z268,Z4064,Z268,Z268⟩,⟨(R Z1124 u94 94),(R Z4919 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),Z5620,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2854 120),Z6995,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4428,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R Z5113 u84 84),Z1384,Z1384⟩,⟨(R u111 Z2220 111),Z5766,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3333,Z7241,Z3333,Z3333⟩⟩,⟨⟨(R Z701 u94 94),Z4676,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1649,Z5260,Z1649,Z1649⟩,⟨(R u126 Z2391 126),Z6751,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3574,Z7497,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3839,(R Z7754 u104 104),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R Z4836 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1853,Z5528,Z1853,Z1853⟩,⟨Z2658,Z6895,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z308 7),(R Z4131 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),Z4986,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z5658,Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z7060,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z512,Z4494,Z512,Z512⟩,⟨Z1427,(R Z5140 u84 84),Z1427,Z1427⟩,⟨Z2245,Z5802,Z2245,Z2245⟩,⟨Z3386,Z7297,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4740 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5283,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2449 111),Z6783,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3632,(R Z7526 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3939,Z88,Z88⟩,⟨Z1032,(R (R Z4859 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1902,Z5560,Z1902,Z1902⟩,⟨(R (R Z2740 u54 54) u61 61),Z6926,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4174 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,Z5027,Z1210,Z1210⟩,⟨Z2131,Z5681,Z2131,Z2131⟩,⟨(R u121 Z3047 121),(R Z7102 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z624,Z4556,Z624,Z624⟩,⟨Z1553,(R Z5168 u84 84),Z1553,Z1553⟩,⟨Z2280,Z5848,Z2280,Z2280⟩,⟨Z3452,(R Z7338 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z798,(R (R (R Z4759 u12 12) u76 76) u84 84),Z798,Z798⟩,⟨Z1740,Z5429,Z1740,Z1740⟩,⟨(R u57 Z2521 57),Z6812,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3690,Z7577,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z7635,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R Z4799 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5467,Z1788,Z1788⟩,⟨(R u116 Z2589 116),Z6847,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4020 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4885 u12 12) u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1969,Z5598,Z1969,Z1969⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6971,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4342,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1355,(R Z5091 u84 84),Z1355,Z1355⟩,⟨(R Z2186 u122 122),Z5736,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7203,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4628,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1598 127),Z5231,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u111 Z2332 111),Z6737,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3521,Z7454,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R Z7707 u104 104),(R u65 Z28 65)⟩,⟨(R Z913 u84 84),(R (R Z4819 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,Z5501,Z1822,Z1822⟩,⟨(R u116 Z2643 116),Z6880,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z287,Z4080,Z287,Z287⟩,⟨Z1129,Z4935,Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z5632,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7012,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z447,Z4451,Z447,Z447⟩,⟨(R Z1388 u89 89),(R Z5119 u84 84),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2224,Z5772,Z2224,Z2224⟩,⟨Z3352,(R Z7252 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z705,Z4688,Z705,Z705⟩,⟨(R Z1657 u128 128),Z5266,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u111 Z2428 111),Z6756,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3591,Z7506,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,Z7772,(R u1 Z45 1)⟩,⟨Z971,(R (R Z4841 u12 12) u76 76),Z971,Z971⟩,⟨(R u116 Z1860 116),Z5538,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2695 116),Z6901,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4143 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z4993,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z5664,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),Z7069,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4514,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1461,(R Z5148 u84 84),Z1461,Z1461⟩,⟨Z2253,Z5817,Z2253,Z2253⟩,⟨Z3413,Z7303,Z3413,Z3413⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z4744 u12 12) u76 76),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u65 Z1701 65),Z5290,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u64 Z2473 64),Z6789,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3642,(R Z7541 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3976 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R (R Z4863 u12 12) u76 76),Z1051,Z1051⟩,⟨Z1921,Z5568,Z1921,Z1921⟩,⟨Z2749,Z6936,Z2749,Z2749⟩⟩,⟨⟨Z334,Z4208,Z334,Z334⟩,⟨(R u120 Z1223 120),Z5040,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5687,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7140 u104 104),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z631,Z4566,Z631,Z631⟩,⟨(R Z1577 u63 63),(R Z5174 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2290 u76 76),Z6713,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3458,Z7370,Z3458,Z3458⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1752,Z5436,Z1752,Z1752⟩,⟨(R u121 Z2538 121),Z6818,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3707,Z7582,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,Z7646,(R u1 Z16 1)⟩,⟨Z864,(R (R Z4803 u12 12) u76 76),Z864,Z864⟩,⟨Z1799,Z5476,Z1799,Z1799⟩,⟨(R u116 Z2599 116),Z6856,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4028 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R (R Z4892 u12 12) u76 76),Z1105,Z1105⟩,⟨(R Z1974 u104 104),Z5608,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2818 126),Z6976,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4350,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1363,(R Z5102 u84 84),Z1363,Z1363⟩,⟨Z2198,Z5745,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7207,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z682,Z4650,Z682,Z682⟩,⟨Z1612,Z5245,Z1612,Z1612⟩,⟨(R Z2346 u125 125),Z6741,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3531,(R Z7469 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,(R Z7723 u104 104),(R u65 Z32 65)⟩,⟨Z926,(R (R Z4827 u12 12) u76 76),Z926,Z926⟩,⟨Z1829,Z5519,Z1829,Z1829⟩,⟨(R u116 Z2647 116),Z6887,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z294,Z4094,Z294,Z294⟩,⟨(R u7 Z1139 7),Z4964,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2031,Z5641,Z2031,Z2031⟩,⟨(R u127 Z2866 127),(R Z7027 u104 104),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u90 Z472 90),Z4470,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1393 u89 89),(R Z5127 u84 84),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2230,Z5784,Z2230,Z2230⟩,⟨Z3359,Z7268,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),Z4703,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5271,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6764,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,⟨Z3596,Z7513,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R Z7803 u104 104),(R u65 Z65 65)⟩,⟨Z976,(R (R Z4845 u12 12) u76 76),Z976,Z976⟩,⟨Z1874,Z5546,Z1874,Z1874⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6918,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4152 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5000,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z5668,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z7074,Z3018,Z3018⟩⟩,⟨⟨(R Z541 u76 76),Z4524,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5153 u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2264 u12 12),Z5826,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3425,Z7320,Z3425,Z3425⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4749 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1712,Z5296,Z1712,Z1712⟩,⟨(R u111 Z2484 111),Z6798,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3649,(R Z7557 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3984 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,(R (R Z4869 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1925,Z5575,Z1925,Z1925⟩,⟨Z2761,Z6940,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z338 7),Z4218,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z5052,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2163,Z5693,Z2163,Z2163⟩,⟨Z3071,(R Z7153 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z644,Z4582,Z644,Z644⟩,⟨Z1581,(R Z5185 u84 84),Z1581,Z1581⟩,⟨(R Z2294 u76 76),Z6717,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3472,Z7404,Z3472,Z3472⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4770 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1757,Z5445,Z1757,Z1757⟩,⟨(R u121 Z2547 121),Z6822,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z7591,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R Z7668 u104 104),(R u65 Z20 65)⟩,⟨Z887,(R (R Z4808 u12 12) u76 76),Z887,Z887⟩,⟨Z1813,Z5486,Z1813,Z1813⟩,⟨Z2629,Z6862,Z2629,Z2629⟩⟩,⟨⟨Z247,(R (R Z4042 u12 12) u76 76),Z247,Z247⟩,⟨Z1114,(R Z4908 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z5613,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6985,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4386,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1374,(R Z5106 u84 84),Z1374,Z1374⟩,⟨(R Z2212 u47 47),Z5757,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3321,Z7219,Z3321,Z3321⟩⟩,⟨⟨Z689,Z4660,Z689,Z689⟩,⟨(R u64 Z1626 64),Z5251,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u126 Z2384 126),Z6747,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3547,Z7492,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R Z7743 u104 104),(R u1 Z36 1)⟩,⟨Z942,(R (R Z4831 u12 12) u76 76),Z942,Z942⟩,⟨Z1846,Z5524,Z1846,Z1846⟩,⟨Z2652,Z6891,Z2652,Z2652⟩⟩,⟨⟨Z298,Z4104,Z298,Z298⟩,⟨(R u7 Z1146 7),Z4980,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,Z5654,Z2052,Z2052⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7055,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u90 Z486 90),Z4484,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1403,(R Z5132 u84 84),Z1403,Z1403⟩,⟨Z2239,Z5796,Z2239,Z2239⟩,⟨Z3378,(R Z7278 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4736 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1675 1),Z5277,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6772,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3611,Z7518,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R Z7818 u104 104),(R u65 Z69 65)⟩,⟨Z984,(R (R Z4852 u12 12) u76 76),Z984,Z984⟩,⟨Z1893,Z5552,Z1893,Z1893⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6922,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4164 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1194,Z5014,Z1194,Z1194⟩,⟨(R u121 Z2123 121),Z5674,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),Z7078,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z599,Z4535,Z599,Z599⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z5161 u84 84),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2273,Z5839,Z2273,Z2273⟩,⟨Z3443,Z7332,Z3443,Z3443⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1726,Z5305,Z1726,Z1726⟩,⟨Z2507,Z6806,Z2507,Z2507⟩,⟨Z3670,Z7570,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z164,(R (R Z3998 u12 12) u76 76),Z164,Z164⟩,⟨Z1074,(R (R Z4874 u12 12) u76 76),Z1074,Z1074⟩,⟨(R (R Z1945 u46 46) u54 54),Z5588,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2769 u125 125),Z6953,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4235,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5061 u84 84),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2169,Z5700,Z2169,Z2169⟩,⟨(R u116 Z3106 116),(R Z7166 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z650,Z4598,Z650,Z650⟩,⟨(R u127 Z1586 127),Z5214,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6726 u104 104),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3500,Z7419,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4774 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,Z5450,Z1761,Z1761⟩,⟨Z2556,Z6832,Z2556,Z2556⟩,⟨Z3722,Z7605,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R Z7613 u104 104),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R Z4779 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,Z5462,Z1770,Z1770⟩,⟨(R (R Z2585 u54 54) u58 58),Z6841,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4010 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1082,(R (R Z4881 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1956,Z5593,Z1956,Z1956⟩,⟨(R u126 Z2806 126),Z6964,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4328,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1347,(R Z5068 u84 84),Z1347,Z1347⟩,⟨Z2180,Z5730,Z2180,Z2180⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7195,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨Z657,Z4624,Z657,Z657⟩,⟨(R u127 Z1594 127),Z5227,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u111 Z2323 111),Z6733,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3510,Z7446,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,Z7698,(R u65 Z25 65)⟩,⟨(R u90 Z907 90),(R (R Z4815 u12 12) u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1818,Z5494,Z1818,Z1818⟩,⟨(R Z2637 u52 52),(R Z6869 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z269,Z4072,Z269,Z269⟩,⟨(R Z1126 u94 94),Z4925,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),Z5623,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2855 120),Z6997,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4440,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,(R Z5115 u84 84),Z1385,Z1385⟩,⟨(R u111 Z2221 111),Z5768,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3339,(R Z7243 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z702 u94 94),Z4678,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5261,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2393 126),Z6752,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3575,Z7501,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,Z7755,(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R Z4838 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1854 116),Z5530,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2659,(R Z6896 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z314 7),(R Z4132 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z4987,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z5659,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),Z7061,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4495,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u90 Z1433 90),(R Z5141 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2247,Z5805,Z2247,Z2247⟩,⟨Z3388,Z7298,Z3388,Z3388⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4741 u12 12) u76 76),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u65 Z1695 65),Z5285,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6785,Z2454,Z2454⟩,⟨Z3633,Z7527,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3947,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R (R Z4860 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1905,Z5564,Z1905,Z1905⟩,⟨(R (R Z2741 u54 54) u61 61),Z6928,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4176 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1212 120),Z5034,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2136,Z5682,Z2136,Z2136⟩,⟨(R u121 Z3048 121),Z7107,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z625,Z4560,Z625,Z625⟩,⟨Z1554,(R Z5170 u84 84),Z1554,Z1554⟩,⟨Z2282,Z5855,Z2282,Z2282⟩,⟨Z3454,Z7356,Z3454,Z3454⟩⟩,⟨⟨Z799,(R (R (R Z4760 u12 12) u76 76) u84 84),Z799,Z799⟩,⟨Z1744,Z5431,Z1744,Z1744⟩,⟨(R u57 Z2522 57),(R Z6813 u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3691,Z7578,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,Z7636,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R Z4800 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,Z5471,Z1790,Z1790⟩,⟨(R u116 Z2590 116),Z6848,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4022 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4887 u12 12) u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1971 u104 104),Z5600,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6972,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4344,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1358,(R Z5093 u84 84),Z1358,Z1358⟩,⟨(R Z2187 u122 122),Z5738,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7204,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4631,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1600,Z5233,Z1600,Z1600⟩,⟨(R u111 Z2334 111),Z6738,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3522,Z7461,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3808,Z7708,(R u65 Z29 65)⟩,⟨Z919,(R (R Z4820 u12 12) u76 76),Z919,Z919⟩,⟨Z1823,Z5504,Z1823,Z1823⟩,⟨(R u116 Z2644 116),Z6884,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z288,Z4084,Z288,Z288⟩,⟨(R u7 Z1132 7),Z4954,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5633,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7017 u104 104),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4456,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1389 u89 89),(R Z5120 u84 84),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2225,Z5774,Z2225,Z2225⟩,⟨Z3353,Z7253,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),Z4695,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5268,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6757,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3593,Z7508,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R Z7777 u104 104),(R u65 Z62 65)⟩,⟨Z972,(R (R Z4842 u12 12) u76 76),Z972,Z972⟩,⟨(R u116 Z1864 116),Z5540,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6909,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4146 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z4995,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),Z5665,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2956 121),Z7070,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z519,Z4516,Z519,Z519⟩,⟨Z1464,(R Z5149 u84 84),Z1464,Z1464⟩,⟨Z2254,Z5818,Z2254,Z2254⟩,⟨Z3415,Z7308,Z3415,Z3415⟩⟩,⟨⟨Z758,(R (R Z4745 u12 12) u76 76),Z758,Z758⟩,⟨(R u65 Z1703 65),Z5292,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2474 64),Z6794,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3644,Z7542,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R (R Z4864 u12 12) u76 76),Z1054,Z1054⟩,⟨Z1922,Z5570,Z1922,Z1922⟩,⟨Z2751,Z6937,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z335 7),Z4212,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1224 120),Z5043,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5688,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z7145,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z632,Z4568,Z632,Z632⟩,⟨(R Z1578 u63 63),(R Z5176 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2291 u76 76),Z6714,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3469,Z7373,Z3469,Z3469⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4764 u12 12) u76 76) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1753,Z5441,Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z6819,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,Z7584,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,Z7648,(R u1 Z17 1)⟩,⟨Z876,(R (R Z4804 u12 12) u76 76),Z876,Z876⟩,⟨Z1803,Z5479,Z1803,Z1803⟩,⟨(R u116 Z2602 116),Z6857,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4030 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,(R (R Z4894 u12 12) u76 76),Z1106,Z1106⟩,⟨Z1975,Z5609,Z1975,Z1975⟩,⟨Z2825,Z6978,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4356,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1365,(R Z5103 u84 84),Z1365,Z1365⟩,⟨Z2204,Z5748,Z2204,Z2204⟩,⟨Z3317,Z7208,Z3317,Z3317⟩⟩,⟨⟨Z683,Z4652,Z683,Z683⟩,⟨Z1614,Z5247,Z1614,Z1614⟩,⟨(R u126 Z2377 126),Z6742,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3534,Z7489,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,Z7729,(R u65 Z33 65)⟩,⟨Z935,(R (R Z4828 u12 12) u76 76),Z935,Z935⟩,⟨Z1831,Z5521,Z1831,Z1831⟩,⟨(R u116 Z2648 116),Z6888,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z295,Z4096,Z295,Z295⟩,⟨(R u7 Z1141 7),Z4972,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,Z5645,Z2035,Z2035⟩,⟨(R u127 Z2869 127),Z7033,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u90 Z476 90),Z4472,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1394,(R Z5128 u84 84),Z1394,Z1394⟩,⟨(R u111 Z2232 111),Z5789,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3372,Z7272,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),Z4716,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1669 1),Z5272,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u127 (R u111 Z2437 111) 127),Z6767,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3606,Z7514,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R Z7808 u104 104),(R u65 Z66 65)⟩,⟨Z978,(R (R Z4847 u12 12) u76 76),Z978,Z978⟩,⟨Z1877,Z5547,Z1877,Z1877⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6919,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4158 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1177,Z5005,Z1177,Z1177⟩,⟨(R u121 Z2117 121),Z5670,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z7075,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4528,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5155 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2269,Z5830,Z2269,Z2269⟩,⟨Z3427,Z7326,Z3427,Z3427⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1713,Z5299,Z1713,Z1713⟩,⟨(R u111 Z2487 111),Z6799,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3651,Z7567,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z160,(R (R Z3990 u12 12) u76 76),Z160,Z160⟩,⟨Z1070,(R (R Z4870 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1928,Z5579,Z1928,Z1928⟩,⟨Z2764,Z6942,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z339 7),Z4220,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1328 90),(R Z5058 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2164,Z5694,Z2164,Z2164⟩,⟨(R u64 Z3090 64),Z7154,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z646,Z4584,Z646,Z646⟩,⟨Z1582,(R Z5188 u84 84),Z1582,Z1582⟩,⟨Z2295,Z6719,Z2295,Z2295⟩,⟨Z3473,Z7407,Z3473,Z3473⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4771 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1758,Z5446,Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z6825,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,(R Z7592 u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,Z7690,(R u65 Z21 65)⟩,⟨(R Z888 u26 26),(R (R Z4809 u12 12) u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1814,Z5488,Z1814,Z1814⟩,⟨Z2632,Z6863,Z2632,Z2632⟩⟩,⟨⟨Z263,(R (R Z4044 u12 12) u76 76),Z263,Z263⟩,⟨Z1115,(R Z4909 u84 84),Z1115,Z1115⟩,⟨(R u7 Z1984 7),Z5615,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2851 u63 63),(R Z6987 u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4403,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R Z5107 u84 84),Z1375,Z1375⟩,⟨(R u111 Z2216 111),Z5759,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3322,Z7220,Z3322,Z3322⟩⟩,⟨⟨Z691,Z4666,Z691,Z691⟩,⟨Z1637,Z5252,Z1637,Z1637⟩,⟨(R u126 Z2386 126),Z6748,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,Z7493,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,Z7744,(R u1 Z37 1)⟩,⟨Z943,(R (R Z4832 u12 12) u76 76),Z943,Z943⟩,⟨(R u116 Z1847 116),Z5525,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2655,Z6892,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),Z4108,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),Z4982,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u56 56),Z5655,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z7056,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),Z4488,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1412,(R Z5134 u84 84),Z1412,Z1412⟩,⟨Z2242,Z5797,Z2242,Z2242⟩,⟨Z3382,(R Z7283 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4737 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1680,Z5278,Z1680,Z1680⟩,⟨(R u127 (R u111 Z2443 111) 127),(R Z6774 u104 104),(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3613,Z7521,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3895 u12 12) u76 76),Z7819,(R u65 Z70 65)⟩,⟨Z987,(R (R Z4853 u12 12) u76 76),Z987,Z987⟩,⟨Z1894,Z5553,Z1894,Z1894⟩,⟨Z2719,Z6923,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z327 71),(R Z4168 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1203,Z5015,Z1203,Z1203⟩,⟨(R u121 Z2125 121),Z5676,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),Z7088,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z609,Z4540,Z609,Z609⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5163 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2274,Z5841,Z2274,Z2274⟩,⟨Z3446,Z7333,Z3446,Z3446⟩⟩,⟨⟨Z787,(R (R (R Z4756 u12 12) u76 76) u84 84),Z787,Z787⟩,⟨Z1729,Z5308,Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6808,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3675,Z7572,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4002 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1075,(R (R Z4876 u12 12) u76 76),Z1075,Z1075⟩,⟨(R (R Z1948 u46 46) u54 54),Z5589,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2770 u125 125),Z6955,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4238,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5062 u84 84),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2171,Z5703,Z2171,Z2171⟩,⟨(R u116 Z3117 116),Z7173,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z651,Z4602,Z651,Z651⟩,⟨(R u127 Z1588 127),Z5215,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6727,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3501,Z7427,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4775 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,Z5452,Z1762,Z1762⟩,⟨Z2560,(R Z6834 u104 104),Z2560,Z2560⟩,⟨Z3725,Z7606,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,Z7614,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z4780 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z5464,Z1773,Z1773⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6843 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4014 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1088,(R (R Z4883 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1957,Z5594,Z1957,Z1957⟩,⟨(R u126 Z2807 126),Z6965,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4330,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1349,(R Z5069 u84 84),Z1349,Z1349⟩,⟨(R Z2183 u122 122),Z5732,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u127 Z3255 127),(R Z7197 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z663,Z4626,Z663,Z663⟩,⟨(R u127 Z1595 127),Z5228,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u111 Z2325 111),Z6734,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3517,Z7447,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,Z7701,(R u65 Z26 65)⟩,⟨(R u90 Z908 90),(R (R Z4816 u12 12) u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1819,Z5495,Z1819,Z1819⟩,⟨(R u116 Z2640 116),Z6870,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z270,Z4076,Z270,Z270⟩,⟨(R Z1127 u94 94),Z4928,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2016 71),Z5625,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7002,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R Z436 u89 89),Z4442,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1386,(R Z5116 u84 84),Z1386,Z1386⟩,⟨(R u111 Z2222 111),Z5769,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3341,Z7244,Z3341,Z3341⟩⟩,⟨⟨(R Z703 u94 94),Z4680,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5262,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2394 126),Z6753,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3579,Z7503,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3841,(R Z7759 u104 104),(R u1 Z43 1)⟩,⟨(R Z968 u84 84),(R (R Z4839 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 Z1858 116),Z5535,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2665,Z6897,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z315 7),(R Z4136 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z4989,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z5661,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R Z7063 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4500,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5142 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2248,Z5809,Z2248,Z2248⟩,⟨Z3390,Z7299,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4742 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z5286,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2471 64),Z6786,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3635,Z7532,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3955,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R (R Z4861 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1919,Z5566,Z1919,Z1919⟩,⟨(R (R Z2743 u54 54) u61 61),Z6933,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4184 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1217 120),Z5036,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2138,Z5683,Z2138,Z2138⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7130,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z626,Z4562,Z626,Z626⟩,⟨Z1564,(R Z5172 u84 84),Z1564,Z1564⟩,⟨Z2285,Z5858,Z2285,Z2285⟩,⟨Z3455,(R Z7357 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z800,(R (R (R Z4761 u12 12) u76 76) u84 84),Z800,Z800⟩,⟨Z1746,Z5433,Z1746,Z1746⟩,⟨(R u57 Z2524 57),Z6814,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3694,Z7580,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,Z7639,(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R Z4801 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,Z5474,Z1791,Z1791⟩,⟨Z2596,Z6849,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4024 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4889 u12 12) u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1972 u104 104),Z5601,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2815 126),Z6974,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z387,Z4346,Z387,Z387⟩,⟨Z1359,(R Z5095 u84 84),Z1359,Z1359⟩,⟨(R Z2188 u122 122),Z5741,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7205,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4636,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1606,Z5235,Z1606,Z1606⟩,⟨(R u111 Z2336 111),Z6739,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3524,(R Z7463 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3809,(R Z7713 u104 104),(R u65 Z30 65)⟩,⟨Z922,(R (R Z4824 u12 12) u76 76),Z922,Z922⟩,⟨Z1825,Z5509,Z1825,Z1825⟩,⟨(R u116 Z2645 116),Z6885,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z289,Z4088,Z289,Z289⟩,⟨(R u7 Z1135 7),Z4959,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z5634,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2862 127),Z7018,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z462 u12 12),Z4464,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1390 u89 89),(R Z5123 u84 84),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u111 Z2226 111),Z5777,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3355,Z7265,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),Z4696,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z5269,Z1659,Z1659⟩,⟨(R u111 Z2432 111),(R Z6759 u104 104),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3594,Z7511,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R Z7798 u104 104),(R u65 Z63 65)⟩,⟨Z973,(R (R Z4843 u12 12) u76 76),Z973,Z973⟩,⟨(R Z1866 u104 104),Z5542,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6910,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4148 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z4996,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),Z5666,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2961 121),Z7072,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z535,Z4518,Z535,Z535⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5150 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2256,Z5821,Z2256,Z2256⟩,⟨Z3422,Z7309,Z3422,Z3422⟩⟩,⟨⟨Z761,(R (R Z4746 u12 12) u76 76),Z761,Z761⟩,⟨(R u65 Z1704 65),Z5293,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6795,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3645,(R Z7547 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,(R (R Z4866 u12 12) u76 76),Z1058,Z1058⟩,⟨Z1923,Z5572,Z1923,Z1923⟩,⟨Z2757,Z6938,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z336 7),Z4214,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1228 120),Z5045,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5689,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),(R Z7147 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z635,Z4570,Z635,Z635⟩,⟨(R Z1579 u63 63),(R Z5178 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2292 u76 76),Z6715,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3470,(R Z7378 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1755,Z5443,Z1755,Z1755⟩,⟨(R u121 Z2542 121),Z6820,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,Z7589,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,Z7654,(R u1 Z18 1)⟩,⟨Z877,(R (R Z4806 u12 12) u76 76),Z877,Z877⟩,⟨Z1805,Z5481,Z1805,Z1805⟩,⟨(R Z2611 u122 122),(R Z6858 u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4034 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R Z4896 u12 12) u76 76),Z1108,Z1108⟩,⟨(R Z1976 u104 104),Z5610,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2848 u56 56),Z6982,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z401 1),Z4372,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1372,(R Z5104 u84 84),Z1372,Z1372⟩,⟨Z2209,Z5754,Z2209,Z2209⟩,⟨Z3318,(R Z7210 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z685,Z4654,Z685,Z685⟩,⟨(R u64 Z1616 64),Z5248,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u126 Z2380 126),(R Z6743 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3545,Z7490,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,Z7734,(R u65 Z34 65)⟩,⟨Z938,(R (R Z4829 u12 12) u76 76),Z938,Z938⟩,⟨Z1833,Z5522,Z1833,Z1833⟩,⟨(R u116 Z2649 116),Z6889,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z296,Z4100,Z296,Z296⟩,⟨(R u7 Z1143 7),Z4977,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,Z5648,Z2041,Z2041⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7037,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u90 Z483 90),Z4476,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1399,(R Z5130 u84 84),Z1399,Z1399⟩,⟨(R u111 Z2233 111),Z5790,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3373,(R Z7273 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5273,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6769,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3609,Z7515,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R Z7811 u104 104),(R u65 Z67 65)⟩,⟨Z981,(R (R Z4849 u12 12) u76 76),Z981,Z981⟩,⟨Z1879,Z5549,Z1879,Z1879⟩,⟨(R u116 Z2706 116),Z6920,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4160 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,Z5008,Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z5672,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z7076,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4530,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1487,(R Z5157 u84 84),Z1487,Z1487⟩,⟨Z2270,Z5833,Z2270,Z2270⟩,⟨Z3428,(R Z7327 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z782,(R (R (R Z4753 u12 12) u76 76) u84 84),Z782,Z782⟩,⟨Z1723,Z5301,Z1723,Z1723⟩,⟨Z2493,(R Z6801 u104 104),Z2493,Z2493⟩,⟨Z3663,Z7568,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z3992 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1072,(R (R Z4871 u12 12) u76 76),Z1072,Z1072⟩,⟨Z1931,Z5582,Z1931,Z1931⟩,⟨(R Z2766 u125 125),Z6947,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4224,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5059 u84 84),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2166,Z5696,Z2166,Z2166⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7158 u104 104),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z647,Z4590,Z647,Z647⟩,⟨(R u127 Z1583 127),Z5210,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2313,Z6720,Z2313,Z2313⟩,⟨Z3489,Z7411,Z3489,Z3489⟩⟩,⟨⟨Z811,(R (R Z4772 u12 12) u76 76),Z811,Z811⟩,⟨Z1759,Z5447,Z1759,Z1759⟩,⟨(R u121 Z2550 121),Z6829,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3718,Z7593,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,Z7691,(R u65 Z22 65)⟩,⟨(R u90 Z895 90),(R (R Z4811 u12 12) u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1815,Z5489,Z1815,Z1815⟩,⟨Z2633,(R Z6864 u104 104),Z2633,Z2633⟩⟩,⟨⟨Z266,(R Z4052 u84 84),Z266,Z266⟩,⟨Z1118,(R Z4912 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1987 7),Z5617,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2852 120),Z6988,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4408,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,(R Z5108 u84 84),Z1376,Z1376⟩,⟨Z2217,Z5762,Z2217,Z2217⟩,⟨Z3326,(R Z7222 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z696,Z4668,Z696,Z696⟩,⟨Z1638,Z5254,Z1638,Z1638⟩,⟨(R u126 Z2388 126),Z6749,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3551,Z7494,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R Z7749 u104 104),(R u1 Z38 1)⟩,⟨Z958,(R (R Z4833 u12 12) u76 76),Z958,Z958⟩,⟨Z1848,Z5526,Z1848,Z1848⟩,⟨Z2656,Z6893,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z305 7),Z4116,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z4983,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2055 u56 56),Z5656,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2939 57),Z7058,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,Z4490,Z493,Z493⟩,⟨(R u90 Z1421 90),(R Z5138 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2243,Z5798,Z2243,Z2243⟩,⟨Z3384,Z7294,Z3384,Z3384⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4738 u12 12) u76 76),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u65 Z1689 65),Z5279,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6775,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,⟨Z3620,Z7522,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3898,(R Z7823 u104 104),(R u65 Z71 65)⟩,⟨(R Z992 u52 52),(R (R Z4855 u12 12) u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1897,Z5557,Z1897,Z1897⟩,⟨Z2731,Z6924,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z328 71),(R Z4170 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u56 56),Z5017,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2126 121),Z5678,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),(R Z7090 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z615,Z4548,Z615,Z615⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5165 u84 84),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2276,Z5843,Z2276,Z2276⟩,⟨Z3447,Z7334,Z3447,Z3447⟩⟩,⟨⟨Z788,(R (R (R Z4757 u12 12) u76 76) u84 84),Z788,Z788⟩,⟨Z1734,Z5419,Z1734,Z1734⟩,⟨(R u57 Z2512 57),Z6810,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3677,(R Z7573 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4004 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1076,(R (R Z4877 u12 12) u76 76),Z1076,Z1076⟩,⟨(R (R Z1949 u46 46) u54 54),Z5590,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),Z6959,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4240,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5063 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2173,Z5715,Z2173,Z2173⟩,⟨(R (R Z3120 u122 122) u128 128),Z7174,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z652,Z4603,Z652,Z652⟩,⟨(R u127 Z1589 127),Z5220,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6730,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,Z7430,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4776 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1763,Z5456,Z1763,Z1763⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6835,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3733,(R Z7607 u104 104),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3741,(R Z7623 u104 104),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z4782 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,Z5466,Z1787,Z1787⟩,⟨(R u116 Z2587 116),Z6844,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨Z194,(R (R Z4018 u12 12) u76 76),Z194,Z194⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4884 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1968,Z5596,Z1968,Z1968⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6967,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4340,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1352,(R Z5071 u84 84),Z1352,Z1352⟩,⟨(R Z2185 u122 122),Z5733,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7202,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4627,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1597 127),Z5229,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2330,Z6735,Z2330,Z2330⟩,⟨Z3519,Z7449,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,Z7705,(R u65 Z27 65)⟩,⟨(R u90 Z910 90),(R (R Z4817 u12 12) u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1820,Z5497,Z1820,Z1820⟩,⟨(R u116 Z2642 116),(R Z6874 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z285,Z4078,Z285,Z285⟩,⟨(R Z1128 u94 94),Z4930,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5630,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u120 Z2857 120),Z7009,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z440,Z4444,Z440,Z440⟩,⟨Z1387,(R Z5118 u84 84),Z1387,Z1387⟩,⟨Z2223,Z5770,Z2223,Z2223⟩,⟨Z3351,Z7250,Z3351,Z3351⟩⟩,⟨⟨(R Z704 u94 94),Z4686,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5264,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2396,Z6754,Z2396,Z2396⟩,⟨Z3589,Z7505,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,Z7765,(R u1 Z44 1)⟩,⟨Z969,(R (R Z4840 u12 12) u76 76),Z969,Z969⟩,⟨Z1859,Z5536,Z1859,Z1859⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6900,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4142 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z4991,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2091 57),Z5663,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7064,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z517 u12 12),Z4508,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1447,(R Z5146 u84 84),Z1447,Z1447⟩,⟨Z2250,Z5812,Z2250,Z2250⟩,⟨Z3412,Z7300,Z3412,Z3412⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4743 u12 12) u76 76),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u65 Z1700 65),Z5288,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,(R Z6788 u104 104),Z2472,Z2472⟩,⟨Z3639,Z7539,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3974 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R Z4862 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1920,Z5567,Z1920,Z1920⟩,⟨(R (R Z2744 u54 54) u61 61),Z6934,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4204,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,Z5037,Z1222,Z1222⟩,⟨Z2151,Z5685,Z2151,Z2151⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7132 u104 104),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z628,Z4564,Z628,Z628⟩,⟨Z1574,(R Z5173 u84 84),Z1574,Z1574⟩,⟨Z2289,Z5864,Z2289,Z2289⟩,⟨Z3456,Z7358,Z3456,Z3456⟩⟩,⟨⟨Z804,(R (R (R Z4762 u12 12) u76 76) u84 84),Z804,Z804⟩,⟨Z1749,Z5434,Z1749,Z1749⟩,⟨(R u121 Z2535 121),Z6817,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,Z7581,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,Z7644,(R u1 Z15 1)⟩,⟨(R Z859 u89 89),(R (R Z4802 u12 12) u76 76),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1797,Z5475,Z1797,Z1797⟩,⟨(R u116 Z2598 116),Z6852,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4026 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R Z4890 u12 12) u76 76),Z1103,Z1103⟩,⟨(R Z1973 u104 104),Z5606,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2816 126),Z6975,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4348,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1361,(R Z5100 u84 84),Z1361,Z1361⟩,⟨Z2189,Z5743,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7206,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z679,Z4644,Z679,Z679⟩,⟨Z1611,Z5240,Z1611,Z1611⟩,⟨Z2339,Z6740,Z2339,Z2339⟩,⟨Z3525,Z7464,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,Z7714,(R u65 Z31 65)⟩,⟨Z924,(R (R Z4826 u12 12) u76 76),Z924,Z924⟩,⟨Z1827,Z5514,Z1827,Z1827⟩,⟨(R u116 Z2646 116),Z6886,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z293,Z4092,Z293,Z293⟩,⟨(R u7 Z1137 7),Z4960,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5636,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u127 Z2865 127),Z7023,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4469,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1391 u89 89),(R Z5125 u84 84),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u111 Z2228 111),Z5781,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3357,(R Z7267 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),Z4702,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z5270,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z6760,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3595,Z7512,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,Z7799,(R u65 Z64 65)⟩,⟨Z975,(R (R Z4844 u12 12) u76 76),Z975,Z975⟩,⟨Z1871,Z5544,Z1871,Z1871⟩,⟨(R u116 Z2700 116),(R Z6912 u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4150 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z4998,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),Z5667,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7073,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z540 u76 76),Z4520,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5151 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2259,Z5823,Z2259,Z2259⟩,⟨Z3424,Z7313,Z3424,Z3424⟩⟩,⟨⟨Z774,(R (R Z4747 u12 12) u76 76),Z774,Z774⟩,⟨Z1706,Z5294,Z1706,Z1706⟩,⟨(R u111 Z2481 111),Z6796,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3647,Z7548,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1064,(R (R Z4868 u12 12) u76 76),Z1064,Z1064⟩,⟨Z1924,Z5573,Z1924,Z1924⟩,⟨Z2758,Z6939,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z337 7),Z4216,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),Z5049,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5691,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z7148,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z641,Z4571,Z641,Z641⟩,⟨Z1580,(R Z5181 u84 84),Z1580,Z1580⟩,⟨(R Z2293 u76 76),Z6716,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3471,Z7399,Z3471,Z3471⟩⟩,⟨⟨Z808,(R (R Z4769 u12 12) u76 76),Z808,Z808⟩,⟨Z1756,Z5444,Z1756,Z1756⟩,⟨(R u121 Z2544 121),Z6821,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3712,Z7590,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R Z7662 u104 104),(R u65 Z19 65)⟩,⟨(R Z885 u26 26),(R (R Z4807 u12 12) u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1808,Z5482,Z1808,Z1808⟩,⟨Z2613,Z6859,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4036 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,(R (R Z4899 u12 12) u76 76),Z1109,Z1109⟩,⟨Z1977,Z5612,Z1977,Z1977⟩,⟨(R (R Z2849 u56 56) u63 63),Z6983,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u1 Z402 1),Z4376,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1373,(R Z5105 u84 84),Z1373,Z1373⟩,⟨(R Z2210 u47 47),Z5755,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3319,Z7215,Z3319,Z3319⟩⟩,⟨⟨Z687,Z4655,Z687,Z687⟩,⟨Z1623,Z5249,Z1623,Z1623⟩,⟨(R u126 Z2382 126),Z6744,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3546,Z7491,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3825,Z7741,Z35⟩,⟨Z940,(R (R Z4830 u12 12) u76 76),Z940,Z940⟩,⟨Z1836,Z5523,Z1836,Z1836⟩,⟨Z2651,Z6890,Z2651,Z2651⟩⟩,⟨⟨Z297,Z4103,Z297,Z297⟩,⟨(R u7 Z1145 7),Z4979,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2048,Z5653,Z2048,Z2048⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7048 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u90 Z485 90),Z4480,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1401,(R Z5131 u84 84),Z1401,Z1401⟩,⟨(R u111 Z2234 111),Z5794,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3375,Z7274,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4734 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1674 1),Z5275,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u111 Z2440 111),Z6771,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3610,Z7516,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,Z7814,(R u65 Z68 65)⟩,⟨Z982,(R (R Z4851 u12 12) u76 76),Z982,Z982⟩,⟨Z1883,Z5551,Z1883,Z1883⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6921,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4162 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,Z5010,Z1193,Z1193⟩,⟨(R u121 Z2121 121),Z5673,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),(R Z7077 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z545,Z4532,Z545,Z545⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5158 u84 84),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2271,Z5838,Z2271,Z2271⟩,⟨Z3430,Z7328,Z3430,Z3430⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4754 u12 12) u76 76) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1724,Z5303,Z1724,Z1724⟩,⟨(R (R Z2506 u104 104) u128 128),Z6802,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3665,Z7569,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3996 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1073,(R (R Z4872 u12 12) u76 76),Z1073,Z1073⟩,⟨Z1937,Z5587,Z1937,Z1937⟩,⟨(R Z2767 u125 125),Z6950,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4234,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5060 u84 84),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2167,Z5698,Z2167,Z2167⟩,⟨(R u116 Z3105 116),(R Z7163 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z649,Z4592,Z649,Z649⟩,⟨Z1585,Z5212,Z1585,Z1585⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6724,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3498,Z7416,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4773 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,Z5448,Z1760,Z1760⟩,⟨(R u121 Z2551 121),Z6831,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3719,Z7598,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R Z7692 u104 104),(R u65 Z23 65)⟩,⟨Z897,(R (R Z4813 u12 12) u76 76),Z897,Z897⟩,⟨Z1816,Z5490,Z1816,Z1816⟩,⟨(R Z2634 u52 52),Z6865,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z267,Z4056,Z267,Z267⟩,⟨(R Z1123 u94 94),(R Z4914 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),Z5618,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6993,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4416,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1377,(R Z5109 u84 84),Z1377,Z1377⟩,⟨Z2219,Z5764,Z2219,Z2219⟩,⟨Z3328,Z7232,Z3328,Z3328⟩⟩,⟨⟨(R Z699 u94 94),Z4675,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1640,Z5256,Z1640,Z1640⟩,⟨(R u126 Z2390 126),Z6750,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3572,Z7495,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,Z7750,(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R (R Z4834 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1852 116),Z5527,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2657,Z6894,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z306 7),(R Z4124 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),Z4984,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2056 u56 56),Z5657,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2941 57),Z7059,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z506,Z4492,Z506,Z506⟩,⟨(R u90 Z1424 90),(R Z5139 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2244,Z5800,Z2244,Z2244⟩,⟨Z3385,Z7295,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4739 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z5281,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z6781,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,⟨Z3627,Z7523,Z3627,Z3627⟩⟩⟩,⟨⟨⟨Z87,(R Z3903 u84 84),Z87,Z87⟩,⟨Z1023,(R (R Z4857 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1898,Z5559,Z1898,Z1898⟩,⟨Z2735,Z6925,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z329 71),(R Z4172 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u56 56),Z5019,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2128 121),Z5680,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7100,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z620,Z4554,Z620,Z620⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5166 u84 84),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2279,Z5845,Z2279,Z2279⟩,⟨Z3451,Z7337,Z3451,Z3451⟩⟩,⟨⟨Z794,(R (R (R Z4758 u12 12) u76 76) u84 84),Z794,Z794⟩,⟨Z1735,Z5424,Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z6811,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3689,Z7574,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4006 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1077,(R (R Z4878 u12 12) u76 76),Z1077,Z1077⟩,⟨(R (R Z1950 u46 46) u54 54),Z5591,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6961,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4248,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R Z5064 u84 84),Z1341,Z1341⟩,⟨Z2175,Z5723,Z2175,Z2175⟩,⟨(R u126 Z3207 126),Z7176,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z653,Z4606,Z653,Z653⟩,⟨Z1591,Z5225,Z1591,Z1591⟩,⟨(R (R Z2321 u47 47) u61 61),Z6731,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3505,Z7437,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4777 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1764,Z5457,Z1764,Z1764⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6839,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3735,Z7608,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34348 ok34348)
