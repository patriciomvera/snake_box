import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s32393 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 981879286095626284) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 7896161321232462676012) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 46734143692867) (lf 1103489670777962516) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407411962027) (lf 101165136543766) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81000834017446539126980612) (lf 1053944574500093963) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846773498580074636) (lf 8855274924974350483510) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990904631520952460) (lf 7305586267904576503816) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905574121656) (lf 12348489760) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10182981046450943836164) (lf 1117010364661170262) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857885867424759972) (lf 8855464078357723643962) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917878962176198) (lf 5682272791614206427148) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3440941) (lf 8560118003799113007142) (lf 3440941) (lf 3440941))) (node (node (lf 86322065875085) (lf 8855301932278463594524) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559227) (lf 1117018059967332424) (lf 12953559227) (lf 12953559227)) (node (lf 6778806307) (lf 6125012668180596998164) (lf 6778806307) (lf 6778806307)) (node (lf 3285391) (lf 118760409858116) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 864790088797028363) (lf 1597603) (lf 1597603)) (node (lf 7046733833) (lf 7527091336166825705524) (lf 7046733833) (lf 7046733833)) (node (lf 1026937276495052932) (lf 134704670638112) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175194287) (lf 882790193923620890) (lf 16175194287) (lf 16175194287))) (node (node (lf 647215) (lf 1026926274868150283) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 1053942375476953142) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 7453223270889304653832) (lf 16040714439) (lf 16040714439)) (node (lf 211114286514240) (lf 6272640672762163413028) (lf 211114286514240) (lf 211114286514240))) (node (node (lf 10256777031044682629126) (lf 1117021358502264839) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 100617327796375) (lf 8412634137495366893632) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 765688905285763084) (lf 16711885013) (lf 16711885013)) (node (lf 3473723) (lf 101166478721066) (lf 3473723) (lf 3473723))) (node (node (lf 10671579287) (lf 8855401011470265925660) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405495) (lf 8634040113371674230868) (lf 106115691405495) (lf 106115691405495)) (node (lf 13134550210374361710628) (lf 891794094777696276) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3539321))) (node (node (node (lf 13221601413) (lf 1116991671687872523) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649251) (lf 7822284277342989189172) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933166964745) (lf 16443179064) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175186096) (lf 91269800181786) (lf 16175186096) (lf 16175186096))) (node (node (lf 7600842271574581133446) (lf 119856096297032) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 8855464076158700388406) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134467) (lf 6494019600652427411464) (lf 14430134467) (lf 14430134467)) (node (lf 3162383) (lf 8560054952304818077732) (lf 3162383) (lf 3162383))) (node (node (lf 14564139145) (lf 6715425576528734748700) (lf 14564139145) (lf 14564139145)) (node (lf 8120639541) (lf 8634058116775067467840) (lf 8120639541) (lf 8120639541)) (node (lf 1810651) (lf 7231871351402665394188) (lf 1810651) (lf 1810651)) (node (lf 3490125) (lf 7453367408067613327408) (lf 3490125) (lf 3490125))) (node (node (lf 15235063971) (lf 9150395803058917769260) (lf 15235063971) (lf 15235063971)) (node (lf 35738356228145) (lf 9150666042126304673878) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040878279) (lf 101165002326036) (lf 16040878279) (lf 16040878279)) (lf 819740903416971292))) (node (node (node (lf 79174032212100) (lf 1080963973643681803) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351104630041640972) (lf 7896161325630509187124) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206375243971) (lf 630578716770140168) (lf 129206375243971) (lf 129206375243971)) (node (lf 134155586912434) (lf 8781650062872800903194) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 10403094675) (lf 1117004867103031372) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 1026922976333332538) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 108860778528776) (lf 119311307415701) (lf 119311307415701)) (node (lf 3375389) (lf 107763145932836) (lf 3375389) (lf 3375389))) (node (node (lf 120407060603027) (lf 8633895967397272535068) (lf 120407060603027) (lf 120407060603027)) (node (lf 32439015923739) (lf 981901273039798344) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 8560117989505461846028) (lf 1827031) (lf 1827031)) (node (lf 3490139) (lf 8560172056890246201400) (lf 3490139) (lf 3490139))) (node (node (lf 125906229436579) (lf 8043645201829859950636) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115490054320) (lf 1103478674856214536) (lf 106115490054320) (lf 106115490054320)) (node (lf 66528037642313) (lf 747680004065984534) (lf 66528037642313) (lf 66528037642313)) (lf 1080949681804935196)))) (node (node (node (node (lf 1204357) (lf 1080958476085461003) (lf 1204357) (lf 1204357)) (node (lf 7046750245) (lf 8634040091381441675308) (lf 7046750245) (lf 7046750245)) (node (lf 55531042086981) (lf 134700240994326) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857656139946) (lf 108861718052886) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 112710479126669) (lf 1116994971229945914) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 7822284278442500816950) (lf 7449485359) (lf 7449485359)) (node (lf 120960037978252) (lf 6125012661583527231496) (lf 120960037978252) (lf 120960037978252)) (node (lf 2007229) (lf 972881979022753824) (lf 2007229) (lf 2007229))) (node (node (lf 117110136283283) (lf 1080983764853276683) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 9150666026733141884986) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603593) (lf 6051225687487578062860) (lf 48934106603593) (lf 48934106603593)) (node (lf 3375413) (lf 107763280150566) (lf 3375413) (lf 3375413))) (node (node (lf 990895282651873428) (lf 963856087936204828) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 8855392030659290234956) (lf 12953559221) (lf 12953559221)) (node (lf 15369789603) (lf 7010456383720266088468) (lf 15369789603) (lf 15369789603)) (node (lf 3359091) (lf 8560262135479863541828) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409359877) (lf 918833289358835764) (lf 1409359877) (lf 1409359877)) (node (lf 7046897673) (lf 8412535051706494795828) (lf 7046897673) (lf 7046897673)) (node (lf 47833655337027) (lf 16443015204) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040943823) (lf 972862187813208090) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302673) (lf 1080969472745799744) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 8855355989767643299894) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 8560027915313891016712) (lf 5839167571) (lf 5839167571)) (node (lf 3285391) (lf 7305658340891777351716) (lf 3285391) (lf 3285391))) (node (node (lf 12282224791) (lf 1117024657037197319) (lf 12282224791) (lf 12282224791)) (node (lf 828762948696850582) (lf 7896161332227578953792) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1558297154224275530) (lf 891789696731185164) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3547567) (lf 108863060230186) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 8855464061865049227292) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372719) (lf 9150566961834990714964) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108474179749) (lf 6493992585651732906004) (lf 128108474179749) (lf 128108474179749)) (lf 3383707))) (node (node (node (lf 1105927) (lf 864791188308672523) (lf 1105927) (lf 1105927)) (node (lf 8633913991695816810634) (lf 8633941016587685855284) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57729259970569) (lf 16443277380) (lf 57729259970569) (lf 57729259970569)) (node (lf 974931) (lf 8560054946807259938842) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 131950455947336) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 9150666024534118629430) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8043744303020015894674) (lf 8781415865796572561416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293455) (lf 7305703376888051138596) (lf 3293455) (lf 3293455))) (node (node (lf 972878684649324680) (lf 7822230220953321111580) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12416639157) (lf 8855464081656258527296) (lf 12416639157) (lf 12416639157)) (node (lf 1810645) (lf 6789167508031340363788) (lf 1810645) (lf 1810645)) (node (lf 3424597) (lf 7969885249331675054128) (lf 3424597) (lf 3424597))) (node (node (lf 12013887651) (lf 7896026213243641315372) (lf 12013887651) (lf 12013887651)) (node (lf 4362592289) (lf 9150639022727563657306) (lf 4362592289) (lf 4362592289)) (node (lf 130857454813382) (lf 108861583835156) (lf 130857454813382) (lf 130857454813382)) (lf 85770967253020))) (node (node (node (lf 352267) (lf 1116992772475125814) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 8043744285419708792884) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634004080183119200394) (lf 6493884492663606050824) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007221) (lf 1044925280483049504) (lf 2007221) (lf 2007221))) (node (node (lf 12013723795) (lf 1053958868151468043) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 7822338323837052616762) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002017000365523092) (lf 127552476479496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3490077) (lf 8560289139485441769508) (lf 3490077) (lf 3490077))) (node (node (lf 8043492070650799079562) (lf 837755297430192156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414162721943142426) (lf 1117009263874179144) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967070935) (lf 7969885229540465754124) (lf 14967070935) (lf 14967070935)) (node (lf 3375461) (lf 118759604551736) (lf 3375461) (lf 3375461))) (node (node (lf 125906229436549) (lf 9150449846254446313516) (lf 125906229436549) (lf 125906229436549)) (node (lf 5033746499) (lf 1103509461182251016) (lf 5033746499) (lf 5033746499)) (node (lf 16175145189) (lf 6493992586751244533782) (lf 16175145189) (lf 16175145189)) (lf 1116978478823964700)))) (node (node (node (node (lf 1204359) (lf 1116987273641295883) (lf 1204359) (lf 1204359)) (node (lf 3825524745) (lf 8855464070661142249516) (lf 3825524745) (lf 3825524745)) (node (lf 125908377182403) (lf 134700509429786) (lf 125908377182403) (lf 125908377182403)) (node (lf 1957999) (lf 127553416003606) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 105562444988480) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 8633941017687197483062) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 765686706262507528) (lf 7449731147) (lf 7449731147)) (node (lf 1949918) (lf 972886377069330464) (lf 1949918) (lf 1949918))) (node (node (lf 12147925125) (lf 1117012563684425818) (lf 12147925125) (lf 12147925125)) (node (lf 34638307581975) (lf 981890277923422272) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 6789095450437302304780) (lf 14564384981) (lf 14564384981)) (node (lf 3506485) (lf 6789194546121779052586) (lf 3506485) (lf 3506485))) (node (node (lf 2214846491) (lf 1080949679992668188) (lf 2214846491) (lf 2214846491)) (node (lf 12685058205) (lf 8855419052257054507084) (lf 12685058205) (lf 12685058205)) (node (lf 15772442819) (lf 84672327663636) (lf 15772442819) (lf 15772442819)) (node (lf 3539315) (lf 127556637229126) (lf 3539315) (lf 3539315)))) (node (node (node (lf 2483200005) (lf 1026919677798285323) (lf 2483200005) (lf 2483200005)) (node (lf 58827831877675) (lf 7084387492795500675124) (lf 58827831877675) (lf 58827831877675)) (node (lf 12027664485213765386246) (lf 1103483074916057126) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1958095) (lf 6789140494130157486106) (lf 1958095) (lf 1958095))) (node (node (lf 1433739) (lf 1116998269764829248) (lf 1433739) (lf 1433739)) (node (lf 7583703085) (lf 9150539923744552026166) (lf 7583703085) (lf 7583703085)) (node (lf 5839151123) (lf 6789149491433807593480) (lf 5839151123) (lf 5839151123)) (node (lf 3178761) (lf 8191102056431446442020) (lf 3178761) (lf 3178761))) (node (node (lf 12416376981) (lf 6715389547731715719196) (lf 12416376981) (lf 12416376981)) (node (lf 35737953558581) (lf 8855392024062220468288) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610245066955) (lf 6272631652368769122316) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342663) (lf 130853293113386) (lf 3342663) (lf 3342663))) (node (node (lf 1297071879269629968) (lf 9150666010240467468316) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12953575583) (lf 9150639019429028773972) (lf 12953575583) (lf 12953575583)) (node (lf 1099004218327990436) (lf 8781415872393642328084) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 131950455947275))) (node (node (node (lf 581639) (lf 954863185621057590) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 954862082686779444) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 16443326538) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 101165404979226) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 136347495497739) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 8412580091001303466042) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522515988) (lf 8560081958509419560968) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162391) (lf 8560081973902582349860) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 8855247889082935050268) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622839) (lf 9150666030031676768320) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 7010555458514021908492) (lf 14832803997) (lf 14832803997)) (node (lf 3359063) (lf 118759067680816) (lf 3359063) (lf 3359063))) (node (node (lf 55528357404707) (lf 837764093523214380) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115691421881) (lf 9150666049822886068324) (lf 106115691421881) (lf 106115691421881)) (node (lf 130857051930790) (lf 127553281785876) (lf 130857051930790) (lf 130857051930790)) (lf 954848888546885643))) (node (node (node (lf 1400971) (lf 918836587893719098) (lf 1400971) (lf 1400971)) (node (lf 103915728511141) (lf 9150566944242804670516) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 5682263782215928414216) (lf 1679437) (lf 1679437)) (node (lf 2039929) (lf 1071950177184858144) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1117009264881107028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139475112869908) (lf 7896161328929044070458) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232641372183) (lf 6051198665889813790732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244321) (lf 6789194543922755797030) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 9150422815860589019164) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 1080981565829988424) (lf 105015911276699) (lf 105015911276699)) (node (lf 14899970264) (lf 118756651761676) (lf 14899970264) (lf 14899970264)) (node (lf 3506533) (lf 8560289150480558047288) (lf 3506533) (lf 3506533))) (node (node (lf 1026919682161262724) (lf 981879282807144492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15235326147) (lf 1103475376589717516) (lf 15235326147) (lf 15235326147)) (node (lf 1925227) (lf 91269531746326) (lf 1925227) (lf 1925227)) (lf 837764098019508268)))) (node (node (node (node (lf 1335435) (lf 819754097556504628) (lf 1335435) (lf 1335435)) (node (lf 3288637449) (lf 9150666019036560490540) (lf 3288637449) (lf 3288637449)) (node (lf 125908377182341) (lf 134701180551200) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175194347) (lf 747682203089240090) (lf 16175194347) (lf 16175194347))) (node (node (lf 7527046286980976582794) (lf 954868683447631936) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 954863182198407222) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 6493992579054663139336) (lf 13893198023) (lf 13893198023)) (node (lf 15973728446) (lf 15570108448) (lf 15973728446) (lf 15973728446))) (node (node (lf 7822230220957683957892) (lf 1080989264223535204) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091751) (lf 1116998268757803072) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777879) (lf 84671790792716) (lf 1777879) (lf 1777879)) (node (lf 3326265) (lf 96768432144426) (lf 3326265) (lf 3326265))) (node (node (lf 4228112411) (lf 9150503880653881835548) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 8855491109851092566092) (lf 35738356244535) (lf 35738356244535)) (node (lf 55531981545509) (lf 765693303332274196) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424633) (lf 130855440597066) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074084997) (lf 1080962874132037639) (lf 11074084997) (lf 11074084997)) (node (lf 129204361732267) (lf 8855274923874838855732) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166964805) (lf 1103489672657010736) (lf 48933166964805) (lf 48933166964805)) (node (lf 1657386792662138928) (lf 6272640667264605274138) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1695879) (lf 112159514787912) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 8634058111277509328950) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 7969741112153366380552) (lf 14698586323) (lf 14698586323)) (node (lf 3195149) (lf 6789167521225479897124) (lf 3195149) (lf 3195149))) (node (node (lf 14564139159) (lf 8412490002516081475612) (lf 14564139159) (lf 14564139159)) (node (lf 66524816023607) (lf 8634040102376557953088) (lf 66524816023607) (lf 66524816023607)) (node (lf 999920078253867162) (lf 7231862344203410636812) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293515) (lf 8560118009296671146032) (lf 3293515) (lf 3293515))) (node (node (lf 2886000675) (lf 7822230229749414133804) (lf 2886000675) (lf 2886000675)) (node (lf 12819292335) (lf 8855464093750886432854) (lf 12819292335) (lf 12819292335)) (node (lf 15638225063) (lf 7969786154746709934100) (lf 15638225063) (lf 15638225063)) (lf 810733698323546123))) (node (node (node (lf 1630343) (lf 1026920777309929483) (lf 1630343) (lf 1630343)) (node (lf 11068262641749675245580) (lf 1080962874132201524) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 99739700883462732043010058) (lf 16443621486) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 7969885237237047148570) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 1053954472319729740) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 918836583665827898) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530389) (lf 8560117987306438590472) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326231) (lf 101166076067876) (lf 3326231) (lf 3326231))) (node (node (lf 87421711769747) (lf 819740898920677404) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 1053954470104891464) (lf 16711688377) (lf 16711688377)) (node (lf 14967070927) (lf 8560081960708442816524) (lf 14967070927) (lf 14967070927)) (node (lf 3359067) (lf 8560289146082511536176) (lf 3359067) (lf 3359067))) (node (node (lf 55528894341157) (lf 864785691287486508) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194305118384) (lf 1103464381204840456) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7584161893) (lf 693636808134836246) (lf 7584161893) (lf 7584161893)) (lf 981870490002604060))) (node (node (node (lf 42333143932933) (lf 981886979388424203) (lf 42333143932933) (lf 42333143932933)) (node (lf 846773498580123812) (lf 9150639001836842729524) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 182524098150412) (lf 675614713043927048) (lf 182524098150412) (lf 182524098150412)) (node (lf 8120901689) (lf 11811553312) (lf 8120901689) (lf 8120901689))) (node (node (lf 29139004465157) (lf 1080981567373705302) (lf 29139004465157) (lf 29139004465157)) (node (lf 99517816152213) (lf 8412679170193105797178) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 7010429357724455305228) (lf 122610110881991) (lf 122610110881991)) (node (lf 3457321) (lf 8191147093527231856678) (lf 3457321) (lf 3457321))) (node (node (lf 18143888187405) (lf 7896071240443822080028) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844221082) (lf 1080983764853276744) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1802456) (lf 5682272796012252938260) (lf 1802456) (lf 1802456)) (node (lf 3441003) (lf 130854635290686) (lf 3441003) (lf 3441003))) (node (node (lf 3691372583) (lf 8412634126500250615852) (lf 3691372583) (lf 3691372583)) (node (lf 14161633475) (lf 134700106776596) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545428901930) (lf 7305703369191469744150) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 94567328710700))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1026915282369413164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 8634031084182186917932) (lf 3288653861) (lf 3288653861)) (node (lf 46734412161093) (lf 1103492969312894996) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411765419) (lf 8560117995003019984918) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95117487743109) (lf 1053944576715079738) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719403) (lf 9150422830154240180278) (lf 3288719403) (lf 3288719403)) (node (lf 112713499443340) (lf 82472499068936) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905573990584) (lf 972878680487821344) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10537312403) (lf 1026940568519524363) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424759956) (lf 9150611983537613340730) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917878962176150) (lf 6051207673089068548108) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3457325) (lf 7305766428382346068006) (lf 3457325) (lf 3457325))) (node (node (lf 103914386186381) (lf 9150449837458353291292) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107381) (lf 1080992560946430024) (lf 12685107381) (lf 12685107381)) (node (lf 1876195) (lf 6272586620770541846548) (lf 1876195) (lf 1876195)) (node (lf 3309935) (lf 122058944790596) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7158066364012550996100) (lf 864790093830291508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606665) (lf 7822239241346715402292) (lf 3825606665) (lf 3825606665)) (node (lf 8412670172895966150788) (lf 1103475378200330276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175194319) (lf 891797393312579610) (lf 16175194319) (lf 16175194319))) (node (node (lf 81605370723245044590002182) (lf 1026926277485690944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1080963973643829302) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 90169080578056) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 6494001601647080685604) (lf 3162371) (lf 3162371))) (node (node (lf 10256777044239291965446) (lf 1117021359509012586) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642742935) (lf 8633995066380284166208) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040025) (lf 828739301008474124) (lf 2040025) (lf 2040025)) (node (lf 3506491) (lf 8560118005998136262698) (lf 3506491) (lf 3506491))) (node (node (lf 12819095707) (lf 9150548916650155622428) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405487) (lf 8855401042256591503444) (lf 106115691405487) (lf 106115691405487)) (node (lf 1603336999258325028) (lf 9932374036) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 1116991672963498036) (lf 11074183301) (lf 11074183301)) (node (lf 129205167022243) (lf 7896071253637961613364) (lf 129205167022243) (lf 129205167022243)) (node (lf 57729259986953) (lf 1103509464403476536) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507124957360) (lf 6494019610548032061466) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1187857) (lf 125353386082376) (lf 1187857) (lf 1187857)) (node (lf 132504104607889) (lf 9150611981338590085174) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134419) (lf 6789167505832317108232) (lf 14430134419) (lf 14430134419)) (node (lf 3211535) (lf 6789194542823244169252) (lf 3211535) (lf 3211535))) (node (node (lf 101165137297544) (lf 6862999529118679597084) (lf 101165137297544) (lf 101165137297544)) (node (lf 8120705081) (lf 8855419045659984740416) (lf 8120705081) (lf 8120705081)) (node (lf 14832853205) (lf 7305658327697637818380) (lf 14832853205) (lf 14832853205)) (node (lf 3539277) (lf 107763951239216) (lf 3539277) (lf 3539277))) (node (node (lf 11476983971) (lf 7084369473998944649260) (lf 11476983971) (lf 11476983971)) (node (lf 35738356228129) (lf 8855464095949909688410) (lf 35738356228129) (lf 35738356228129)) (node (lf 16040878247) (lf 8560117993903508357140) (lf 16040878247) (lf 16040878247)) (lf 837755301926486044))) (node (node (node (lf 1138699) (lf 1080963975456096310) (lf 1138699) (lf 1138699)) (node (lf 1351106279510409228) (lf 8043735278220454035508) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129207314784459) (lf 6051162634893771505672) (lf 129207314784459) (lf 129207314784459)) (node (lf 2040053) (lf 765702099425329184) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 963886874261880843) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 1053944574500208698) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 111059801817096) (lf 121510330671253) (lf 121510330671253)) (node (lf 3391773) (lf 108862657576996) (lf 3391773) (lf 3391773))) (node (node (lf 120409073885339) (lf 8855256896282189807644) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629418) (lf 1026937269984591944) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967038111) (lf 107761535320076) (lf 14967038111) (lf 14967038111)) (node (lf 3539291) (lf 108863999754296) (lf 3539291) (lf 3539291))) (node (node (lf 99517413499013) (lf 8412580083304722071596) (lf 99517413499013) (lf 99517413499013)) (node (lf 1597507) (lf 1103483072902791176) (lf 1597507) (lf 1597507)) (node (lf 8121098345) (lf 10066591766) (lf 8121098345) (lf 8121098345)) (lf 1116978477548142599)))) (node (node (node (node (lf 1335429) (lf 1080958477897957420) (lf 1335429) (lf 1335429)) (node (lf 3825606695) (lf 8855401020266358947884) (lf 3825606695) (lf 3825606695)) (node (lf 55531042021381) (lf 1103483073842315286) (lf 55531042021381) (lf 55531042021381)) (node (lf 130857655943338) (lf 8781541974282720559126) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 112711552868493) (lf 1116994970222805003) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 7896071254737473241142) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 6272586614173472079880) (lf 1695823) (lf 1695823)) (node (lf 1810621) (lf 13153894432) (lf 1810621) (lf 1810621))) (node (node (lf 10537312389) (lf 1080983766665396314) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 918839882200711232) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 6125012663782550487052) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391797) (lf 108862791794726) (lf 3391797) (lf 3391797))) (node (node (lf 990895282651873420) (lf 981870486714122268) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559213) (lf 9150539935839179931724) (lf 12953559213) (lf 12953559213)) (node (lf 1925347) (lf 7231817312605183361044) (lf 1925347) (lf 1925347)) (node (lf 3391859) (lf 111063962566726) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483101701) (lf 954862082686615563) (lf 2483101701) (lf 2483101701)) (node (lf 10920940896786848202788) (lf 8633895980591412068404) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 47834058006599) (lf 1103500666968145956) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943791) (lf 6125057707475405668378) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433745) (lf 1080969471201902603) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 9150503894947532996662) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 8781388844198808289288) (lf 6107603027) (lf 6107603027)) (node (lf 3482023) (lf 7453232293481722200100) (lf 3482023) (lf 3482023))) (node (node (lf 14429905047) (lf 1117024657037197323) (lf 14429905047) (lf 14429905047)) (node (lf 855785096552431766) (lf 8043735284817523802176) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1558297154224275482) (lf 9395503116) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162439) (lf 7969885246033140170794) (lf 3162439) (lf 3162439))) (node (node (lf 14966841503) (lf 9150611967044938924060) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372703) (lf 8855464092651374805076) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099005867797004484) (lf 90169885884436) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3342721))) (node (node (node (lf 73735) (lf 100064618414134) (lf 73735) (lf 73735)) (node (lf 8633913990596238000266) (lf 8855301945472603127860) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57730333745161) (lf 1103500669115629636) (lf 57730333745161) (lf 57730333745161)) (node (lf 974899) (lf 96767358402586) (lf 974899) (lf 974899))) (node (node (lf 2214731785) (lf 131950724382792) (lf 2214731785) (lf 2214731785)) (node (lf 1080969475564880016) (lf 864793387868880954) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1744981) (lf 6789194527430081380360) (lf 1744981) (lf 1744981)) (node (lf 3178773) (lf 7453277329477995986980) (lf 3178773) (lf 3178773))) (node (node (lf 118759605059720) (lf 7896017197248293535772) (lf 118759605059720) (lf 118759605059720)) (node (lf 136901614297269) (lf 9150611986836148224064) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810637) (lf 7453250294686092181516) (lf 1810637) (lf 1810637)) (node (lf 3473749) (lf 8781541988576371720240) (lf 3473749) (lf 3473749))) (node (node (lf 15235113123) (lf 8855256905078282829868) (lf 15235113123) (lf 15235113123)) (node (lf 35737953509409) (lf 9150666044325327929434) (lf 35737953509409) (lf 35737953509409)) (node (lf 130857454813350) (lf 7969885233938512265236) (lf 130857454813350) (lf 130857454813350)) (lf 85771235688476))) (node (node (node (lf 614411) (lf 864793387331960843) (lf 614411) (lf 614411)) (node (lf 103915460059301) (lf 8855401024664405458996) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634058124478226456714) (lf 6789032397843495747592) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121147479) (lf 891803990382395424) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 1080980466318344203) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 7896125300132025040954) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 130851011411976) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3522845) (lf 6494019617145101828134) (lf 3522845) (lf 3522845))) (node (node (lf 8043618172539944263818) (lf 8412553052910864777244) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105016045559979) (lf 981902372551442504) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967038159) (lf 8781541968785162420236) (lf 14967038159) (lf 14967038159)) (node (lf 3391845) (lf 127555697705016) (lf 3391845) (lf 3391845))) (node (node (lf 810742502000967812) (lf 918828887084433452) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13356277955) (lf 1103466580496564236) (lf 13356277955) (lf 13356277955)) (node (lf 16712016101) (lf 6789140491931134230550) (lf 16712016101) (lf 16712016101)) (lf 810742500255236140)))) (node (node (node (node (lf 1335431) (lf 1116987274916986924) (lf 1335431) (lf 1335431)) (node (lf 7046897703) (lf 9150611975841031946284) (lf 7046897703) (lf 7046897703)) (node (lf 125908377247941) (lf 1103472078994309146) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503521126143666798638) (lf 130851950936086) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 6346382602072256233604) (lf 918839882200645643) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 8855301946572114755638) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 9127067656) (lf 6375989319) (lf 6375989319)) (node (lf 1949886) (lf 1071965570347876384) (lf 1949886) (lf 1949886))) (node (node (lf 14295408773) (lf 1053967664244621323) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407855654) (lf 1026926274868215872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043093) (lf 7010456379322219577356) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522869) (lf 7010555475006696325162) (lf 3522869) (lf 3522869))) (node (node (lf 2214846487) (lf 1116978477548503068) (lf 2214846487) (lf 2214846487)) (node (lf 12684992669) (lf 9150566957436944203852) (lf 12684992669) (lf 12684992669)) (node (lf 15772442787) (lf 7969687075554907602964) (lf 15772442787) (lf 15772442787)) (node (lf 3252619) (lf 130855172161606) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 1026919680415924276) (lf 4630683653) (lf 4630683653)) (node (lf 58827831894059) (lf 837768491569725492) (lf 58827831894059) (lf 58827831894059)) (node (lf 12027664488512367419398) (lf 16443031590) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1958063) (lf 7231862351899992031258) (lf 1958063) (lf 1958063))) (node (node (lf 1695883) (lf 1116998268757737483) (lf 1695883) (lf 1695883)) (node (lf 62126769446957) (lf 8634040096878999814198) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107586627) (lf 7305658325498614562824) (lf 6107586627) (lf 6107586627)) (node (lf 3227913) (lf 8560036937906308562980) (lf 3227913) (lf 3227913))) (node (node (lf 14563860629) (lf 7084324429206577840156) (lf 14563860629) (lf 14563860629)) (node (lf 3825655861) (lf 9150539929242110165056) (lf 3825655861) (lf 3825655861)) (node (lf 122610245066907) (lf 6493992581253686394892) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408201) (lf 8781623050071129653290) (lf 3408201) (lf 3408201))) (node (node (lf 1297071879269613584) (lf 6715425585324827770924) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 12819325111) (lf 9150666041026793046100) (lf 12819325111) (lf 12819325111)) (node (lf 1099005867796758692) (lf 7010555462912068419604) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 136348502523915))) (node (node (node (lf 1122439) (lf 954863182198259723) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 963869282075738164) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033081294923) (lf 16443441240) (lf 50033081294923) (lf 50033081294923)) (node (lf 1666396739890462770) (lf 8781478926086960513050) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456905) (lf 136348770959432) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 8633941019886220738618) (lf 3959857203) (lf 3959857203)) (node (lf 1531270608053633044) (lf 7453313342881852227592) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211543) (lf 8781442902787499622436) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 9150395794262824747036) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526453) (lf 954875276826345544) (lf 12953526453) (lf 12953526453)) (node (lf 14832738461) (lf 7305703363693911605260) (lf 14832738461) (lf 14832738461)) (node (lf 3408215) (lf 127555160834096) (lf 3408215) (lf 3408215))) (node (node (lf 3557138469) (lf 7822257251347178405932) (lf 3557138469) (lf 3557138469)) (node (lf 106115691421873) (lf 9150666053121420951658) (lf 106115691421873) (lf 106115691421873)) (node (lf 1908841) (lf 130851816718356) (lf 1908841) (lf 1908841)) (lf 963856091224653852))) (node (node (node (lf 1663115) (lf 954865381221548043) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 8855464075059188760628) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 666607513789169672) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147449) (lf 855780690384781344) (lf 8121147449) (lf 8121147449))) (node (node (lf 1220629) (lf 1117009263874179083) (lf 1220629) (lf 1220629)) (node (lf 11363446580124630417428) (lf 8412670162993851039802) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 103367511432038939215151174) (lf 6124985642184786214924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277089) (lf 7305703377987562766374) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 864776895194464284) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911211163) (lf 1117010363385823304) (lf 105015911211163) (lf 105015911211163)) (node (lf 14899970264) (lf 127552744914956) (lf 14899970264) (lf 14899970264)) (node (lf 3539301) (lf 8781695115361749106744) (lf 3539301) (lf 3539301))) (node (node (lf 8412526040113556504708) (lf 1053936877918814252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 1103483073171226636) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 6494019608349008805910) (lf 61030076604459) (lf 61030076604459)) (lf 864785690750451723)))) (node (node (node (node (lf 1597579) (lf 837768490630152203) (lf 1597579) (lf 1597579)) (node (lf 7046832165) (lf 6863008549512073887796) (lf 7046832165) (lf 7046832165)) (node (lf 1026937276964839618) (lf 134702522892320) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 132507192090831) (lf 765696601867157530) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7527046286980775231620) (lf 963875882702389312) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 963870381587365942) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 6789140484234552836104) (lf 14966972619) (lf 14966972619)) (node (lf 991345) (lf 15972810784) (lf 991345) (lf 991345))) (node (node (lf 1237015) (lf 1117018059967332363) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 7822338327135587500096) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885015) (lf 7969687071156861091852) (lf 16711885015) (lf 16711885015)) (node (lf 3359035) (lf 7969786166841337839658) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 8634031075386093895708) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244527) (lf 9150639015030982262860) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731139018789) (lf 828743699054985236) (lf 57731139018789) (lf 57731139018789)) (node (lf 3449251) (lf 122060286967896) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 1080962874132037643) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431523) (lf 9150422829054728552500) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259987013) (lf 16443113520) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192074417) (lf 6494001596149522546714) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1433759) (lf 116557292929096) (lf 1433759) (lf 1433759)) (node (lf 132504104607919) (lf 8855419040162426601526) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916739) (lf 8191102041038283653128) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 7010528450110397169700) (lf 3244301) (lf 3244301))) (node (node (lf 12416360585) (lf 8633850931400998748188) (lf 12416360585) (lf 12416360585)) (node (lf 8120639543) (lf 8855401031261475225664) (lf 8120639543) (lf 8120639543)) (node (lf 999920078253801626) (lf 90169349013516) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375437) (lf 8781478938181588418608) (lf 3375437) (lf 3375437))) (node (node (lf 11208532131) (lf 7896017206044386557996) (lf 11208532131) (lf 11208532131)) (node (lf 12819292319) (lf 9150611998930776129622) (lf 12819292319) (lf 12819292319)) (node (lf 16040927431) (lf 8560081965106489327636) (lf 16040927431) (lf 16040927431)) (lf 810733704162213916))) (node (node (node (lf 1122313) (lf 1053942377423388726) (lf 1122313) (lf 1122313)) (node (lf 1351106279510458404) (lf 1116991671688036404) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291179273090748661770) (lf 1103509466550960216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 111061009776666) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1080976070084001868) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 954865381221662778) (lf 12148170915) (lf 12148170915)) (node (lf 121510330785989) (lf 8781478916191355863048) (lf 121510330785989) (lf 121510330785989)) (node (lf 3162395) (lf 7969822192339821985828) (lf 3162395) (lf 3162395))) (node (node (lf 102815008792731) (lf 7527091322972686172188) (lf 102815008792731) (lf 102815008792731)) (node (lf 1116998273120780468) (lf 1080976068271767624) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827035) (lf 8781442889593360089100) (lf 1827035) (lf 1827035)) (node (lf 3391835) (lf 8781695110963702595632) (lf 3391835) (lf 3391835))) (node (node (lf 55528357404677) (lf 7527136367765052981292) (lf 55528357404677) (lf 55528357404677)) (node (lf 106115624304824) (lf 134699301470216) (lf 106115624304824) (lf 106115624304824)) (node (lf 66527500738633) (lf 6051225692985136201750) (lf 66527500738633) (lf 66527500738633)) (lf 1026906483658555403))) (node (node (node (lf 42334217805837) (lf 981886982677020730) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 9150666023434607001652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 6051207670890045292552) (lf 112713566560397) (lf 112713566560397)) (node (lf 13872496543862660726840) (lf 972874282441244704) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 46732801187861) (lf 1080981567642140758) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447589) (lf 8855401027962940342330) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 7305577262904345001996) (lf 122609976631495) (lf 122609976631495)) (node (lf 3309867) (lf 8560081975002093977638) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635348) (lf 8043645193033766928412) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 855787295844155546) (lf 1117012562409111624) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1859683) (lf 6051207677487115059220) (lf 1859683) (lf 1859683)) (node (lf 3457387) (lf 8560262132181328658494) (lf 3457387) (lf 3457387))) (node (node (lf 30239724199971) (lf 8633995055385167888428) (lf 30239724199971) (lf 30239724199971)) (node (lf 15235375299) (lf 1103472078591655956) (lf 15235375299) (lf 15235375299)) (node (lf 1630361895557480490) (lf 96767089967126) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 918828891312324652))))) (node (node (node (node (node (lf 1106053) (lf 1053936877918584843) (lf 1106053) (lf 1106053)) (node (lf 3825524773) (lf 8855392013067104190508) (lf 3825524773) (lf 3825524773)) (node (lf 55530505183301) (lf 16442884116) (lf 55530505183301) (lf 55530505183301)) (node (lf 129207851638955) (lf 104463671476246) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112709673787525) (lf 1080966172666970123) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719399) (lf 864791188845625398) (lf 3288719399) (lf 3288719399)) (node (lf 120960038027404) (lf 693629111553441800) (lf 120960038027404) (lf 120960038027404)) (node (lf 1121530463204868280) (lf 1044936275599491104) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12147925139) (lf 1026940571136852058) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 8855491099955487916090) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917878962077846) (lf 7305586270103599759372) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3506477) (lf 7453340380972290916390) (lf 3506477) (lf 3506477))) (node (node (lf 846763051944411276) (lf 918820090991411228) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685107373) (lf 1117021358502264904) (lf 12685107373) (lf 12685107373)) (node (lf 15772459235) (lf 6493947549655459119124) (lf 15772459235) (lf 15772459235)) (node (lf 3457393) (lf 127556503011396) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1089541) (lf 98965106786356) (lf 1089541) (lf 1089541)) (node (lf 7046897713) (lf 7896026217641687826484) (lf 7046897713) (lf 7046897713)) (node (lf 1026937276964839556) (lf 1103483074781839396) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175194287) (lf 909811792090497050) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187979) (lf 1053947873035026443) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 1116992771199664182) (lf 12819226791) (lf 12819226791)) (node (lf 1071978770998051014) (lf 7969732104954111623176) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3195139) (lf 6789149506826970382372) (lf 3195139) (lf 3195139))) (node (node (lf 10671546515) (lf 1117021358502264843) (lf 10671546515) (lf 10671546515)) (node (lf 855785096552530086) (lf 8855355995265201438784) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1794139) (lf 855760899175350284) (lf 1794139) (lf 1794139)) (node (lf 3522875) (lf 7453367404769078444074) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 8855419025868775440412) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405471) (lf 9150548947436481200212) (lf 106115691405471) (lf 106115691405471)) (node (lf 1603338648727093284) (lf 972858889278324756) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 837769595577647158) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 8043645206227906461748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57730333745221) (lf 16443228222) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175136944) (lf 6789167515727921758234) (lf 16175136944) (lf 16175136944))) (node (node (lf 1140957193) (lf 128651921014856) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 8855491097756464660534) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 7010528434717234380808) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 7010555471708161441828) (lf 3244303) (lf 3244303))) (node (node (lf 118757323341960) (lf 7084360458003596869660) (lf 118757323341960) (lf 118757323341960)) (node (lf 11511308769138242404404) (lf 9150566950839874437184) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 14832853197) (lf 91268860657676) (lf 14832853197) (lf 14832853197)) (node (lf 3375445) (lf 8560172052492199690288) (lf 3375445) (lf 3375445))) (node (node (lf 12013854883) (lf 819749695013699628) (lf 12013854883) (lf 12013854883)) (node (lf 35738356162593) (lf 9150612001129799385178) (lf 35738356162593) (lf 35738356162593)) (node (lf 15235342503) (lf 107762072190996) (lf 15235342503) (lf 15235342503)) (lf 864776894657298443))) (node (node (node (lf 106507) (lf 1116992772206690358) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 8855392017465150701620) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206509461699) (lf 6124949611188743929864) (lf 129206509461699) (lf 129206509461699)) (node (lf 2007269) (lf 882795691481792544) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 981901273039798283) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 1080966172667084858) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406084) (lf 118756383326216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3440925) (lf 118758262374436) (lf 3440925) (lf 3440925))) (node (node (lf 120409073868947) (lf 9150404801462079504412) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629402) (lf 1053958868151468104) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1827023) (lf 8560172032700990390284) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 111063023042616) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 8633941012189639344172) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 1103486371437723656) (lf 4765294659) (lf 4765294659)) (node (lf 7584161865) (lf 999881586956828694) (lf 7584161865) (lf 7584161865)) (lf 1116978478555529244)))) (node (node (node (node (lf 1597573) (lf 1116987273641295879) (lf 1597573) (lf 1597573)) (node (lf 3288653833) (lf 9150548925446248644652) (lf 3288653833) (lf 3288653833)) (node (lf 117111747289283) (lf 1103489670912180246) (lf 117111747289283) (lf 117111747289283)) (node (lf 129207784521898) (lf 111060741341206) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 95118293049477) (lf 1116994971498381370) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 8043645207327418089526) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 84671522357256) (lf 5302214727) (lf 5302214727)) (node (lf 16376365244) (lf 1044942872669356064) (lf 16376365244) (lf 16376365244))) (node (node (lf 12147990677) (lf 1117012563415990362) (lf 12147990677) (lf 12147990677)) (node (lf 34638441930775) (lf 954868679756546112) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882121) (lf 6272586616372495335436) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424565) (lf 127554489745446) (lf 3424565) (lf 3424565))) (node (node (lf 8117414155484147122316) (lf 1026906483658915868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 8855401037858544992332) (lf 12953559197) (lf 12953559197)) (node (lf 1859779) (lf 7305604288900155785236) (lf 1859779) (lf 1859779)) (node (lf 3424627) (lf 118760544075846) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630585349) (lf 981883680853491723) (lf 4630585349) (lf 4630585349)) (node (lf 10920940896786848186376) (lf 8855256909476329340980) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 98530627489893313900199942) (lf 1103509463061299236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943823) (lf 6272631660065350516762) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695889) (lf 1080969473014235200) (lf 1695889) (lf 1695889)) (node (lf 3288719405) (lf 8634031089679745056822) (lf 3288719405) (lf 3288719405)) (node (lf 6107619411) (lf 6272640657369000624136) (lf 6107619411) (lf 6107619411)) (node (lf 3514795) (lf 91270471270436) (lf 3514795) (lf 3514795))) (node (node (lf 7896026205551422750854) (lf 1117024658312331376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855784546461073558) (lf 8412670166292385923136) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558297154224209946) (lf 972854491231813644) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227975) (lf 8781541985277836836906) (lf 3227975) (lf 3227975))) (node (node (lf 10625612834976808796176) (lf 8855491083462813499420) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953575607) (lf 9150611997831264501844) (lf 12953575607) (lf 12953575607)) (node (lf 1099005867797004452) (lf 91269397528596) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 102263909990407))) (node (node (node (lf 188423) (lf 918834388602028086) (lf 188423) (lf 188423)) (node (lf 8633913991695749628042) (lf 9150449850652492824628) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527523827993837576) (lf 1103512763743715396) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 811091) (lf 7231952423892539605018) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 136347495497735) (lf 3288604689) (lf 3288604689)) (node (lf 1080969475564863632) (lf 7822284280641524072506) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48933972254741) (lf 96766150443016) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195157) (lf 96768029491236) (lf 3195157) (lf 3195157))) (node (node (lf 118759605043336) (lf 8043591149838238384156) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953526455) (lf 8855491103254022799424) (lf 12953526455) (lf 12953526455)) (node (lf 1810589) (lf 8560054939110678544396) (lf 1810589) (lf 1810589)) (node (lf 3490133) (lf 111062486171696) (lf 3490133) (lf 3490133))) (node (node (lf 8338730055520019054755) (lf 9150404810258172526636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362543137) (lf 8855491123045232099428) (lf 4362543137) (lf 4362543137)) (node (lf 127558517047462) (lf 8781541973183208931348) (lf 127558517047462) (lf 127558517047462)) (lf 918820095219302428))) (node (node (node (lf 1155211) (lf 864793392365174842) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 9150548929844295155764) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058123378647646346) (lf 7231754255613330292744) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147447) (lf 11140382752) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 1080980468130512980) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 8855355991966666555450) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 8560262102494514708488) (lf 1761367) (lf 1761367)) (node (lf 3178785) (lf 7010528451209908797478) (lf 3178785) (lf 3178785))) (node (node (lf 8043618171440365453450) (lf 8633913981795782049820) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105016045559963) (lf 1026938369496236104) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967038111) (lf 111060070252556) (lf 14967038111) (lf 14967038111)) (node (lf 3424613) (lf 130854232637496) (lf 3424613) (lf 3424613))) (node (node (lf 1026919682631049378) (lf 954857684640268332) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13624713411) (lf 134699569905676) (lf 13624713411) (lf 13624713411)) (node (lf 16712081641) (lf 90170020102166) (lf 16712081641) (lf 16712081641)) (lf 819749699241558060)))) (node (node (node (node (lf 1597575) (lf 819754097288069172) (lf 1597575) (lf 1597575)) (node (lf 7046750217) (lf 8855491092258906521644) (lf 7046750217) (lf 7046750217)) (node (lf 117111747289221) (lf 1103489671180615706) (lf 117111747289221) (lf 117111747289221)) (node (lf 1648379043718479918) (lf 8560262110191096102934) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7526974222789667537028) (lf 918839886428602432) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 9150449851752004452406) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 6125057697579801018376) (lf 7449731143) (lf 7449731143)) (node (lf 1818814) (lf 14496235552) (lf 1818814) (lf 1818814))) (node (node (lf 14295670933) (lf 1053967666459263076) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730989123407855638) (lf 1053947873035092032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384981) (lf 7231817308207136849932) (lf 14564384981) (lf 14564384981)) (node (lf 3359031) (lf 7305703380186586021930) (lf 3359031) (lf 3359031))) (node (node (lf 4228128799) (lf 8633995046589074866204) (lf 4228128799) (lf 4228128799)) (node (lf 7084401006900703232156) (lf 8855464088253328293964) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1876069) (lf 738671705165398036) (lf 1876069) (lf 1876069)) (node (lf 3375481) (lf 8781623065464292442182) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9463472261) (lf 1053941277911760948) (lf 9463472261) (lf 9463472261)) (node (lf 58827831861283) (lf 7822257255745224917044) (lf 58827831861283) (lf 58827831861283)) (node (lf 12027664488512300269574) (lf 1103509463195516966) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974385) (lf 7305649328194964455450) (lf 1974385) (lf 1974385))) (node (node (lf 1302663) (lf 1116998270033264704) (lf 1302663) (lf 1302663)) (node (lf 7583834161) (lf 8855401025763917086774) (lf 7583834161) (lf 7583834161)) (node (lf 6107586579) (lf 7453232278088559411208) (lf 6107586579) (lf 6107586579)) (node (lf 3260681) (lf 8781397866791225835556) (lf 3260681) (lf 3260681))) (node (node (lf 12416376969) (lf 7527046286976412385308) (lf 12416376969) (lf 12416376969)) (node (lf 66524279136309) (lf 8043744292016778559552) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245001371) (lf 6789140486433576091660) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457353) (lf 7453313364872084783152) (lf 3457353) (lf 3457353))) (node (node (lf 2617548835) (lf 6862999537914772619308) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 8855419057754612645974) (lf 12819325103) (lf 12819325103)) (node (lf 16040927459) (lf 7305703368091958116372) (lf 16040927459) (lf 16040927459)) (lf 774704900767711243))) (node (node (node (lf 1237127) (lf 981884780365135883) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 981883680853655604) (lf 24741897609229) (lf 24741897609229)) (node (lf 50032947060803) (lf 16443490398) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007267) (lf 107762474844186) (lf 2007267) (lf 2007267))) (node (node (lf 96766755176584) (lf 981896878281670732) (lf 96766755176584) (lf 96766755176584)) (node (lf 3959873587) (lf 8855301948771138011194) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522401300) (lf 101164197019656) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227927) (lf 7231952429390097743908) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 6863008536317934354460) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184565) (lf 981896874993221704) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826911) (lf 96766418878476) (lf 1826911) (lf 1826911)) (node (lf 3424599) (lf 130853695766576) (lf 3424599) (lf 3424599))) (node (node (lf 6778363941) (lf 8855274919476792344620) (lf 6778363941) (lf 6778363941)) (node (lf 106115691389105) (lf 1103458883646619656) (lf 106115691389105) (lf 106115691389105)) (node (lf 66528037642341) (lf 8560262109091584475156) (lf 66528037642341) (lf 66528037642341)) (lf 963856091493089308))) (node (node (node (lf 1155085) (lf 954865384912748602) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 9150611980239078457396) (lf 103915728511117) (lf 103915728511117)) (node (lf 182524098199620) (lf 81372987424776) (lf 182524098199620) (lf 182524098199620)) (node (lf 8121032793) (lf 882802288551657504) (lf 8121032793) (lf 8121032793))) (node (node (lf 29139004465171) (lf 1117009265149542484) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387137825643986964) (lf 8855392020763685584954) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151126) (lf 6272559594774731063308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3408169) (lf 96768163708966) (lf 3408169) (lf 3408169))) (node (node (lf 18143888236557) (lf 7527136358968959959068) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816351084699) (lf 1026940568519524424) (lf 102816351084699) (lf 102816351084699)) (node (lf 1818844) (lf 130851279847436) (lf 1818844) (lf 1818844)) (node (lf 3359083) (lf 108864402407486) (lf 3359083) (lf 3359083))) (node (node (lf 1026919682631049348) (lf 1080958476085690412) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14161600707) (lf 16442818572) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098570) (lf 7305676347593705472022) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 864785695783780396)))) (node (node (node (node (lf 1335443) (lf 837768496066019380) (lf 1335443) (lf 1335443)) (node (lf 3825508361) (lf 7084369478396991160372) (lf 3825508361) (lf 3825508361)) (node (lf 954875284410613892) (lf 134703328296992) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507192090799) (lf 828746997589868570) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385031) (lf 981890277923356683) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 981884780365283382) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 7010501413119470108680) (lf 16040714443) (lf 16040714443)) (node (lf 991297) (lf 1044953867785797664) (lf 991297) (lf 991297))) (node (node (lf 47832447049751) (lf 1117018061242564708) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841255) (lf 7896125303430559924288) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 738667307118886924) (lf 16711885013) (lf 16711885013)) (node (lf 3391803) (lf 8560081977201117233194) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 8855392004271011168284) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244511) (lf 9150666036628746534988) (lf 35738356244511) (lf 35738356244511)) (node (lf 1603338648727339076) (lf 855765297221861396) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473785) (lf 127557845188696) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000375941) (lf 1080962875944468532) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498147) (lf 864790089333997620) (lf 129204227498147) (lf 129204227498147)) (node (lf 40136939708425) (lf 1103509463866605616) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175186152) (lf 7010510430214329516058) (lf 16175186152) (lf 16175186152))) (node (node (lf 1695903) (lf 117656804573256) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 9150566945342316298294) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 8560036922513145774088) (lf 14295916691) (lf 14295916691)) (node (lf 3260685) (lf 7231889378995314442276) (lf 3260685) (lf 3260685))) (node (node (lf 14563844233) (lf 8855211860285916020764) (lf 14563844233) (lf 14563844233)) (node (lf 4362543157) (lf 9150548936441364922432) (lf 4362543157) (lf 4362543157)) (node (lf 990912328639266970) (lf 8560027917512914272268) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391821) (lf 104465416306736) (lf 3391821) (lf 3391821))) (node (node (lf 11476967587) (lf 8043591158634331406380) (lf 11476967587) (lf 11476967587)) (node (lf 7084410014100092207262) (lf 8855491115348650704982) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16040927399) (lf 8781442893991406600212) (lf 16040927399) (lf 16040927399)) (lf 819740903148535836))) (node (node (node (lf 4899086345) (lf 1053942377691824182) (lf 4899086345) (lf 4899086345)) (node (lf 11068262641749675245580) (lf 8855355988668131672116) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 113813212455107) (lf 5460866824533992112136) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859763) (lf 8560199061995336056858) (lf 1859763) (lf 1859763))) (node (node (lf 3422740499) (lf 1117004865827602439) (lf 3422740499) (lf 3422740499)) (node (lf 12148170899) (lf 963872580610621498) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 104462731952136) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195163) (lf 8560118002699601379364) (lf 3195163) (lf 3195163))) (node (node (lf 120407194837147) (lf 7822239228152575868956) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 1117004865827602504) (lf 1531963) (lf 1531963)) (node (lf 14967070879) (lf 7453313345080875483148) (lf 14967070879) (lf 14967070879)) (node (lf 3440987) (lf 7969849224932702535736) (lf 3440987) (lf 3440987))) (node (node (lf 99517413499043) (lf 7822284272944942678060) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115624304816) (lf 1103472077786349576) (lf 106115624304816) (lf 106115624304816)) (node (lf 8121032805) (lf 6125012669280108625942) (lf 8121032805) (lf 8121032805)) (lf 1053928084040663068))) (node (node (node (lf 80999653353768227677749252) (lf 1026922976333217803) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580123788) (lf 7822257256844736544822) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121509793800333) (lf 6124994647185017716744) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835801273) (lf 1044931877552914464) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 46732801122309) (lf 1117010364392734806) (lf 46732801122309) (lf 46732801122309)) (node (lf 101716973625493) (lf 9150548933142830039098) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 81373255860236) (lf 122609976631447) (lf 122609976631447)) (node (lf 3375405) (lf 101166210285606) (lf 3375405) (lf 3375405))) (node (node (lf 1279039888305635340) (lf 8412580074508629049372) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 846779546229620890) (lf 1053967664244621384) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7181475939) (lf 82473304375316) (lf 7181475939) (lf 7181475939)) (node (lf 3506539) (lf 108864805060676) (lf 3506539) (lf 3506539))) (node (node (lf 12282290339) (lf 8855355984270085161004) (lf 12282290339) (lf 12282290339)) (node (lf 8338874188302428700867) (lf 1103475377126588436) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13355938164155175485482) (lf 8560081966206000955414) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 954857688331354156))))) (node (node (node (node (node (lf 1138821) (lf 1053936880133685292) (lf 1138821) (lf 1138821)) (node (lf 2617548809) (lf 9150539918246993887276) (lf 2617548809) (lf 2617548809)) (node (lf 55531042054213) (lf 1103509461987557396) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857656139978) (lf 107762206408726) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 95118293082253) (lf 1080966174479351866) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 7527136373262611120182) (lf 4228259887) (lf 4228259887)) (node (lf 990904631520952460) (lf 6051225685288554807304) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007261) (lf 12751192096) (lf 2007261) (lf 2007261))) (node (node (lf 14295408787) (lf 1053962168901124186) (lf 14295408787) (lf 14295408787)) (node (lf 9002857884217955877012) (lf 9150639005135377612858) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 82472767504396) (lf 1777753) (lf 1777753)) (node (lf 3522861) (lf 7453367402570055188518) (lf 3522861) (lf 3522861))) (node (node (lf 990878240020267148) (lf 954848888547246108) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685107357) (lf 1117024657037197384) (lf 12685107357) (lf 12685107357)) (node (lf 15369789635) (lf 6789095454835348815892) (lf 15369789635) (lf 15369789635)) (node (lf 3482023) (lf 130855037943876) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 918833285130780683) (lf 872488965) (lf 872488965)) (node (lf 7046832137) (lf 8043600170231632674868) (lf 7046832137) (lf 7046832137)) (node (lf 1630279) (lf 1103489671851704356) (lf 1630279) (lf 1630279)) (node (lf 1958123) (lf 10335027226) (lf 1958123) (lf 1958123))) (node (node (lf 1187975) (lf 1053947875249963072) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 8633995060882726027318) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8191093033839028895752) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 7010510435711887654948) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 1117021359777448042) (lf 12282159251) (lf 12282159251)) (node (lf 855785096552530070) (lf 9150503900445091135552) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 52232909840411) (lf 882782497342226444) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 107763548586026) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 9150566931048665137180) (lf 12819095703) (lf 12819095703)) (node (lf 12953575611) (lf 8855419056655101018196) (lf 12953575611) (lf 12953575611)) (node (lf 125909316706469) (lf 6125057704176870785044) (lf 125909316706469) (lf 125909316706469)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 864791193073483830) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 8412580087702768582708) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 1103490773510832196) (lf 48933166948361) (lf 48933166948361)) (node (lf 974947) (lf 93468823470106) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 128652189450312) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564880044) (lf 9150639002936354357302) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698569875) (lf 93467615510536) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 7231916400593078714404) (lf 3260687) (lf 3260687))) (node (node (lf 118759605059732) (lf 810733699665920028) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115288719541) (lf 8634103152771341254720) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853149) (lf 6494019602851450667020) (lf 14832853149) (lf 14832853149)) (node (lf 3391829) (lf 108863462883376) (lf 3391829) (lf 3391829))) (node (node (lf 15235080355) (lf 7822239236948668891180) (lf 15235080355) (lf 15235080355)) (node (lf 4362592305) (lf 8855491117547673960538) (lf 4362592305) (lf 4362592305)) (node (lf 16040648871) (lf 8560172037099036901396) (lf 16040648871) (lf 16040648871)) (lf 864776899690758172))) (node (node (node (lf 221195) (lf 1116992771199516683) (lf 221195) (lf 221195)) (node (lf 103915728511147) (lf 9150539922645040398388) (lf 103915728511147) (lf 103915728511147)) (node (lf 8043708269824413548682) (lf 6272523563778688778248) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007253) (lf 11006148640) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 1026937269984591883) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1116994970222919738) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406036) (lf 122054918258696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3473693) (lf 127554355527716) (lf 3473693) (lf 3473693))) (node (node (lf 6862900449933387776138) (lf 7084387479601361141788) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814563866) (lf 1080980466318344264) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1826975) (lf 108861046964236) (lf 1826975) (lf 1826975)) (node (lf 3514795) (lf 8560199078488010473528) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565637) (lf 8855301941074556616748) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033730115) (lf 16442785800) (lf 5033730115) (lf 5033730115)) (node (lf 8121032777) (lf 6272631657866327261206) (lf 8121032777) (lf 8121032777)) (lf 1116978477548142603)))) (node (node (node (node (lf 1138823) (lf 1116987274648551468) (lf 1138823) (lf 1138823)) (node (lf 7046832167) (lf 9150566939844758159404) (lf 7046832167) (lf 7046832167)) (node (lf 125907840311491) (lf 16442900502) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071985919098699946) (lf 118757322850326) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112710479093893) (lf 105562176553024) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 8412580088802280210486) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 747672307484590088) (lf 6375989323) (lf 6375989323)) (node (lf 16040845503) (lf 13288128544) (lf 16040845503) (lf 16040845503))) (node (node (lf 14295474325) (lf 1117012562409111563) (lf 14295474325) (lf 14295474325)) (node (lf 31339772698647) (lf 963875879145504832) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426865737) (lf 6493947545257412608012) (lf 66526426865737) (lf 66526426865737)) (node (lf 3473717) (lf 8560289140584953397286) (lf 3473717) (lf 3473717))) (node (node (lf 990895282651824268) (lf 1053928081825792028) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12685058221) (lf 9150548943038434689100) (lf 12685058221) (lf 12685058221)) (node (lf 1859747) (lf 7453178241490100633620) (lf 1859747) (lf 1859747)) (node (lf 3506547) (lf 122059079008326) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409392645) (lf 981883684142137396) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 9150404814656219037748) (lf 1400875) (lf 1400875)) (node (lf 12027628456416746422278) (lf 1103478676869480486) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040943791) (lf 6493992588950267789338) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302667) (lf 1116998268757737479) (lf 1302667) (lf 1302667)) (node (lf 4362477613) (lf 8855392018564662329398) (lf 4362477613) (lf 4362477613)) (node (lf 5839151171) (lf 6494001586253917896712) (lf 5839151171) (lf 5839151171)) (node (lf 3383707) (lf 7969741127546529169444) (lf 3383707) (lf 3383707))) (node (node (lf 10134659209) (lf 6641602571436743295004) (lf 10134659209) (lf 10134659209)) (node (lf 1515577) (lf 8634031095177303195712) (lf 1515577) (lf 1515577)) (node (lf 1558295504352788506) (lf 6125057699778824273932) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260743) (lf 111062083518506) (lf 3260743) (lf 3260743))) (node (node (lf 1297054836638056464) (lf 9150638988642703196188) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12953575599) (lf 8855491114249139077204) (lf 12953575599) (lf 12953575599)) (node (lf 9003056068993060733092) (lf 6494019607249497178132) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 105562176487435))) (node (node (node (lf 319495) (lf 918834388870463542) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 918833285130944564) (lf 1417261) (lf 1417261)) (node (lf 12101532535098123517960) (lf 16443293766) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 811059) (lf 7453313352777456877594) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 136348502523976) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 7896071256936496496698) (lf 1466419) (lf 1466419)) (node (lf 1531272257522516036) (lf 7969786148149640167432) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227925) (lf 7969786163542802956324) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 8412526031313100505116) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 9150639008433912496192) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832804045) (lf 8781415867995595816972) (lf 14832804045) (lf 14832804045)) (node (lf 3539285) (lf 8560199074089963962416) (lf 3539285) (lf 3539285))) (node (node (lf 1351717) (lf 7084387488397454164012) (lf 1351717) (lf 1351717)) (node (lf 4362477601) (lf 9150639028225121796196) (lf 4362477601) (lf 4362477601)) (node (lf 130857454583974) (lf 118757188632596) (lf 130857454583974) (lf 130857454583974)) (lf 954848891969896476))) (node (node (node (lf 1269899) (lf 102263910105146) (lf 1269899) (lf 1269899)) (node (lf 103915460059277) (lf 8855419039062914973748) (lf 103915460059277) (lf 103915460059277)) (node (lf 8634058124478159274122) (lf 76974940848136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986667575) (lf 792726996127137824) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1117009263874179079) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112869924) (lf 9150503897146556252218) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48934106488855) (lf 8560289124092278980616) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211553) (lf 93469628776486) (lf 3211553) (lf 3211553))) (node (node (lf 8043618172539877081226) (lf 8855274910680699322396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276715) (lf 1053959967663112264) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967087321) (lf 7969903243938975268876) (lf 14967087321) (lf 14967087321)) (node (lf 3457381) (lf 8781623057767711047736) (lf 3457381) (lf 3457381))) (node (node (lf 1026915284114751620) (lf 963864884029227052) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14161584323) (lf 1103472078054785036) (lf 14161584323) (lf 14161584323)) (node (lf 136355549880548) (lf 7010510428015306260502) (lf 136355549880548) (lf 136355549880548)) (lf 819749699509993516)))) (node (node (node (node (lf 1204363) (lf 819754091852234763) (lf 1204363) (lf 1204363)) (node (lf 3825606693) (lf 9150638997438796218412) (lf 3825606693) (lf 3825606693)) (node (lf 125907840311429) (lf 16442933274) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175194347) (lf 738675003700281370) (lf 16175194347) (lf 16175194347))) (node (node (lf 7527046280383705464964) (lf 954868679756480523) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 918834384642572342) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 6272631650169745866760) (lf 7449862223) (lf 7449862223)) (node (lf 15973728446) (lf 14898937888) (lf 15973728446) (lf 15973728446))) (node (node (lf 117110136283269) (lf 1080989262411497483) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 1080969471201968192) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885015) (lf 7305604284502109274124) (lf 16711885015) (lf 16711885015)) (node (lf 3424567) (lf 7453277332776530870314) (lf 3424567) (lf 3424567))) (node (node (lf 2080595991) (lf 8855355975473992138780) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 9150611993433217990732) (lf 1564735) (lf 1564735)) (node (lf 57731139264581) (lf 747678904554356756) (lf 57731139264581) (lf 57731139264581)) (node (lf 3408249) (lf 122059347443786) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000343173) (lf 1053941278180196404) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 7896044232040197341236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 963883583311200390) (lf 16443064362) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210993) (lf 8560027925209495666714) (lf 7584210993) (lf 7584210993))) (node (node (lf 1433735) (lf 112159246352456) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 9150548930943806783542) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 91268592222216) (lf 14430150867) (lf 14430150867)) (node (lf 3178765) (lf 6494019616045590200356) (lf 3178765) (lf 3178765))) (node (node (lf 14563860617) (lf 7822194192156302082076) (lf 14563860617) (lf 14563860617)) (node (lf 4362543159) (lf 8412679173491640680512) (lf 4362543159) (lf 4362543159)) (node (lf 999920078253867210) (lf 7010501415318493364236) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244363) (lf 7969822198936891752496) (lf 3244363) (lf 3244363))) (node (node (lf 2885984291) (lf 7084360466799689891884) (lf 2885984291) (lf 2885984291)) (node (lf 12819325087) (lf 9150566962934502342742) (lf 12819325087) (lf 12819325087)) (node (lf 15638225095) (lf 96766955749396) (lf 15638225095) (lf 15638225095)) (lf 774704907143184412))) (node (node (node (lf 1368199) (lf 981884783653765174) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 1026919677798449204) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979623499) (lf 16443572328) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007251) (lf 108861986488346) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 1026932871938015243) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 9150449853951027707962) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530437) (lf 7969822176946659196936) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277079) (lf 7453313358275015016484) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 7084369465202851627036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 1026932871938015304) (lf 16711622837) (lf 16711622837)) (node (lf 14967070935) (lf 7969786150348663422988) (lf 14967070935) (lf 14967070935)) (node (lf 3490135) (lf 8781623053369664536624) (lf 3490135) (lf 3490135))) (node (node (lf 6778429477) (lf 9150422824656682041388) (lf 6778429477) (lf 6778429477)) (node (lf 106115557171377) (lf 1103463281693196296) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129454227529) (lf 8781623037976501747732) (lf 62129454227529) (lf 62129454227529)) (lf 981870486713761803))) (node (node (node (lf 42333143965709) (lf 963872584167505978) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460010125) (lf 8855491096656953032756) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495237412451287052) (lf 5682272789415183171592) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121032761) (lf 891809487940616224) (lf 8121032761) (lf 8121032761))) (node (node (lf 46732801122323) (lf 1026938369496236043) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387139475112755220) (lf 9150539925943575281722) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311441748167) (lf 6789068428839538032652) (lf 119311441748167) (lf 119311441748167)) (node (lf 3424553) (lf 7969786164642314584102) (lf 3424553) (lf 3424553))) (node (node (lf 15944730714125) (lf 7822284264148849655836) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844221098) (lf 1053962166686400584) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1818840) (lf 8560262104693537964044) (lf 1818840) (lf 1818840)) (node (lf 3391851) (lf 7969885257028256448574) (lf 3391851) (lf 3391851))) (node (node (lf 1368103) (lf 1116987273641525292) (lf 1368103) (lf 1368103)) (node (lf 15235342531) (lf 1103466581033435156) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098538) (lf 8781415873493153955862) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94567060275244)))) (node (node (node (node (lf 1597587) (lf 864790093561856052) (lf 1597587) (lf 1597587)) (node (lf 7046897701) (lf 819754093060210740) (lf 7046897701) (lf 7046897701)) (node (lf 1026932878448541828) (lf 2007072) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1974511) (lf 855768595756744730) (lf 1974511) (lf 1974511))) (node (node (lf 385055) (lf 981890281211904064) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 1026920777310076982) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 7305649318299359805448) (lf 14966972615) (lf 14966972615)) (node (lf 925761) (lf 1071975465952673824) (lf 925761) (lf 925761))) (node (node (lf 10256632915856606773254) (lf 1080992562758418538) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841239) (lf 8043699256020504772672) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777877) (lf 747674506507845644) (lf 1777877) (lf 1777877)) (node (lf 3440955) (lf 7453313361573549899818) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 9150539909450900865052) (lf 6375596055) (lf 6375596055)) (node (lf 35738356211743) (lf 8412679184486756958292) (lf 35738356211743) (lf 35738356211743)) (node (lf 1603338648727339044) (lf 882786895388737556) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3506553) (lf 130856380121176) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074117765) (lf 1116991672695062580) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 7527136372163099492404) (lf 129205167038635) (lf 129205167038635)) (node (lf 57730333745223) (lf 1103489673193881656) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507124957360) (lf 7305658335394219212826) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1695919) (lf 117657073008712) (lf 1695919) (lf 1695919)) (node (lf 132504104607917) (lf 8634103147273783115830) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698602707) (lf 8781397851398063046664) (lf 14698602707) (lf 14698602707)) (node (lf 3293453) (lf 93469494558756) (lf 3293453) (lf 3293453))) (node (node (lf 14564139157) (lf 9150359765465805717532) (lf 14564139157) (lf 14564139157)) (node (lf 66524816023605) (lf 8412697187890150195264) (lf 66524816023605) (lf 66524816023605)) (node (lf 999919527894007962) (lf 7010510422517748121612) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457357) (lf 7969849220534656024624) (lf 3457357) (lf 3457357))) (node (node (lf 12013838499) (lf 8855247897879028072492) (lf 12013838499) (lf 12013838499)) (node (lf 1581121) (lf 9150639020528540401750) (lf 1581121) (lf 1581121)) (node (lf 15637995687) (lf 7453313349478921994260) (lf 15637995687) (lf 15637995687)) (lf 819740897712504843))) (node (node (node (lf 9740205138888510980100) (lf 1080963975187660854) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351106279510458380) (lf 9150503893848021368884) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129206509478091) (lf 5682227753418909384712) (lf 129206509478091) (lf 129206509478091)) (node (lf 1728691) (lf 118757591285786) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 1117004865827602443) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 981886979388538938) (lf 12550856883) (lf 12550856883)) (node (lf 121510599237829) (lf 107761266884616) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244315) (lf 8781478931584518651940) (lf 3244315) (lf 3244315))) (node (node (lf 102814874558611) (lf 7896026204447548293148) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 963886874261880904) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038159) (lf 101164465455116) (lf 14967038159) (lf 14967038159)) (node (lf 3473755) (lf 107764488110136) (lf 3473755) (lf 3473755))) (node (node (lf 125905692565667) (lf 7896071249239915102252) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115624272048) (lf 1103473177297993736) (lf 106115624272048) (lf 106115624272048)) (node (lf 7047258185) (lf 84672461881366) (lf 7047258185) (lf 7047258185)) (lf 1080949679992307723))) (node (node (node (lf 81000833945388945089052676) (lf 1026922978950807610) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846771849111306380) (lf 8633913996089433210934) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120960038027460) (lf 6272568599774962565128) (lf 120960038027460) (lf 120960038027460)) (node (lf 136905574121688) (lf 1071953475719790624) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10182836931262867980292) (lf 1117010363385823243) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915996881045) (lf 9150566947541339553850) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 7969660049559096819724) (lf 122609976533143) (lf 122609976533143)) (node (lf 3391789) (lf 7969822193439333613606) (lf 3391789) (lf 3391789))) (node (node (lf 1279038238836817932) (lf 8633941003393546321948) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855786745484361882) (lf 1080989262411497544) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6778806339) (lf 6051225691885624573972) (lf 6778806339) (lf 6778806339)) (node (lf 3539307) (lf 111063828348996) (lf 3539307) (lf 3539307))) (node (node (lf 12282355879) (lf 9150503889449974857772) (lf 12282355879) (lf 12282355879)) (node (lf 1613893) (lf 1103483073708097556) (lf 1613893) (lf 1613893)) (node (lf 131407411962059) (lf 8781442895090918227990) (lf 131407411962059) (lf 131407411962059)) (lf 963864887586111532))))))
set_option maxRecDepth 524288 in
private def p32393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144218442f80a210ba03ec06500f9116e035845a885b0144216443580a210d2219c05108650486026812082470134091445980d6116203fc06500fd1d9e3cd878c8eab1e6c3aa47178f361c5a37bc79b0ded1cf63cd876c8e531e9c39e46ff8f4e1bfa371c7a70dc5000e3c980028d9f1e4c36746c18f461b02351c7a30d451c9639487248e271ca438947078e521c1a375c7290dd51d863b387608eaf1d9c3ab474d8ece1d323a0c7670e811ba63b386e88eeb1e1c3bd473f8f0e1cfa39ac7870e691dbe3c3876e8d4f1ea435347278f521dd2350c7270d411d963b287828de71e0437946a58f4a1a92350c7ab0d41194e3c886528f131e3c32946a78f12194a001c6a700051a9635280028d471a8c00150b7854218641d3824ca0b3036c0269058a103015c8405033870640ca806c071201940160389004a00f01c48034ff380e23fca233c07308cd026e036809a812f01b404b45ad8cca16b2182c66906090c1e33483068403015c100446980e611a2236c07308d90936038824c848b01c4122424780e2091a124c07104913ece0388fb2849701c4125467f8cc619fa273c66709cd04b602a812c812b01b404a409380da024a04cc06d013116ae33285aa8b6719942d945af8cca16ba2d8c6650b6113ae33384ea89cb199c27244e98cce13a2181c66906050c263348308860319a418046818cc61a027d3c06f1f4d05a6037816882cf01bc0b3416d80de05b221bc059086d3f863348fe09fb70fcc7ed50b580723f2213bc2770d1942ce2c88022a1630984843c70f0e071e1c3814187871609e20c2c1870d16061237dc199210e1bec0d650af806a033c7e350878332013c18890868dbb1b743d286ef035d1b6e3d186da823f035c08f50ad803e108a855c1bb03dd3ed60388fb48d8f127c2e840a38d8e028a854c1350659426e027909aa14f0304068818e8e571cac35850a58df606c2851c071052e0302235c07308d5428616080c0a0bb028c82e8120a13f14642bc446f80e611ba040c0270101427609483268d831b04051478b8f4e1e2c329504b8146412c0d8509b81b6065c034835f0622055484386df8daa1b7a82ac00301464154352505780e2415a84cc1f1037a09f2398c7270e61425e81c9076a12b00fc1369093837a07aa361c6c30145424606882c4a11f06ec82d508d837607aa845c04b018a01f402f90898d661aea843c0db023d1e1602b8784846f01a411b471d8f4e1c72842c04b0196064c0d6811f0df71b5437846bf8df61d9435f508381a209cc162506b80da0344139906aa1030a64100507f8e1e1be63c386f8a0fb04c41ed46ad8d5a1d323c2c2990f0941b616981d320d91d6e3d3875a8f331e6c3cc46c98d92028a3a3c7a70e8d41ee16982f0a0f30b4c1b2507785a60bba83ac15120e141ce17e81eaa0e30b4c836506f8de21ace3c986b2a0db0bbc81883648e371ea438d46b98f4a1ae2826c653209a1da2835c03f01251cb6051807f0d821e8c35b46c5814610bc36287930e5941a61f484f10869419e02686a8a0cb00e47e3506381b61aa2830c04d023d417e82e80a28d531aa405146d58f261b5282ec6d50f261b12354c6a90d8d1b463d186d0a0b70a9436bc05706320802354c6a90dae047a82cc197023d415e0de824c8e571e8c39550558f4a1b0a829c06905060f2c0669051835a028c825d04b0dd905ae037816aa09f02a416246cd8f4a1b32826c7a90f1107d603881f49fb301cc7ec47778f4e1dda0fac2a1049107b60f6800b03e9412e3d186c0a093015c152878583760802355c6ab0f09411e2aa8574a08b0034821c02103d505be037816ea083187c3495031a0621c6a0e3c1c5038e198281fc38d20151ab6356879ea07b04ac194503b811212220bdc15102f540e63cb870b8f4e1c2a81bc66905ae0c0a81acfdd00451c563d48714a067198c16c8357060540c63d48708a05f12ac268478d8f1a194a816c6e50e931e6c3a447598eb21ea4370502b8aca4042357c6af0eb214a2814c5230af1409e2958365204b1d843b38722a047133c29490218e8a407e3d48758a03b198c2f6867ea03715340c550198a56405e329875d0f361e323a8c7a90ea140561bc837b05ca091a809c6e50e1b1e6c386501185860aec060500f895a14aa805c553201540360e582a3048d402e044818aa0130e34346500785420912802c29f048d400e2a7841308fd40062a2846308fd3ffe2848ffd8952133a7fdc009003e10727fcc1bf037a0df27fbc37906fa3fd603881bd0542091a7f9c1bd04d609127f8c3a706f13f0e1f98fc29fdf01cc24c83f308dd3fb66728ce9087e33827f5c38506f93fa61c5868c9fcf1cbc7f2c7810dad3f8e2db86609fc30e0c16c83009fbf02cc05c80229fbb06fc0e086609fb7016424c84369fb3126c2374fd794320e145844fd5894603027e9c0e509913f462a584849f9f196c2814fcd803e0fbc1f8811905f219827e5c54b09111a1633186848d07198c3414fc980a6034c0304fc780a601827e2c10503ba008a7e1c0730932119a7e0c1e903c2008a7dfc6571f7b154c7ddc3930d193ee61c68fb78aa61a327dac2a304913ece0e182449f63115c2fc4faf8f2e1dae3d3876a9f5b152c3464fab8cbe06840d183269f53115c2974fa781de05a27d2c4bb097a008a7d1c2d507320d8a7d0c4ad0a51) (ReplayFast.packedGroup 6 0x1b48f687d9121601ec15881d51a6547b683e869b0fc141f6036807100de054403d8e2f1a1e09446864ebb8d362462753d07d0fb9327603881d31c5e379c1af8ea7193a08347624de79d76379c1888ea0a3d717642cf51e98afa08c42fb51e788ae14a28e8c07300de150c8e8506da372223483691bf0fd205444888541111a46e483691bf0fd2054448891e580e601bc8f1c55b0a75478600b800706a604628efc57d0462477622b85faa3b713448ecc2f123af1c4c3a74e2f80da01c40378d091c5a094c71751d1897214f2836d1d723a20cbc1a9906d1085475e8e888690162006403791d70402376c0e983531085475e12791d5800e00648e9c35303d5474643482d5065e01cc00380710032204c1c591d1072e0d4c4218e2b039e07c417790bb0e12249c8e4901f0a8243642a58911120223842568fa89c5701b4038827e9bb738ac1888dda9bb30c4463b82071bb535e68e583111af237640bc8d00a3a30e2c197806d00e20d4c4219071039e09fa8e7c38923860c228e6c5550d2916d62da8660a39701b40378e191b0205e468551c9871601b4003807100323fa48e3d10b04fd471611883690bee39263ba87209c3708c40a88e489b0701b4038806f1a1a386c0bc8d82a36f02c405282c8a0fb05444834e1f8a3246da6cec07321f22002692c07300e24342689c68b20f933e6036806f19f2344a40cc33b0682206267cccf91b3a05dc6924d139a26387a8e1d0b507c1456e334915aa38315842b95089802e001c334866702310206013805f211202028dfc38d237546f61c683daa37701b4037901aa373005c057812d0a3246e268cc17902e634628dcc0af002e04b48dbc5610aed46d634583e09b13186432048878d36221a689cd8902f2344a67cc17302ea33e2696c1771a5946ce28d8682839307240e58660a0bb036c82e51b180d6123c36051af81a209a404b51ad83460dcc0b351ab852e09948d4c1bd048935b602a8d6ca34f15f42d151a58d362d328d1c69d23431a7c5e9519f8d3e2f2a8cec69b168535b602c85048d7f35d42488d6c846f06e403e86bf046d05560cb80db02a9144e289841ca33701c415080c09fdf18247f7519981da05ba82ec04d20b9465e0238022a32b16343305193857a0e2c045827ca3230684073812ca0bf064c82f8122a31f0b5c1c88302a31b0a6416442cd81a2025a163c2cd01560b1a8c5c3a105be0dda8c4c5530122063a8c3c5490af146160868302a30704541a98302a3031524346517f8a9213928bec4bf0a7145ee0708166a2f312e42724ff385463fca8bbc3590d0545d62ce84258e7a1de220dc41b001a10928b9c04108f645c61f6841ca2df1c4c177516d8cba16c28b5c5430972139a8b4c2d906f9459e3a3876b0b3a19342675165897213a28b1c1e5060d45861a98308a2bf196c2d685ab008e0fbc20e515d896e139a8adc3890d19456616b8304a2af1c9c37e5155882616c28a9d03120f5454611f8feaa29f1d2438f514d8b0a181a8a5c54702c614e28a4c5890045451e3ae874909a145162c485870045450e03580690bf1428615c90a0a2830e14346513f8c4a030289ec51f0ae144ee08784e685670acc12f513981f605fa89bc70704c144d62ad8574a26714442b85131857e0f72897c71b0dc144b611f8608a25704fc0c45129847e0dda893c73f0ebd449615f8640a2470b4c1b45121837a091a88fc06b00d244762be85faa23712ac2975119801207aa81fc553207e0e34060806d0315445e345847ea22b0fac21b5113835a0bb403e511180820252887c46b08de0fb47e542fd85fa010c0f84d5185120a546a84f799eaa0a1c7bc510d805e0134063910d023e1b4636886b6a21b05e403e510b8cd219940f851098b16181a395c54d031d10be016843d085e1cac02f5107806a0252882c06f0aca156c060801102d1440e0d080e702cd44062998fa6a1ff03b416c8166a1fb034c87dc03b1f8d43e625f85410aae14da87bc1ed072207b40f782db060543d60b3816b01de14da859c593216543ce7cb84931f1517062e08660a1e3154434650ef84ea1a321fbc3f707ea1982876c54b08fd43ae1f8841ca1d31d9c3ae8528a1cf188c34850e585360b12871c4ab0a51438614e8692a1bf0b5c18050dda10e096a018c0d90061436e1eb868ca1b3158434a50d78c5a1a4286ac0071f8d434e2c285aaa1a3186430550cf806e3f1a866c1ab0779432e1c9827ea1930e940604fd583563f52863c58b0c19186e30d80c0a18b037c09650c3808e1072860c1af00fe0bb635c86ee806300c417680fea17f0fc421050bd863e19827eac2a91fa942ee2c2860c8d9f01f407f86cf0d7542e61f584f92117127c21b507385a60d8a834c30b06b53fb61f5841c9f9b3f740f74fc58cc61a32365c6d10d95194e39286528dbf141c2bc415782421b7c0ab47a78f4e0ef23d5c54f0d191ea635387088f4f0aa434847a583d6070430646db8b52108235ec0db03221aec35b86bd0daa1b6c379906102aa06b4185835d077e0ef23d1c3eb08411e6e03e86bd0de606ba1f8c3f107de19823c9c3bd05521e462b086908f1f12ac20184ce8f1b01147e6478782223f123c1c48f20d11e06032908a8ef7174c7f6411f8326047a030c05900c1020603280808edb010c839405f8096017a0aac06702a9055e03381568863)) (q (ReplayFast.packedGroup 6 0x18d43d68063032e187c30a8ede831b0d7c3d291bf031a204c3f4853f00e601c4470807b11aa08c4863892691ab01b4038806f1a1a215e0a889071221213e1cb904090530e5c349481987120c023fec1d50b491f8668384731c0d1f661f490548f9b006410047c186be1e9228ec51d0d051e962918682831b06348df87a50f821f3448388568f9b0544036807100de1a6c4318d2510ba08c4686807b0a7e213a3d2c35f031a1f648df87a50a921f323d2d1d10cce15248df868d07121f8434d806d00de1ff43d28d99105201ec64e88191a2120a669288d88f4b01cc036800700e201bc485883d123e054419a87a51a22095471847fd8d3601c403787fd121620f40a883351c891ff66cc87fd066a349441b47fd80da01c40378e451a9201ec46a47e180e201bc1188cf70fc20cd47228d9911a91f866cc88288fb306348df87fd0fb20d7c8dc91e51b321a6c039806d00e201bc3f088db121601ec0a88d0d0462431c48f47e19a4a33c43f08ea7046233da678c07100de235419d88d9046239123f0c0b100da0064037807b040233c23eec07300e242ec036801b000e33d23ecc35f0f9b1a6c3f08d9923ca1f343ec8cf91a4a1f7267cc07300e208c468047fd86be06348df807300e215042a587fd046233e43ec87cd1a03115c19d8f1e99f308c4038806f19ee235419d8e4499ef01b4038807b067635223fec18d237e152c2a087fc99e33444680830f1a151ff6039806d0036001c038806f0d361ff43f0891f11da242c46d90bb02a201ec2118919081234523fec7fd193b349475347fd86be349446c833b0ff92fde204882f8f1220063a684ce8f6f154c242418d8fde0d7c0c6833b0f6d1fee392815106c91ede8df87b70a7e1fea3ffcd9b1b0e05d467b47fb8ff61ff40a8890710011ff6039806d0036001c0378d111c9e11cc20e8e4c8a7f152c6cc418d86be01b403791d1100215240c687ef067601cc038806f02a23914727869b1016187c72985f30c16201a0c6c7b7071a043c0c6435fa3720d64836853f105e2fdc3f782d5065e02c4003801900de080464e91bf0f6e33c43fe838907a207ac3f5835f01e604ec8f082f123a21c24400871b02a20d946ed8dd91c76086464447fd8ffe1ff4662c6670d191ffe16a866d00e601c46cc87fb19f2340c0a887ff198a1d1480f86a71f5215ec30688068fff141c28591c10ffd340e8f2880099f301cc03784a7095614f44004cf58842121a678c66d19e215243fe4cf18f6e001c00c806f09964784678850b0ffe0d4c6ce81eb0fd6054407d91cb1b0a080c6bf4cf1865e33143a6879f0cf6179c3fc4cc586a61fac07d84d1095212ac6ce87fe993b2fdc05883d707aa006410087ef237e1edc678835e97ef327434d80b1003208041ea881d0716218c5fb8cc519ea1994346854d0fc133d60b88cf1a11246048f04cc5903a0f545fb838b00da01c400c82fd04fd2fde036806f030a1f841afccf519f20d7c5fb4c9d87163246036807104f931fe2cf88758ede1c3a417c53f06b241b43f88887103b0e2c0368071057e09f23ddc2d105e114fe8dc80b1003214fc4228201237e1f0c3dd91e110ea20bc40e49078a82479240ec907049e001c00c868d0a9621c403d835303d620740e9806d00de342467881731a39241e00380190cd21994885881d23c603ec5fd482f849e001c00c838907a207ac40e8cf903a603ec6bd83111b4d1eee127806d000e006433385490d1a0e241e883d703d620740e98d31120e3664438807b1a060c4469746c98a9214448ae4615892218543b286c888ab36540ba8cf088a7114c22a90548a7f46e48df853f0032093c00391d30f7602c400c8201014a001c0388ea118fe20bc75b4c7f80de01c471680b1003208041ea8c9c8f7702c400c820100e2074c69b87bb1dde01b403882071a6631fc63383d5198a324418881750f811eee09d835319ea1eea69bc0a5000e01c40378e39040e3f1c6454d3180e201bc6988e2c905f08347e38c968a7f20bc8dc91bf01620064100824f014a01cc03882310a7e0f5416490d110ba1f7469b8bf70a9247825fbc06d00de35e467c453f846220bc1ac906d0032093c039800700e214fc5fb8e2f03de42ec34d891f0bd2241630f863e8a7f1a2c8df83dd0462093c039807100de475469b90bb0c161834692868f0cb614fc482854b11a934de2a08ea69a67081c1018cc09a1f01b40388d4702ee36ba64ecde71a621f0246ac7cd02a22352482d1ed1a6624125fbc06d00de09541288d0e920f34dc1298ec4905f46e48df80b10032080412780a5000e2fdc1c483d107ae07ac41787c10f763f1c64e482f849e001c00c8bf7071207ac1eb83d1237246fc03980711cc620bc67a8cf9120e0d7c85d91e31c5d20be127800700320e240f583d707a202c410091e10276474442b8c9d105d398e1278007003207ac83e81511c5e366473151e383a607544194e6383a620a26ccc07300da12125fbd1bf17ed360e0ea8d218afa167a483ccf5046201cc03791e3120d33d60388d8319ea05d40bb8d9899eb360c036807119ea05cc6904d3180da01c469881751cc52fde039800700e20064037868d0cae19a432a9089221614f430691f117ee20bc8f78906a3e3001c00c910b0cd201c43dd87dd23df074c1188c2297ef01b4037815117d62fdc0bc8c109a67) (ReplayFast.packedGroup 6 0x1d4c3ab87470f3e19ec2248ffea42302dc05a836d0779482663a80f3242147fe02b80591e1602dc0538393071a08341628f4699670b1417d8cb2830702d40538011000a060c8ff8092a0d341a48864ec9816e029c9164cb3a412016465982071d9148b613a82c485f7001400982fb03d548ae05b80a721b60b12912c179244948a6053800504da024a913c06903721a92912c0c700fd488e029805919c1488600a80052403152490050c182f2430290fc65b09d148760298c92a43701640298ce123e233a290cc05500a6320a3d9c7b10d361eca90bc5830b5543be05b80a721b643bc162521584623e8a909c38702d1484602a80530285483e324867a8d5b1ab426752078aaa15da902c05500a6052a901c5550ae534a622084431f3931d663a8d29240e481421e8441241e480c7c0520f9a5215e2906c1d905ee482e43a85a4a40b31d4694920700b2482c22392051ef9482e02c8f8ca4130aac1068cb2a40f34a463a805900a633840298ce500a610e466f92058af2480e00a800509c648062a5841ca3ff0e140b351fd832606c28fdc6270d2547e600a80050cce19942104ed9816e029c1654d2998ea34a476c51ed99c611cc6374ed980a647b2694cc751db20ffc02c8d289db331d402c8057027e147c7af8f631dfa110c7b586db040e3b626e8c0571e12081c7704d29827e34a26e2c3111ee936b67c6844b1f2131d663a80591b9131d663a84431ba231d421e844100ae36b46e28dcf0a3e1b6c1038daaa3ef147c20e51f58cf61a9c3ca4c7580a631d28f9c6ad0cf547c621d8cdea3df160c2d64cd199a232f2856c669215947b609f8cd4a3cb17bc8f0c5830b61475638582f6a0bb153c8ae4e2383263862694cf631a2f10f47af46db802a001436d4001800210d2639cc731c4605dc6944c7382f205cc68b4c7188f60612630c19720b9317e0eb907698bb317c6398c5d02ea31c262fcc5f18c205dc6424c5f82f205cc62f51cb83b216928e3c38b231f0afc1f0518b8c4e17428c4c68f0c813bce45d80fb0f910d3e1a786809d530cbc341442f87ca10ba659c05900ae014c6598ea904323bca8bac05700a632dc75682191de945c63d482eea2df080c1038cce99a3080c668516b87264622885c05900ae110c10a8f0aa15b0e447db5089874e0e041ee507da3ae41ea836c05700a641b483e8ead042a328a83ec05700a608241108cb6a0db015c0298ce91e1a081c7735051841a081c761501b83ca45b41804ff380ae015416b83289ddf160c2e64ed7800a004c0f8838f03dd3b1602b8055075a0caa753c689238d398e00582008c0b180c30285c89ca70e141bc442d87ca10e42164e4d8b16183a3b2c3ed08cd1ce60ca83c320a114ce299816e8c27071c100445b88b6184c3b287389c8b0e1c7db4e3b80d2019c6638373191938e61fd86609c63029c05283ed008a008a717c52502e20d740a8816b1919055e0cb80db02e6055a5c6c393156b062c39580e102dd247e3138b4c8bff12742ff83fb08d123ee28891c091f3053c228853a91531dd43af4863a21e3f423fdc7270e111926335866d0c961924323869b0d3a1fec3bf877d0e4a1d844318ab5167623e447d8d37075a15542ad85670aca1a4c5da86330c4e14ac29480c1177a053c2288457171a247c4d081511c5e2bea431d0d90ac20e5c43188a91a6e0e9c55d8a810a8245f40a78364915343641cb856116862a4c2a0917d0766053c1b28ad490c743643c882a9072e218c45488ad152618c431383bb076603045a68ad506c60d94118814f02a2279c718898090c743643c882a9072e158469b83b1074e218c42f8a810c62189c1b1836501822b14118814f02a2272c4b18e318726021c80d4e2f85be0e041bc47fb8ff62ad459d88f911f634dc1d6855b0ace15943498bb50c2218cc31380c1177a17d42fb8457045e2e348c98a0b04622bec716c38123151fee86c87910ac238bc7188d370ff635ec4b147fb9a6e0e9c54083971c5a1fec3b14e319c5e43643c882a90c2222a44568a930c62189c1dd83b301822d3456a85f50bee115c2288231164a279c2a5808b090938be3c8861121b238c41d68b430c4e43e47178b4c9c631e443088abb0c4e43e45628e2f88a217d2716c2a90c2234dc1d883a710c6217c54086310c4e03040a88ac5238a17dc7d489cb045e464c55445978e121c4c35387a10b2e19ea6f5c05500a605126f3c2d502a240626edc52b0eb205f26ecc3810d19369e30f86909b3b12ec20f4d9b8c9e0bca6ccc4071b0f15f42ce4d858c92192c8ed4d7b8a9a15d26bcc349231d34de1d686949a6b10142ed859c9a67075c179870f0e221dbc3a6859f0c9a1342698c40722cd34be2c290bb1fe6181a681c463090d340623a8cf98e821dc267bc5ad0b56011c8b84cf58afa45d42fa4cf185ba04241834c9d8726024413e491f8a960224242490b801242b246dc1d5055e098a46cc51f22d52356020809a910f01cc03890c6908b179446947f18afa1f0e2cf87c1a2de1dca3d6c0f305e50d7e036807103ca09fa0c6c18d0f822234443818d0f822234422833b0f5a0d7c3f8806d237e14fc3e1887100f635842f3886e90f7474443d47ad86be06343e0888d0fe221148dc80b1014a01b4003801904020cec77e81f91f8e17a443f81ef03aa326c69a80c51bd601bc71880731dae))) (q (q (ReplayFast.packedGroup 6 0xa7c7d94cc79e523c9c21e8cc69ba334b443e4dc5874e0f726d6c1630a7534b60338069224534a60e982609a3707641304ce38bd61a0433f85cb0b920a9418c849f09f244542d78cdd83760802659d11f03b244dc3bf4c7585be0c924c6c1d723d5253e03580690c6e17e249cc3a70d2524de1d68692926b0e0c1bb492f803a00240f847d38cba17323e7c5850b591ece01c908c88630f9421847b1a18a05323d7c56922f91dee02181188eaf3d9c7b985f31e451d4e20491a68dbb1b746968e288db7152427346d38b06172235dc6bb0ef51b361be82651fed1b0e35d8ce88d7b295c5b180fb13191aee6948dac8d7317942f18b808a6703bc29946ad819e441a354c9351272102449b46a5837a07ba293c66107e2137e2c7802288f7070c802442b871e406a214c59108c2181a188c311125e075c49c431183a607544a742fb8a9a3eea148c23f04f109de13481fb8082024a0abc06701b6065c82a402980521af203ec553031d00a602a802900a6320c03e802902ae015402b84431c2237c428f86db040e37b20abc055243210f470340cd8a9e13a205ac5611b4d012625584ce805301f463a92090d7a00a405a815700ae014c0248015000a033465b8c9303f611c48fb41fb805e019406b8193018e07ec91240cd80a6324c63780cd199a137c8fc90ee819b137c0c9805319c612340358057196e47e406b8049019a0a1421586a906160c4466e81af036205cc1df868d242232320abc0b50d7a0054002815723ed07ee35d86b90daa0a4409080a1085207ea0abc02900a6055c64941b5831e05a20abc0b508f611c4014805302ae31ba0c1c53502d1055e0c98c75005e031c86040ff83d616c205ac02900a602d407f806500ce31bc0c18c8c81ff02d403e80290d5a014c0ab8ccd050a482490e80cd032631d406b80490522337c07f83e50066489a07fc0530092337c66383e500661a940da8ca304d60bea05ac07d00521ab40298157199a0a1490e80cd032631d406b804904ee337c1f28033016a03fc2158291035a489c352817102f2331c0da8c6f2452328a07fc053002601a43d78cc70c8242dc1ee40b58d5a0a1406680b7016a014c0088013078a337407f806900d6019c71d8cc719c63234126816f0a6a040630c869081ff014c66f803307ca064c35680d700920a4435c86cd244e1a9466381b50f62328c08080ff08060bac912909518dd0a4636982910d8509de03e802900a6055c66686bd241231d43a98c6f0a4e1ab4142921d019a486c33e921d0326035c02485ef0b0609dc0d687b3085509de0298be7016a029c008800502e205cc04980950b62323413b854502d1149e029802902ae01f4666921d078a1d5c24a849319d6149c66e475780a600a40ab807d199a31d490e83c50d5a0a14066819301ae014c0248cdf19ba0f94019875708561b0c9138cc7035e1ec6029801102e205cc8d68c8c8eaf0ad43d8475380fa00a4356805302ae3334142921d019a064c63a80d7009201940bc842b035d149e3478ce688571bc437686d50d820a46215812082af00a435e920918ea014c90e921b032619f40ab82910a4e3b648f2824f077e09cc637802f0ddf05e41ebc0c72225055e02986890d160f5c764922b02ae31ba148c0530052337c03e8053005231d490d863b19d6125406b83e517ce1a3437784f105223f9c21a46ef80521af4029856f19cd1ab602b8053196d149e05b80a7059100a603e8c750d7a00a49044157849e0e3c83440b989561ab2014c43d017202d400a8011005215042a592210a9a15bc0b484671d163e0c72a8f7f09e2149c0ab40298a3e10f43ab84430ea61f4c3e780291f0a1a346598ed71ba100a622180b7002a001420e842108e232cc74c802902f235cc841906c8053064c0658029016e06bc83686ef21061ae49128d72996717a476c47cf80ae1f3a3e9c75700ae436c3e7cf531e863bd436d82071d991d5e8fc8c488ea7147c221843d0556015c1068f0d22ea1b6c78446fb8992198236ec17902e6346a35ecc7501e637aa0fdc02f00ca035c0c99225018e1aec35b86d500061b040fd906089bf0054002847d09bd0a460cf84f1024108de7be84491f2101f603e80591d1d01f603e8757244505562a6868c80fb0a443e78753244631d402c805700aa3d8c7858e0901ae1b7403e83bf07aa3714842407d80b201f472b8059016e029c165815522163e420aac05700b23c2c62780b5002218ec3468f930a8e0a4c0b7835d046d01f602a80591c1205541ae807c85231f3c9118c75019603cc02c805700aa014c0a182911e16382472b86dd02aa0d7403e83bf07aa1bec7ba407d8052015402c8e0900ae3c2c06580b7016a029c1038ee3058a09cc8d5824f1ace3ca403e909b0d7a3dd236ec19301961b72148d22318ea004405a816706ba016402b8f0b046e0a441458f75235a3ca211bc05900ae3c2c0658029016e029c0028013040e3b8c11b91d3058908de127827304ca359c11b8f288f9f488c63a805900ae05c40bc8f0b1ace1d5c83582071dc51d5e02c80571e1608347a344df89be10723a9cc750eae1d4c0b980591ace060c72b4753a44631d434585790aea15543a980f300aa014c0a1838d072602dc0538cb28eaf1a2c2ba85550af2488c63a817923fe1d4e28392230a3e146429187cf0fa61f94254866b09e6) (ReplayFast.packedGroup 6 0x48f2454c8a91f514cc699882eea6b340441f05357895a45c23e0c7c10b3d4d5632d84bb255d4d4e33084df8b1a137a2cdc66d0b354d4694d8022a69f1034274534d804207ba9a5c33d16894d262aa84510a514376117837307b60f7419782ab21ba0bba9a3ca7b24a22b223a9c4090ea6463402453458c3e18f29a1c5ef0b994d067228b92a44348849934f27865e3c9a2cdc2d1066a1a9c41785970f2a0bbc2cd867aa2e30b4419a9170a67f0e9c1c3834d25314ca63cb876b0e8e348499484d0a67b01d446d5319a3ae134a8d3d319234d4cee97e87088f1319bc1688788a67310242038b5aa66f4bcc23c44f5895a13d299ac74d00914cce290867ea66321d48d344f589ea14aa3e1c67f0d06174c19787c2a65f46348d35127a24e11d2357c6af0ed14a6616f929918e91ea6337873785a21ea2047c08f00f91166203882e8007000c248873708b134ce2ec8d32a65b174c340532b859e0de2994c0f3039e0c1a993c57d0bed494e92988751a414c960ec87f08eab1a4c251869489eb1d5427a5323893a38e423753218042132298fc4d3231a361a98ec45708e949ae0ec9260a043115c204804920421d2c0a7877524d60df298dc1d513c14c5e94b837d003a4c5a98cd01f0ed14c5e01084c903914c562048049262746342d2531188124a12987c2d926014c362018f80a6170ac431c51db85a212ac8ed52b980424ae2984c2a70c254c1e086830699c7160c67153058c221554348530386aa1a02980c3531e4d13062608660a5ff11441ff847ea5fb407c295527985a2074c93c52c5874e4b1297dc49b08d14be62018ffea02f405c7d452d7a5ae14a297bc79f0cf54bd62aa8528a5e71cfc3a552f189563ea2977c00b00421072976cb1108062c7a975c6650b061982974c40f0b614b9e19d83431439406e2a9808f20354b96158825aa5c70d04964c333259120960148824a573007426492b8a5a34b441bb42418026073412080c0a5c301bc00c9296a5bf11ac96ec49b093a1a4296dc66d0cd6289296cc5e30bce296296bc55522154b56037807106f54b4e25b8660a5a30b941738022a59f063c0678144a58b0dec03892c4a59b02fc05682c8a5970e9c1ed52c9867a2a52963c297048d4b161d3901506f64b0e1518692a5830b7c1d9929906594afe1bb86010cc14af632f83b3064d4aee1ad8142a573199417285890cc1418e0269062a56f0b3c17752b58bd61a02959c3a1069a31d2958c1d305dd4abe2e685cb255b128421b52ab8cca3912954cfdd03d54a9e16f83b306f14a9616f83b306ed4a8e1f6846c8eab1d543ae4f8f9f1e17542f08b7c9f1f2f342ed8b828f83192c3e04f839f063e3c21e8ce6a5430cf45a7529f8a9244f294eca0f168a494455e529b8b1e198294cc47b06ed4a5e1be83790542091a94ac6670a9e376221fc445087e3df2949c65d06ed4a467d7867aa51f160c2f485aaa51b1a74597528b85be0dfa942d2851b0d4a262549287880e3664942c8010ee14a0e345854d02d20df2940c4ab24ff12a45db503b8aa640ea93ec409204149ee10085d0a4f30ccc17752778812459a93ac0f305ed49ce05680bf058949c600e8246a4df152c2ba526d8caa1722935c22f223947668ec84d4a4d303ec91a91a6a4cf148c80e526580164202931c2d10f5242128a4c5b30b5a105c8a448bb805222ea930c2d105dd497e43a82f6a4bb146c33f523d870e058c91e525b8256140a92cc6770b3d495e1a88680a4ab176c6cc525385a20cc4177525185a20cc4927c1d905dd493623b8cf90b45492e1978680a49318443205247807e026a922c3350f821d4a921c2d1066a0bba920c4a909a138e61fc8e3881ff008400680fea47f01ec23b523d8a72195c346523b87020b7c1d0837881ff0fec1f680fea47310742d85237807e025291ac7710ee61c4c3a6923505e9401619f9004a46b194426952338ba618f2918c611072e1a5a917c1cf05dd48b62c185e90b5948ae1d98694a45310247fe43f387e6126423452278d3a20fa898c38b22611d663ac911aa44b02b423752238baa175c5c252218ef21cf46c3521da04a0da290dca7924331a7452452178eea4472908c00d03e148268eb84cea3ff0cfc19a8a8ea3f31a745a651f78982008a8f8d0a10c8147ae2c185d0a3a740c4839518d8e9a1dc2414c6111051461619391838342039c0b4517d839e16c28bac7970e161d1c17891378ca21342889c3ff0b61442e1d38694a20f17ac36951058bd6485a361c33d06662a4a261c4c30cc11aee35d86c2a04312ac88d9021099d43be386875c8eb31d6489c50c1893a19023d8c7b1029502de00980b7049942de15e8280a137448c8189076a12b101c7ff508d886e1742842c3310f7541b619a87baa0d3105c82fc1e70b6141464d880fb176515c62918570a037105c244500d809a417a802c33515213fc60e1829f04993ece332868c88b7124422d4b8d8a9a2e323cdc0c70f353dce0d291049ea708448284d03888647c22a2c5451a051e0e02887828f03009c3c04dad8a8e36b20c1c1a503053c9e1c8918484ef034413b4ef5805e48923eec54b0fb93b661ac851c9daf034c8c64ec98712460a08fc04d023d018606980609cab0e047f8493585b224d2299c1a50a650d7e1c7835e9af304346bc4e3b86b246ca714c1a522011806300900c9bdb)) (q (ReplayFast.packedGroup 6 0x29e29abc3430682290a99fc3410686290299ac1d320ed4b9e51d823114f14b862d6865d06014b26306861d04894a6616d82dd0045493e17092989997493c665529985c6008a946ccf1060e0b6c011524f8432080c65852459e72083478051afa35e2cca91ec0910f6d3d7608683089de3143c56e4e839eba3cdc1e28e8287830f041e18e7a99973bc47a98ccaa3f30ba433051af867a299a071c0e301ca198286ed0dd1de2085466551a78a8e14da8d2c0c1010e2e328a5c33d16a143761078227196140ae80c902aa193199417d502ba59228bc19b8a4ca043021c13e501986824b9a1d1c3a321913f662a68fe89e4f0e4c04382bd04f936b68a58dad1a6b13142344bf794d6143452c445d9fa2443c22e8fd89743470458f4a019402143c28589ee9403280428689ec969b2d34287850b16dd2d365b2850d17412c7e34d869d162e2cec2848b30950f2c342868b28942b141c3d449e78a9a1b7c00949e5a4160bba4e5c57d1a691fde01487f693871a6c8fc4863a34e3ea23d4c54d0af1165e2be85f48027004c240c54d0483147c2bc407d8052233a009c59704821ea403e886326fa165c1c392c5074e053c0b183db065e004c167910b0aaa1204255852b0eba1c3434d8a77249e2852240c69b178d004e1c383a707ba4b140b1815b0a9a0ddc14b82470016004c01091af237e35ec7ec84210901218e987859680fb165c120807c8ea71e5c33d42418a9a0e1c3a986590d1901f63d4869b0afa165c1c39373258a192499f814f02c601f416782d92216155412088632032279a120ca05155e29945d38ba303b24d5a03ec597070e0e9c1ee92c502c6056c9b9933f0f521a6c8df837708f60a5c12380130042270c4f2886313ce408403e9329155235ec7ec89cb090207641ff932e80fb0e9c1c38377037a072c1ed91bf0a9a29746bd85790aca01f412049e794de4ca455d49e5940a2abc53282d103b243724e1d3010b2d218e25584a917691d4e8df8387174a0e9c1bb83dd0576091c6bd80132055165e3d488630cbe0b6416f87530d3a2cbc9ba85968ea7218c16f82d90cb20b3c3d4857d13ca1a74722937713ce2c7c255932913862a1c0ec8752963f27845468b1f03b249124f3ca45143a28fc255866d17ed27962be886305b2197c3d4869d26ea3c9a431c9e70f5248f45a6936f234a218c34e859794922d044f28a9103b2401416884ab0cda0bbc38885972669218e5a6869d26de48f443189b713c2270c255932890c74dbc5d2923d070e4b8494684ab20424a64994884710c62a1a994c57d0b354a6651f881f10c54a365228a8d0bba0cd4942c2d1264946963d4928d0f5248f45a6857d0d3a3c9a431d34710c545c61d990409e4f15341c38a41165627740ec9317165219ac256917125322a225a6c69d0cd239146bc923d169a4a145a08b231522102433680490e9a1e7c79391a4a50b0e1c3348e451af248f494284ab20422a1c3369328a50b391458f84090bba4a1498b937e969b19a47228b2f16362a243368f27169a1e5c8d2c5dd0cf52d362be876b1a6a2c324f3d23d234a1ea49c0869d0c92292c5988b43169a279c0ec84ab0afa45c49b78a92a7031a6c3d451a58f5248f434e938123494e0e34e869b13cd4e0634d869d0c924dec1c38b4309564ca62ee8f27265219ea9bfc4ab09522cd29bec69b175d4dee34d869d16614dc620493708f531ea432c93798a9a0e1c34653778cbe4dd62ad914aa6e70e9c86c536d8a2e15e23d4d3170f514d9650c81d914f54cbe9978048a6bf293499ec69f14f54c5e2b08d7aa437101c2eb9284a413148c8bb47a9974a0e1c970854d0f520e9c1ed83dd06ee0a5c123800b002648248d7d1af26ca063a904c54d1af615e42b280c100fb022409f807c974b0e1c1db815b06f11ea62a683870f524d049b6935d24362e9494c9317142e2d3c5cd8ac70812482492853178afa408459389ff171e1cdc5554ba5870e15345d28a0717622ccc2be873725322ac290dc7a926824db49ae923d070e4cf490d8669262e053c9b9840926bd4dce6bd85550a561d743a4804926e3101c5ae521b94be408490d533da6da4d7491e8387140e2ec45998b8b14ce19a498b814f1f521d7c381810d267a1caa9b6d23d17922ea45078bb7172615f42548409099e1d2c3b781d50b454d7e2678745203e4d842954923880e248a9a0c54d20514b062e9929d8a4619fa491c5df0ff9203e204935e8f5348f41c392e126d24a749ae8e450cd24b049a0869f26da056c9b787a9268e218c491880f10ca23f42be873690c735ec2b280c10112218a9a3c3b50c4b189434947a997a628645e09347159215f43d447378cde1cdc928536d870e4a5c009936ca6834a749ae8e450cd24b045998b4f167a15f49b7934115294dbe1c3854d25314d0633782d1105e101c58c52c18a9a299c41f8a4d13824db40a78d7b0aaa14ac3ae875f0e921c0c02483ff267a122294ec471247a15341c38bc917522edc2be84a9268219a4538929d25334b041d99299027215e294ecabd0f524a729b6c38706f20df480583b723364dae2b28d7a911f223c1978028a6d30e1c7e2c54d1f894d9e2b28696a6cb0e9c1ed9363827e15e29b0c5551af54d7e2038b54a6bb12ac2568ba4a6b700a444752c3876a4b0c1bb44818a9a12040448d7b0aca030291ec54d0ab6) (q (ReplayFast.packedGroup 6 0x4e82688cda51a2205dc70e4e218c2e44226d2c1791a21342e0bc81731a15365e0dd83231b270a941004d8184aa11cc2894d2785460932691d3d70d292fb6202859c97d72fb4608817917d52fb60bb817317d9345668a817702e6349a68acd1502f2388267dcd8119f533ce6918cf299ff33fc6c981751b4936366c581751b3d36066d081751b19348e6c081751b2d344669181731a2150460e981d514e93bd601c92a885db177c5e841b3818e05e477a82ed03651f363e680c0a81f00ac02f540d871a062aa05c1c904895026286866b0bce0d0433d90392561501e24d8764a80b14940b450078392401aa01c6710bdd5006013805ea7ff19b43358a9aa7fb1b242a4851f029a15cc0a284e7069a06a49fdc0eb02594fe616a8364a7ef01a40338d0ca7eb008400f82e907e142960c990a520c109062a48240a7e700e42d581f0a7e30e4c7e253ef8b0617ac2d6429f83860a7c10053ed81a60a64165533383da42ac16b83470712010c18150438a82156c29c49f981f61eea3e0c6470f81144e9f793330a2627ac2f285df13fa410c4fc53338ba64cca996c1fd03d5276e94c8023020a0c0a482c383060d144e2e9851313fe178c9a289fc8a274cb428989fd0bc627fc1aa869f13b5144e9f793ed0ba6144c4fc85df13d5144e80e83550b0648b494781e9120a49cc3c285cd07d6144c21b53ed8ba64fb49f7c9ff0bce27aa9f6c34b0d014fae1a4838927d30eb41ed53e78936119a9f2c65f0a054656334919487570eac1ef52f787124bda9f0c347206d4bde1a390dea48b15f43b7877525ee167a86ed0250a55016e02d90dd2489123e24784971f3109260f58abf200d072e12482450396181a368cef50da2047a9edc5850c1141be0ca906ea39b0e5c8e6490d8b1644b2397c151121904863978fe5024144ee2a8913aa0df032c0d6906f00bd4e4621e8f84a6571544804530d85a61a9a97bd327039e08bc13c463f857e18fa894c385225145e61a68ec4a26b487c2d850f3a25a08fc949503583e207bc802c38f05ae0d241814f5d8aaa43ca630c3911eb90a461c28290957f0e0c9c84ab98a8645e247dc54911f52ace1a887a488a701ac229461580d61852556c06718c12a9e01c903495430af415b80c09523150489a4a7f8ede1ff2515c58d086d2586319869290bb12b40a8852a90b703ec83d4623871e1a32279c85d10b6188c27985750af2159c2b28523158e1a6c56293d50ea3404432044f3a656188c3c88ab30a8215242a68ab9155a258425684f30ea20cbc1ac8353158e28ac33580fb09a22a843a685e725ed1d4631187910d16217442d87510f1b15bc348475187b60ec41f085770f62159406993d889e72a443a8878d145613cc80287a5158d1e363c6852327b51e369958549155a188c3c88ab30a822ae42568aa127c21d1480f854b154e15344b086870d1615dc2aa85670a561ec40a88abf14fe4c340a38fe10f1a4f8e022841c957f04bc09682dd06051d46548832f09e628ac1ab93da89e715344b08a910c461e445598541157212b42a48aad265603ec2688d850e961d143a7876f0ea21c4c178864f15424f6c2a48aad0a962a9c20186230f222acc2a08ab9095a4cac34885230cfe15542e984f30b3a109c8838abea657188c3c88ab30a0e15e42a493e51559188e31190d915664f8c56386950a4615542ad85790d062ae434585490a9a0cbc1ab84ad155a258451580fb265613449f2c50915414cae3a2874f203e1c4c295907b05e2053c9958a7ea7c71a6c30f8ac4a7c3152c2678403154d4f7e2b385748c47217442d868f0aea15dc34585490a962a8428385230a322ab45538ac71566100c3358fff0e9a1e7c34e869b15222b1431183b120224d64322832f0ba619ea809c17b202641ea9eec69305464b0c1bd80ed02d11b6e28f86daa27f188c89f53db8d3a2b1a9ecc3db27af0ec41d780c0a5970e0496553d58d3a2a429e9c28104fe0adc12653d19c5a0e8413283dca16f021c85b53cf8c1237b42e853cd80da01cc24344c3a49e130a9e5c1270651033e0678096a773161c20885aa9d134ee459943c187823cfc1e58e88a7931a7403e43d7805e06541eb53c7871a1caa9e2c4ab09a51886310827ca7873e949bb53c1897212f40b753bf8b12077c2d653bd9fe2172c310c6170c4209329ddc5531f6548e62c49238a7732c642848b3ca76f0d0c1a08a3ca76b0cf452f53b3868228fa9d8d34b14e14ebe1a08a44a32b0b5c8ca53ad8462096a543ca870a16143c58753ab808607aa9d4c7130f4219ea9d3c41309114e962ab8572a747104425d84e8a743185c304538d80e64e329cfc1ab06f10a5e14b8248a73b12fc330539b99ee45329ccc29704894e5e1188362a0874a3c821922ca72b011c2d5504f8176413a821c047208610729c9c1bd04954e4616c8302a71f068c0b75119803a44629c6c3ed00454e2e1f690c108cd48e60058021247143ce24790f2a7130a8412652e7a5ce27029c3c3f908cd47de02a81a701d647dc09653858a3e13aa66bccd71e6e083477f5381864a04e419651a789e23182666cccd1e8610f47a341618a8e131c0b091a725f614f28d3c547234e14e423481611fbd49fe9ae927f17514df6860846aa6ef493c330445b8be6116a7a9c3eb2531332e6658c9b1ea63a929baca6d26df0cf459e52a1a542) (ReplayFast.packedGroup 6 0x232c75982291929232e10e821f197921fe7f581a306ed21a625591470a51086e0768166804f334410d802710d2334410d80271931086e668821b044208246574869841e3252401c151204d1f3630c863c801f174c46587cd001d1f6622b807b1add1f362c1861f0fb21722007c00f0bba1f3441988cb001e001c038801903e20d046d2891510d2207440191e31a7e21fc0c68231069a3ae269fc81d00de347e1c092c48f9b1f34434c869001d232e0078d1f0bc6232a68fc5e7001d1f1e3e387f49a3b0d248ac4d0f80f635223e6d3eb0f99229e254850b09a11f1e3e388a7113e22544368cff846201cc036807100de01ec6a58d0d08ae05444414cc18dba33fa639c69d1a4a229a633c54f08264f32483c06d00e2432a456c007003207c2434c69d1145215e0f5922c908b1a7434d88ac8f9b45a4007818d103a0d7c3e685e312311f362ee800e851b0a34833400f801e02cc00d85d30f9a497421b47cd8f9a003c3ecc0b30036187c3c884368fa7409429747cd908a24b23b6c07300e23932246c65d0b9111560bb8260869f01ec23c42378ba6110c11b400fa582003a057c4551afd016e68e8e1702ee3652013c215044e0884751400f8eda46fc6398927069e085402580b3016202bc00780a500e601b4031807100de22d442b87cd10d2016c44691b9077a0e647768e3d1a7e3c146f78f03046a08cc0628027032e036c24687d880b7174c1a78215044e08a4639892710ae016c00780af0166029405887cd00e201bc3e98fea80b7003c05780b3014a02c43e68071058a204c02d8eeb06b608c48b4888c90af22d43b68c73124e0d3c113804b01620294039806d00c601c403788572516223448382c5102608c478b8f151a8e3c4c221848d07d203141ce839b0d89241e036800700e2006475382fa90af1db41a78215044e08a4639892700e232b44468857072601b400380191d4e055242bc0b1014a01c4162881304623bac18c8f108edb0d3c1148221044e085405880a5000e01c400c806f0eda22348b48857120e4a2c63182c503d63a8c18c8ec2920f0d3c10a822104521db4446916910ae02cc05880af001e029400380190ba61f341ad8ea51dde07c242bc3a728e91db63f48c73124e0d3c1148221044e085405880190ba6319c100947b0b061b4c308876d10ae204c11893ad0e021bf4386871b0e4e41dc2fb88430c9e0d1c1c48363072e0f6a42bc6650036001c7f492010b551db63b6835f108641dc384901f0e36215c83c839721b2241c34a890112221554807476d81620294038801900de0b1440982311d6e3c44721876d1a1d32fe99a9087275931ce038946d123a17646d2892c98cf1fa4633806d00de350c71f81751cd5319e1a7844311a5318e038806f05be3faa36bc1771a3d0d3e63986d70ba61b4c1a794850dae174c30f86d2869f187c65f946d00e2174c65691c9069e249c496888d10260ac41188cc0869f001c00c85d3069e1a041a581eb18c6319c3fa51c980da01c4a0991c924ae51e2a42c0b1014a0b241659483871633ee1a693e898e71b5c2e9948298d331cc67d4c678d3e202a631c06d00e2319ca428c6304a231a2a42c25304aa3262a41c0a5001e02bc05980b10f9a3bbaa40c0b1015e06341de4cbf814a4352656c07100de0ecc9454783995a17cc65f44e189c21082090c19701b613c40908782a8ff517ca3ac07100de51f236bc6d720824b04a3a547d87020deaa3ad47512391b5e36b85d30d0251ee48e85df11a551e645a869f125951de19e88b4a2d301c4037838322d11b5e96085d3123a1b5c30f94758bb224b236bc0b100321b5c2e74c6798ce325c12b8cc0a85b162ca1654738042007c17454718aa20e347d9521f8a9e104c90f9154816f09fc14080b7214551be1c9904ca8db01c403990baa0bf106482f4291847e0e14148946b84fe02560688094a8d316240ef9154a8cf1a6c59d5465a15e050aa31c4091b0d518628c8146a8a711242218c4928a6313aa2fc81d03194dbe1a0936ea8bb18ec2f74cf988f233e42d2545b8c9e0bbaa2cc687213d515e3348665007207c40de81ed0d1242bc85a827ca8ab1a2403090af04f9413655083dc8b3b41342ce5453808e511aa28cb330d362cc2a27cb670d362da2a26c0fb14bd512e07d8992a8931a74543456b8ad6439aa23c6650cce1e8aa22c69f1695429e3438689214d510e28394418d0e15e2a1fc2d3287b08c41b4543b8b1618221bac3751c524afaa1cc58b0c4e1822a1bc087050143c6333839321e150d60eb833305a21fc2a19c5d10c260c743305431854a41241008fe1038a20641de4613854a184aa17c0e3004550ae0e3942aa85b189c2e4542b854a0c741005429807a026aa13c627126d50960f291eea847189c8a64ce38d26338c34854218a9e104c27244c38986008aa0fc61f0bd218f2a0ec6270d2115b62b68694a837128c24d9108a73f06949cf4efb8c4e172a6f2c4bf270d33466f28cd1195137966f2820d040e3b426f2ceb304323bea0cdc1970322066c6f24c81809601340288c8098f3065c0c88c7885fb06ec17e5419875a0f7aa0bc1910f3550562a0854d02d1504e345827c819f00d406749fb88e609544fd46af895615f4204859d08ae1aba364c6c90a92144402284e4a3cf12b48f34e1d847e0dec1bb865d01da060c3064da58b16))))) (q (q (q (ReplayFast.packedGroup 6 0x232e48a821311950a8e48a88cb04220814654424b8042091412582a30851350e0eb8d4305ed3a0e1b985329cd7007400481ee9cc706ac8204e4d847e0e1413f4d9b8ed61c2c6cd859e9c7f18643494e3d857e191230dc61d0c35385e33785dd0a16229c19d91f29bdf0e3c94c83069b2b0e248b04d7f87124bdc02193e0860b0b5c1a48111060935be11783629a9b0e4c0c44d4390ea168269fc2d7069240f266cc1d70fe133461c791629963122424283ed08dd32661d690d8992b08c47914c5988f60cb260bd21306ed094660b8d591a7a09446a64c5587020f6a434c0fb10d1314e34583da988b115c89391e69817015c60544e388221064271928c9867096484382ee8c4719a43114c318a1648a2610c23f0c19118e231860c983f078c08b83069837024c0559001048d30661c683dc982f305c78e82551da1305e12b82531d8130461c493e088bf117c884490585b22412607c0ab0401302e0dd86b098131e142f49332980b0f845ffc68b0af12fe62c285b097e7435435a4be58926469a5f1c5c30cc12f6e729847b06fd2f6614e913f01820b2c2518d3697af14cca194bd583920932219c6d90e6210ca497c1a50d2921fe7f381228fff13c42194001800240323c0c1a7025903ae02b83210cc20fc40758fa509911bbe2e286608d9702947e346b580a6034c06046b187e2465a31ec0ad1f8d12667318fc687cf49947e343c3a2a641e21e0c393010e063a146c4e7227645ea134d13f0c8104e67c0843d19c9049668887fe823f13ec0e34035870a21fa018cb33130603ec526402b8aa611fa012c3c11d050046015802517b600943318669057e00441ad902b1835004601280110282510c6104011804a306ca20830b051a00940088659026e30241948327027242bc60c8bf90d0e1a2413f818f235a30445f590590d9600c2012c02b05820afc012830b1932433c15f86690cc60094185902b06b62ffc127803517e600ac64c8687023e302c09b8578823f05e401781930f3500d615f8025061600ac134402580562f9c08f81390d12009414f90af04fd009608f81392882050401280570cb21a2416083271f8e00d413f8c5303560494a0d83b31fe104e601c8128804b510408f802b05720afc1278137193204e4099832317c62f5c5f283c3032a0f9c5ee908302522f5401286ee87cf087c5f4863b0d250a3601b82c11f8d04a63328669037607c208fc11f057e00ac5ef94410cb2198c3348141186232c4815411f80561a1c32a865905820afc08f8055051a326409481250166510409c83250aea127c7ea85d0851b047c09b94408413064c2778122823f047c0158687049e08241468bd917aa44349b18bd6851b047c10481412881082601586590cc619a416082bf049e0ca48158c9917e6302c88690cf17fd047e08f802b04e60a34857820917d10a368578bdc84d342bc64c411f84d218ec0158be7023e00d4a2a411f8caa1742040c0d720cd00ae3318669057e0f9c040835b00560c64025c207186500ae60f8081288204e46078081288204fc602819301960f9c02586590cd20afc331808106b6510409c832d061600ac06b811f1fca1ad402f863d0c7616fc6228c59189e1254146404b809609a461b428d80d20a3218dc56521cd02061f3821d1881012e18d868907ce073c13f80110cce19a41278c9519a20464006804517ea0314040878128021ac402591ad183e05d460b404b88e20314032804b188a307c497819502ea126460b86030306316462a8295092e1b02668c1710f022fd264acc050636093c5fa878102f2307a18dc68907ce073c13f80110d0e1994333863d17ea081c61980570b7e070c14f8c4f061610f4624841b08e212149c68045180a0874620831b181e1b4460f4c51808e108a497cc4908e6314224cd2fb1b4d0fce01e811887cf0f9c1f98c29192a312222dc04502310f9e1f383f384e630a21f3cc1f07fe1a1c2448bf50022093c31a845b0c7a10f431d8c2918b2313c1328c371b4a0a3c1f983e718a1116e61486670cd21e040b881790ef630121f3c3e708e6116a092c6650d1219a416090a1214603c603688ad04fd00460788011027e5102078c66918823344332892f043a30a2008c0110cb2195c09280f1034a314a008d44119a219a4332892f003a198c15c82bf0022049c09c902b040230941038c30802319a4332892f002230a2217c49f21cd00466688011002e428466c801f0012303c69f86b10916012c3328667084231241108c570c7631642178c4f0932127c2df8c5118aa30cc0cf8293236134fe668801f00121994333940f040e18f461984210b7e312421e8c4e99b3032c60f4cd180120b047e38be6997b2c4c657c69d17013266331866906b640ac5f14c538d0e15d231ec2c1195e18f462b8c49189e110c87d8be68c7b315c0078c53195e1a1c33286890cce0b0415c863d17ce3124a29841b193609fc64c8484995f32bc2248c56995f32bc62b4cb1826e0ca2657c43b189e314c5f34c438cc619a41ad902b1885314e1608fc70076312462b86590cc619a415f84450c7a314c2e38141026e0ca48158c4099370104a234c998c06195432c868900b21284a2380c100164ef49cf8da6992b1a1c33286670836011c24283ed0841245648a8edd1e02081c66c4915922a08541048c9a922b3a941108cb09197) (ReplayFast.packedGroup 6 0x19c5f246c580a2125436254a9854e0802a53c2d706920c9aa52c4ad1655528e7f8827ca9431a6c576549f8cc2131e263949e9a9b15346a6549f898a008aa4ed49d15860d0c547549d86760cdc5a553f395922d441cc8b08a32b00e40f8858327e538361fc91948fc31f847064db5a21a36d2a4dc95329330cf44c153b5a29629ea9d2d3b5164d41869d290608da706ec36985c9215607c42c6838f22a53dd60dd90ab03e20e3c18143c59eea13bc1e28f468867125421981229eeb38142778f74a92f37ec8868d54a92b0e2c1ee5493969217745a853a589de10ca896c0db2149388e2a093a49bc313747e94ddd8ef6116c2d8435186a2147223ec47d22213216610849d225931e663c8191032e378263cce231bb931de63c8c85032631da2c9c593047a182284bc385047e09f260bcc1706fd3d9e6f681f506493afe0d18371043534ee75f8d3b04a63b32791d0970cf51eae33387aa9dbb0e9c1c0837693f73d9c6b08f231ec23b743ab89fa981f303c7e3542f80a600dca17549182060612827c02f0192094c06c46cf834e0f6c82740d981b205dc3674547830a063c2a3938e81cb198418180e50d61523e16b90370cc2137485f548d808e06ec0f881ef071e015c038829f05ae40dc3588109217d522e1d38c18a0ff41fc1164c5f895a054484c42678726264c1c9948b1356099c4cf93d113460e3c4a9838512e20e2c4c1909518be1d3aa45d41f2915522631d93da84e348b42f482710c89514e313896128a6030262fc71318bd099e3458267270a099c34594890a3e1392a44c4d917fd46e634f898284cf0e4c1c5898304ce522289ec1d70bb21512133c68b07160e4c133838f070a25c48dc913d291a38844d7548d8726099c4cc838b071e4f441c289712372269c4a98983067a0b4c4d1948d0e12317c17789ab039e48b2a46d01f23ce15546d351b992a6523c384948d2371523e4a98983067a41ec07988d8a27b501c89e548d872e521e2ad8694a3731c6c25c9079029e410a133c38b0726260c1c79487072646e413389aaa9170e4c1c5898329131a7c4d8547b8772258213acf4d0ba1099e1c7839312a60e144b8838b1306317c38787090ede1c6c13389b128f62632133c38f0726254c0eb838512e20b4c13a89af1b12099c6d242758d161fc499885d307fe09d432251b987261f943f494692372079c7d2851f284146e61c984130fca1fa434591550cb646e2a43c33d12a55216a10865b22a951ee1c7839312a60e144b882d30afa35bc4d74c5f867a317a8dcc4e90b62044c8dc417b82a241ec38487110e361ba483c83c902f5516e8eb902ea8ab29144a281511461514e0458cb18d1632c279bc1a502d53bfe842903126713b6e9d4907a84073b6c79b82031dfd35be31386931ade50eaa07c507238135b62b08d6ca80308bca1d53f7803e003408c53e18bba179c589462b8c5644229eec1510956437686e93f894fb286c4aa80fb14f94f4e06b90a4a7a3146434591c0a77b3fec22d5351896e45fa83ed07d205d4d3e38e8368a6730e649fc52fb85a63362962caf512de03ec51c427584ea12222ffc1a30f4d14de2ff85369fab475c17a47af897e15a43d786950cc2068c10d4bd58cb2197c5ea40e981d21e0229ecfd50a794056083811300451ffe96a90148927124c3ff4e1d870a38720b0c01d02c142de1c690b693cf16544f340138b2a004a75bc3231d6d0f9e06983e6a54300e48554c1f871e307a946c54f269d31ce63988449df7162c77d40c5818a50020c3c2bf030d0eae1a683aaa51701949fb46c9896e1b22941c549270949961da93dc954f014c553521987164f4a0abc04d02ad05860048160a4270e2c9e852018a824a0a8f9c2e12535478e7ed848489ef3f6c27b86ef1fc6172a7bec54b0af111061e9868c82733df409c84410872337a7becf8d1efa111c67051c9a31a3ff28dcc107228946c630f8936a35b441c77791ef054e33728c2c70304c53bae1c68eea839b07f40e6513b956604b253cc51f227529de8c18bda94934a9c16f83b323091e3e287878e906b20d453b8a79106a29dc34f9209149129e634d8a78a34f14642824835906a369a8cbc33b0cf520de3339180906b499c53c861f0c8220d441b85670aca404490c518f811611728b6c5670aca404434783dea2c7156c348516181f613528acd2a106820d0c524433f867e292c53d833914590cfe8ac8a93067e2b228acc331066a2d428a9c34913b6044481b514783a6075453951278c4e4422873c0e905d143562a784e489c3011427050cfa2321dea865c2d305e9428e0eb925f13190d561aa8682a133115c45485f4a10705449fc4d6f872e35ba812c1d90ed61c2ca2d859ea003404460c48cba13207b2151c8cb05453fae01092ae9fcf4ce45b384051711306e204854585a62792231c58508c62fe42a281bd007e09b460d456da7ae15b489f4fe58aca18c43484f5380b23d4a7eac16702da069429b4f4d87ee10da788c2a521993c1600e802125de45242104f0388e63d32780c045217d3af612b82531d793bb602090be9dd70d341ed4ec18c3224da75cc35310311e9e3d386949d6f069c15283bc9d67062c01e81889d4f0e3c1a9918e9c9317dc72483629d4b0b5c8ca93509d4745140f285b0995303840b4491580ea08bc13e44e383ca1a2c271916d060d)) (q (ReplayFast.packedGroup 6 0x294029924f285a349c13e839304364fdc6c8405184e21882012c0391f8e00042e185bd0376303c052812900a6141c01281eb03e246540268051098e527c9bb831705c64ee40a382fb08b502765438b3d0a122cca028c053007206ec0948c0f1f8e029428380ab0002170c05685bd004a465402681f103d602a485780510cc23e948af8577285a1172028c507062e0b7c92782e3028e4ee48d2877a809b0c84095949f01d5009628383490aee1a3ca53812f0af21a2c81b4001837600e46078fc7014a42bc09480530da616e404e81b3004a3c4c026830b018600046f18e8b1a563a6c27783e50872019424a84930d8a2ab402840018616030c040811b013e13bc10486d90e62028424a800081433e1c21c8430813f384c6838e0700ca10e42618195032238145eb8dde8103141c2bb404d80723f1c7c98053014a06ec60786d3004a141c2dc804d0922048c7c5404d80a600e47e380a50376303c36980251e2638247478193215e359c032804d013a16e418580c3216a04a480686c120ce418c37680d71cae06bc8fe8dc902e20f1409d831d10fd0096040802500723f1c02980a50376303c36985b9061642d48578f471ace3e34747813d1b9244341278253013e3ca2040c025007242bc0dd8c0f216a3f1c02980a50da616e40d9809d0616030c09481ad010205041a48e951ae2373c0f5824f2219020601c8fc700a602940dd8c0f0da604a485790b501860c2c2dc809d036600940d680811aaa34ac6af8cfd07964f4a040c0391f8e014c05281bb181e1b4c09490af216a030c18585b9013a06cc01281ad00ca02046d18e9b01ae12548338197033e01460ce8e2700a23a5a040c065037600e4607830b1f8e030c85a819301423d546db84950101028603281bb0072303c1858fc7018642bc12484950142093c129809f1e6109260c9804d0d82419c37680d71b820f2c8fe41ad809a04ec09e8f511f3e3da474a8d71285e038c24a83cb032601943609063201a1bb472f84f1035a3e6c0b881831c520ff20d9c129037616a485581f1206a0bf41c7948e80a350cc741853306da4a92012d0b51e2637ec7898e1300a600e47e380a50376303c369809d004a092409e90350b52050478980510b72030c05690af025212546f18d071afa3804032817907961ce4702831d2866527c7e581b3270e1f82124cf131c1d009685a80251bf204dc7a4402580723f1c02980a50376303c36985b9215e04a4012824f0f66027c17582d71af2527c124812f026e460c6e58d691e56413c72c42499a0a094c6fa40259c1242d48578d97025e04d409b80251b9635a47bb8e9102f20f5a04ec0391f8e014c05281bb181e1b4c2dc830b216a42bc04e8e87013e093c124828304d6365c09b8f77050e3d22141c283051235ac7ca8e93221a04f46e642839e9239dc6a9813d1b6909ae70582891bf1092628390b5013a3a1c01c8fc700a602940dd8c0f0da616e404f826b215e046ca5181238d2606ec01c8c0f0252365c847831d296e051a08dc3b30d25027601c8fc700a602940dd8c0f0da616e404e92a10236027c9ed83e90245027e0298039037604a46078fc7014a1ecc16b949f1af202a46f6809f0cc20e0c7d38378824742d46f98df7026e048a08dc053007206ec7e380a5181e1b4c2dc809d0f664a8485a811b294e027c9ed83e904920a3c1448f1884930c2c8578d47055a3d52091cf5705063cca04fc0390376303c3d9834905ae4a84094824908f652dc8a6409d80a600e47e380a50376303c369830b215e093c04e826b0dba10cc04f80a19f3e3a6c6ba813d221a374a04fc0a1013e0c2c27781230db21cc421684351f0e0f8c2d4915303e110ce36e805300723f1c05281bb181e1b4c04e809f061642d409482950512353c277843308723cf47a1908f0b5252326a7c2890dba014c01c8fc7014a06ec60786d3013a09ac12785b9061642d485781291a9e0c746ad8d57296e35426adc0391f8e02940dd8053181e1b4c04e85b9025250cc18e949f04d602b485a90af027a40d42d48fcb270e35461d994a29a9f0a2414a8d511ce63cfc886813d1b651b7636e8289049e42d46fd8289052a027c85a90af1b2e04bc6a88e731b6600bc0bc879a8dbb42d47098d971ef1027612780a1013e027401c8fc70376303c18580a9216a42bca1d941307d2351c6f98df71b2e04bc09a81370642049ca588dd707823dbc74f8f571e66059c36e90529a8f353c14782891cde351c78d910d027a36ba6a7cd5b05063ccc6a78e71027a44346d84d5b9eae356c73f813d221a36f26fbd0b51be637da1f4c0391f8e16e40dd8c0f015a029485a812900a60fa46f98f131bef37dc1418dfe9e27365c3494df3a16a0a5414782891be6365c78943e98142027c18584ef02461b64398843507c60fa4927949f08de3e641478f2e9d0f3a1c7a5828f1e293a1e14182891e5921fe7d594328927067c278887f092506760c9819d1d0d418e0339062a96f01cc33083f9285d14c6298849b270d528e30394a29f5701bc7d5949f195152d61e5912ca8f3178c15a8f38908b2114a3c54b396961a7c5e844319f2610c47c354b1870a0ddaa57c45724f952b615782b51431352e034806500d6352aa55cd210ede1e749074e7b8a9213aa6dccfa509d1130e1f286c4898313042614d579aae39ec8868db897cb) (ReplayFast.packedGroup 6 0x21443f68341102a19a41c4810d1f5a1ef4049884d27c6100c03d8d41042231b2110c69b00520cbc1438ec50676217a03ec029065e0a1c03e8ec50676212a03ec029065e0c8c46740598a3e4812014c221104a0c7403e802906da22f4143805322f2212c1e280f31bd64ff428388bb1de612a41c6854d1f66230c9948058878b08844128029063a01f4143917910960b441b688bd05e21c443a688a7048222ea110c3c5240a0c7403e836d0d3600a446483c50cd20a1c1c48fad116e22f433580a700aa014c002850702863a9c28f83e101e604343fb809711760aac45387c90e961d3403d87030f3e31ac13182210cf50f161a9828686db14646b6431d863a0c8e02a80530a46052a18ec359050d0bb62a0868c855b150c8b242a58a4a119a143c2ad065e00a417688cf253a0ab41978029050e17b4152405980b2231217ec39301220a02156c2870f4a4f241568ff3050e1a743d28287066e2192176c69d050d0ab614387a5244e0cf414342a58d3e2322144c4070b390a1e143935b05124d6c143888f1fe60d0440f42898676211a143c88f0f4a22c202cc05900ae162c8c542838a163ff210cc219197109c61c18fac84d712e47d34257a2064acc8c84253895a200a124cce927223e4210dc5a90bdd082685a8142838f197432f85cd261212320e2c1151d92197c36d41c385422f520dac62719c506ce2a884ea835f16240dd85ac824715b49eb8692815f0ecc71f40258246009405785c70b7e190c06983e71f8e04ac01b8da709f2051a057c025085e10da02dc05b015d06b60d6817702ea368a0d6ccfd02e634aa08fcf8f179e488c5e9405b80b605e40b98d08804b171c08f8025126e4fb20c8c607243104a62a085490991009608f81fd0b8a009409e94410359009608f8129215e048c01285bf00020c8c0a385c7063a0c2c2e281911dce06bc79c8d611b86380c7428257221906be77381af042e30f473e8dbb1bfa3d1427b8f030da106be6ac82171a7906462d99257033904a608f85bf24ae000408f81af086e02b47e38305093e00948578fdb090616fc2e385c502460f7c2d9819d025215dc09b83271dce0b7c6f6860f13f6456410b8f1d1eb617cc7a74129a15e000413d812903220a020d7c5c50246047c0fe812b064e1964a3081ad806e1b2ca17411f8b8e06bc349812307ce06b421b85c7054a08040d9811f0d2106ce34483e0835f171c0d78201054a1a4a0d7c5bf000200942d98123035a10dc0d7819d1886171c1f390af053e09ec2e2800b038e047c7e384bf01523fbc304848313f640aca188698835f146c34241ad817e02b424c419f8e0e4eb20c8c68b0b8e45049e88ff11fb64422091c1230016416c0c8419d833a177435c85e716fd06760ce82ed170d06762ec86b88323171c349413580f633f2094c68900020a0400893ec8247171c091801d20b61a4a091c025028204ec7e380ad086e16fc06980a9014a42bc09a800100a6008c0e281c30246140c2b4827b0b8a171c2d98fef09061bbc3448687036a0614334812917d6510c1888c2a82532ff46038c0319fa30046c08bfa824710dc2e384fb0d21039624b84911f2d00962df800100760fac0128fc7015a04ec0a080e5086d009601283e7007616fc00080530c7a0fac05085c7288e10dc25b85150d0a039408a8107038e008c9c6807100da003c3b6827b04a21fac40388130fde0cd43ab40e5814241748f7841e814347bc2104025807600947e3409f94b61a6c52c402587d600eca238053014a02b4927843703fa1714260400180a600e40dd81291f8e303c05280ad000216fc2e2802507d6493c2608436804b029401c8053232a027c16b82ff07ee454a000c1bb0072303c09480010b7a170c01280a101c903ae21d8f8c81cb00e47e38053014a0b5ca4f94a70d1e19847d28349015a42bca1680eb01ca32c487540eb8072027c09e85768143014c01c81bb02523f1c00080a5181e170c01282d70982527c2de812f01d6027e2d59034804b00e400085bd0376303c92b802480a3458407d8fd4804b014c01c81bb0252303c7e380a50002170c85a81f10b7a465405081eb215e027c01290eb062e0b7c18e805107be01360268b170d362c6206bc34328f1013634e869f170d009604f8053007206ec0948c0f1f8e029400085c3216a07c42de9195009a07ac1278025061642bc207924f004650bc9bb916b01de048c84781411ca6035c66089930bc601444c84123864e1a3c937409f813e014c01c81bb0252303c7e380a50002170c85a81f10b7a4654050804d03d6093c012830b215e04ec847831702821ac433090eb01de45ac7298cc100a2035c2f285e71361035e70a8e9d1aee44346ea409f80a600e40dd8129181e3f1c05280010b8642d40f885bd232a02840f590af013e0b7c84b949f21d64c8c7e840a188224f0a04fc1bb215e42d401c8fc7000207ac2de919500a604a460780a50b860134127830b013e02846b98e11221a3a62050c24f06160284a4b82251c0244346af40a19cf20894740409f837600e47e380010b7a46540298129181e02942e1804d004a0c2c04f80391f8e030c85a80a1027a3d447b482251f3902866be8da31b6e52d46e0409f837600e47e380010b7a46540948c0f014a170c04f805307e21ac4330942f01de364204fd0af216a00e47e381eb0152))) (q (q (ReplayFast.packedGroup 6 0x448608d89221d13062608ae6875702ec05482c90755130ea2d90ca817b02f490484c289df453c9fc44c389ee02f496080bd032e130c27884f909de2dfc4fa8a5905a607642a585230f8647042bd857d0ae22e0a277c4ef0d3e276451e854b05a607642918ab30f86470454294350af62c542b8d1270c4e146e7ed93ce89f313e43318fbd09e2146c58b8a59132203ec0a88eff0adb2acc551451b800a198c7de856d0a361a7c448854b1f5a15c41cb86930eaa1a542b394528a371a7c4b944f18a3613c427c419f833e3482278c4ab09e218fc58b89f515662a8c1cc86a7170642b44c893dd0da31554a0e46a787320b542be82311f46392438f86110ece1e443378b708c7f12ac2b6869f13b2152c856897302a2166458a8571072e47ea2b8c151095643742aa85708b330b542be8231238a0da4308871f0f221d9c3378b0e8adb1a7c5598a848a37198c1c78fac817b513c0ce804d032e123428d856d16f612ac02c8a5b05a602f44fb81d90c7e167434a838d0aaa16622cec69307b60cbc2ce463f895618fc55281d9072e1a9c4c983e502a2432c81893f88d4f00141d783b1072e35ec2aa856521ba053c81f463f83b20b4c1d68d37126e15542ce832f07b60e342ccc99307ca05442cc459da64a189c5c240bd8716520c5528fad000a0e2c4698b7b017a264c2ce86950ace1594826459d8d0e0e5c82393dc8adb065c026848d0a36016434d8b7914b212ac2b68aa3075a34dc2aa834d07b60e2c1c689f5132207640a880fb0b3314ac87790ca8adb12ac33683350a9615b42cd867b1e461e5c2cc91668adb141c28591c116e102f60488005171a02a405e85671a4514ce048827e833f067c3b943fb800a0c6c8f841cb8542072c31e9006832f065c93383fa86db43441b693a0832f0fec0cb8b5516ba2b645a98b57095614cc585859d0c3e369c82082c1126e15541cb8b59152e15f433690e90ece1c7c2b685d30c7e4e5c4f5456d8afa1d9c38f856d0be60d8a2cec2d505a62a5c9f58a4e8adb1d9c35387790ed24c9c690822f0462073c0c389ea8a671a745ae42c1800a369c82081ab0c3e162c7108da528363f0c8cd93cf058219020cbc3fb0a66065c2b6861f1b4e410449b83af0cee1b445bb8b6116f6203c54e857d05aa19b42ee859d095202d45b546d19b4e155430f89370da22d945b48a9908ae15f416a866d21d212b405a8b5e8da3369c2aa861f09561b645c284570d9614a42e9875f0c7e1dd436846d98bba187c36580b5169a449498a81d513e519de2c58e2128363f0c36c84668adb2dd45b18b8109561bb45be84570c3e369c82089370ada15541cb8a9f0a520b54336875d0f321c5c3b3857b0dde174c2e581f70cee0c4a377c66d232d1bb630c8ec10b16369c710904127ce3f0c1d786d9804249ea0cbc1970d832dec34e8b10832f0fec65e8197092a369c2aa86c10db22c52360cda70aaa1b0436cc6af0da7174c9a246d1a3be27da1b0c57d08ae12ac20494af245220bc3a58361242d1b0634e8b848b8b115c67a4197832e12565b4869d1619065e1fd8619197a106c20484ab0b16369c71090411b4a15549f384511f8618f40d582a10a52007c2e8943302de0ef43ae8eb7189a30346238c1506161d2424a80db032e4184024456d9702142c3c88b6c8a670fec5708adb15be2b9c20484ab0a662b8c22b861f1b4e1b042aa90228a672b6c25586190d8201243a2901f1b4e4d2471044c18d3a2b2a1fdc4c10b8a13042b6853307f6130436886d90afa1b745b3869f161a1b4c4c381510dda129c2568b5f0f22145c2b0925d0b761402376d0991f5218443b18693126e1c941cb93f915311b7622b840909561b2c2e9867f0a0e01243a587450eea407c2cb93050a511b661fd84c117061a7c9048b148da70e347e245338a661302368cae315c22b6c56f8ae50bb21b2a260c4c1289e0fec24686d116f22e0c0ce86cb88ae102436546d189320fec20d848d08121b4408f84571fca11ac7bf46d188121b4422b8d011b0d1b4634d8b848d971abc9828cf487f70fec31e91268d8b0074990451b8a362b92360cadb0a161e4456e46b982a21a1603d817e8c7b4e1c29890d68c4318b43c845ed9f8650ca1fdd1271f8617b496e846707f6198c33086270ba250ac34945eda24e3f0c2f7942c8b8b2d6c34f9209161515b65bc85438d3e4824588453396fe1a7c9048b128a371a6c57345158d36264227ccb790d3e2c4227bcb670d3e2c32278cb7f09df1a7c58944c395ca1a7c56544c196ba1a6c5ad44998d362dea249c69b16cd12365c0869b16fd10ee34e8972886b08fc9498c208867026c46a803f17f110c65b4937117010c8e2a08322885f18648b1442d88a248fa20fc00521650fa62a1851f06450f96a258b6887c7189c48643d788122c321e2c3b50c5e1a4a1b6c59127cd0c8e2ad8572863b1a5434883970c220d8c32785f686330c6414f4287881a4352110c43d1e11029e0f292e080fb0d4c1c483da80b3152c8ad4057871a0f8202ac3532595014e7b98e54805310f4747400580520cbc902850700b20c8c00288f100a60154143814301e6146447e84a909a21d1438d8ec5259621944448333107e0e2408683db0fca0e5c9fc8a910e5d005603d8262800b00a4110807d06760a1c19791c71d8a014c02a814300b2029c02b8015000a) (ReplayFast.packedGroup 6 0x38a40b482e7257d102e2a583a728ea0e0472288650cb217bc0ce89e7174a4b0c2708c5a87cb123424a80bd0262106c2f7819d08164b2c197834d10d22e1c5528a5b07ca0b446994869891a02f4098819d25960cbc34d86490c7e2d6a205c3a7077e05c48de948b10ca004c43493c7027e04ec7c48f7b1d3a33b4205906e90d303441e282c890cb522c1d391bd0a9a51d41c087a92256056c3aa87ec8a2b14544c94495817a015409841578ab6442a098c13102ad0266068809882af055c24a46dd8dba20d2002c0051b71217e0028faa90a300149ec484f800a527a263c005098d21360029014909700148a944e3800a138a423c0051bdd20fe0028ea2905f001478244df800a137a412c00526a5207e0028ea48c37001430d4123800a048a358c0050d6120560028bd884d30014134480f800a51ba403c00526ed200e00291448fef001469147ef800a4b423f6c00515411fae00293d68ea300143a847e5800a276a3f0c005227d1f26002938c874700141d147c3800a4a623dec005249d1e1e00291a48e6f00149ac46f5800a4522293c0050a4d1b0e00290a08d5f001481f4581800a40422b6c0050f0d13de0028fc0818300140604023800a008a1e7c0051f49055e0ab81318a4640740984157826202f41e78b131632055c4b984f704e228f407d86bd161e2a1c453874f0e2641b4542922b0636156c58881970e5e2762138c66904e113de5858e1f161e1ce43a2901f0c3e369c820934722c615541d98b1123ce19dc58a415791222c640ab84f11c3e2c3c54387390cd61d343cf9041268a0ecc2e990190cf50f3e0988caf079e13dc34e899314b60f9470f8b73095215b46d385550ab615945bd819713ee07642c083ff09a649a43a58b850ede186491991ca8b03152c87684510dbe21a22b6c0bd16ba10c425484d30e8a1d3c80f8713210a2a941d9922b1c7e15542ad8b8523ce2dea27bc3cf195e04c405e86690706387c7d6869d13262d742188b73095215b426980f3157e0d2427b854116f6187c6d39345268e15542e986770d5e2e122b6c3830cd23eb45ae874b0ede1c0c2b685410b0227dc03d88da8b0315fc5c286d31b0d15fe30c823f06da1a422b6c38309ef19a434643cf995e04c405e83870a9a46ec0ab841b0d3a10c436f8005070e46ec9bc8659183a312c5d2934706360f341e78c3f187204fc85344f1870e19a40aa428f876643620abc0050ea60e1c7d684f10cb219544f38ba5268e0c6c71f93a101820dcc805413189ee00142b68891162e2c4c02680bd06ae28f49a0897301f6148c55987a50cfe2a1419785d3286a075c85189f91fca2c54326857f0b021c3c38483c507c6507431383230ede1c0c80f89d903da0b1c2aa856716221ff415892e51b5214ac06081310a52102c6f48ed3051e030c24881568adb1ef40268663017a1a7c5bf899106ae296407d856d0a9645049b689f516e207642548523156619fc55186c303da0b1c2e9873724a60abc8128fe50af62e0c6d486f50c4e4fdc11581f7211915b63de869f132202f4026835714b203ec5bf8fe70ada2dc42b08517236648ac711832f15462de44fc84ab263115b64c88a5901f612a4269874f0e2642142b6435786ae1e923dec0bd070e3f1402644e1800a35ec2b280c120760224395848508c2138229dc55b208634d429d47b38e9a229a150c2a11c7d1dee04c80d10c811de6893858b0edb3f6c2e84767875a3baa3abc2c30c811ce639c8b0a8ea7156c6bd473998622c3a398c66907221a3238bc23106391bbe34f8b0e8d8343d429d40bd952202f231fd2770ea5130e0028fe51a4510ee2ad926e832f001429f85672142190430c918f227d02f605e9267032e02f421d863f09862d8456d8b6316d227b42a586ef22b6261c528815103b20d0442790708987065c2b88197017a10ec31f87170e62152c8ad84c316ea2dec4f8898b14aa076407d90cb0e221d344538b6b0d7b158493744c38876065c05e854b22b61cc431f87170d7a2e044fb8a5b07ca076426146bd895610ec0cb80bd0a96456c31f87170e621af43ab87390ece166c19a857b20fa03ec3608619085202d47f28437279d1d9e4e2872f12b11d5e2a5915b128e1ce450f926f0aaa213c9ee4739800a14fc69b8937069a45b235eca570d7a0d0483e4731832e02f421d86ef8a7e1bba38bcae115be2b9c4e8871712d21cbc02c8a328e5f076407d902f0e961d3c3b7871305ea0bdc32792588e2f21bc377c005063635ec2b3901123124002376c2bf1b111b064c789472652256231fc0bd0876166630f9124887710ec24a44c19f7a004417e8c9d037a130427cc24d1a4e0a8434944c19f7a00446c4443b898202f40cb863f0db210ec65e84f90b321b0227cc54b0dbe13e22ccc54b0dbe1bb434e8a3d162a16644ec46ed94b627dc5c2859983b208c499783ff1f9600ac03a84511a36455c88e443b8db232f436084ab215a152c21d81510dda2c544ec82310b322a1416b83491ece15d42b3816b1c8d1bb60a884ab0d3a27dc5c282311b4e155422e852b00ea1d7c6ed8703079e097a36cc54b0c3210a43c885750aca10dc353c58b279d18fe0cb854b017a130431184f10ae213e627c86c08ae3152c36f44f9895613e421d815101f640bc3a2901f208e14aa21dc43b132513e652d869d147913c67de8091247a)) (q (ReplayFast.packedGroup 6 0x46b2417c00b105d0a369e0828c89c70d7c271483f86be20fa3f7d2d50fdd2d2634e869b169240949c14d578d362a626aac69d147d33d632f8cf52085354e1f88d51808a108a6a7c63110a1137633083f109ba4f8a6a3c407080a2ba269ac3b7273e1a52594d4a5165134ce2a693c701c250323d3cb37114e2cb20aecfe50ab636b429d815d0f4d34ae16a943c859b09cc1664aad8d362ab2691c14b01be1e022cdc50b0952166a685c0fb114d34265d5850b1771037e0a680df0295341e1688a80814f0e3c0534cf383c6044448249ed85b227b455f41c78cb2071a36bccf31a161b5c70c40bd8d1e02f2681cebf034634068bd830296fb27740ec8b2c96eb15347d945378a8214da2f3cb7504f10ea608a890481370ea462a85d30b06026c9df800f20be0f3c9dc8b7c8753179c3388c59009a026c24083a8919312f427b43a98ba6026c2f38c5900a630042c186671a061a6c5c18b5b13223f9447d8ced1a022dc41d48ae516f20b544644d038bce045c62c83e49a0315246804cf58ab633d2680c55b0a762d5c67acebf0d2933b61c083a71a3e055c885869309c306942704c018b06300211bc2371a0633825ebccd508863d8a321c9e3168e08c456845e18b02190a249c51f1ef9026e62c849318b2179c338804d18aa316404d85d3284a4b642f38665022e19d47ec8cf48137316404d84938bce124a04dcc590bce19c4026869b0bc20e242f38c5918aa19945eb81e9197a05545ad811715460cec4fa8991013601ec1a992cb27260ea46a44cbd8cca3eb25ebcc550bc2045c1a985d30b660e24332800f06020c240228f53038d178662c8d010bc219c402645e19a02316462a81170ce2174c2f0833f19da2f5c62c8d010bc22a625ebc50f0bc2316462a8583022e174c34e8a9323de073c93087110e9a32f42a68ffd213e2f5a676ca990ce20cfc28785830d3a2a4c67689809a0319d46808c551a0b19945fd4d0198b2179c62a81170ce2174c04f8cf58b061a6c5518991066a33b616880fb23b232f61ff85aa995f4fd420e4c9d8a82427a636c04914dd3166a0f8c548a7b150429e47b390b603ec3d9871098ab179c0294b9f8a1a143c5cf4339a3fe28a419c8a46989b0e241a983a50e6d312e09f83da96ef19942d38b768a6f196c2ad853722c5311e1c98fb29887033c0c74c3f8aca030261cc69d15a9301e20785aa87770eec84e4a978d362a5a5ebcb0f0bc22cea08bcc07022e4fac5eb4c1da7b6305685d862d08cd303e3f69494981b00fc021818e822f387c6068c0f008e174c08b83eb03fa07aca418c0717ad303e08b85830ba616aa1f5c5831dde0fac9574c0d822e174c8f74bd78d3a2f5a603d41f022d300e09591a68c4b0ee43124bd588222f52600c4130b552f5e2f38bd691f308c4a1f88f90bf12fee2a690088bc7297441a845714dd0ea62f185e717062b9411889f486570ea419541098b0e16240844beb817602a41644bd986920b8c27b4bd78bc62c5a5eac58308322d4a5c6c39102a92e061e78b7d909a1b6a2aec55d0ae92dde26b866096eb48dc13e46f58b66103c37a487f877621fa5b6c021001a07ba5b1c009012d295e75980972819045e52b91b1022d2d8616f83a1247638b48c18c5896af199c25c866096a7199c1e78806969b42a41924b1187720302585ce6b0991045e34e93e08213045c0844ae38a9e2b8427384e5081a2132570c54f09760f3c426841509d5173e2c785ce945743ec0a245cf8cb6163442684e6893f173c2e5849f1455251e13c894704f92b7e23f8eed09092b2e5b6850b16c514162e38504955b1a74a494aa181c205b254fc69d16752a7669b84a3126d2a6634e8a4a952f1a744c048bd917a41ea084c1090045295e338819c94ab0e8462a42e385c64f2a527c69b0d3a2d222acc5591af528ce251880e93f70fdc2e649f1824e008a4f6c56d0601276e1a1833b150927661c290f293a312ac98c907a8a2314449a849c5872602442a9818a91b3045446c498b8a96188a3b6c76d2211261e16a8973846223224b4ce3f07621864333854f0eae1104134495984fa3f744a3c03f03e124368c1832c839718640e58e3e91fb186471f8691035623c630c8d2507f50dd61d383811a6e24dc1ba8e2c8a3718642c5851b1c4122a625688a8919f199c99548c988ae12b40a8921d0a5d231624f8f4c9187159c2b941978aca065a454c8a923bd0db62e987cc8397072c1b640538482014a45ec151267522ee3b48727264d22de08a8d1c9163189c21484372859056e0ad87ec912347b466f488f875a52043f54889a71e05bc43fc5670d2921a60b7940c90cb0ebc3c3472f8ace1fb213dc2cb04f516760ec85448ad7189c7da4533872614ca1acc5cd255e09d6a398f4c8263196c32f8274817b159c24683dc80a702f4098805306b24b2a029c0bd02620e9c820944f017a04c40298515874e4102246c2c3091912560b48ca91cd62412091c56b024512362c087e126cd0f9634d8aa280a702f40989373092a1234029850725960cbc1a6819d1efa141c3d483e50a2a4dc45528a5b13f2075c90545158a16102e34d8b7087cb264c285898880a7123424a80bd0262055c1d3838107ca102c0ce92cb07ba0d3402985150e5e2a9452d89f705a21672397c69b16f227d43978a5880a7152c7f482b7057a442c32c805289c3) (q (ReplayFast.packedGroup 6 0x2e145d885091c3e2efa1aac50706a92a2e1a98d2300f9270e70f8a8b14f226bc5d88b8506a60e245df83e100fa270c565cabf0612340c8358124938701f41c4835307c212a407984d10e961cfc4938cbd1fca0ec45cd87ed0806270c23c4a8b94f22e145d8811f179e101c1a985ef1ec2016420d4a7986a61e924e5c407262642524e1c07b142d211e1ab8b4e800b487c63384130a9e4e8c244803f000a51a404980ad08de400a360cb2d0a162cda234c87f0a82211c2ad91630d821274234853b003e059a423c3b3290d165e3b587771b0e4bfc2cb408d821e02321afc97d02a22cfa009c01306be4f5237ac57b22f9190e0e7826086bf0d7c009941f15250d7e009809b04821a745478a891c3e190c545410798ce487c8aa81070226200a180c38f108e0d7c0f2842b0602044437a48d991b244d2009c0131386272a066cc67022a03324e5c69d002619b404d8b471396387c59c8493165e142c53c8797232d29e66988b149397004c336809b1646387c59c824113952946165827c9387507c4e14a3d8c9a134a4e5cb2f0a160cec31f49818a1618fa483d21f082651a446cc1e7000923562a691c0908f079418388470cba4ba2423c1e506be0c1c423865d20d1232687f8d00914f143c52c40f180e203c2009ce1f00251f665988b17164a1e3c5a143d7880a0f5a39cc9070d8650dc06040138d3a004a271c11509c513ae2c1884e88ab1154287850d14c11156529850b14a10e7e56d850d15e10c565d1850d16cd0ab66698cdb0be6330a141d0af21fa0a020d9cb9f159504761cf811d0629004e19d866d00260ab439c88c909d6026c338869b1662260459d81b30f2e1bfc38e87470506229c1ff804d25f22c942a58da3197a188c0e7838327062b5416a823108aa0da2275c6710a3e23642a4811509c613ac20988d525461a6c6d89383009a26045a18b250a1a1f62464c739002619b404d867104821a6c19f8a4b166226040d9903913f120fe67a86608e83319ca348ae128411ce6a0f82ac8c8723e402942ad8676090415680130cda026c3a08b37165a142c33d87970ed61c743a3883f0c8609c439c483f8cd20e3c7d687388e83004c1568241107e19b404d88c913961e5c33d85070a1625e44ef87411efa2c723a0c1d51a421dc43a0840900f611dc22b83231669232604d88c913ba28ae3b58d8293971dac92a8052907f0e3c334866d01363eb441f88c98f2e2a1c33d483f81361d1c3b587391395166e9bf8b28855b19c481582410026166c523897d165a0ab407d87110e9a1e9a2cdc09b048219b441f8db30b362904285867b1f5e35d22cdc57d05a21fc42cd8b7c907f1a6c336809b107e290c5208a4b0a1618fc51f8197832e49ba41fc2d119b10ab6523897d13f22cb2084c4130559033620981091ace232406644e389c60d7c0f2883f19a24e8c20c87c285cb0b9411d837d006a32a2009c54d00260cbc515810d0722063c0c4919128c928ae80c801291f3143494446f5881e1f0a0aec31f09ee1bd2009c01302ba153451e415d8136004c51584810cda2a1c33d879714f2507c6b5815d255635b447c87470e1619b49bf878b0af635c402483ff0d3616c49178a4a9ae3291493c89e091f335b404d866d0cf61e5c3bb871d0a9a156c34d938314962b5447c823124620d8a0aec0130902026c515941f0cda2a1c33d87970e8e35c42a6815c9ae32a1c338937f0d36133c0268403164935ae2408a870a9a35341c9806f1b6e063a53cc66d0cf603cc3cb870b0e8e1eec4538a42945715345158a3d87223eca515c66d0cca15342408fb314822a1c9bc8393159a27740e98f22802719b404d8013099628ac543867b0f2e1dac3a390ad0e7128ae009809b145619b42658a870cf61e5c3b587470e7245ac3858d7c8e73132c6da8d990e7128ae265866d013603cc0868a870cf61e5c3b5870b0f76291c6cc8a3c836719ec285946680271534336809b1b7235ac1c88189029e464453c81b3165a2a1c009867b159a35c43cb82d5269d06ce1c8854d0a3e06cc9678a2a9ad7026c6dc866d14f236cc6b58d9d8a1a014a6b5c66d1b7229e433d87970e1612046b54a79a2d602345439291139502362a68393031e02348b58a790a3e36740d949cb93962cb26dcc10f021a2cb4a1a8a409b6f464403a87290cda19c48b583c1011a36e46db8b0f163a100c23c4db78e8e12a47fe8db7222536e683292ba9b6f15ec401878b02be35b26dacb2d166e2c4c97c8b2093972c6c4e58b0c9b67290c4ef9285166d171620485c49adb0b446b64db18d3623ec59d4daf80861a926d6c1d724c1192e177864b0cf536a61578a0a9b4747942d94d978562277a6c0cb310c7e2c92321c97d15a2190c16a836306d20e5c0a89487167d1a164be89e30d0a2c8249ad049053e24d26becd7513c649e45234d759a4235ce0eb81d5136d2a4e34e869b152535c6566823113b935b616a8a309ad72cb44ee926b148135a61c8838312cd2e363348b8c99e315549184109a2aa319c084921e983f01ec1178260907f0e3c678883f0b62197460f4c09869a50622aec5410ab9223e1d3888e832f156c0cb482f803220ba603c2bf181110d61c284348b0f0fbc6f04161803e058218fc587180d070e1b781c281d30c7c0744d6789764a3240fc669103d358694791e49ab702ec9324d598bd6) (ReplayFast.packedGroup 6 0xe240e7811f07fe10ac1d283e509d60784184898f118e2e0c5b78b6513e61f947fe82b1063e1d2c5ac870300290c2608f838906a60f941d2809509aa0f8403e829b059202a40569115083a01549f584f315220c2419d89af160e2f245708e2e89d74d3421044d5874a4c0a1f2c11f03ca262c20d43a587120d4c08f842b0cd216a43d185ef083610842c68021003607bc1d290bf05ae0c242e88d272326353a08fc353012a0e2433483e5023e0f8403e829b11920be426a82c9015a17cc27544d587120d4c08f807d119203cc0f2809527d61a6c5628bbd179a385c5d7411f87ca0d4c04a83890cd2047c26a8b8507c201f414d82c9119202b417c85f39e9a08da08fc1cf012a079426a8b85177e2ec45e7811f1395135698183e586a602541c4866907ca500c0f081e900fa232417c810527d61ec427984d509d71a6c5c144d586760c021f2c09507ca148c5c243e586a602541c483e514f226bc5d88a1707c241ac7e58b9b080601ec6b144c586a6304416b933302660ca21f2c1e50a4617ba1d2c1e306a60e24334903322d20b640828c4b13da137c33083e1074a13147d386cc84131e0410443098f0a41241ec42ad9ffa282a0e0c121162d025604a835307122c5c04a812186a6234a04ac09506a60e241f28b7c81d30704053c353120102561a983e510320b6c1c4830902223f8486f80a728060f8432e8059012a06343f28a8b0a0e01f475f81c301d20e5c14d80f30cbe19a430982c9015a2a4423582ad07fe4454423812107fb026c90787970e3a1d1c26a869b155e2bd44ce9083174d0ab61fe85bb09d61e0c2f98205055913ae4e1828887cb13ac1f281e506a60e24367d3eb1a461b3c1ef43e589d607941c4835307c201f414d82c90cd207840f488c905f204140528803168e13ac0f4838906a6029c03e88c9020a07941f0829b059202b405482f91fea41ac155850703c2073c33485a91f964fac3c287b122b61504900910f162a0f944488aa98d362aa258ac09b06760c04907869b0f2e2b944fa86ff27590f961f28851060113ae053940306a60e241f0807d0536232417c8043020a2cd40ee898b2806106c334819180a61ec411b40a783220cbc0538389061204442758fc707122c52275c191014e13ac1c4832f16fb437c40c82db07c2070684082a2814f13ac0c8832f0382029c1c483e100fa0a6c16480a52386232408281e910060be40f08669168f4fac3c287b10b9907060c8832f11a6070259ac1ef059200840568421086e2ca611b805291a70e248e141c183220cbc1c483e109d629e40c8832f07124fac3c2807d11920be402181050382262c20d88d2838307bc01081c1255d234e33481dd0f62173411b88d309bd2c8e69183da930f10dc09c44eb83220cbc1c484eb130e2c5e18480371f8e2c5606983e0930f06441978389238613ae0c8832f09d60e2486f8a8b03220cbc1c484eb0612044453c85ef10320b6c32f8fe121be160c334813307c201f402c90810536340c0e180950592063405687e519ea11ac4c38f53108e04865658adb0241261e2f7858307fa16ec5658783040a17ca275c4eb03220cbc480c38907c11ec61fb8fdf1e9913ae53c85ef03d207840f285a903220cbc1c48669162a01549f5915b235606341ed829b0762340c46486cf0592431417c80ad018613ac7a68cbd0ade24045b9899313ee2b9c5528b5d130e2dea367c14b0d9e1ec258ad3eb0f092b8611482111e1917ce6508cab0be6325a56dc205196d048663d8c87193e32840908ca6959708741088eac938708741088eb51d4217cc7554901998e214465b8c83191a33845708ce691930c0c074814290a30844110c2211e151e0e3c18cb48493032c0d84237846e092238bc43d1c1110ae0228047061110765eb8f6a86033d8c68b8cd485133db47b285f31e410646144838906a60f849f58a8b216a034c18481111f8d025604a8353071210ac0f2819125de3f84693827e851329e403e838906a60f8402a828900a6264c5738cbd15b62b2c5ae89f703ea0444118807b012a3522144c38900fa0ec41a9805511924fac180850714f20f841448cbd1fca107456d81f5111e1c5c50680d115fa268c5c782311a1d1c5e0fa8389197a0ec44648507072e12a438b868f138621444b8893f04623c82428cd1109a21d2c3a2873f0eea1c6c548885115de2bfc201931c90a30c7411889cd2106283a38bc3890cd21a442b7868c883b267c47a885101a22b54740428987623f94144890115fa2eec3f685d70bde07d464a8a0c85133f941d88397083a184434789c3162a12a438b896512e226ac33782d50afa175c14447179a22486c268891d16061d2c3a287ed0eea1c6c38b8a12962b2eb447a8af7156215f43f682d51c922bc61188a06883b1a448b18555083a12a490d845993562c0c56193dd178910764cf8bad15ee2ac45d4857d0cde4d746f343018a0e29e403e839707120d4c1f089b117822ecc56584a901e613443a2871b08b106461a983890856079418082bd1f6610741f6847d25de3f840c84459976612a45c3805527d62c2456482d506c619bc22c823117a2286456dc2bd15b511662be845895c30a2c5f24adb80aa0d4c1c4842b1f66079418092ef08fa486256ace5102ea357a4e1c06d01a2353a1aac3551069211e347943286ab211c0e289c306aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1742366c23102a2390a305d41d0c4e162c2f7860a8d7f1a6c55741098d362c02002c10900091ace1e786da8d4b174c869809a8d0b2ebc22b8b888c574e8c5b646138b16189c85e85d107ea1322277cac917822f4c5d984ef05aa12a4337857d0ca51836313943b283a1a4c11c90cc8a773f9429d460b8d263c442e545ff88963bea29dc55b0a8214ec2ff86948797333401483cb060117ce1f885b08b832b5c34f8b0889df26c458493f31592420c5e54431a03e3e8216dcb4b0b820b6a1ccc9cd13ae24fc4f489f7140e283450783991ffe054427742a18a7a0a84252435586aa10c2252c619094a38fa144c28917391706581839915850fe61fc8bce87db30741f690ba8b1b34546c68cfc8adb1024431455d8ca6485229ecfb503ea1a4a005c00d001618bc316824508ce1832273c6090c16164423344d582d6068c49744c58d3e27a2148c69f164d00f6148803d1c991296866869087e30fc437d42f988ce501c17c448f800e123a237c54b0d1a0c6c85f91171c722a4423743619ad225e44bf897512ee25f41b0897a891f006c21093cc89174f9c348435f95a20d7c3424315862a142c2878b7088db2cc42858b3a88cb1a6c61c445982a214ba225c627283a3c4434941cb8c32072c3484449a52e02ec654444586fa0ddc6544029992600a474540bb8176091c1bb443f8b1618246f685ca86ef0ddc0d1837c8857139c8ae9354883f162c1fec62b235218321fccb030462284a04bc18f012e02a40b743e597622bc457b424b8b22092c14540eb81d610fc1f28f8481d73e740758f8087cb10e47c84389a8d609e21aac355175a100c2038b9686ab10142038b8a85270b643e1824b05250c3e9648606861316f430442f98c5a1a5a16dc45917590a4e32e87c305171184306428988122eca01bc0371f9100b670f802c849308c44b842239596088a108cc5d04221b5a111cadb194507060e08c5c8443088c110844b088a337a0bacc6918ba10f468a8cfd049205d46c542499b3e10f46d0422384423e142238ce8809f007c210402d805a0d4c8e7804e805b043401642219f0233942248f9c809f00b4086804e805b071401642198bbe284a104c6170d4d070602d82070dad057614f85bd27b5047e7038717190503a62a48fe880b32fe43e490ba805b047c1c4835301d22df402c80e9009e04140888353005a471c30b81c100e21a9420f815d2735066e7b88cef04223c3a074c353005a0e2402c80e91d7236547f082dd05b604448e383e10c764e640e040e986a60e2402791c707c20f6c02181050c76070403881bd23561a943f28c4d08ca453202cc05925ee0d4c75c82db01d200b402c8eb914f217bc16d8d9502220b745fc87c9224d03167ed85bb2299016602a8353033600b41c4805907c246ac062858519ee42ea062c19b005a016420d80c4838318243058073083d0316027804307120f848d580c521563bea062c2f90cd250ec06285c11651066e1c4835307c246ac0168a7901cb17bc065c62727b503162c588870ada0fe43064095a102364c1ee407d80fa45bc652820d1d9d01f677b82191d5d017e0228420809f0d4c1c488c907b500b604a934506a60e240e0835307120f8401692f7151602548ad863b0f1900b61a9838907c20d4c1c4802d206e0c0c16e820900f900b608280e5012a0afc1a98389005a04cc367402d85f20e2404a82bf1fee013c021835505764484603906b0c760d4c1df814b00be3f6c7e5915b0ade1504062802d11222d644f58ad9130a2d541188151191500b61088e81005a066c72840c598f208840628e6c80bf025415f804306aa41ac7e5805f019615048ad40cb88da00842f481ee80bf02541a9814b07120f6c31d82c3057e456c2b784a5111d00b606582490de21acc02f802d04223d7a110c78311222d62062c0cb04921bc435980c500be00b46a040c7918e22e443787f90f9633fc460404f820a456c9f580c7009e03961a9838906120f6a063c7811a25013e53c80950c76301c15f804306aa08847ed915b27d641ac15d912106a60efc6a58483029615bc2a080c7009e0a2463b828b1122324c1118cdb18d60394149422384460c3c64142239a96088c4ad86bf01ca123c0ba8e60851308446af8e8109063d7c7b2828915aa11cc4ca40c7818e120c6a28e6d1dfa390419d8175135e267c4cc89a70806115c7834223809e31dc1458c6f0526324a063c223191e319463e8c89018e44b2111cc791cda092437886d51c8241646f84221812a0afc021835505f20414603906b0c760d4c1c48139189604cc184822104450d562d484ea8447088c1804309834650548ad4223814e320415f82bb22420efc7fb928b28be088c63b8c6f0516324c149848b0b0206ac2ae830919d50886021822101290c2688780e48527031c825428b85160a4c66442238422029a110c2bf0bd213ac26281388243335c090820b0422333a090ccb904463bda08fc3530712070204ac353012a0e2458b81210129029e1108cb6812b02541a9838927d62c8a04ac11f1d720b6c6ca811106a63f8497b8309012a0b743e483ff01e6197c28383bf05d629e4053807d0a7a42041cb84f307620d5419d83fc86ab0d544d78b0717922b2c7174309823e0c2408f8a7923c90e964d78bb1160e4f745e443099d720b6c1a992f701d1047e1a98507012a) (ReplayFast.packedGroup 6 0xd12059c69d214a036c06e80b3018e328c71a843d1c65031e0ea931b204e273a059c35f205a1e9a04ec58b041216fc224400180aa000469f812b001f1e442b085190a0900065488669001e02740f28055200a0b5c08a898b1aa6077405980c7000204140f18190818f0154802810503c607741c7834927d60b5c33483251df60ee49c4827b09be27ec06c40b3801e02740f285ee813b015416b800f0cd2027405980c7022a041408882512155031e059800f013a000402a834905ae19a40638be30b86171c31380cd088a0274334805505ae003c00080c717c60d2405985c30b8e189c0668251024e050a066c3030d1612f425d80cd09c63dd2066c4f70b5607a40668b770a4d02ce007809d000201540ff93eb058e0b5c1a483bb0cd216e42de86610166122c06382ff1fca3eb4060942901a9031e1a493eb0d263adc0a140b386924fac08a86931d6e147c0a4409d80aa4fac1a482d7077605ac0078325077246a40598115065204bc099866905c6184c163804d018e1b34090869f0139031e58f8120816701541a482e3001e0b5c33480b301d609445b684c9018e001c24a40c781663bec02a93eb001e0d2416b866905c603ac1288b6d0992209401f929b0d622a9c19283b923520eec0b58fe51e9a031a128c58309e216aa075c05506920b5c181868b0166147c21540b3801e015416b80b301d60064003848b25d640d2075c5ef0cd2015416b8349064a0b8c181868b001e13dc1fb91eb01af1a3c2ba40c7858e01340ba8a9723721b32059c05506920b5c9f582c7001e19a406b8019000e02940598887206a16a40668f4d018e3f1c1e587c681af01541a482d706061a2c007862b17b217ba013c4c7103d003e54880550692437c1c780271bda19a416b8d1d022a04142b693eb058e17bc075806d001e0944405881301ae1fd2075c0551a3a045433482d7060a04142b685ef1fca137c1f880531e9a03ac09e8236804f19a402a82d70692347408a810521be0e3c2b693eb065204bc16385ef004d15b62c18a910be5149e0528fc70d76031a278c5a707e1138e0239384898b1a7434d87d884f701b40528a50816301c403680a5016209ea24ac6691f9909ce139808b04d1122e00b801b0991112630f8da7118a1742222cb6d16150fbe4c380528177164430c848b21a1020e7d391830a05015670f808300aa2a4405d403d807a24121d4c66905d90dde30c8778857352b45a894ad05710b965cb8bc508ae2f3a0f0c5850c4e1db205dc08309e202ea06cc1050222008a05dc08304e2020c16c838322d202ec0f08083017619a416c80d906ee0e0c1728445053e45a408281110046137c1fb934286ef19a40f2858309c6038c2f940d9810602ec16c838322d203640f0d0411b4e34d435940d9810602ec1f1801305b2334448281e3049e0ddc2f681e1120a0b641c191691fca34d46ad80c1018649fc0e7866905d6014c0ce83551e9a3a346e3862d1aca00bc0bc80d90ad90dde04180bb05b233442f74307917634820f0c2d9070645a4334890b060e0fbc29340bb81060b641c181e1088a02ec6d7808305b20e0c222829f22d219a41d481050222137c3308fd300420fdc8c584488177020c16c83830cd2507c2c180bb0cc20ea42c392b917f211220f0c083120a0784a0f90411b4e187c9a383770cee3fd20f0c083126a02ec1bb81bd03c217bc77d41e185b20e0c24a92968177020c49a82d9070619a42c181e10cc202ec2628efa81774a5c05d8fa68d671a3c1fd456d9356269c4cc899f0ada26ba316c6ad046d17b648281dd19e645a43594495817612522a3c56f02890dde16c838306fa0ddc24a453b964e2d3c22b8b4489df103c6d1447d8c5e18b406043bd8bb22f2a16ec391260204341a98d9505ba0f841ed8547059b00fc1664083971a387c04143a5839213e21ccc3af12c10c1e6a88c51060d0ae615889e88543189c3c84291845e06ae22890ba81070a840418da72082187c0d58291005a0ef2148c2b90c81020e150898b0732020c016853a810717b4150898b0732020c1d2847d052213ba23ec5ed074a0a844c5839901061b3c148c47d005a0a42367cb0715ee2bfc57786cb160513be58485d916050a4614884ee88fb0a841cc898b0bda020c1d2802d2965020e1c7942503ca188c6b092ef09f209fc1c4808308f917b6150898b0cd214dc2f642918d3e0a4454a4537897214dc41f45ed874a0a844c5839909c63f94235819d09aa17b436a86cf17962b244d88bc117a62e740a884ad05aa19bc2be90168dab0e94150898b09aa0e647f2846b09c617b4367869f0daa00b454a46d585420e644c581c505230b541488983167a2d3c5a2866f0afa054425690168d9f00b42e045ed979e2c0c4d58bc5172e054422b85ef1cb9131631386cf02ba47aa1d2c2a1005a0b6a1ccc98b071e19a42c58627283a449c17686930a6217b216dc60d00250a860168241098a41046d382a11b4a004ca0f8f11072e155430f855b05b60e9424f85d324fe014c36a839903aa0abc690819f0ee22bf457b874d21290e66503840707311b56599809d250d0e961d284f28d9f03142f744c595220b1c36780130a7a135426286cd94322c244d88bd316a22f2c1188151055e390a262c013098a004c16382b10d3e260c56b8b4f0d9a2d12367c58b0c4e112c2ff860b018a)) (q (ReplayFast.packedGroup 6 0x48b4058830f17aa0074332905f08220eec12b816d100e135c26d81cd03fa1ef426e92d31fca46042b9813104de1a3c5a681c1152d095e2c185b10822417c170825686c30e7c2858ef080fb48b400580d5065a48b41b0800b00fa0e0e338869d1b621434026407da45a002c06a80c7241e1e5c385807d0d361a749c1838308c901f62c185b100b20d8416f92eb195a0ecc916800b058e2f5426b81fd169a01f21e5c66523a212e455c91f317a90eee8e884b9100d0d86916800b01aa0cb4187c30f245a002c02c850706c22c7a187c00b018e48b490787970e8e13143a9830e87430e1c9524383a66a292a187d22d00160354196922d00160e0c58f830e871f1a7c543430fa45a002c06a80c7061d0e0e916800b01aa0164063830f0a0e0d862b087911806496c2dd915e82c3104420c91d10f7a05844018b5686bf0d0c9d9434986860d044114345947e51549788a44865b1a6c194c69d0682292a192cb1f061f1a6c54b869d1662079452543058a62181a17cc6070a621a6215bc63d0c0d002e02c800b245a326412082978d360c52005c0590ece002a12bc1cd17a9080e9c781c996c60c0a093c54d071a295a005c2f9001601642c1812707160af415b85b1222209fc03881c925de093449b8d37102a0b7c9cf41c9871609fc03885830b62199482f841105c21ef490c8ff10392136c1014127a45a160c17c800b00b219943388257052e07348db812717aa368a122c0e31bb9049e91682f90732016443f8a9d236e1ad400584690cca160c12b816b193224dc06a80990ce247bc6d185bd277a3fec1f882cf03821a6c09389911342502449e40378256091428c803702950b8611d8b52839b0b840e6425785be0e84716923b16c211ec9ce8257065904f609e8c4286071534699886885f3302402c42e3869a0f7a122c5190256051a101c44121b60c92005c241001503ae19783da80170164005946d013b0eb454e887f181d002e02c809d07020eb4a43800a813b02749f48058813b0d3402cc0d500b2027413d40d98b0a03ac8c540b3a3820c5204ec0b3013a51c487880d90025027605990c9247202cc332937916ea0e3400987cf17f21614187809d085e4e2a0aecc6d14c9041628391c108a903fe34d8a5c80b302cc02c8d0500250166059848101fe041433880d5016628542a6866505f60d6c3e7815d17f20b1c7fd92ef0406332c01d813d21f6310c02c80ab070e0912090c69b14c9041668280b381aa090409082e301660d0451140b38242035413d80ff020a0b8c090832f01aa0d0451089410166471c4d940b381aa0d0441a807b01aa0d041978e1f2596289450d823101661c043a492f9143d02ce059826085c70cec090d22d024103fe1209239020a035407f41e581f636148ba867a81ff2fe42c2861903ca362430382bf273203fc21783a705f1048612080d5018e1a6c0908aaf145a258c0b3c0fb0c9204cc33d87970e161d1c0b34133955e143c551412184821a6c090810501aa031c332866d026623b45328b89133a0b8c1c582ed174e1a142c18fe5073216c414183ff25de4ef410083010cf61e5c394847700ea0a0490c81c10fda069488543019c3e0c52171c99d175e281493c807b03a61c3c3818261046233b457a41338cda090434d80d5018e0b8c52e813314b219ec20187970e8e012497c8a6f193a29aa171c10502421a6c171866d018e27e438987a10cf6143c5c1810504821a6c17180c70cda27e438987a10cf61c2480f850f0a0e2d6c18a832316f24dcc2558fa902a22b9217fc4ab03c10b8e06a80c712a20b8c49e81e90a1e2642171c66d0cca0e2c17689a5018e160c2d8899107fe143c05cc0b90cf509ee34d825186820cec51641e181f64c644fc41218f9e2fe41208ffb25de05742c2810501aa19940f0941d224e0484a0342179fca189c89391630ec908268c2870e83d319b49d4927883cb18649ed41e387163eca0ddd3df091906465348151129505d61698a8082cf1eec1789137155d052628383228267229c532412fa5e648fa093ca6512a2297452c840315222974537812725e60122093c9bf0bc648fa090c569273a442c1744115847a30542c941118d160a02082c0130f9e057415081e081b32fe430c842f01b1009e338869d0d3601342878b3080172fe42c292ef1ff6009c317800b048a0162075c5bb1f86453206ec90d1ca5036e1a490de81b3453432092730ec903563388000819b143c02440c78ba61f3c04d40b3842e097a04ed3992911025e5c5807b140d009e9ed914d048a02fc3b2401b8312063c01f8096800301546bc8055069200048b4838307664a9c7f08abf149231d40b281bb0222009a000c001016a015400082d706920eeca0f809d200a045408886231b4e41043348fe513161acc2b78d53003602947e383ee813b2a44000941f013a2db402a86252352369416b8349077639ac0b381cf0c3e4fac334824109924a6c24a8007022200e401f804710963f2c3459345246615e47f1805302ea141c18080b3134e267c4d59315133102ce34e867306c1027654880550692437c34585790002507c334805505ae0d249f59345013a347408a8305077618946d3846f1fca3d3478080530c3e45ec079855520820e5c31a830b05d604cc09e8329023e190418080290b720b1433080c3094e02cc1e686a10e32) (ReplayFast.packedGroup 6 0x260434d894b061e254211bc67100021a7416082370016291c19c8341022e08dc1af800b058211a44be42b78cb60ada19cc23700160b0419c86d3149d0ce6005823705820d7c4be8a47067211a61208b2d0d8207921afc69d11f619c4000823700160b044be8a4706be026c1a08b2d09ae2c4a1afc23700160b04527830f8c321e42160c0d5046e0b041af830e8583090434e830f0a0a08dc33880010cf2045c338933f065a2a4470f859b262241048ac83b3058110be43f847d0d221a4c2b28b1087f71024269430f84820c3c2828117046e002c338869d12ea2c6c00084db147d0f5e43f88f0868b0754130430f8ce20004120830f0a0a0ecc11b90410d361a7408b86491b020a3c58f430f84821a741a2830f0a0a045c11b83d705a63364597897f08d2102407d89d116810f5e5698967159a15f420480fb1a850d1634e830f106a15f4282823710462514518834514820fec4db869b149621fc47d83d706361b0c5218a452492317a1fdca3111f60f5c5218a4528aa22a21a2c835022e518c3b4901f08d20d12187c69d061d0f5e33385368777162c403430f8be2141408b823700160eec34d8c730b22075c18785f118e60fec23243bb846e0e5441b83ba861f0c3c2a243bb846e141408b869b085e075c1dd83d70a890eee5668409077510be4a289b71496075403d842f0c32072c3bd8bee8b23292c1fdc87f0c320fea1ddca31139e0eec4b34505846e19c428280552031141634e85048b0f14947e145058a0a08dc009869b0ad22c92282c69d0a0915b61f1860c8a0b14142ee800b0ada075c25e870f0ede0c3c2d2456d846e004c33880010d36292c2b4c6190f22149e6d2829f06ed141611b80130ce200041ad8a1d03ae2a1420282171da913de1519018817702ec9d042a38ce2015211bc00b0ce213dc05b832f0a0a0eb449b82e307b60a741c582c901a609042f78053083608dc2e382a28a0b46c427b40378a3200dc60244f1868213c227bc67100aa02dc271827a89e30cec51444e38c3e3f946d385150ace517c3a840d787be46d406b44dd8b2a0c3a16ed30f05b912f61998dac89770cc46d641cd8b1e0732145c59105150a1e25d828689430d5c00043758cbe217a103c6170ced080e1c89306814b029460741f586ea48ea0f4cd2512d104261af93a480e301c41d181f4816f002c62a81090ece002c62a810903d2081c0f483b10406002c62a8109216e128434884bd1fca0e9c1d8838d0fd601b405b44bd910e506c3f644a180163154084838d040632440f490b71fca1faa0f4c20303d2002c62a81090ce212f48df87a90a3e131402985ef0836203c2508256897b002c62a8109040646fc25e44c58ace35ea101c1e9001631540848203040e306414e82c908930344222c38d0f52312c9e342078d1e35ea101c6710016315408481e9088a1a4c1d3948107620e342a6830317f6033c3d48d7b0aca080c068805722564e3c2f7801d1b26081a222c00b18aa1d4c08441e98016315408481e9237e0e3405e8d7a83d346fc82083b11fca1d42084c109290607a2084c4490016042422284c50d36138c27888fb09ba1e5c90781751b3a2ef20bac1d7286a05d43f844dd83ae1dac3858d2109b913c60eb86710002137c3cb920f026650d45d78b9918362c12271c1e90892042422284c50d36075c338800101d2137c3cb920f0c4e12e607487910d260e5c25c90770e121c6ca00907289bf075c3858d9b20ee36b453e44dd9b5a13ca262c445021211243388001098a184434d864914ba254451c8627106a15f423388fb07d229ac62f8a6e88cf19c40008466898b042422481e90ce200043c892db0d3629ac52e898101d22992222c49503d1042622481e900161114084869b13521314347929f1756136e02984d78a1e0792262c9191fca1a542b38c0e8213002c0f48449088a12543c8869b021226a45dc87b304822eaa25ec38b0d2e15942b387ed07b912561d3908928ea3f94397910a88df387434a44498b3207a2180c151147107a622a844908de002c0f481d70d361924180854911f6125481287970dbe483a24ac9d514163674791430183d21a6c0eb8495204a1e5c180920e89732bec2858af4892b27f44ea8c1b140911be22481e9048219c4000869b0c922974233ca65114e18fa22ac3a70a2a47ec22a41e9801607a4224844508ce32642348b6102120b4c34d8a11179a2e544d48bb912e62f0a233c00b089211140f4867100021154084869b14222f345ca89a91582451c93c823100f642c222ac381074e055c68f908917d605a400e8009003e4b1c3f74449a36214540c68fe52082187c21ac3b10ea110ae28584a923e907a6a13800b0856111422a84350a921a6c0058a1115821b7c0f444358892326421a869b13522ee43d98baa8893189c3c8844888ab0e9c8fd44498d362b045088d0903d1111633880010d3629ca215c6190f2210ac28d443592d62bcc57c850b03c910ae30c893888333084642846687ef184492243ef869a2952074c66701d1056e11f843528fa276424e815a879b075c4df43bb81f648321cfc87523950c3e20280528407049c1d18202840f30b461a820717d10b8615483dc84df51cc71c4257846e05047b540598a3215ca005c0d5001648b4196805881630b7c95e92ea80b301f418790f10b0601f42d880590016))) (q (q (ReplayFast.packedGroup 6 0xc2a9802b008a0244047909700224502047c0450056130400140458056040c00980030b2a011408180130db200aa022cd7b090214fc2a9838726f2057c08580450cb219540de80890219017e210805f011d04369cf861a8057000c01580910726040c0098595011a0112015cf7d0bba165433885ef00a6040c009851f0fba1464001802b021a0e44085829309d6080a086c0030206004c2ca80530ce217bc2ee85190056147c1ad810d070e182a086c10b008a1e8c857841c808b154c7e88489008a1caa015c02b1fb6095a070c0910726154c29982fd22d6062c11c823d01c20b2c3db8e310911040e00180d705ba165400180d7071a04341a98c61021645ac87b40d78266035c1978103238e09ea081c18901ae0cbc001838d0a9a46fc8de80570f52146409e82a30586049c8c881a302861cdc08181da854709ec06b41dba37a4b2c2ac938e831309040ed415f82be040c0c440d78006233c06b4243874e2e948858a330d25056e0ad9096837b10a430482430045042e085808e81af000c06b855303b60244a068d7b034a06f422e83390605076e00191bf0b2a076c4f38d7b0ab615942b383030112223c06090e11831076e8df8d7b0aca159c0ed808920764f1c7e88045808a118421041db911e11f434941bd8aa60244a0685351fa1035e0018481000616543d48507016e15341c68c0d03e206fc0de8edd01ae073c2ca920f29561e5c3b5870b03b641dc2d28d4700a5076ea1c883483a3008490841c99e4e0e8a0c8c1a51af5063609381c902dd035e2ca859900ab07b405b4003800613dc15180d701fe000c197805481af09ec00140558a9614fc93793df0aca160406b8750800719c402a800282eb0ffc2d04003826606340ba80ff0006004c2f88191152e1a6c34e854b03a21eac48f943906d61a4a0c8c18d02ea000c07f81910a9607443d582db0729074634e869b166207942838ba0832305d40018a96831b05d40018d5682eb000c2b480128007000c099c5db0243165402941058c4e10fa001c67100aa03fc082854f0cce3fa408280ff000623ec0999295024104ce335866d09722722090c69b020a063407f80030a9e199c09981748007041407f929501fe063408288fb0b2a014c34d812125b6153c333857d08e204cc41d89bf14d62fdc41c8a39241e52ac11882d50f2e076c0e8878b0eee12bc25884ad0bee000c88e41338d1a3df4283867b0f2e165c308864107a61a4a090d2db1366289428684de820b04841c083a725aa04cc09080ff0a2a136c07f81210a2a0412099d10b0ace159460741218322063409082c1286a03fc0cb86bf03ca1a6c09942c1824206440c6943501fe065c34d89628243064407f818d0afa0b040cb86bd024219b434d8a39083229aa160c0ff032e1a6c516419183220634a1a80ff05824c940ec82d31a4229f492f42c18ae20b020c8c18d0afa03fc35e84dd25b6141421d8191137228d45308a6305aa05442568536832315f40c882d5136a13cc51b4191885628dc4dd8a69032212ac29bc6531a55141696d89b314462894279c50b09bf19ec515879689bb4b6c4a189411292252c20cc2d50855063607f818d0832199c2a78fe88833063420c838b01fe152c6ec8659074e442c9618e55273e15940528f728833063420c84dd01fe152c34d8197175e26b458287b303ca503c5de44dd89ba03fc37686bd0d360c5490784df0f2d0ce62a587dd1fd2196432a83388833063420c883489bb0e9c23744198dda10620c6c0ff0926063225cc1d90f8109de1c0854b0d1a19641d38edd0d26180c7e8847f04ee0f720c6c18d01fe12e426dc4db09ba152c28391c11401137634d8a0503ca24f226dc0ff0a96409434d87970c9219ec059c507016512e60c6841981fe041620c854b020910662ca869b241e29943cb8d3100a506360c680ff083212e427984db1276280c9b981e50a16282226dc66d0a9640943cb8466897303fc29f82ba88cf1b7c33d441981fe14fc15d8834831b03fc2a584190af2141c0c6883509e619b433d87970e1640944fc8a02831b063415d80fe883303fc0c6859500a60aec41a899b127625b4203859c857749bc2a586191b124f7c2b287570576030219cc23f225232148c983a2858324c40f289c681ff1654338800101fd033620380cc806b0b6411f9151083200d40a4c01f02d103fe160833901fe052423384db097208dc0e78aa905a21a6c3f88b9889b7119c07f8149097208dc0e7869b132e189c8fd9163072e0e9c5c8907515d912e619a8aa881ff05246aa814901fe119e11b859903d9052634e8c5502920ce611b81ed02cf15b40094149829208dc0f6859904f505260a48467046e0ce40b3446985a6341a0b3c237039e1a6c0f685990c92059c16892610fe21c3c389876f0f42169433d8409175e189c1f184b882cf059c5574467846e07b4074869b0b321924233435f91f62fda0a4c1490583176c02941498292090411b81cf06be0cd44ae84091c3e16944af82c10ee10d7e11b81cf06be11a44ab435f86be11a6930870f0ede13742d2435f92ba10242a285a512aa1dc49b9874d1862257a0a4c1490baa31644a841499282251419d814885831d346184149928219b411b81cf058220d4690876f0f3a19ec19c894902921b2c4a642c1928219b41608237067303a40f642c19292) (ReplayFast.packedGroup 6 0x56e1d3815b08dd0bf68a8865d1841023e0ef854f011e21344834275800228ba125c275086d08ee1b89198839b1b147ee405b80b6365c59d412b8c4e1de2058c6c51b25013e004804e80fb0a6c349405b856a36a2022c4a30d8d00de00e800903e5003e250800f006e2acc1a49477108500de0078037008a0cbc1d682e307b60e2c8db4045800e006440e8856806f003c02d88330682482448e400f801e2acc000400f956602c401b800f0726016c5ba8308801f0cbc02285190256158400793e52079011602d8ab301620c24a0f8ab30162092c17e803700b60c24197820b00fa088c28484a910fe51ec5488fe5008a084406081cd0212100c97c874b0e9e0cb434f85c10e6a1c4c0188a4d2196087c10e844e839b152c04585751fa23f2c2aa845107fe408a08ac23b039901f602d8ab301620c242c180370a92147c1e5905f0e82084403e81090042050c08a83ff22b20ca69018c4486130a8c18443218cca3ef2125d35726e9088e99f91ae842304649d8420b86524ed20d6c1ad1c4e06b468c8d9082bf1634660843918d1050e2c481df0b6104de32d905f079d04ce527944481630cbc145803780b600dc05882a3283e02c401b832c82330d0c9d7407d8a92147c5c083cf0822139201bc32f006e082c1978119075604cc1978a55016219c40de93e9126e0eb454e84d50d160b8c1208579102a04dc068815f00fa1a6c8229119219e13240a192eb06420d04108895082bf057c6d1906b1f9504ce099820b90fe2a742c08c088267016c058869b041502c65488ab3044602c424091af026604242a6909f26ea0e4417e92f908061d2c39f847508a2508c19541338162153484f8481072232f4548824b10fe51ec7f281330181043e2a6810f08264e12058c391283e02c2097d2f9080604ba195d159021214ec22b833d14e102c61118391065e0b1c559949b05724ed4548804509aa1a7c2e08b4502a2392a022c2df0766011405891fb14ed09ae1358ca90db5088e197811915660e44197887f193206f49f48937075a34dc54e92cb09aa1a2c171848d102a0a7435a80d1048215e42c194271962443c11185ab1b4616f42dd90cf04220e8a111c5830cca0cbc7fd93bd21720fc40a183211dde16a411141379dae1ad409b832a82bf152c2c18665081e105c20c8fc902bd1066071845a82bf0534220815e8747264c4cc885111210e461c881ed00b62acc53a91b100b6284c0e983a28723016c559830884972a449558665085e16141258089203640ec3de83f10cc203bca48430994ea0cf45a542fda76e296c19e8b1885470d0c1a08a4684170d045394203a51e17a491683eb008e4cb2099c089196104661c693e881b7162c6f68308811b103c20b87bc80b72acc000805a80df082c7ac405b9566036c2ca808d00de001c00b806d108622b40eb833d116a46fc3f4805b04820462046c87f1566036c099854d213e0234536820305fa1d9c9af42038b2a014c2ef89c1090207544e58a66811b04cc2a6909f0ece21fc55980db0b2a080c04691af05460bf618d862522e21d4c3c342a395664dbc2ca8053033a0a4a101c1330ece153484f8ab326de165402980db03ae0e442408753235e4d2c2038509265e0a8c4e5413390fe2acc06d813305fa080c18d83d38d860f3630f86408407036c5598133065e080c9af42fd8b2a014c2ef89c103aa090453389cb1c3e29b2101c59500a6177c4a9887f05164fa41d692cb037a07b44e0868b05c628ec538816b03aa06ec0a885ef1c6d04ce2ca80531566036c19783cd29320bf4099824107ae46bc8ac86d31c3e076c9b7413385fa0cbc06d8ab3079a1654029819d026646bc07d840703ae0daa099c32f01b62acc1e6914b0d3e04ca0c5c385254d04ce19780db15660f3447d936f07d24d2c25685490a3e15cc2aa85950bde067402981d70266042420285a5188a1da4101818a826723ec28f813285fb0cbc06d8ab3079a165402981d705fa0e4412091af01f6101c91a92691c3e472c151c2a322b10f362ca828b27d20eb40f681d70d160b8c0dd83a3833a17bc7734353858e0d4a1c8c59503da075c16382b906a50dae91a85a486a706742f78ed0864f16542ef80528547174c6d282a31c410bf619e89e885bb26bc07d8bb085b7281c07d893e8583189c35342a39fb61812149c1d713950a2e1c593e884f707541e6426d83ae07544de425782a229c211ec15120f1080e0a892fc83b712a4284928683172b5c5a7810d85be0ecc894410b8a9e11fa082c0af0395036e08280070032042c2ca81ef01b60d248df853f046d036e6bc80db116e08dc345848e820b04349f5818b03b61654085810d03da08dc1f78671126e0eb454e8d3710fe0b8c2c088150bde0344082845c83b704340dec3ad290d062e3b3810c8313022422e410d8ce200042ca810b0312146498b81ed02190626338800104820cb42ca80530216045c3389357267e23e482091590766146a085c0d5021500ee8578fc7007612220afc7bd27020c9c0fe89f082670a1c2a78132827b42bc244410ba906042c9a2832c8267173c95781fd15c504367be82368217042c3388595016a17ba085c671000219c42ca832f02160e2c1f082bf0bdd042e08b867126ae090499f832d276e23e41eb9158811f153c145840d08c209b42434045876631d2015c1030026)) (q (ReplayFast.packedGroup 6 0xfb2085cd5701d620d406b80e5010a483c3cb874702ba0ffc5fc81cf0dfe25444df866507023eb452e801505563712075cd570be2026c07280d70cca0e047d685e30702021453280e514de12ac9b983a725ae29ac3ae850b0f3203ac90740e59aae055c06b85411aae078c4df80e5106a28e411880ff12a228e407288350876035c00581cf14ba26fc03d82610dfa156c38d8727063903fe06b866517f6355a072c0d70cca15040728fe9153103966ab80d70876002c33282ed01ca34bc22889bf0a82161452e808514ca2fec4a887af14d604bc04640e582ae355a06bca7301ca035c535808514ca142c07f87970e8e425404640ff8cd603fc33d40d794e6355c64c80d681ff045c06b8d56810b0d7c04283e914dd0396338800f01ae0cfa042cd57010a120411b895111f629ac25685490cce039453980ff0eba1e64085920f021f003c128410b810a174c10b809a81ff297429280ff106a178c7d492d7060103fe3468dd908b1039611b81cf01fe003c08b94ab284e20d2042c085119e355a047c611060d02160478a730a9e199c0018117010a20d434e8a4b1fd207d449b89bf14721844118827b060d021604280e50a3e0a1a042c83d011e29cc00184151f9602141d540e5907a023c539800301ca162c5a981fd0255039633385110d9212dc20683ba811f043c209854f0ce220f40858bf921a64e14089808f2126039222ccd2f1472114422c410b8216104c28f8ab882170014209854f0a3e044c14387410127122404992250215085e10b90d289830ecc16f8c168197032c353941b1bda502c27d813085934b34164448d9bca123225cc021001a07ca257d10527de35640238fec88db13f49fd435386a61a6c1a98a4f06a64e0c1a98d5706920d4c25781ed204a1a743cb920f0a0e12c48e0838308d912c62a5854d046d12be5568353857207b4191835285930b243f590e089470cbc9658348891f152420d448d9f861402243c5250ec9118e00780d709e1067e15881d50bb2067a230c69f1781113e8288a7a8523216c384901f0e36446c1489122888312ac07d9262887f38748854209856249e40e982088247048c30c8756885b168c215c74d147910a612a9138835708bc0d5852e8843003ca4e441192ca03ec558436b81f60daa1f5ca5f03a627fa1e5c34114490e46199833b14d90b6e16d89c0869707b4616832385fe50440eb89c085ff504450942cd8ce213bc005426b8d360232090c38d2775027e090802d037a027c0e3c00f06820e4204fc1bd024200b404f41bd865e1e92090c1210d3e0232090c00f13b60cbc3d28b18811b02344c881c700a619945fd804c81670e9c332838d1f6e30641668444811b071c046800114b10236090854905fe199c1f581c7170e23ec046804d01661c24389901f0f42483c2838323253e2de42aa84ad0a5605441a540b3838e0fac5c38171016601340908237039e490c177907715460b3c572887f037a09ac72a42ff838e2e1c0b880b3046e073c08b8aa324861c3c39f80530ba6026c86983ff0b0a04843338b5b0a9201347f48dd913ea10b41fe4121838e2e1c0b880b3046e073c1f58b6701f60bdc388874d1a16023409085d3022e026c55180530b0a434c67b83ff21f20bfa090c1c7170e05c40598237039e0fac07d82f70e221d34685808d03ca141c86c83230ac20e5c5bc804d22160f2a059c4110a9602cc0e38b8708222d9c0908b7f0ba6045c0638421013510460908b7f038e2e1c20986a502422dfc208839702e2153c33283eb038e2e1c324804d23f637640028ae501e61b7c76d441182422dfc33283eb02e2071c20885850852153c209915508c6073c5bc804d1bb20f2a214c41102422dfc0e38b8716ce152c05985d3022e031c210d0d31546073c1ff82d10cea0142059c3eb038e2e1c5b380b303c910461f581c7170e026c2088b6703ca1af418a4411838e2e0c0908b7f0cca0fac0b8854f000a03cc0268fe91bb227d4572840f8462102e8e9907a87d7071c5c3800f066a2a8a1e5d07515c90bfe17f8b788697376457242a78b0617ac9578cdd017e0a9c21b9106862f1484196428b870a20da0e3c053014b17ac94e40a181520292046c053038e02341e5834b256902362078a53038e160c33284110c62189c04680a105160b7c1d98f4d25d6173423d8bdb074238a4915428b93de10443138b6f0c3e2dc40e3800f15ba062e15883f08143104430f8b71038e160c33288bf277e16ac1f58bd50b8e457c18b828b0ddd023652981c7001e160c33288bf063e30042d5808d082e4abc4038b5f01420ffc605840b03fa131c0778b6b03162b744e880fb1f7e2622205c583063e30042d58417255e4cb405041c7884227bc20c8b71081e102c5b9869f161e00b452981d3153649e4387870325ca08bc340832f0562160c20886310c4e2dbc1f88add1dba071c9569115208a16ba205c4190815103e20c840f16e1108620c8b710842103e2f5840e8843160c20885ab277e52a41f5441d83ae4b94380870d0e7a4ac4327898c8823104420cd41f00a510465b8805319c6103e34d8b7287e3074c65f43cb81aa2dca1d5cfe510fe51ec06043a3801e0e46552833314b50dc600790188693003c81541bf837e439a18bcbe30b7a0c5c0e343439ae6291c0e989e2865b17ac33f432b8206004a184c4fb1e99) (q (ReplayFast.packedGroup 6 0x19429281c50ebe1d8c38187750dd61c9488f8501124a222c12088f322722104138803511b62042048c06700d64d042a680910dfa407c38d8a910a02243c445911b070e33144794091a6820244408803d1166019403482b31256507c46d891a81232a449a0809111be01ac032890f03921d7c39f90c9123611dc20288d08123090c9a0806500d20244190891b02c6243c0e4875f0eea447c492823f17e20bea132c69f1255058e0b189c484874d0444593410a021c8c3b0850503934d040e2c06700d6446c1214165a236239a085ca9125bd015ea0f869f107500f690480570fce00f4492810b1236507c49581651022071447984fd00ce019403491390dce1c0c3ba894f04bd071602b87e702ca204401e89250216246c332806700d601940348549038a3764420888b287e1c84381873f0eea13ec13086f50bf50596085891b0cca019c035838b05da243c0b287610392090e297852d11e612b42aa829111fd059601e89250e461df412191431116184449c410b807a249488f877d021620441c581c901d223ca085d11f0efe1c1c0328069068900f627e80570fce00f4408806700ca01a40858381111634b439087230e061cfc3748d1b2272246c47984fb0c862fe2085c03d1022042c02b87e700ce01ac032868d05da1524487875911e5042e03280690cd2199c3448665108223cc48d81c90e0a346a01ec0570fce0194034838b01d223cc0e487230486222c19c823f006a0bb4334810b17e221040b283f301f62ff201ac8df0fce019c0358065121e446c3b186eb2272210401a803d0af616140e7891b08124932121c38b00ae019c032806906ba34b41b3836910820e5c16a866910ce0bb41a390df18222a841ec906b04ca34320e4c0570fce019c03580650dd21d8489c911b10820ea4487405780c6019c035824300ae12844208373124a03a47ec88f30caa07244458d2d0e461d8488d85059522243a0e4cc85047e07221b9c4a11082090c682891b223e1dfc3928d2d074e222a12ec06500d232ca02bc8111a0a246c121854d071a075412e8057065e019c03487310d1a21040f68c232136304c1b9888a84bb341448d881103aa0e34032806905560974380873d11a220dc49188f2848713f4033806b1522436448788ff095a090c44587d31a59090e1c6824319f6219a121cc1900c615340dd892b071a018c03282091022055432c82428a0334b427ec4a1108113ee1ff806b00ca01a468d891b247e104c46f44f783b2426a279ca91113913c6157801489cb045c007867b0c96191c63f42fd800e1392041c23f0c4211bc27383b70d1e020c24682fc89df256413c41498fde05241bd425784ae28ea272c01928da1392275c2ef08bd13960f88e2a84f709ec50840c981921a4a241d3371ff910b67ed8482873f0e7c93542f383ae1024179870f0e221dbc21644e18b1616ec7e1860689bf142492044dd8562005214bc147029a46448578cc08367483c3cb870b05ee1a6c22f411384825124089850703660cac143c34d075a314c2bc4113a83e0a5a049c54f050e001420981131572024a26dc7e101821a4c14d8640898f16ec845869080fb0a7403e44b5906a026c69043cb801e0f2c55b44b38032001c0f544af880e10ae07d81d705ee350c2158710892f5214005437586ea22c2098c6570261048e6928122838f0bac0e341338c6a04ca19cc0e90671124623285c088e72a44444446388c60dc2236c00f25c5117e0428a7a835306a4236423b834608ea1bac62908bd0c7e2708f36854f195c1ba427380da09ca14ac5670d65036606c8efa846b0e4c39c411d8cde04720a1c14311b108ce07d84ab02a222f48e683c28333106413541958bd60a9c18f93b9095d05fe2ef89ca8197189c49c80ca81930ecc16f92bf22024a9a03cc45702a2404c1e1907b032a1c3c38487110eea407c38d86e91f5214b4891817f0c9a12cc25a8233046a01e403b85f5092e4152019c1d90afa0b4c118907721364cc4387870900661c0c3ba871b1a364eb42fb85fb20e603240bb8473052a12440cc872c896f47a4414939688b31a6c0424441801e0ccc564443ba0fe41da20ac1d320fe4ac2206c4050bbe075c90584bc87db1a7499e43e980020d6a1ddc2f72196003c541435fa2aa002a19fd03b085d0c762a59140860f0fbc08143018cde110213ac00f04ea20d204bc09700f65132148c549226509de9ca85ac81bb0b7c06e427586662b1a128c0d121c9085e2088a2e82bb0544148412f86463092085c6890cb20df207fc6890cc103ae007827481cb0fb435240d78a964db2042cd5701ae03ac07f808501971994313839901965072042c0d701d628e40728a6f0cca20f45fd809d12a228b40a88085072e042a042c0eb147203fc0428a6501ca29bc25586d121b9042e8fd80ff821e20d40758a3901ca29bc06b808514ca355c0858a2d01fe25440a8812f0e3e1d7469592f1137e29740abc38b197904be04d808514ca1e64907850f0119042e6ab809b01d628e40428a6501ca29bc25580d71a6e32642aa8a6b0a16483c3cb875b0a5614a40a885e302422542075c10b01d60f8c41a410b81ae19949bc867102160cbc00792cb067d042e6ab808514ca042c285937314d5042e4a889bf01d620d407280d7010a042c06386a5039e0ffc0ae874b0e06355c13b8a5d183e) (ReplayFast.packedGroup 6 0x6440f741ff9cc6369a0f7c4190119077600783351575075634e8a4483931a745a141c5815602b43c34065874e019421f41a58d3e2d120c8c5430931060615882b513c105c634f8a4482cb20d40eb8bce82c72f244d78b0710ba2efa0adc46909d5052625081bd02920cbc1a491bd152243641ed92cb18a602441c585750aaa031c00780e302b60ccc4e6896503a60544807875d0e1a0eec120821682b712b42aa80c7001e28bc4a982570cde437418686df09e905260a484a1021f1a6c0874149865e12840de8349001e51fc1ef8c530375038e0078abd066629c2063c00f15060ccc51d40bf801e297c1998aaa817b110422f409187220f2a047c69b1752482434f8b2a81072eb45e28a7523b62b0a035c06b0e96133c0249281094229c48b09317134d01ae39f847480d3467c5a2400982d605a4004814880cf1534a068191060501961d3838d02b608fc34a89d9010e0dec0d2847c80c741dc3fd91de806b297c4a9807b1381008e01a869d0045015e16f83a106fe38a434a403da5d6160c33280bf0c6607fc2e883090d31008e01a806700d200f40118065011e031c04d805701222164035866d0cf6044c250883126e6426c43e4057806a031c04d808f010600f4031806700d2040c02b800f094224dc69b8835213622041c080bc818f00f40418035030200d4032809110b219b40358083011e008c01e806700d21284418909b10fa0e0441b830f11ce23dc62c80b78a1619ea047c0b700ca00d401e809102062164336806b039e008c04d867b0a0e023c08940b780ca00d401e8091020601ac0e7808300c60aec05b4091810646c401e408380ca020c48b84a11076075c0418035007a019448b8103094220ec007806700d2426c1f7888480cb507c0118065006a0244063803d016e03540418a91121220ec090920f0fbe141c0b1849711d50246032866501062a4401e806700d2073ca0f89090942024441d838121362212048c83b106e055447581630fbd019601a80d500c901ae01a833b10b1019601a833b006a003c1a08816804700f43cb876b0dfe1c7404181c500462a443cb875b006a019c03584a100ca038c1f7810302ca240a032c7970e3a1d6c3bb84a1006a07240488065020502460338069120605c4489929511ae3ea432691dc80cb003c01a809b00ca073c3bb871d0ed6447c25a8091204a484c40241c98f2e128403281cf0e163b0401a810310b2490c41840658eee1d6c38e803500ca05c488f809103033b0408141719ba220c2071c75b0e3a019c03580e3030234b40b841818eb61c744398d2d01c5019601a8307070200d4033806b1206446c47387ab119e08da011c0350ce2245c18388851a5a117c01a891702064bdc0e7806500d2008c0ee8180804700d448b810325ee35fc01181ee838b12843cb870b0dfe1b8c0e2941f107621840e492791011072601a833500ce019492187bb039e03cc0058321243e1f7c89c88ea838b507c41d81c5290620220e2c06500d234a20c0c261101105c688d887881c7019c035882b223620b2048c8351a5a2202011c035022e003c031806700d601943348d7f068e0b5c97b8c1103ba073c2cf857b0cc2008c7278d5d03020a9a011c66901c63834011408f89624702041c69b006900f601a803d0d3622aa01ec083006a019c035803d0f8a507c45084a11042023c00988490056224c04887f321e2225c279830f150e49f2048c06500d2346c843926a811f023c25088210106507c450806700d202bc1eb886b09ee1fca047c4a11042507c450803d0f8a019c03588a504ba447c3f9877d21e21d8444b911b09e5020e01a800f0676212202bcd21084a447a01ec06700d212844108057011e024484d886b007a02bc452403d807a1fcc250882104ba020a01ec03d09422084034805700ce024484d886b152222740b188970a9e199c8a0409189422084a0f81d71141023e0b880350006020ea0f88a080af00d40078335109100f601e84a1104100f601a8171283e22840018117001e08dc0e7806700d2426c43583b3015e1a4c04788a4806b128401a803d1042072442480830fe60194034927903a642c201ac057010600d434f92671011015e01a809103a607541ab80571061024615781c90122019c032806904b21c14374824322720714120885284870abc032806904b21bf480f806700d61284548882d2236090441541c9956600d2048c0350122072455987be8393024404187b5007a1f1425087b9038b0cc4168806500d20abc0e98c3282c7019c03580650eb1020e120803515220244033806b00d2058c37286e70dc21c343ba901f0e36072488d852d0a5e07142aa864d095a34b434888e310e6184428b80d7010617f447441c9806a12845488091007a1f5c44e882d11ca03ec8428ab310a9058e2508a910122019c03281c902c61f5c416913911c90726048803d00ce01943e288212272225a0b1c4a1006a0244033806b1566058c3dc87d10f7e446c3ae870d09761f6ca0f869f0fbd058e01a852300ce01ac0b192070a59058e01a8ab30eba1c340b181c510a612ec473941f0391058e3b1872509422a4401a866300ce01940349139102e3e8c40d83851f5a209c34f883b02c615fc36e41c98d3e23aa0e2c4a11055058e41d941f106100d601e88b304ca1414a0f891b007a22cc04887e700ce))))) (q (q (q (ReplayFast.packedGroup 6 0x80c00d874703a61a6c1568a04843f084c0b081c705d60c84101866517f611920e3c01b042602dc3cb87470e16003c00581cf20ee071c5748aeb1ffa0ffc00581cf20ee4a3ca5041c78426003c05b87970e16002c0e782ef0426003c05b87970e16002c0e7907700361d1c16781c70d362bd457d92f90119071e2c186650bd24a3c13b90ea82c3006c10982eb016e1e5c385800f038e002c0e7907702c1071e00d8213038e073c916821f062a074c5008157071d087e05b87970426006c0e381cf245a1c7410f822904860b4c34d81d3140a2a447f28cbd044a0eaa121c54b039e48b457a81d313a6078c34f8acc84531a6c476421f8b06071c0e785b1082e0ffc91682cd042602dc3cb8747022e003c0f2821e844b022c6b78cb0843f160c33284cf1ffa129c3ea8806838f006c109800f016e1e5c385907705d6058617b869b283e4b1200dc21305d6160c05b87970e16003c1af81cf0036071c10182ef05ee0b3c0798b57043e0584002421f816e1e5c38581cf001e0bdc83b92470d3611944b784d5069a34420e3c213001e02dc3cb870b0b060d7c0e79077038e19940ef8137256e19820e3c0b70f2e1d6ca368c6710ee220c43d887123ce1a742aa8d3710d9006e2a88c47003605862c1835f083e3f6c160401b8426003c05b87970e16160c1af81cf003649d40e3401b842602dc3cb870b0b060d7c0e7801b0aa2003c5ab8161043d006e05b87970e16084c2c1835f001e073c83b82eb0406089493a85512232006a112c38d08c9087e32f82cf0f5a13a210ec6270b060b7c1d982f925d5084ea0f84a108b108160f390690015076e10f80af022502de05b821d040a1a7408b800f283e076c250821f0cf619ac8208da711362cdc52182950426277a10fc11307ae146a0edc0b5016f087410280b70d3a1a6c08b800f0942483c54880850a0e2d0c0ed88fb11aa4dec1198a96843b46c408b800f0c9219ec283828684270764272420587de045c0079171241e0a3c0edc383163d02de34e8117001e076c1028e1f159e19ac05b41db8d36045c00783ad069a076c629866b08cd08161208acc83b721fc1d6834d19322a741ef8afb10ee16020e3c413250500260b49271001106f60c58970835719941224033857a1fb42b387f68047008c0194079804601e20cdc0230d45028e01180a282ff2e6c4ff823115dd046e2de811a829710240eb806f05e6193c32885a3231a0fea06ac71b203e05440d59122816303eca2d82f480df128403784a101aa02c419b833b149a148c058833701aa0cec7548a4c81d7114487140b189422a4407580b106e103ae007832f01aa1e9451740d5837a0ccc175846d152202c2037ca9100dd02460e984dc80df01bc8bb8e1f012202c4199819b067605fc533850901aa052c4a9800f065e0a5c07980eb205d05fe0379186829701bc3d440eb8e8a1c6c0a483a7072e031c12b93f8816301bc8bb80b11c3e024206fc32f262e507c04f85770ac6157c075814d0296037c27f824108b604e2075c57918a646d414d80d317e502c6075941f013e01bc0bf84ed22ee043c12080b082ff45dc007941f013e1434284817e81d701bc8bb8463001e03ac0bfd187156103ae037917708c603ac0078ac303ae05fc1d1406f8a46076c0e38341066601bc2e9800f0a3e14645588091040a0a4c561420583b60ccc1a0851f0a32071c28380b18b0619940078ab101aa05241d38fe50496081434791eb016250ca102d26f283a2aac1098ac683b7076c231941f021d076e28c80910a3e066c0378507065e299c0ed80d5040a1554937941d017e09d4109c40308ae01aa102c149074e28ec1cb80d501d612b410993dd1f6615344a941db8ba617bc53a91c70646272a0cdc00f143e0cec1d1406f865e01bc23181db238e492c1d18323040a29d42ef851f0a32066c533420580de118c19781db238e492c19183a3001e0ccc56185df0409076e037832f0d02027c0ce8463043e0ccc53a85070a3e14645338a6d080e34c40ed89cb0e6620d410e844d084e50b210fc463001e2b0c07581d7040b147c28c8ab10337272c048406f8a32066c0a483a70cca003c28f820500de1594347824b23d5084e51d838d21ba095c4a94205801e0cbc10283df0f0a47ba0cdc19b001e147c0a48205a092364c41785b28337003c2aa86651fca442c2c1835880df066c109820500de3ba20cdcf0f043e08a41128eb1197642d477c40d581aa12840cd833b2412038a06ac00f0336482455e834101aa289a0cdc00f03362a3419e84a1144d066e19b833309422912037c32f03363c3c85a806e83df0ec489841818ace15dc33e929c82e3499c04740d78d3e148c047832d1785023e5598181011e128453781ef032205c45d38407077e198c55d929d0ba610342159435172226945e380d71c8a189c225877883df003c1988aba83031a7c047c171032212840478a6f174e2d0c2ef81d71c76272c5da408f82e2023c25092091489023e0c885d7011e075c20385a50ee61c4c25e920915662a320b8c19103de175c0b8818106a23b642b6869f151a50d45a0418182e206440f785d70b2a128428e83511db2148419782c7030209b40f68ecf0d3e2a344f082d124d61054387844714fd05c60f784a11db205c20f7c52111f61284537867f0ba60d4455d9435178e50e414f812a8323) (ReplayFast.packedGroup 6 0x1dac0e786931aae186401bc69d014d00a643f8a91051e0ecc01b8692804f08dc0e7800501162a440498027016e21fc14783b30f2e1a4c38582f7006e507c01480fb26f500de16f84a1006e12e426081690992180407f92a680530014a0f8a96804f12840028a91004e002c021941f0051010e0018237039e1a74021402780260014548830f004e4dec34d869d15262a5c0aa8b42812708dc0458a91000a024c86c8791055246a405980d90206045c00180e5149d040e049808b01660364310856121b208dc0e780051522041c38987a1016e483c3c98507034e12347e783fc81b3001400980b70f2e4dec54b816108c902ce049879121b20c3c0598012812708dc0458a910942024ca0f81ec812712840028093022e00a6338802926f5024e002810f0f2e2c7c907408b8942024c00780b70f2e040c086808b01b200146ab810f846e073c385810681172a4404980d9000a040c08787dd085e022c05b87970e8e3f2c1ff8b1f0d3a04542cd84ce821f158493780050942024c081810d01b202dc3cb870b001e08dc0e78d57020f41dc232410381b2024c05b87970e16045c00780050ce212849bd8d57152e079442d8113051e124206cc4a1283e036429f88ad046d0366049831b10fe0f4a059c237039e507c05b87970e161dac08b800f000a12841d9868f0aee141c34e8115014e41dc0f28966814f12d452340a3800a293a049c00502cd01ce001869d1aae507c52340558d36082a021c00515222c8459f8a8f24861c443a6878f00a500a654b869b0d3a2c7c54980fb0416476c5a14013800a004a005c005026d001e25084a2800b001c00281e30962077c0ab838b152201cc04a80d91c3e001c2c186650126198400281e30962010c1cc90570016055c7f28a9108d615240f3807300da077c1c58095219212840e7941f077e3d3402a848b026200cc1ee85e723ee1a3c0618c81023e3e0c0538ccd0052064c7ae8285014606c2049c005000e078c25880430732415c0058fe50136152403981df219212842c181ab039e507c0df82e9002e00cc8da832f028a141c0ad4055a7fe0152036c4a1195d010e24a8004801742bc85a9412800b002c35e8007283e1284003800b024202cc00281070136040c00d8113021e483c3cb870b04d61a6c0428469256201b2002c0b3000e002c0908665025a001402184d9012504b625080070016199454881cd03d6105c01f8fca820702cc003800b0242199467640b38196001a036ca0509ae24f2005c00b0a3e461c005ce1f000e160c036807300161994548803c80e7001c64c801a807b128488c81cd007a47e2036c00700160e9c349910b000e19941f783811522128405993730ace0c7c72a8ff90cbe0b9c9d58ef5025a151c6ec405582261a6c042846900da01540ee833501622aba036c0850226026c33881b31e464b1202ac085066a258a004c46300a9001e003838d152246fc00484c51af615943f6908910ca0f72004c007237e2a44250846300aa006400483af074e0c0c6bd8089187d002600384a108c6015400c80090d2500662a691bf076230640dd8bea80130e3400491bf1af6159434780c101121112004c29d05c1001e54884a10406002400783ad1a6e509c00383ab00aa117406882e2800f080c2508019000e01b403981f31fa208da004c20307322a44102862702060e041d3910b0ffe159c00441039522040c10286270136080c30f81fd09aa15ac34d89a917862c045e68e1b1421081608182031fca07f454884a10d221a4c3c885550ace0e5c1d394810bc21a6c042846913522f0c58082531771080e7f2839903fa2a441c58e3d040a080c34886930f22159c24f821d006603041f0908f046e0dd48c7421d82063aea102c38b09420eb443f80a101e20302101c495020607f471e8ebb0c4e0e2c7f2839900660f74347926f046e415c101415b8ce2483c3cb869b0e16056a101cfe5071600cc937823703fa0e6466e84a103a2251c2c78e1f255d07f60fe84e3280507f633891b10bdd071e21a869282b7056c04241618e16216a0aac0fb23b504de34e8115822a5144559813702562cca09bc11516622c340528b2d0bae01bc54484a114820b4409b89dd264a1074597822f287104de05284a1165a15b45978a41022a2cc458685d7286a2a22095d37b022b499c0008899022a277482082951b4d04569338b33283e2cb458685db044629048128797016a02dc293832a81471bcc05140438086038625092a880af2d246ab403da08a4464264401b822a006c070824f0cca160c16f8661076600f402b8a91257204dc12341158036199408a8e4502aa07f405b87970e16084c007858306be073c17b80f3022a04ac00241558b0604542a7821301c20d7c12782eb0036199416f866109660f3c5ea803f091104de1d991fa822b006c2c1835f01c2093c08d40e1803619942c182df0cc203840aa8c63022a04da070c0e102ab084c175820300360fbc9c1411b8cca160c16f8661043a0ecc01e912100ad038600d8385197a038208ac1df022903862c1801b0cca0b7c330915f0236160c102801b18c6199416f800b03be213c1c283b302aa037200dc213016e1e5c385800f003605840e3811306c2341483b941f039e002c07081d31401071e0e385830426003c05b87970e16087c83b81cf0b620ffc17581610642)) (q (ReplayFast.packedGroup 6 0x64201ed209094200ec5388abd134e009401e8a0f24f20824388807500f61d345c9802b00862ea407d84df0d7a2eda021c54f274d00f6904803b02ae2e4c0c884a114e22af44d380e301d22ea420181e11c3e49fa01dc69b004b482401d80251796000c5e1402580760094904803d000a2f1490489a717520c9c0218a0f03b20dac022c4070055010e90489a7157a12841c582bf01c627e438786ed0c820fdc5e4403d800a00ec0129209157a2f1401e838b178a1eac0c8840d172500f69048a0f157a076425080e324c21c3c3b781910bbe10346c18b9303d22f2201dd209000a507c5e54025894248240028a7080230904005400980220024344803b004a42bc140403ba8ae0042012c011004a050401e94431855009662080090d120f840214011802200241e64011807619943318011004a19943318227041a0112008c0090cca00ec3318c2f002217bc61e402597be004401240458bde30d201ec6650cc6199c334803c8077011401d85bf18ad011601d80450b7a315a022c6650caa198c2f785c88077002461d822717cd00962f78be88023002410a820f17c100260128009008a00ac3328663033a004430b809b0431009600486650cc6517462b4009804a012c33286550cc6199c33485ef002207b402785d1009a199433481ed28b2198c0698fc70076003421b8c2924e60024191404f8cca009433185ef002219a414c804f01a600ec1f382c5001e00241a68052809f199433481ed0096198c333804c804b012ca2c86650caa198c33485cb24da3f6c303802517d2067404d801103da0c8c5ee402581a63f1c00680248097516402f8fdb0d0e012c02791e28097012c02b80450cca198c62b819d0022144a025c0570cca198c0258011033a315a025c6630cca11c433481ed009601d4614832308c608dc0388c4080af199433186670cd2015a038c6870d124d8c395405f989e00ac33286630cce19a42218c5700af17bc00881ed007a30a2022c6650cd2093c0f68044809f326c23f4045808a013c8578bf4809f093c022804b0cca198c3338669009b00f45ee404b809a2fd433286630bde18ec3348c290646118c620804f0b7e012a027c0d10056199432a86890cce313c2e8843d05323124848841b03f60f54775805f00420252026cc570cca198c334819d00e6369404d832318510116a20804d0cca198c2f7824f00ae01d4333804f008a002c0294045a8b21a1c32a86890cc619a40078349053e15d41ed82c306ee0114038404f8cc6199c34386650d1219a409f8575031e013c20d823706460d54613404f8cca198c2f7863b28b21a1c32a86590d12199c8f18489090a1744027818308f6036c18c8378809b093c02b80730cce002c0264073a8b2199432a86630ba606743e692c708f63faa02bcc3704aa30a202ac00b06a9014e33286630cd207b4097403b8d0e00ea026c6650cc619a41a540438cc619a41a4403d80160c8a015c03d0056014c9f785eb24ba065201ecab30057066420c802b009900de1d9922b10fe0322015c419013e02340168a5b0056264c01b89f704822da4029866515222dec1198ae7070207d465e8aa516ba01ec1044037806e12545734037871600ac4c9802d14b6106404f88cd006e2e140298a9103c632f45bd854916ba01e407d8b68806f03a45b4802b132600b452d8419013e014c548815d16f500ae6828052804f1124164401b872e4e5a009c393204209a2005c02700160e4c8dd803d002600ac08b800f0a9a311c01b867100a6006c2f780431f7a106c1d583c1027e04ec1104043872646ec2a68c5b027e0f041d5403d800a059c005402b8a0e2354089401b9ed6153462385ee8027043443f8a91038a10ba005c69b006e002c0028a910391002e0059317004d002e00d80131522010c34d800b00aa00ac3328585007a00dc00284a10ce2082c3248bf9062a0ffc05c402b801600dc002801b0056293a02ac0050036004c2e985fe8087006c01b800b00861a6c015c0050ce21284042820b153e00ac34e938315262c9493591d71861010e0138043006e028a021c66526f1006e01393170036001425080b70f2e045c0078057006f009c5488005283e00dc05b879d0eea010c34e80550a7e32b4639886d11461fd444a91df113d01560028027006e02dc021869d022a1e7c3a68795203e189443f831b15224c5c6bd80c103b6166c2aa84cf09a200a407980550a56053c0c280d10799015600292ec8087189443f831b283e15342508393046a0bec07880110182303404388ca806f15a4009402995220624057851a804f001409b8043283e00dc05b8797022e00a404580050942009c34e897d126640944a24027804e1af434e8043006e507c05b87970e8e045c0148a91000a12840ed81e5148e29140668052808700dc08b8029000a12841928037016e1e5c08b8029004e1284002808b051e0e5465e8056806f00dc0018013005212840028a910d3a293c0958a8f148e25f459f830f01f61b048ed4037805212840028a910ce2507c026869b0d3a355c5498a9726f62d0c07d850f23b500a60028671094200a2013c4a1000a19c40138029801e000c151941f00a9009e2508005004e01cc01382370116084c0148a910942001411b81cf016e1e5c109876b00860ee48d48d57017600da021c4a1000a08dc10980b70f2e) (q (ReplayFast.packedGroup 6 0x1c3c38182ff09e10086240804d1522006c009813317a20c6c04683550836028c172853d07f211ac792401b80262474548854b213e006c002801d004a0c6c01d926e803b004ca59401b9356128453a80131522000c210849300c22c0c5d680fb0a9615e4283902f01061d1491582df203e155407580a48027004c00d89ab0aa60e3402b401b8026152c00d909f1775006e00d8b031522000c0a884a114ea0b4c03e8a1304822eb407d802b0a12137c05887450e9e1c6c37584292245004e03e801b003a26ac009800f075a34dc1a6802107be02646888a911e6d004e5cb807d142600744d5807b00262f44250804714e9006e03e8a1300262f441df84a114ea00e41f78b971586082403d801a80fb010c5818a910126000c4d5806f048201862508a7504662eb2023c209158500865098b9700262f442508a7507de2c0c83d870f0e06024200dc0471355004e0098ec10036048c5dd401b89da149a009c0131426128453a8bcf0a2a2c0c169806f25621c2438d801b208100761df8046802712543768bcf00be02d42f88013030e13e4053801d004204a2009c3991522247482b801313560afc1c5827d1606000c26a815103de09cc172937d1cb5004e15f801307623062023c0931695010e1c2891d094229d424a842102662f445488837011a000c5d689ab01f641041d98295158602048ed40398702021a017c0fb0785002e0058bb2803f152c02f400d8a46003200bc04100d90036006832d01b50036006867f0d0606042bb93410172158402385bb003e0364071400d80fa19fc34180391522128400b90af027639ec5598e1f0b761a4c3488fe5065a131c05b808b001a010c11d81c30f523df40d683111b56018418880e91d8e34e47198e651d7a00bca0b401780fa005c08180de802f3df42bc868b0a9a15dc0708a9101fe005c2b28039019e1a0c0c084db0276034c07286410d1e023a081c4a1007245dc196834302061a7c8a341038d3e09ea07fc039094203fc196831081ff01f406f40e99a761aa206fc0df005503960af802a81c315e47be8683030250542a68039019e01f4250802b0276057c196831101bf3b9477084391dc501f601c84a1065a07b201cc0390a46128403e832d03a215dc023c561211500e601c807d0a4619fc25080b9008e16a40e88f7d0af2152421140b9827200aa01cc07d0a462a4425080390af215dc2a4856101720cb40f8407d8a46038403e80d101a602b405485770f5215e42b0868b04fe3df4072911501bd039601585790a923df425081391ff64ef4071d13b028901f6070807d0a4645dc80e82ca81c30384088902881c3148c814854b0a921a2c13c854d0d5a0cb420d80df80563f9433f8a91027215dc2dd84e10b6e16fc2b086930262070c03340db9efa123c2bc40d98d2215943c884a1098e16fc88a813122fe4fda02dc06f00b62cec93380da80b7038459b802b0bae128452180d9163a18d40eb80df00b607b41638ecc81bf075c01e8acf25f60b4c83b8b390e121c6c6b740d981be038459b802b080a175c06d80d913be07642a28cf9159e01ec9b4897881b3036c59b93f112f2036408a854900a644f456740e181ca04540718b1d0942290c06d941f1676038459c810b1522036400189790056115c9f885e50806277c163805b03a63d047a785a91d95039618b80da81c7128452180db01c2038c4bc80d9022a104c88240e39672036ca0f8b3b06424da44ef818b159d03860da80da81bf128452140db8482002c59e40d981f6132c0058a91167a000c06c82f70e221d3481793c50a0e01141968b3681b3073c0eb93ef166d035e5488002801300240704037801200da036c00900d90336004826e8193002427740bb80123eea05cc009039902de004824a8167002408240a780120e92052c00915bd028e00481ca813f0024176409b801233b2049c00917f5023e004831e811b002417d408b80123d32043c0091f5902160048be280e700242da4071801250ca034c009200d019e004866080bf00247f4405780121a32029c0092281013e3c281af053e08040f580ab0716179a025c51901bd010e0048fdb21160fd47f1836f218d00160048fbc800700149a08002800b000c002848100150016004804b094229c40278aff05a6010c5e28a0f03b200145c98191080a014c02b93310a8a0db45e440578942038a029c0051726010c5e2840515fe128453880031796175c67c854500ea019c108404f80060136004937880970bec0014043a83e2f2c0d28d05000500960048e44800b0024001855312224c5c7de8005004a2f2c18d926f17f600ee9ef84db0156062401484a4804b0024001869f1f722d12002c0091c8a000e0028003007601a401d80d7004900eea0f80030076499c5e2403b8006128401d817114e100ee0c881710482177c00189a700de12bc5d44025800600145a28523203a001401d8025167d00ee0028003014a2d12012c0050006023c5a24003801612840028119004a000c05b81170f2e124c11b81cf03aa1c2c3b591d505de03cc32781752505009634e8005167e507c8ce4005804a001401d403d80120c72012cab3004900ee01d9483004900ee01d8bcb2362009201dca0f094229c4012800f07de2bfca13818b1791009612080250076482401e8bc5134e12845388ba90c6a0ef4071842b080e) (ReplayFast.packedGroup 6 0x5054a02817f00b106761cf85a501ba472408e41998936062a0cac01d07d9037e00e845f00d2035c0ca810b00e60384045813702a2017c2a480dd01be20d404ec09d032f3f9489380cd819a0a9206fc38b00e6038409b92f10ec61c947f2803307ba0e5c1d693f901bd065600e845f003e01a2015c43d0055017602e802a8327100401541918bae00aa0c7c5250991062e292846a82d714940b5416f8a4a05ba0b6c52502d9000e29c800282ff155c001415f8a82000a0a0c4bf00050426037843a820f01bc97d4019804a0062080c38b05f903fe03783f0818301bc0c540b5892a1152059c06f227902be037822a815b01bc11640a1815a0282051c06f2561025e0379334811f093c04b4073803a117c24a80698d3e038a030c65b060900be0a8811e8053128408680d10216076483b870f0e121dd438d82d3096d008e16982d101810076548801d0052008c29f80871fca187c8208cb10c82071c1284023848200a400e8061152200340118105005e01a406883a71a3e442c1c0808f0d2501a6006806102261284085802f01d62a4400180bf046500be00680610046024c0824023801a507c00984a100c2042c014810d03b203fc00e8053077e042401780eb009a03440bf802300e500be00684a10226042c029814124d100a6006941f00260074029857d00c22a4400184a10b3202340cb810b0212041407580290ac2041c017811304660c040689171021d00be006819700c2132c0c74029811a2a44006819700c203ac2cc84a10212042c0018695072e00a40688151005e4a7c089401d91fa34942508069010e0aec2b480af003a0e52034c101152202cc05183c5040d01865488471063602d430c8061056e38fc2738599074e01a205ac241001a507c0098a910006014c2be8457016a057c30f86910aaa14a43ae873d00561b4c5f6406188e2018430c8471152202cc080869301460ed41034061952215fc1eb84a5063601820c7c241022501ae15080b500d61af404f406b805623ec07884070f221844548800321b2014c22b85c500d6175c28388d5019103c608a869f0015032654880030956128422f820b02ea03a44e881e109220ecc054409f82061a7c082407388160f1c65f402980520edc3228385009a20dc04f803d283e0154078864100e6197c16c80c880e70df47d3807281e300a432285d3283e004c117823f00a649249104029a83e0e1425083b7063603c43614011802200a2009c0110025063600881bc82ff00440bf4035802200d2035c01100d5031e00880c6817f004405f4189802211820c3c011042d02f600880bc812f004404b418380220b6a0c0c011082105d6008844e82e30044191416980220faa0b3c0111d110596008936482c70044828416180220a220afc01124fd056e00882b882b300449f941558022099a018c011006105060089370827f00449ae413b80223f5a09cc01111c104de0088842826700443f1413180221fa2097c011101904b600888f4825700444964129802224a2093c011115d048e0088bc0823f004457e411d802229b208cc01115ad045e0088b50822700445c5410f80222aaa086c01113fd042e0088a5e820f00445c7410580222c9a081c011173903fe00888dc81d700444cc40e9802226c2072c011127d038e0088a4c81c3004451d40df802228ba06ec01114cd036e0088a9481b3004450c40d3802227a2068c01115dd033e00889d68187004458440c180222a0a05cc01115ed02c6008888c8153004456440a78022260a052c01112e1026e0088a0c813300444e0408b8022254a044c0111345020e0088964810300444cf407d802223ba029c0110106014c5a784a100fa078c2a4827501021254583407d8022014c5a7807d094209d4120808101362c1a041c011094209d40b2801100a62d3c03e8083160e125404d408380222a44001807d135e128441a835d20ee02040a8870911f641c480f91cd02c5014e2508835067a020c02983b32082468a042c3b30d2621fc54882df1ca603747d3808480a700442508835067a01f44d78ac700a62ec416e89f90e221d345488003205e4f1428391a10022507c00984091efa2e6a029c011094220d456382d1067a020c1df8921124e2a4447d854900062efc256866f0d3e2f4ca0f80530026285c0ec92510e12407c38a8fe51b4e410430f81ff023a4d1c2aa839701820fa40f685290626030c76f81f90c29020e0088b07048202060088a910006128441a807d135e08cc5d8407d8022020403e8b4f02420234548804d0106049c0c6815908e5020e0088a91010201f45a7838d283e2f4c0468a17094220d402680a9060601d406883dd075a0824563407d802201f4040c0110102020c5cd854d1522249c93793df0aca062426d40838022013458384a1106a01bc0468a170026076483b87110e9a4c5c2408bbf17624be4015408180222f4c34f8093169d01f6a0f91a080c308e430e84e6808f146c1a9401b9fca21fc548854d00360eaa00ec53f0039010e2f2802a8077100c015402985b60f9497380fb04920b72012c54d00bd0086284802a803b35ec98b887f0c4a0c6c01480c0803702246588ab48027004c2108a91000600844d5824100c22c0c00e801b22e22b0a00dc0211356128453a801316962a4400184210482018458180431426006c5d68b9713f2)))) (q (q (ReplayFast.packedGroup 6 0xb4c051814f08e603bc07692f100ce1d7c3b1857b0eea1c942fa882906c9028e22f82d31a9a028c06c40bf8206115c80f80b7a6c2438a059c0b300120074250869301960e5c02980bd081d02ce23882d3126e002406b84a106ba004c0ec86931fca0bd41cb870f0e121dd438d91df06c6014c11780cd218d026e06b86110f2202cc00486910d26032c2aa839700a6115c03782d308160bc411887090862026a059c0d708e218441ae80b300a6115c348853d03320b1c0ad869f1e2e08c406940b388e2035c308835d229a161c16040ab848203742a580d707da038c0048fe507321af49ef8f7d24de04742838555205e1d1480f900f029e0544357808a80ff0084268407b894201fc0af830b09421534055801300f602cc02981050062115c2c18fe50356062c1a4835b1b7d02ae04f815f01e212ac250854d08121a7c055803100a6064498f40b38d3e00de250854d0d16040c074800b0416117c0ba815f02f612ac2488037015200ec0f04037810a00da057c0ab094201ec009854d0d3e03a4005820b01b205840af82330922032423740ab894201ec009854d020a1524018814b022901ee2a4807b015612842c2854d0356029c018810502320f8c219813501a502ae03d80ab07c61242056c0a501f602e2055c095094216142a68549035610cc34f810301d2058c09a80d8812b128403f407b894201ec03fc19501c501ee250834902be15242a6807b00fe1a7c053407f82be15240ae80f080f703a40ae800a80db0434081810b0182034202ec18900b5015634f80d2808700ec23a40419c3e04fa01fc49d031500be250802b01ae00940758113017e125411980d08057009406f40178aaa002406b85612112115c0088709203e005c296802f0111005e00480d72112479c877801180460bc2004c093048200b49048055002e002400f80df01f6044a004c055003a00b41208093241205d40c182b1001203ec0e980110412017413140118482482400b8055001203ec089801d005a024c0ba818300ea05e40e980431d32399c10d8fca801300740168241012648240ba8183002e015402085190a0e010c06e810b023a12a4004807502ee035c008804907fe3f2a008c74b0e8a1aac80f930b260a14aa004c02d00821464904811d002e042c12080dd003a024c0ba818305620154283804301e6035c00883ff008a004c65e8da30702073c88c904504c605b40c7870100121bdc01f80ad085a00ac634401183060ac47fe874b0ede1c0c35587fd04be4c2c009822f0c224f6c49c8010802f015402085190a0e00740168241012648240ba8017030601ec03680dd023a00ec241406d80f603ec048820900bb1c040c3870d07de025c05c401788e2015401682412412024c037838b01be03ec09680d7092a02e40a8801720e20e5c05583dc802f024c120802d2412015406f80fb025a0e2c67d801d092a01040e781d70026078c00b856f057a130a02ac0d701264824016808b0482020407e80f70266010428c8507003a05d4021805501d6007c0c182b103a600e4052809702121c3c388805d0df21c0c3a680af04c6096c02481b900fe064c0cd86b680ab0204044803b1ffa1d2c39f931d08ea014c027c451224d01061208093005a482400e8175008601bc07980410262020404580fd009e0d340c380550af2152c0af80eb0076023c05280b3002602540368183031a065c029406d82be152c03683d501571d54019406d849e0f7400b8397039e079c930907100da1c3c0a98e750e7e1e6c23c4095805a022c04080eb00760294059801300de0aac15883dd01ca0e5c00b81cf24c21c3c384873f0e3611e448a9072802f368c00b8110811f024c05a405581e60904049802d241201bc00e817500860104027808b07020e2c1e88183031a47ec029404fa41205347b58bff07c242d487e91e4808301bc0798041028e0534857812501ce0684a0a8578808301541208093005a4824079834d030e013c7be808f0716078c8f0828302be4bbc04a80b51ff64bbc1c5816d03824444020917301560e24893824c811f0904049802d241200740ba81830562023c10480dd021600ec1a780cb016a1d0c02980e10e0e05a49d6404f809e0d3402a802d01e616a405b854b027a00e42b98145037e06a497540b7839e160c0498241005a48240c3801d02ea05c405b80fb01be042c01a92470076358a05bc093048200b40c3804300de037408992610e1e1be438186ab015e024431c81f7030618447f284950f2202dc2e841718482024c0ba806f05560ac40c1838b03c6037c1ee815f01f649841cb87090e3608f424a80b8809f024c120802d24120d340c38055003a05d4037817102e606941c5801f03c6037c0f3815f01f64984027870f0e121aac38d81a705560f748448397047a02e20d3c0430c7218443c8849f0d2106961a6817102e6024c120802d2412061c00e81750086060c8228f7d011e491c8618d65041235dc26680dc82e301540e791ee82d300b40b4803b069e1cec06b901f09564bc422b92d702a2038202ac241012600b4904801d02ea010c03780130bde3dac1a6805502e2075c06f4055803a00b41208093241205d400985ef008601bc0c3817303da007c06f805505a227920b9c241012600b4904801d02ea010c0798e6902e605e471b8d3d215e05140d080e72322) (ReplayFast.packedGroup 6 0x17400d800f02ce40ba007c0d70956128407180070e9e1d34389878901b6003c42d82f7092200f4014401b8c9e0084268874f0e2611b41784005800e013400e849109420014034804d000a008c007801d005641dc388874d01e2211434f80d7262e059c02483ff067e006a015c005011a1a7c014c1d301a5001600e8007009a030c002801d01b2000422f800b000e045c0958023001e0b4c01490770e1e1c2438893170e061c6c3a6812300423ff41ff833f00a64eb41e3939680530074000845f03a60362011c04d016e025400e80070052002c0118013000a02a408b80d900d6494406b805d0e2212ac01080451001008e0ac80a9022e0bac105800700460c8406c80d7262e0174010866f20fa03cc01581cf20ee41c4387814f0e06061403a815b04c500ae255802b0e8a01241ff85b117f215ec2ae805280571c6c986939720e64ce42bd8053045e053c2d88c71217500a600e80f1012a001c05b82eb003a1a7c002931701b6034c0b3802b0692001c06d931700b619bc06b84ab000a034c01783ff23c2073c83b8709261a15ec2d5802902b603fc029402f899e1d3c389809680570bac009806f03b20644022819c804f0074250854b00be021c06b820b02aa08cc09d40038282000c8818502804b02e4056902e803301bc83b80ad05ed005e35e8006802b08cc04440118072001e00e8017002223ec0038117006e427a003c01d002e004486c83970ac2040c06b84a108be001c00480191af60364074823d225e1ae2008c01d002e040c06b80070942117c1698123004e036400880e9004a25cc059862700a5004600e80170206013c00a8d05003a005c091802701b2035c00384a108be0b4c081820b20f61c3c3848775203e1c6c008805308ae08c48f3939719e217e2008c015002e00740918027000e0d740088029818a0b0200ac01d002e048c01380d901ae001c250845f02060d74009806f02ca018c0298015008d009e00c808d004b005c00e84a10416045c06b84ad0206001c22f82d306ba04a4074815102f603e4079817501ea147c36d854911860a342b985550a62403c813875d0ec60f241ce839b0e1a1bac392817d20ee448c03b81b708a6389200cc01d002e040c06b84a108be04a40038009004a02f4074801500f2014a00bc4a1004e014c00b8029071600ac00c80d7004a20dc7f28583031606ac019802f004a002406b8007007600d400783ad0466028409883aa8077020403e806f00f100d606b8457004a0024003835d006a05441198d8f0292068c0b54035804a002406b8089010601bc01091da80670e2c41b80250012035c00384a121b20e5c025907b07861c440a8874d01d600ec0404019800e128400b80290056009c0298019002500a600b8027000e014c014801309421a7c00c80e28053007404f90c901ae12840038053003a0d2406f869f108a049c053823300f2045407988fb0a92050c28f805d07fe0ca200cc5d9020d005e013801700aa014c00380c1094201a200bc06f0052009c00384a100a6035c0048033046200fc0858017011600d435c86e70e061dd412f86371f61005e02980070462035c1ae854d00320ac4021877f0e0e097c03a80168087035c02984a1007e042c22b800704620d747d886111fca1a4c29e818b1e3e0f5478b403f800e08c400480d706ba128400e907b08161c3c1cb87750d2618447d8806c8067002406b8007003a128404c810d025e026c83d84570e1e1c2403c8775203e03942fa864d26c214a2014c00706ba12840138053002601bc06b8009012600a40cf8099025e01e4072402781ae189c8fd858b0d22449c030858700e1005600480d706ba12843138fe523f6162ca138397081608bc066860e8023161406b87cf21a60ff49b58486800f00440198007003a027c0038139004d001e0218007003a128401f80d908be074c02680e9002a1c0438682f70482058a01fc4a10d3e00fc0718137004f422400e83a7004e02d201fc69f007e023c069403f8086074c01f4043803a0aac844815a807f010c04780d7000e007425082c706a6015c3138053007e115c7658f3502360d6a02bc00709421a4c79d83b306b5010e7f280070146007425086110d2624e41d982c706a60d6c2c18ec3208a412484640338022034406784a101c2074c00e80c30562031c24880d700120bdc38787030122098c05280750a9a006400bd40d1a6605ba008c01d00ca015c24884a100ca015c07080b101a2014c1c580d7004a002422b80c71fca00cc1ee83ad002e004494f870f01721cfc0214057811e0a2c06b801d009a02142508073070a014c02b809d08ae03c403d80bb0e221df405f8611015e1d743a4803a817f115c25080730bea193c00382f081771284039804d003a02141c2805700f60274078874d007700ec9e2407b803a12840ba807b030102be3c88691027e4bd204ec01d020601ec0874065849e0074250809d00e60e14032828b015e015a04ec0d7094202c404e80b7803a1242032c4a102020192051c01d01464dcc08b88fb27a201ac009909f197a00da051c28f26e618d447d869f01b6427c03dc54b00f5019ea1f8052809f035c238804f0902019a027c04f0902002a027c0a3009e02da051c04d018615343ae870d0176128406c809708bd019e026810300a6115c00580f3018602fc38484a108be)) (q (ReplayFast.packedGroup 3 0x1d34254807e8007001c00280010016000c00780390185003e091801308be02f4254800920f61c443a6804509a5000e009800508be0004004800b26e6030c0018d7b00de05fc02289d08007001422f80010016152c9b980c305a6004c074800f02fe007c022800302ca141c028400f8002002c2a5937301860014255800f0aaa0162007c0e908be002405e88bc800b00b4000c01d001e0004002824f003a003c0058027000d001600e800f000a0006000845e800b0014007801d02c6036403781d305ee1c443a68005001e00740b1800b01ae005c81780210245003e34f80050942007408a80a701c600c406b80170956) (q (ReplayFast.packedGroup 2 0x2c06781d3003100260378009000a000400b80d7001e0052004c00500020204003800901ae010493785551179002e000838b010e001a002c0930001000e00e80070002000c09080010072030c0ab80d9000a117c2a58009001603a406b80130e8a1b7c81740138e3612ac0a880d500cd003e004907b0e22) (ReplayFast.packedGroup 1 0x3412084a1000618d40028001000e02ac00880e0800b035c00080050022002405c8017023e0084012874f0e26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32393 : (runProg 6 (evenMask 217) (s32393,get4 s32393 0) p32393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h40 h64 h76 h80 h84 h100 h104 h112 h115 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u115 Z3055 115) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32393 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4224,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),Z5268,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1714,Z6138,Z1714,Z1714⟩,⟨Z2758,(R (R Z7252 u40 40) u104 104),Z2758,Z2758⟩⟩,⟨⟨Z270,Z4407,Z270,Z270⟩,⟨(R Z1128 u118 118),Z5428,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1972 u104 104),Z6757,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z3119 u123 123) u128 128),(R (R (R Z7448 u40 40) u80 80) u104 104),(R (R Z3119 u123 123) u128 128),(R (R Z3119 u123 123) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),Z4616,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1336,Z5574,Z1336,Z1336⟩,⟨(R Z2236 u123 123),Z6901,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3530,Z7595,Z3530,Z3530⟩⟩,⟨⟨Z683,Z4988,Z683,Z683⟩,⟨(R u126 Z1530 126),(R Z5696 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2516 57),Z7055,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3823,(R (R Z7808 u40 40) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4263,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z986 20),Z5316,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1762 u100 100),(R Z6334 u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u115 Z2858 115),(R Z7299 u80 80),(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R u7 Z316 7),Z4447,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R Z5450 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z6800,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 (R (R Z3289 u48 48) u63 63) 64),Z7489,(R u64 (R (R Z3289 u48 48) u63 63) 64),(R u64 (R (R Z3289 u48 48) u63 63) 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4713,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1381,Z5602,Z1381,Z1381⟩,⟨(R u76 Z2284 76),(R Z6934 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3594,(R (R Z7647 u40 40) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z742 71),Z5026,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1580,Z5757,Z1580,Z1580⟩,⟨(R Z2584 u58 58),(R Z7075 u80 80),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4307,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1060,Z5342,Z1060,Z1060⟩,⟨Z1827,(R (R Z6550 u40 40) u104 104),Z1827,Z1827⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z7327 u40 40) u104 104),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4484 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1224,Z5496,Z1224,Z1224⟩,⟨(R u121 Z2123 121),Z6818,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3382,Z7510,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z592 76),Z4937,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u20 Z1409 20),Z5628,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6963,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3677,Z7706,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z847 65),Z5206,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1611,Z5814,Z1611,Z1611⟩,⟨(R u115 Z2651 115),(R (R Z7132 u40 40) u104 104),(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z4064⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4359,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5373,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1903,(R Z6716 u80 80),Z1903,Z1903⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7396,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4548,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z5526 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,(R (R Z6864 u40 40) u104 104),Z2177,Z2177⟩,⟨Z3451,(R (R Z7541 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z632,Z4962,Z632,Z632⟩,⟨Z1464,(R Z5664 u100 100),Z1464,Z1464⟩,⟨(R u127 (R u112 Z2433 112) 127),Z6999,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3739,Z7746,Z3739,Z3739⟩⟩,⟨⟨Z899,Z5239,Z899,Z899⟩,⟨(R (R Z1658 u80 80) u128 128),Z5986,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2683,(R Z7189 u80 80),Z2683,Z2683⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4243,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z974 20),Z5281,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1729,(R Z6174 u80 80),Z1729,Z1729⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7273 u40 40) u104 104),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z288,Z4414,Z288,Z288⟩,⟨(R u7 Z1139 7),Z5433,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6766,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u126 Z3206 126),(R Z7457 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z476,Z4639,Z476,Z476⟩,⟨Z1340,Z5584,Z1340,Z1340⟩,⟨Z2244,Z6918,Z2244,Z2244⟩,⟨Z3563,(R (R Z7607 u40 40) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R Z701 u80 80),(R Z4993 u100 100),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 Z1539 126),Z5714,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2542 121),Z7059,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3833,Z7813,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4272,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z990 20),Z5321,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1767,(R (R Z6382 u40 40) u104 104),Z1767,Z1767⟩,⟨(R u115 Z2863 115),(R Z7303 u80 80),(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u71 Z320 71),Z4458,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5461,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z6804,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3324,Z7494,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z525 76),Z4721,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1391 u123 123),Z5608,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6939 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3620,(R (R Z7668 u40 40) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z749 71),Z5044,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1584,Z5766,Z1584,Z1584⟩,⟨Z2602,Z7084,Z2602,Z2602⟩,Z3881⟩⟩,⟨⟨⟨Z88,Z4319,Z88,Z88⟩,⟨Z1073,Z5348,Z1073,Z1073⟩,⟨Z1834,(R (R Z6610 u40 40) u104 104),Z1834,Z1834⟩,⟨(R u57 Z2940 57),Z7341,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4502 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1231 u84 84),Z5506,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2131,Z6828,Z2131,Z2131⟩,⟨Z3388,Z7515,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z596 76),Z4942,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1423 76),Z5640,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6972,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3710,Z7714,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z854 65),Z5213,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 Z1616 64),Z5833,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R u115 Z2660 115) u123 123),(R (R Z7153 u40 40) u104 104),(R (R u115 Z2660 115) u123 123),(R (R u115 Z2660 115) u123 123)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4364,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z5382,Z1105,Z1105⟩,⟨Z1920,Z6720,Z1920,Z1920⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7409 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4575,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1282,Z5532,Z1282,Z1282⟩,⟨Z2187,(R (R Z6876 u40 40) u104 104),Z2187,Z2187⟩,⟨Z3456,Z7564,Z3456,Z3456⟩⟩,⟨⟨Z647,(R Z4967 u100 100),Z647,Z647⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5670 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 Z2439 127),Z7018,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3775,(R (R Z7759 u40 40) u104 104),Z3775,Z3775⟩⟩,⟨⟨Z910,Z5245,Z910,Z910⟩,⟨(R u1 Z1672 1),Z6022,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u115 Z2693 115),Z7204,(R u115 Z2693 115),(R u115 Z2693 115)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4247,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z978 20),Z5300,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1746,(R Z6234 u80 80),Z1746,Z1746⟩,⟨Z2825,(R (R Z7285 u40 40) u104 104),Z2825,Z2825⟩⟩,⟨⟨Z293,(R Z4424 u100 100),Z293,Z293⟩,⟨(R u7 Z1146 7),Z5439,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),(R Z6781 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7470 u80 80),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z480 76),Z4644,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1358,(R Z5590 u100 100),Z1358,Z1358⟩,⟨(R u112 Z2269 112),Z6922,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3569,Z7633,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z707 7),(R Z4999 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1545 126),Z5729,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2550 121),(R (R Z7063 u40 40) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3841,(R (R Z7825 u40 40) u104 104),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4291,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,Z5327,Z1032,Z1032⟩,⟨(R Z1789 u51 51),Z6410,(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R u127 (R u115 Z2868 115) 127),Z7310,(R u127 (R u115 Z2868 115) 127),(R u127 (R u115 Z2868 115) 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4462,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1195 20),Z5471,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2099 57),Z6808,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3351,Z7498,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z575 76),Z4922,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1395,Z5614,Z1395,Z1395⟩,⟨Z2332,Z6947,Z2332,Z2332⟩,⟨Z3651,(R (R Z7681 u40 40) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z5054,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u127 Z1589 127),Z5784,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2611 u118 118),Z7117,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4330,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z5353 u100 100),Z1077,Z1077⟩,⟨Z1871,(R (R Z6654 u40 40) u104 104),Z1871,Z1871⟩,⟨(R u57 Z2947 57),(R (R Z7357 u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4507 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z5515,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6837,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3422,Z7520,Z3422,Z3422⟩⟩,⟨⟨Z609,Z4949,Z609,Z609⟩,⟨(R u76 Z1430 76),Z5650,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2393 126),Z6983,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3716,(R (R Z7723 u40 40) u104 104),Z3716,Z3716⟩⟩,⟨⟨Z871,(R Z5223 u100 100),Z871,Z871⟩,⟨Z1633,Z5860,Z1633,Z1633⟩,⟨(R (R u115 Z2665 115) u123 123),(R (R Z7165 u40 40) u104 104),(R (R u115 Z2665 115) u123 123),(R (R u115 Z2665 115) u123 123)⟩,Z4083⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4380,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1113,Z5395,Z1113,Z1113⟩,⟨Z1924,Z6732,Z1924,Z1924⟩,⟨Z3071,(R Z7433 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z436,Z4582,Z436,Z436⟩,⟨(R (R Z1311 u30 30) u58 58),Z5542,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2207,Z6887,Z2207,Z2207⟩,⟨Z3471,Z7578,Z3471,Z3471⟩⟩,⟨⟨Z652,Z4977,Z652,Z652⟩,⟨Z1485,(R Z5677 u100 100),Z1485,Z1485⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R Z7027 u40 40) u104 104),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3782,Z7766,Z3782,Z3782⟩⟩,⟨⟨(R Z914 u84 84),(R Z5250 u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u65 Z1695 65),Z6054,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2719,(R (R Z7222 u40 40) u104 104),Z2719,Z2719⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4256,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z982 20),Z5310,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1758,(R Z6294 u80 80),Z1758,Z1758⟩,⟨(R u127 Z2853 127),(R Z7294 u80 80),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z297,Z4432,Z297,Z297⟩,⟨(R u71 Z1161 71),(R Z5444 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z6795,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R (R Z7481 u40 40) u80 80) u104 104),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z491,Z4684,Z491,Z491⟩,⟨Z1372,(R Z5596 u100 100),Z1372,Z1372⟩,⟨(R u112 (R u76 Z2275 76) 112),(R (R Z6927 u40 40) u104 104),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3587,(R (R Z7638 u40 40) u104 104),Z3587,Z3587⟩⟩,⟨⟨(R u7 Z719 7),Z5010,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,Z5747,Z1554,Z1554⟩,⟨Z2570,(R Z7070 u80 80),Z2570,Z2570⟩,⟨Z3860,(R (R Z7836 u40 40) u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4301,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1053,Z5337,Z1053,Z1053⟩,⟨Z1820,Z6502,Z1820,Z1820⟩,⟨(R (R Z2901 u40 40) u54 54),Z7320,(R (R Z2901 u40 40) u54 54),(R (R Z2901 u40 40) u54 54)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4472 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,Z5484,Z1212,Z1212⟩,⟨(R u121 Z2115 121),Z6814,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3373,Z7502,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z582 76),Z4931,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1401,Z5621,Z1401,Z1401⟩,⟨(R Z2344 u125 125),Z6951,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3668,Z7695,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z823 1),Z5198,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1597 127),Z5804,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u115 Z2643 115),Z7124,(R u115 Z2643 115),(R u115 Z2643 115)⟩,Z4059⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4347,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5360 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1893,(R (R Z6686 u40 40) u104 104),Z1893,Z1893⟩,⟨(R u121 Z2953 121),Z7379,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4540,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R Z5521 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2166,Z6846,Z2166,Z2166⟩,⟨Z3430,(R (R Z7526 u40 40) u104 104),Z3430,Z3430⟩⟩,⟨⟨Z626,(R Z4954 u100 100),Z626,Z626⟩,⟨(R u76 Z1439 76),(R Z5659 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u112 Z2429 112),Z6990,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3733,Z7730,Z3733,Z3733⟩⟩,⟨⟨Z882,(R Z5235 u100 100),Z882,Z882⟩,⟨(R Z1654 u128 128),Z5962,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u20 Z2679 20),(R Z7173 u80 80),(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z4092⟩⟩,⟨⟨⟨Z265,Z4391,Z265,Z265⟩,⟨(R Z1124 u118 118),Z5413,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6749 u80 80),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u64 Z3090 64),(R (R (R Z7439 u40 40) u80 80) u104 104),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z457,Z4610,Z457,Z457⟩,⟨Z1322,Z5553,Z1322,Z1322⟩,⟨Z2220,Z6892,Z2220,Z2220⟩,⟨Z3512,Z7585,Z3512,Z3512⟩⟩,⟨⟨Z663,Z4982,Z663,Z663⟩,⟨(R Z1496 u125 125),(R Z5684 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z7037,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3805,(R (R Z7790 u40 40) u104 104),Z3805,Z3805⟩⟩,⟨⟨(R u20 Z922 20),Z5262,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u65 Z1703 65),(R Z6110 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7241,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4208 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4232,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z971 20),Z5273,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1723,Z6146,Z1723,Z1723⟩,⟨Z2761,Z7255,Z2761,Z2761⟩⟩,⟨⟨Z285,Z4408,Z285,Z285⟩,⟨(R u7 Z1132 7),Z5429,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z6759 u40 40) u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R Z3120 u123 123) u128 128),(R Z7449 u80 80),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u76 Z467 76),Z4627,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1337,Z5575,Z1337,Z1337⟩,⟨(R Z2238 u123 123),Z6903,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3531,Z7598,Z3531,Z3531⟩⟩,⟨⟨Z686,Z4989,Z686,Z686⟩,⟨(R u126 Z1533 126),(R Z5702 u100 100),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 (R u115 Z2535 115) 121),Z7056,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3824,(R (R Z7809 u40 40) u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4264,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z987 20),Z5317,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1763,Z6354,Z1763,Z1763⟩,⟨(R u127 Z2859 127),(R Z7300 u80 80),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4448,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5451 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R (R Z6801 u40 40) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,Z7490,Z3317,Z3317⟩⟩,⟨⟨(R Z518 u12 12),Z4714,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1384,Z5604,Z1384,Z1384⟩,⟨(R u112 (R u76 Z2287 76) 112),(R Z6936 u80 80),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3595,Z7650,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z745 71),Z5027,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1581,Z5758,Z1581,Z1581⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R (R Z7077 u40 40) u80 80) u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4308,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1067,Z5343,Z1067,Z1067⟩,⟨Z1828,Z6562,Z1828,Z1828⟩,⟨(R (R Z2929 u104 104) u128 128),Z7332,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z334,(R Z4490 u100 100),Z334,Z334⟩,⟨Z1228,Z5497,Z1228,Z1228⟩,⟨(R u121 Z2125 121),Z6819,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3384,Z7512,Z3384,Z3384⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4938,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u20 Z1412 20),Z5629,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u126 Z2380 126),Z6964,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3679,(R (R Z7707 u40 40) u104 104),Z3679,Z3679⟩⟩,⟨⟨(R u65 Z849 65),Z5209,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1612,Z5825,Z1612,Z1612⟩,⟨(R u115 Z2652 115),Z7135,(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z4068⟩⟩,⟨⟨⟨Z194,Z4360,Z194,Z194⟩,⟨(R (R Z1102 u30 30) u54 54),Z5374,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1905,Z6717,Z1905,Z1905⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7399 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4555,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5528 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,(R (R Z6869 u40 40) u104 104),Z2180,Z2180⟩,⟨Z3452,(R (R Z7547 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z635,Z4963,Z635,Z635⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5666 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u112 Z2434 112),(R (R Z7011 u40 40) u104 104),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3741,(R (R Z7749 u40 40) u104 104),Z3741,Z3741⟩⟩,⟨⟨Z907,Z5241,Z907,Z907⟩,⟨Z1659,Z5990,Z1659,Z1659⟩,⟨(R u20 Z2684 20),(R (R (R Z7197 u40 40) u80 80) u104 104),(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4244,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z975 20),Z5282,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1732,Z6194,Z1732,Z1732⟩,⟨(R (R Z2769 u118 118) u125 125),Z7277,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z289,Z4415,Z289,Z289⟩,⟨(R u7 Z1141 7),Z5434,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z6767,Z1977,Z1977⟩,⟨(R u126 Z3209 126),(R (R (R Z7463 u40 40) u80 80) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4640,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1341,(R Z5587 u100 100),Z1341,Z1341⟩,⟨Z2245,Z6919,Z2245,Z2245⟩,⟨Z3564,(R (R Z7613 u40 40) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R Z702 u80 80),(R Z4994 u100 100),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 Z1541 126),Z5715,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z7060,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3835,(R (R Z7818 u40 40) u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4275,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z992 20),Z5323,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1770,Z6386,Z1770,Z1770⟩,⟨(R u115 Z2864 115),Z7307,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u71 Z321 71),Z4459,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5462,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6805,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3335,Z7495,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z529 76),Z4723,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1392 u123 123),Z5609,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z6941 u40 40) u80 80) u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3642,Z7669,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z751 71),Z5045,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1585,Z5776,Z1585,Z1585⟩,⟨(R Z2607 u118 118),(R (R Z7090 u40 40) u104 104),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3892⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1074,Z5349,Z1074,Z1074⟩,⟨Z1838,Z6614,Z1838,Z1838⟩,⟨(R u57 Z2941 57),(R (R Z7348 u40 40) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4504 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1233 u84 84),(R Z5509 u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2136,Z6829,Z2136,Z2136⟩,⟨Z3412,Z7516,Z3412,Z3412⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4943,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1424,Z5641,Z1424,Z1424⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6976,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3712,Z7717,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z856 65),Z5219,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1623,Z5835,Z1623,Z1623⟩,⟨(R (R u115 Z2661 115) u123 123),Z7154,(R (R u115 Z2661 115) u123 123),(R (R u115 Z2661 115) u123 123)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4371,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1107,Z5387,Z1107,Z1107⟩,⟨Z1921,Z6721,Z1921,Z1921⟩,⟨(R u57 Z3021 57),(R Z7416 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4579,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,Z5533,Z1288,Z1288⟩,⟨Z2188,(R (R Z6877 u40 40) u104 104),Z2188,Z2188⟩,⟨Z3458,Z7567,Z3458,Z3458⟩⟩,⟨⟨Z649,Z4973,Z649,Z649⟩,⟨Z1475,(R Z5672 u100 100),Z1475,Z1475⟩,⟨(R u127 Z2444 127),Z7021,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3776,(R (R Z7761 u40 40) u104 104),Z3776,Z3776⟩⟩,⟨⟨(R Z911 u84 84),(R Z5247 u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u65 Z1689 65),Z6038,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 Z2694 115),Z7205,(R u115 Z2694 115),(R u115 Z2694 115)⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4248,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z979 20),Z5301,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1755,Z6238,Z1755,Z1755⟩,⟨(R Z2848 u51 51),(R (R Z7286 u40 40) u104 104),(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨Z294,Z4427,Z294,Z294⟩,⟨(R u7 Z1148 7),Z5440,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),(R (R (R Z6788 u40 40) u80 80) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7473 u80 80),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),Z4679,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1363,(R Z5592 u100 100),Z1363,Z1363⟩,⟨Z2271,Z6923,Z2271,Z2271⟩,⟨Z3570,Z7634,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z710 7),(R Z5000 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1546 126),Z5730,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2551 121),Z7064,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3854,(R (R Z7826 u40 40) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4292,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1038,(R Z5328 u100 100),Z1038,Z1038⟩,⟨(R Z1790 u51 51),(R (R Z6430 u40 40) u104 104),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u127 (R u115 Z2869 115) 127),Z7312,(R u127 (R u115 Z2869 115) 127),(R u127 (R u115 Z2869 115) 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4463,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1197,Z5477,Z1197,Z1197⟩,⟨(R u57 Z2100 57),Z6811,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3353,Z7499,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z576 76),Z4924,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u20 Z1396 20),Z5615,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2334,Z6948,Z2334,Z2334⟩,⟨Z3653,Z7684,Z3653,Z3653⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z5193,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u127 Z1592 127),Z5786,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2612 u118 118),Z7119,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4331,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z5354 u100 100),Z1079,Z1079⟩,⟨Z1873,(R (R Z6674 u40 40) u104 104),Z1873,Z1873⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7361,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4508 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z5517,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6842,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3424,Z7521,Z3424,Z3424⟩⟩,⟨⟨Z615,Z4950,Z615,Z615⟩,⟨(R u76 Z1432 76),(R Z5653 u100 100),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u126 Z2394 126),Z6985,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3718,(R (R Z7725 u40 40) u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u20 Z875 20),Z5225,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1634,Z5869,Z1634,Z1634⟩,⟨Z2666,(R (R Z7166 u40 40) u104 104),Z2666,Z2666⟩,Z4086⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4383,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z5405,Z1114,Z1114⟩,⟨Z1931,(R Z6733 u80 80),Z1931,Z1931⟩,⟨(R u64 Z3078 64),(R Z7435 u80 80),(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z440,Z4583,Z440,Z440⟩,⟨(R Z1312 u58 58),Z5545,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2210,Z6888,Z2210,Z2210⟩,⟨Z3472,Z7581,Z3472,Z3472⟩⟩,⟨⟨Z653,(R Z4979 u100 100),Z653,Z653⟩,⟨Z1487,(R Z5678 u100 100),Z1487,Z1487⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R Z7029 u40 40) u104 104),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3783,Z7768,Z3783,Z3783⟩⟩,⟨⟨Z915,(R Z5254 u100 100),Z915,Z915⟩,⟨(R u65 Z1698 65),Z6062,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,Z7227,Z2735,Z2735⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4259,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z983 20),Z5313,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1759 u100 100),(R Z6310 u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2854,(R Z7295 u80 80),Z2854,Z2854⟩⟩,⟨⟨Z298,Z4436,Z298,Z298⟩,⟨(R u71 Z1163 71),(R Z5445 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z6796,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R (R Z7482 u40 40) u80 80) u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z493,Z4687,Z493,Z493⟩,⟨Z1375,Z5598,Z1375,Z1375⟩,⟨(R u76 Z2278 76),Z6928,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3589,Z7639,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),Z5017,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1555,Z5748,Z1555,Z1555⟩,⟨Z2576,(R Z7072 u80 80),Z2576,Z2576⟩,⟨Z3861,(R (R Z7843 u40 40) u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4303,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1054,Z5338,Z1054,Z1054⟩,⟨Z1821,(R (R Z6514 u40 40) u104 104),Z1821,Z1821⟩,⟨Z2911,Z7321,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z330 71),(R Z4474 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1217,Z5485,Z1217,Z1217⟩,⟨(R u121 Z2117 121),Z6815,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,Z7503,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z586 76),Z4933,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u20 Z1403 20),Z5622,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2345 u125 125),(R (R Z6954 u40 40) u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3671,Z7696,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z840 65),Z5199,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u127 Z1598 127),Z5805,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u115 Z2645 115),Z7126,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z4060⟩⟩,⟨⟨⟨Z141,Z4354,Z141,Z141⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5361 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1894,Z6694,Z1894,Z1894⟩,⟨(R u121 Z2961 121),(R (R Z7383 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4544,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z5522 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2167,Z6847,Z2167,Z2167⟩,⟨Z3441,Z7527,Z3441,Z3441⟩⟩,⟨⟨Z628,Z4955,Z628,Z628⟩,⟨(R Z1442 u84 84),(R Z5660 u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z6991,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3735,Z7732,Z3735,Z3735⟩⟩,⟨⟨Z883,Z5236,Z883,Z883⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5970 u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2680,Z7174,Z2680,Z2680⟩,Z4099⟩⟩,⟨⟨⟨Z267,Z4392,Z267,Z267⟩,⟨(R Z1125 u118 118),Z5415,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1957,Z6750,Z1957,Z1957⟩,⟨(R Z3095 u58 58),(R Z7440 u80 80),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z459,Z4612,Z459,Z459⟩,⟨Z1325,Z5556,Z1325,Z1325⟩,⟨Z2226,Z6894,Z2226,Z2226⟩,⟨Z3524,Z7586,Z3524,Z3524⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4983,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1497 u125 125),(R Z5685 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2507,Z7039,Z2507,Z2507⟩,⟨Z3806,Z7792,Z3806,Z3806⟩⟩,⟨⟨Z928,Z5264,Z928,Z928⟩,⟨(R u65 Z1704 65),Z6114,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7243 u40 40) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4239,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z972 20),Z5274,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1724,(R (R Z6150 u40 40) u104 104),Z1724,Z1724⟩,⟨Z2764,(R (R Z7260 u40 40) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z286,Z4411,Z286,Z286⟩,⟨(R u7 Z1135 7),(R Z5431 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6764 u80 80),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z3123 u128 128),(R Z7451 u80 80),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u76 Z469 76),Z4628,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1338,Z5581,Z1338,Z1338⟩,⟨(R Z2240 u123 123),Z6910,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3533,Z7599,Z3533,Z3533⟩⟩,⟨⟨(R Z699 u80 80),(R Z4991 u100 100),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1535 126),(R Z5703 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2538 121),Z7057,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3829,(R (R Z7810 u40 40) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z35,(R Z4266 u100 100),Z35,Z35⟩,⟨(R u20 Z988 20),Z5318,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R Z1764 u100 100),Z6362,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u127 Z2860 127),(R Z7301 u80 80),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4455,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5452 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2024 u104 104),Z6802,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3319,Z7491,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z520 76),Z4715,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1389 u123 123),Z5605,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2295,(R Z6937 u80 80),Z2295,Z2295⟩,⟨Z3596,Z7661,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),Z5033,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1582,Z5759,Z1582,Z1582⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7078 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4316,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,Z5344,Z1070,Z1070⟩,⟨Z1832,(R (R Z6582 u40 40) u104 104),Z1832,Z1832⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),Z7333,(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4498 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),Z5503,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2126 121),Z6820,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,Z7513,Z3385,Z3385⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4939,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1417 u12 12),Z5630,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R u126 Z2382 126),(R (R Z6966 u40 40) u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3707,Z7710,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z851 65),(R Z5210 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1614,Z5826,Z1614,Z1614⟩,⟨(R u115 Z2655 115),(R (R Z7147 u40 40) u104 104),(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4362,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,Z5379,Z1103,Z1103⟩,⟨Z1909,Z6718,Z1909,Z1909⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7403 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4559,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5529 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2183,(R (R Z6874 u40 40) u104 104),Z2183,Z2183⟩,⟨Z3454,(R (R Z7557 u40 40) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z644,Z4964,Z644,Z644⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5668 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7014,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3756,(R (R Z7754 u40 40) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z908,Z5243,Z908,Z908⟩,⟨(R u1 Z1663 1),Z5994,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u20 Z2685 20),(R Z7199 u80 80),(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4245,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z976 20),Z5283,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1743,Z6202,Z1743,Z1743⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7278 u40 40) u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z290,Z4416,Z290,Z290⟩,⟨(R u7 Z1143 7),Z5435,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R (R Z6774 u40 40) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7466 u80 80),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z478 76),Z4642,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1347,(R Z5588 u100 100),Z1347,Z1347⟩,⟨Z2250,Z6920,Z2250,Z2250⟩,⟨Z3566,(R (R Z7625 u40 40) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z703,(R Z4996 u100 100),Z703,Z703⟩,⟨(R u126 Z1542 126),Z5722,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z7061,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3837,(R (R Z7823 u40 40) u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4283,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z996 20),Z5324,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1787,Z6394,Z1787,Z1787⟩,⟨(R u127 Z2865 127),Z7308,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4460,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1183 20),Z5469,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2095 57),Z6806,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3337,(R (R Z7496 u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z545,Z4724,Z545,Z545⟩,⟨(R Z1393 u123 123),Z5611,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6942 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3645,Z7672,Z3645,Z3645⟩⟩,⟨⟨(R Z779 u12 12),Z5051,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 Z1586 127),Z5777,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2608 u118 118),(R (R Z7102 u40 40) u104 104),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4326,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1075,Z5350,Z1075,Z1075⟩,⟨Z1842,Z6626,Z1842,Z1842⟩,⟨(R u57 Z2945 57),Z7354,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4505 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1234 u84 84),Z5511,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2151,(R (R Z6834 u40 40) u104 104),Z2151,Z2151⟩,⟨Z3413,(R (R Z7517 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4944,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u76 Z1426 76),Z5647,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6980,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3713,(R (R Z7718 u40 40) u104 104),Z3713,Z3713⟩⟩,⟨⟨Z859,Z5220,Z859,Z859⟩,⟨(R u64 Z1625 64),Z5857,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R u115 Z2663 115) u123 123),Z7157,(R (R u115 Z2663 115) u123 123),(R (R u115 Z2663 115) u123 123)⟩,Z4080⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4372,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,Z5388,Z1108,Z1108⟩,⟨Z1922,Z6723,Z1922,Z1922⟩,⟨(R u57 Z3022 57),(R (R (R Z7418 u40 40) u80 80) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4580,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1302,Z5539,Z1302,Z1302⟩,⟨Z2189,Z6879,Z2189,Z2189⟩,⟨Z3469,Z7569,Z3469,Z3469⟩⟩,⟨⟨Z650,Z4975,Z650,Z650⟩,⟨Z1476,(R Z5674 u100 100),Z1476,Z1476⟩,⟨(R u127 Z2446 127),(R (R Z7022 u40 40) u104 104),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3778,(R (R Z7762 u40 40) u104 104),Z3778,Z3778⟩⟩,⟨⟨(R Z912 u84 84),(R Z5248 u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u65 Z1692 65),(R Z6042 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u115 Z2697 115),(R (R Z7210 u40 40) u104 104),(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4254,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z980 20),Z5307,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1756,Z6262,Z1756,Z1756⟩,⟨(R (R Z2850 u51 51) u63 63),Z7288,(R (R Z2850 u51 51) u63 63),(R (R Z2850 u51 51) u63 63)⟩⟩,⟨⟨Z295,Z4428,Z295,Z295⟩,⟨(R u7 Z1149 7),Z5441,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),Z6793,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R (R Z7479 u40 40) u80 80) u104 104),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z482 76),Z4680,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1364,(R Z5594 u100 100),Z1364,Z1364⟩,⟨(R u76 Z2272 76),Z6924,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3572,Z7636,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z713 7),Z5008,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1547,Z5740,Z1547,Z1547⟩,⟨Z2560,(R Z7068 u80 80),Z2560,Z2560⟩,⟨Z3858,Z7829,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4298,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1041,Z5330,Z1041,Z1041⟩,⟨(R Z1791 u51 51),Z6442,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2878,Z7313,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z327 71),Z4464,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1200 20),Z5478,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2102 57),Z6812,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3355,Z7500,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z580 76),Z4926,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1398,Z5617,Z1398,Z1398⟩,⟨Z2336,Z6949,Z2336,Z2336⟩,⟨Z3656,Z7691,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z814 1),Z5194,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1594 127),Z5793,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u115 Z2640 115),Z7121,(R u115 Z2640 115),(R u115 Z2640 115)⟩,Z4055⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4339,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z5355 u100 100),Z1082,Z1082⟩,⟨Z1876,(R (R Z6678 u40 40) u104 104),Z1876,Z1876⟩,⟨(R u121 Z2951 121),(R (R Z7372 u40 40) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4524,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u57 Z1248 57),Z5518,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6843 u40 40) u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3425,Z7523,Z3425,Z3425⟩⟩,⟨⟨Z620,Z4952,Z620,Z620⟩,⟨Z1433,(R Z5655 u100 100),Z1433,Z1433⟩,⟨Z2401,(R (R Z6987 u40 40) u104 104),Z2401,Z2401⟩,⟨Z3719,(R (R Z7726 u40 40) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u20 Z877 20),Z5232,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1637,Z5954,Z1637,Z1637⟩,⟨Z2677,Z7168,Z2677,Z2677⟩,Z4088⟩⟩,⟨⟨⟨Z247,Z4384,Z247,Z247⟩,⟨Z1116,Z5406,Z1116,Z1116⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z6743 u40 40) u104 104),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u64 Z3088 64),(R Z7436 u80 80),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z446,Z4584,Z446,Z446⟩,⟨(R (R Z1313 u30 30) u58 58),Z5548,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2212,Z6889,Z2212,Z2212⟩,⟨Z3509,(R (R Z7583 u40 40) u104 104),Z3509,Z3509⟩⟩,⟨⟨Z654,Z4980,Z654,Z654⟩,⟨Z1490,(R Z5681 u100 100),Z1490,Z1490⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R Z7030 u40 40) u104 104),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3801,(R (R Z7777 u40 40) u104 104),Z3801,Z3801⟩⟩,⟨⟨(R Z916 u84 84),(R Z5255 u100 100),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u65 Z1700 65),(R (R Z6082 u40 40) u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7231,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4260,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z984 20),Z5314,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1760 u100 100),(R Z6318 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2855,(R Z7297 u80 80),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z312 7),Z4439,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),(R Z5446 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z6797,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7484 u80 80),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z512,Z4688,Z512,Z512⟩,⟨Z1378,Z5599,Z1378,Z1378⟩,⟨(R u112 Z2280 112),(R Z6932 u80 80),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3591,Z7641,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),Z5018,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1556,Z5750,Z1556,Z1556⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7073 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3862,(R (R Z7844 u40 40) u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4304,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1056,(R Z5340 u100 100),Z1056,Z1056⟩,⟨Z1822,Z6526,Z1822,Z1822⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),Z7323,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4478 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,Z5486,Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z6816,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3376,Z7504,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z587 76),Z4934,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u20 Z1405 20),Z5623,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2346 u125 125),Z6957,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3672,(R (R Z7700 u40 40) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z843 65),Z5200,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1600,Z5811,Z1600,Z1600⟩,⟨(R u115 Z2646 115),Z7127,(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z4062⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4356,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1099 u54 54),Z5370,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1898,Z6713,Z1898,Z1898⟩,⟨(R u121 Z2962 121),Z7386,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4545,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1271 121),(R Z5523 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,(R (R Z6851 u40 40) u104 104),Z2171,Z2171⟩,⟨Z3443,Z7529,Z3443,Z3443⟩⟩,⟨⟨Z629,Z4956,Z629,Z629⟩,⟨Z1447,(R Z5661 u100 100),Z1447,Z1447⟩,⟨(R u112 Z2431 112),Z6995,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3737,Z7737,Z3737,Z3737⟩⟩,⟨⟨Z895,Z5237,Z895,Z895⟩,⟨(R (R Z1656 u80 80) u128 128),Z5974,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u20 Z2681 20),Z7175,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z4108⟩⟩,⟨⟨⟨Z268,Z4399,Z268,Z268⟩,⟨(R Z1126 u118 118),Z5421,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1968,Z6751,Z1968,Z1968⟩,⟨Z3117,(R Z7442 u80 80),Z3117,Z3117⟩⟩,⟨⟨Z460,Z4614,Z460,Z460⟩,⟨Z1328,Z5557,Z1328,Z1328⟩,⟨Z2228,(R (R Z6896 u40 40) u104 104),Z2228,Z2228⟩,⟨Z3527,(R (R Z7592 u40 40) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4985,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1498 u125 125),(R Z5694 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2512 57),(R (R Z7048 u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3808,(R (R Z7798 u40 40) u104 104),Z3808,Z3808⟩⟩,⟨⟨(R u115 Z958 115),Z5265,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1706,Z6122,Z1706,Z1706⟩,⟨(R Z2745 u61 61),Z7246,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4240,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z973 20),Z5275,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1726,Z6162,Z1726,Z1726⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7267 u40 40) u104 104),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z287,Z4412,Z287,Z287⟩,⟨(R u7 Z1137 7),Z5432,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u118 118),Z6765,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3205 126),(R (R (R Z7456 u40 40) u80 80) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4636,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1339,Z5582,Z1339,Z1339⟩,⟨Z2242,(R (R Z6912 u40 40) u104 104),Z2242,Z2242⟩,⟨Z3534,Z7606,Z3534,Z3534⟩⟩,⟨⟨(R Z700 u80 80),(R Z4992 u100 100),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1536 126),(R Z5705 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2541 121),Z7058,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3830,(R (R Z7811 u40 40) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4271,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z989 20),Z5319,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1765,Z6370,Z1765,Z1765⟩,⟨(R u127 (R u115 Z2862 115) 127),(R (R (R Z7302 u40 40) u80 80) u104 104),(R u127 (R u115 Z2862 115) 127),(R u127 (R u115 Z2862 115) 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4456,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z5460,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z6803,Z2083,Z2083⟩,⟨Z3321,Z7492,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z522 76),Z4716,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1390 u123 123),Z5606,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2310,(R Z6938 u80 80),Z2310,Z2310⟩,⟨Z3613,(R (R Z7662 u40 40) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),Z5034,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1583 127),Z5765,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2596,Z7082,Z2596,Z2596⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4318,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1072,Z5346,Z1072,Z1072⟩,⟨Z1833,Z6602,Z1833,Z1833⟩,⟨(R u57 Z2939 57),(R (R Z7338 u40 40) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4500 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1230 u84 84),Z5504,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2128 121),(R (R Z6824 u40 40) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,Z7514,Z3386,Z3386⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4940 u100 100),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1421,Z5639,Z1421,Z1421⟩,⟨(R u126 Z2384 126),Z6971,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3708,(R (R Z7713 u40 40) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z853 65),Z5212,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u64 Z1615 64),Z5832,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u115 Z2658 115),Z7150,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z4072⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4363,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1104,Z5380,Z1104,Z1104⟩,⟨Z1919,Z6719,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7406 u40 40) u80 80) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4567,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5530 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2185,(R (R Z6875 u40 40) u104 104),Z2185,Z2185⟩,⟨Z3455,(R (R Z7559 u40 40) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z646,Z4966,Z646,Z646⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5669 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R (R Z7017 u40 40) u104 104),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3763,Z7757,Z3763,Z3763⟩⟩,⟨⟨Z909,Z5244,Z909,Z909⟩,⟨(R u1 Z1666 1),(R (R Z6010 u40 40) u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u20 Z2686 20),Z7203,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4246,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z977 20),Z5290,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1744,(R (R Z6214 u40 40) u104 104),Z1744,Z1744⟩,⟨(R Z2771 u125 125),(R (R Z7283 u40 40) u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z291,(R Z4422 u100 100),Z291,Z291⟩,⟨(R u7 Z1145 7),Z5437,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),(R Z6780 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z3257 127),(R (R (R Z7469 u40 40) u80 80) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z479 76),Z4643,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1349,(R Z5589 u100 100),Z1349,Z1349⟩,⟨Z2256,Z6921,Z2256,Z2256⟩,⟨Z3568,Z7630,Z3568,Z3568⟩⟩,⟨⟨(R Z704 u80 80),(R Z4998 u100 100),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u126 Z1544 126),Z5723,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z7062,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3840,(R (R Z7824 u40 40) u104 104),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4284,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5325,Z1023,Z1023⟩,⟨(R Z1788 u51 51),Z6406,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u127 Z2866 127),Z7309,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4461,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1193 20),Z5470,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2097 57),Z6807,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3341,Z7497,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z574 76),Z4921,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1394,Z5613,Z1394,Z1394⟩,⟨(R (R Z2320 u46 46) u61 61),Z6946,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3647,(R (R Z7673 u40 40) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5052,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u127 Z1588 127),Z5783,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2610,Z7107,Z2610,Z2610⟩,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4328,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z5352 u100 100),Z1076,Z1076⟩,⟨(R Z1844 u40 40),(R (R Z6634 u40 40) u104 104),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z2946 57),Z7356,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4506 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,Z5512,Z1235,Z1235⟩,⟨(R (R Z2157 u46 46) u58 58),Z6835,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3415,Z7518,Z3415,Z3415⟩⟩,⟨⟨Z599,Z4946,Z599,Z599⟩,⟨Z1427,Z5648,Z1427,Z1427⟩,⟨(R u126 Z2391 126),Z6981,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3715,Z7721,Z3715,Z3715⟩⟩,⟨⟨Z864,Z5222,Z864,Z864⟩,⟨(R u64 Z1626 64),Z5858,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R u115 Z2664 115) u123 123),(R (R Z7163 u40 40) u104 104),(R (R u115 Z2664 115) u123 123),(R (R u115 Z2664 115) u123 123)⟩,Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4376 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1110,Z5394,Z1110,Z1110⟩,⟨Z1923,(R (R Z6726 u40 40) u104 104),Z1923,Z1923⟩,⟨(R u57 Z3034 57),(R Z7423 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4581,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5540,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2198,Z6881,Z2198,Z2198⟩,⟨Z3470,(R (R Z7573 u40 40) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z651,Z4976,Z651,Z651⟩,⟨Z1484,(R Z5676 u100 100),Z1484,Z1484⟩,⟨(R u112 Z2481 112),Z7023,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3780,Z7765,Z3780,Z3780⟩⟩,⟨⟨(R Z913 u84 84),(R Z5249 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1694 65),Z6046,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2718 u84 84) u100 100),Z7218,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4255,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z981 20),Z5308,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1757,(R (R Z6274 u40 40) u104 104),Z1757,Z1757⟩,⟨(R u115 Z2852 115),(R Z7293 u80 80),(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨Z296,Z4431,Z296,Z296⟩,⟨(R u71 Z1158 71),(R Z5443 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z6794,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R (R Z7480 u40 40) u80 80) u104 104),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z486,Z4683,Z486,Z486⟩,⟨Z1369,(R Z5595 u100 100),Z1369,Z1369⟩,⟨(R u112 Z2274 112),Z6925,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3575,Z7637,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z716 7),Z5009,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,Z5741,Z1553,Z1553⟩,⟨Z2563,(R Z7069 u80 80),Z2563,Z2563⟩,⟨Z3859,(R (R Z7834 u40 40) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4300,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,Z5331,Z1044,Z1044⟩,⟨(R Z1813 u100 100),(R (R Z6474 u40 40) u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u64 Z2887 64),Z7318,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4470 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,Z5479,Z1210,Z1210⟩,⟨(R u121 Z2112 121),(R (R Z6813 u40 40) u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3372,Z7501,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z581 76),Z4927,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u20 Z1399 20),Z5619,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2342 u125 125),Z6950,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3665,Z7693,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z817 1),Z5195,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1595 127),Z5794,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u115 Z2642 115),(R (R Z7123 u40 40) u104 104),(R u115 Z2642 115),(R u115 Z2642 115)⟩,Z4056⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4340,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R Z5357 u100 100),Z1088,Z1088⟩,⟨Z1879,(R (R Z6682 u40 40) u104 104),Z1879,Z1879⟩,⟨(R u121 Z2952 121),(R (R Z7378 u40 40) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4531,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5519,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2164,Z6844,Z2164,Z2164⟩,⟨Z3427,Z7525,Z3427,Z3427⟩⟩,⟨⟨Z621,Z4953,Z621,Z621⟩,⟨(R u76 Z1436 76),(R Z5657 u100 100),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u112 Z2428 112),Z6988,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3722,Z7729,Z3722,Z3722⟩⟩,⟨⟨(R u20 Z879 20),Z5233,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1643,Z5958,Z1643,Z1643⟩,⟨Z2678,Z7169,Z2678,Z2678⟩,Z4091⟩⟩,⟨⟨⟨Z262,Z4388,Z262,Z262⟩,⟨Z1119,Z5412,Z1119,Z1119⟩,⟨(R (R Z1949 u46 46) u54 54),Z6748,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 Z3089 64),(R Z7437 u80 80),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z450,Z4599,Z450,Z450⟩,⟨(R (R Z1314 u30 30) u58 58),Z5549,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2217,Z6891,Z2217,Z2217⟩,⟨Z3510,Z7584,Z3510,Z3510⟩⟩,⟨⟨Z657,Z4981,Z657,Z657⟩,⟨(R Z1495 u125 125),(R Z5683 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),Z7032,(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3803,Z7778,Z3803,Z3803⟩⟩,⟨⟨Z917,(R Z5256 u100 100),Z917,Z917⟩,⟨(R u65 Z1701 65),Z6106,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7237,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4262,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z985 20),(R Z5315 u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1761 u100 100),(R (R (R Z6330 u40 40) u80 80) u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u127 (R u115 Z2856 115) 127),(R Z7298 u80 80),(R u127 (R u115 Z2856 115) 127),(R u127 (R u115 Z2856 115) 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4440,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z5448 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z6799,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7485 u80 80),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4712,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1379,Z5600,Z1379,Z1379⟩,⟨(R u112 (R u76 Z2281 76) 112),(R Z6933 u80 80),(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3593,Z7646,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),Z5019,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1559,Z5755,Z1559,Z1559⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7074 u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3863,(R (R Z7845 u40 40) u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4306,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,Z5341,Z1058,Z1058⟩,⟨Z1826,Z6538,Z1826,Z1826⟩,⟨(R (R Z2926 u118 118) u128 128),Z7325,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4480 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1223,Z5495,Z1223,Z1223⟩,⟨(R u121 Z2121 121),Z6817,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3378,(R (R Z7507 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z588 76),Z4935,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1407,Z5626,Z1407,Z1407⟩,⟨(R Z2347 u125 125),Z6962,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3675,Z7701,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z845 65),Z5205,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1606,Z5812,Z1606,Z1606⟩,⟨(R u115 Z2649 115),Z7131,(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z4063⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4358,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5371,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1900,Z6715,Z1900,Z1900⟩,⟨(R u121 Z2963 121),(R (R Z7388 u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4547,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R Z5524 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2173,(R (R Z6858 u40 40) u104 104),Z2173,Z2173⟩,⟨Z3445,Z7530,Z3445,Z3445⟩⟩,⟨⟨Z631,Z4957,Z631,Z631⟩,⟨Z1461,(R Z5663 u100 100),Z1461,Z1461⟩,⟨(R u112 Z2432 112),(R (R Z6996 u40 40) u104 104),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3738,(R (R Z7743 u40 40) u104 104),Z3738,Z3738⟩⟩,⟨⟨Z897,Z5238,Z897,Z897⟩,⟨(R (R Z1657 u80 80) u128 128),Z5978,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u20 Z2682 20),(R (R Z7183 u40 40) u104 104),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z4111⟩⟩,⟨⟨⟨Z269,Z4400,Z269,Z269⟩,⟨(R Z1127 u118 118),Z5427,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6752,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z3118 u123 123) u128 128),(R Z7443 u80 80),(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),Z4615,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1331,Z5564,Z1331,Z1331⟩,⟨Z2233,Z6897,Z2233,Z2233⟩,⟨Z3528,Z7593,Z3528,Z3528⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4987,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),(R Z5695 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2515 57),Z7054,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3809,(R (R Z7803 u40 40) u104 104),Z3809,Z3809⟩⟩,⟨⟨(R u115 Z961 115),Z5266,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1712,Z6130,Z1712,Z1712⟩,⟨Z2757,Z7247,Z2757,Z2757⟩,Z4220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32393 ok32393)
