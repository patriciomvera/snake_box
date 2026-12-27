import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s26366 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 9328656424) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 9371783757939645825076) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502125765) (lf 9150666042126304673878) (lf 119310502125765) (lf 119310502125765)) (node (lf 1071986469458493610) (lf 891800694129475616) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7527046286980976582794) (lf 1116978477548240924) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 9150485880549023481910) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 738667311682322444) (lf 16040714443) (lf 16040714443)) (node (lf 2089191) (lf 7305766428382346068006) (lf 2089191) (lf 2089191))) (node (node (lf 5838921751) (lf 9150638988642703196188) (lf 5838921751) (lf 5838921751)) (node (lf 855785096552431766) (lf 1144024264971190336) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 53332287348809) (lf 7969849205141493235732) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277083) (lf 8191246185913173721150) (lf 3277083) (lf 3277083))) (node (node (lf 121506572181645) (lf 1080989262411497512) (lf 121506572181645) (lf 121506572181645)) (node (lf 1144019321196298414) (lf 9150611991234194735176) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1144036915261587614) (lf 891795196571336726) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3391829))) (node (node (node (lf 1335435) (lf 900819990360948790) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 954862083492184116) (lf 7046832169) (lf 7046832169)) (node (lf 129206509461699) (lf 1117018059967332448) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826572574827) (lf 7010528450110397169700) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695919) (lf 9150395794262824747036) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 8855419040162426601526) (lf 16040583343) (lf 16040583343)) (node (lf 132505178546321) (lf 828739304229896204) (lf 132505178546321) (lf 132505178546321)) (node (lf 15839494332) (lf 7305703380186586021930) (lf 15839494332) (lf 15839494332))) (node (node (lf 466965) (lf 1116991671687872552) (lf 466965) (lf 466965)) (node (lf 8120639541) (lf 1144030862041055296) (lf 8120639541) (lf 8120639541)) (node (lf 136903762043093) (lf 8191048005539336503318) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260721) (lf 909834883848290372) (lf 3260721) (lf 3260721))) (node (node (lf 10805829783) (lf 6863008545114027376684) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 9371927886321861476428) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603338648727339044) (lf 7010510430214329516058) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3277151))) (node (node (node (lf 11074183301) (lf 131948912050187) (lf 11074183301) (lf 11074183301)) (node (lf 129205167055019) (lf 1080962874132398132) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724082885) (lf 9150639029324633423974) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192058031) (lf 8191183121224739258404) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879587985) (lf 1026906483658850332) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 963872580610555962) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121510599237781) (lf 7010456383720266088468) (lf 121510599237781) (lf 121510599237781)) (node (lf 991329) (lf 7969885249331675054128) (lf 991329) (lf 991329))) (node (node (lf 102814874558611) (lf 119852807749672) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629418) (lf 1035953265466703936) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060556427466) (lf 6789140491931134230550) (lf 122060556427466) (lf 122060556427466)) (node (lf 3506491) (lf 1071965570348154950) (lf 3506491) (lf 3506491))) (node (node (lf 6510092321) (lf 1080958476085624876) (lf 6510092321) (lf 6510092321)) (node (lf 125907840311429) (lf 1026937269984690260) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 6789140497428692369440) (lf 16040911047) (lf 16040911047)) (lf 3359083))) (node (node (node (lf 1663115) (lf 125351037239307) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 8412553067204515938358) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 7969669056758351577100) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107185) (lf 7010528451209908797478) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516339626131) (lf 963856088607408156) (lf 99516339626131) (lf 99516339626131)) (node (lf 103366442524820) (lf 1053944574500405306) (lf 103366442524820) (lf 103366442524820)) (node (lf 12617996333166656897094) (lf 6494001592850987663380) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3195149) (lf 7969885253729721565240) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 1026932871938015272) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058205) (lf 7896161336625625464904) (lf 12685058205) (lf 12685058205)) (node (lf 69825498701911) (lf 7010591492808599076886) (lf 69825498701911) (lf 69825498701911)) (lf 3342663)) (node (node (lf 55528894308389) (lf 1144008871808598060) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 8855419057754612645974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738601) (lf 7674674284960909033504) (lf 66527500738601) (lf 66527500738601)) (lf 3408249)))) (node (node (node (node (lf 548899) (lf 119855827861544) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 1026919677798383668) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114362699792580) (lf 1117012562409160794) (lf 114362699792580) (lf 114362699792580)) (node (lf 15906726117) (lf 8191327234213792120864) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187975) (lf 7822194192156302082076) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 9150503894947532996662) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 6789167508031340363788) (lf 1712209) (lf 1712209)) (node (lf 1892535) (lf 855775195645329446) (lf 1892535) (lf 1892535))) (node (node (lf 819742003734659206) (lf 94562295316520) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825655861) (lf 1035940071326974016) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 8191237155624174780436) (lf 5973401673) (lf 5973401673)) (node (lf 3522845) (lf 909831585313407038) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615939724) (lf 1117019159478976552) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738356162593) (lf 9150620998433449492552) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338129) (lf 972859989864153110) (lf 6510338129) (lf 6510338129)) (lf 3539285))) (node (node (node (lf 1597603) (lf 900822189384204346) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 9150539922645040398388) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 1144040757645852768) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438324327) (lf 6789194542823244169252) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731789) (lf 7822239228152575868956) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446959) (lf 1080963973644025910) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080978823360118928) (lf 8191327223218675843084) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523604031) (lf 828755796904312874) (lf 8523604031) (lf 8523604031))) (node (node (lf 5973155873) (lf 954863182198259752) (lf 5973155873) (lf 5973155873)) (node (lf 8120639529) (lf 1080981565829988416) (lf 8120639529) (lf 8120639529)) (node (lf 119311374647496) (lf 6789122477532624715798) (lf 119311374647496) (lf 119311374647496)) (node (lf 3473717) (lf 972885278631592004) (lf 3473717) (lf 3473717))) (node (node (lf 12819095707) (lf 9371765739143089799212) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 1144026463994642508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15839568036) (lf 7010591495007622332442) (lf 15839568036) (lf 15839568036)) (lf 3375461))) (node (node (node (lf 1368199) (lf 139647037456448) (lf 1368199) (lf 1368199)) (node (lf 8633913991695816810634) (lf 9150611980239078457396) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130305886871749) (lf 9372063010803357253738) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485263) (lf 8781505953182282924068) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1204243) (lf 1144000075715313692) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 1053944574500143162) (lf 3959857203) (lf 3959857203)) (node (lf 120960776315028) (lf 6493974571253223391252) (lf 120960776315028) (lf 120960776315028)) (node (lf 794689) (lf 7231979461982978293816) (lf 794689) (lf 794689))) (node (node (lf 120407194820755) (lf 131948912050216) (lf 120407194820755) (lf 120407194820755)) (node (lf 105016045559963) (lf 1144039658134208576) (lf 105016045559963) (lf 105016045559963)) (node (lf 122060489179290) (lf 738672809240461334) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309887) (lf 999913473465630800) (lf 3309887) (lf 3309887))) (node (node (lf 10805821596) (lf 9371846803936382615596) (lf 10805821596) (lf 10805821596)) (node (lf 8412670170696942895236) (lf 1117009263874277460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 6789149504627947126816) (lf 57731273498697) (lf 57731273498697)) (lf 3539307))) (node (node (node (lf 42334217805837) (lf 136347495694347) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460059277) (lf 918834384642506806) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 7010456379322219577356) (lf 7449747535) (lf 7449747535)) (node (lf 132507124990128) (lf 7010555472807673069606) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117108525670533) (lf 1026906483659112476) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 9371972912422530613306) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 765693307493105684) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 7969903268128231079992) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397525) (lf 1026937269984591912) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244535) (lf 8043744296414825070664) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364418639) (lf 8191183113528157863958) (lf 69825364418639) (lf 69825364418639)) (lf 3342667)) (node (node (lf 125906229436579) (lf 9150620983040286703660) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 1053959967663194198) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205487591464) (lf 8781478929385495396384) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 139647305891880) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 1144013269854847028) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 9150621008329054142554) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 1071944679627227168) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302667) (lf 9371720694350722990108) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 8486457137089800208438) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 765688909446594572) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121032793) (lf 8191246172719034187814) (lf 8121032793) (lf 8121032793))) (node (node (lf 7896026205551422750854) (lf 1035922479140667432) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524816023607) (lf 963886874261880896) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288981) (lf 909808495569223700) (lf 6510288981) (lf 6510288981)) (node (lf 3195179) (lf 972881980096708670) (lf 3195179) (lf 3195179))) (node (node (lf 6375612447) (lf 1144046255204073512) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 9371999941716876279880) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 6125039693076896153626) (lf 53332287299617) (lf 53332287299617)) (lf 3490135))) (node (node (node (lf 303109) (lf 1144016569262653498) (lf 303109) (lf 303109)) (node (lf 90068884478223274941366282) (lf 9150548929844295155764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 1144046255204073568) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332567638062) (lf 7969786163542802956324) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 401425) (lf 9371765730346996776988) (lf 401425) (lf 401425)) (node (lf 62126769446953) (lf 9371972910223507357750) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107603027) (lf 6789077440436839301140) (lf 6107603027) (lf 6107603027)) (node (lf 17114587327) (lf 7305739412282139934768) (lf 17114587327) (lf 17114587327))) (node (node (lf 50031738724379) (lf 1116992771199516712) (lf 50031738724379) (lf 50031738724379)) (node (lf 136351858475188) (lf 1117012562409111616) (lf 136351858475188) (lf 136351858475188)) (node (lf 1794139) (lf 7674566193072293806102) (lf 1794139) (lf 1794139)) (node (lf 3408183) (lf 7969930297422576746566) (lf 3408183) (lf 3408183))) (node (node (lf 14966841503) (lf 900814488306450476) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 9150639015030982262860) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 8191210137324945391642) (lf 1892455) (lf 1892455)) (lf 3506533))) (node (node (node (lf 1138699) (lf 963880280748900424) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 9150639001836842729524) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 6789068428839538032652) (lf 121510062301381) (lf 121510062301381)) (node (lf 9372026984762365821102) (lf 882795693897973796) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10403094675) (lf 9150503880653881835548) (lf 10403094675) (lf 10403094675)) (node (lf 1387139475112869908) (lf 9371846811632964010042) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1761367) (lf 7674566191972782178324) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 8191210153817619808312) (lf 3514795) (lf 3514795))) (node (node (lf 8043492070650799079562) (lf 954873077803057192) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466222637210) (lf 1144040757645852736) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832804045) (lf 7305658333195195957270) (lf 14832804045) (lf 14832804045)) (node (lf 3195205) (lf 1071978764487688286) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 954857685445673004) (lf 1335331) (lf 1335331)) (node (lf 12027664488512367419458) (lf 8634112170965712289876) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 62129454243881) (lf 6789194540624220913696) (lf 62129454243881) (lf 62129454243881)) (lf 3359091))) (node (node (node (lf 95118293082253) (lf 1144040758250029158) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 1026920777310011446) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731143) (lf 6789122472035066576908) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 7231952430489609371686) (lf 811091) (lf 811091))) (node (node (lf 954848892909928580) (lf 1116978477548699676) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 9150666026733141884986) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038151) (lf 7010591491709087449108) (lf 14967038151) (lf 14967038151)) (node (lf 3293455) (lf 936849884542795832) (lf 3293455) (lf 3293455))) (node (node (lf 121506572230805) (lf 1117010363385823272) (lf 121506572230805) (lf 121506572230805)) (node (lf 96111964126363120197550110) (lf 981894676372734024) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202699612375) (lf 7969849206241004863510) (lf 140202699612375) (lf 140202699612375)) (lf 3490125)) (node (node (lf 125906229436549) (lf 9150666019036560490540) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874309) (lf 9150611998930776129622) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630363545429098570) (lf 8191210140623480274976) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 810733698323546123)))) (node (node (node (node (lf 1204359) (lf 1053941275965161483) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 918833286473154612) (lf 3288670245) (lf 3288670245)) (node (lf 99740291233317385788735498) (lf 9372063002007264231514) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 7969741127546529169444) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 810733701276532764) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 963870382258569270) (lf 12819226795) (lf 12819226795)) (node (lf 132505178595533) (lf 7969786150348663422988) (lf 132505178595533) (lf 132505178595533)) (node (lf 16711876792) (lf 8781650069469870669862) (lf 16711876792) (lf 16711876792))) (node (node (lf 466967) (lf 819754091852234792) (lf 466967) (lf 466967)) (node (lf 35737953542185) (lf 1035944469373550656) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288969) (lf 999880488116797460) (lf 6510288969) (lf 6510288969)) (node (lf 3522861) (lf 7674737355146901635140) (lf 3522861) (lf 3522861))) (node (node (lf 4228112407) (lf 810742497369554988) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 8855401037858544992332) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 7969714100451206758426) (lf 1876069) (lf 1876069)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 119856096297024) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 9371927873127721943092) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104516) (lf 9371981942711529554020) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192090831) (lf 7231952429390097743908) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436219409) (lf 918820090991345692) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 9372062982216054931510) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531272257522515988) (lf 7969669061156398088212) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1040497) (lf 8781478938181588418608) (lf 1040497) (lf 1040497))) (node (node (lf 85232590957989897410068490) (lf 1116994970222805032) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576115755) (lf 128649974775872) (lf 34638576115755) (lf 34638576115755)) (node (lf 1558295504352788506) (lf 8781370837496880168982) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359035) (lf 972886378143219782) (lf 3359035) (lf 3359035))) (node (node (lf 4362346525) (lf 94564442964012) (lf 4362346525) (lf 4362346525)) (node (lf 125907840344261) (lf 8855401042256591503444) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 891797395594592282) (lf 61029808136231) (lf 61029808136231)) (lf 3424615))) (node (node (node (lf 614411) (lf 1053958868151468043) (lf 614411) (lf 614411)) (node (lf 1351106279510458404) (lf 7527109351664846848054) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886822541) (lf 5903633720499123699724) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913489) (lf 8191264186018032074788) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3557007381) (lf 8634031075386093895708) (lf 3557007381) (lf 3557007381)) (node (lf 103916265447573) (lf 9371900854828492554298) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 7010501419716539875348) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 7674728341350577111096) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 1080973869248479272) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 1117024657037197376) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 6494019608349008805910) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 11476983971) (lf 9150566939844758159404) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 8855491114249139077204) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642341) (lf 8781442900588476366880) (lf 66528037642341) (lf 66528037642341)) (lf 3506547))) (node (node (node (lf 112711552966797) (lf 85766202261532) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 1116992771199598646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966989007) (lf 6789140486433576091660) (lf 14966989007) (lf 14966989007)) (node (lf 2089209) (lf 7969822193439333613606) (lf 2089209) (lf 2089209))) (node (node (lf 954862087519248516) (lf 9371972895929856196636) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015777091735) (lf 109957605818432) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 7674674278363839266836) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490073) (lf 999900279326097464) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682645) (lf 131948912312360) (lf 121506840682645) (lf 121506840682645)) (node (lf 140200551866551) (lf 1053952271081799752) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144036915530088654) (lf 882787997316579350) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3244369)) (node (node (lf 1026919682161262724) (lf 819754094670823476) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973352521) (lf 9150621006130030886998) (lf 5973352521) (lf 5973352521)) (node (lf 13355938164155175485482) (lf 882793494874718240) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 100064618266664))))) (node (node (node (node (node (lf 548875) (lf 109960223064104) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 918833285130879028) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311039013063) (lf 9372026971011221946454) (lf 119311039013063) (lf 119311039013063)) (node (lf 129758144315562) (lf 909815092638990368) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 7527046286980775231620) (lf 1144000075715117084) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 9371846809433940754486) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 6494001588452941152268) (lf 14966972615) (lf 14966972615)) (node (lf 2089175) (lf 7453340380972290916390) (lf 2089175) (lf 2089175))) (node (node (lf 10256777044239291965458) (lf 9371999917527620468764) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1515577) (lf 954875276826345536) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 8191210134026410508308) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326235) (lf 891817186803892286) (lf 3326235) (lf 3326235))) (node (node (lf 6936696433977169445004) (lf 1117018059967332392) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1144019321196298398) (lf 9371972920119112007752) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9371950412022486253726) (lf 8781541974282720559126) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3424597))) (node (node (node (lf 1597579) (lf 981884783653765174) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 8412670159695316156468) (lf 7046897705) (lf 7046897705)) (node (lf 129207314768067) (lf 1144039658134208608) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574823) (lf 7305676355290286866468) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7600842271574581133446) (lf 9371756723147742019612) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8781505959783715651750) (lf 9150566945342316298294) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080978823360118984) (lf 7969849200743446724620) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2089087) (lf 7969786166841337839658) (lf 2089087) (lf 2089087))) (node (node (lf 729109) (lf 1144013269854748712) (lf 729109) (lf 729109)) (node (lf 4362543145) (lf 117654187327552) (lf 4362543145) (lf 4362543145)) (node (lf 136903762043081) (lf 6051252714582900473878) (lf 136903762043081) (lf 136903762043081)) (node (lf 3375413) (lf 7969930296323065118788) (lf 3375413) (lf 3375413))) (node (node (lf 12819112095) (lf 819749694476828716) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 1035940071327137868) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603336999258325028) (lf 7305658335394219212826) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 136348502523968) (lf 13221666949) (lf 13221666949)) (node (lf 129205167022243) (lf 1116991671688233012) (lf 129205167022243) (lf 129205167022243)) (node (lf 121510062301387) (lf 9150666050922397696102) (lf 121510062301387) (lf 121510062301387)) (node (lf 140203907735759) (lf 828752498369429540) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14027071633) (lf 1035913683047809052) (lf 14027071633) (lf 14027071633)) (node (lf 131953275027600) (lf 102261024358458) (lf 131953275027600) (lf 131953275027600)) (node (lf 119311307415701) (lf 7969687075554907602964) (lf 119311307415701) (lf 119311307415701)) (node (lf 991297) (lf 8191327243009885143088) (lf 991297) (lf 991297))) (node (node (lf 120407060603027) (lf 6442975272) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629402) (lf 1053967664244621376) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060556427418) (lf 7010501420816051503126) (lf 122060556427418) (lf 122060556427418)) (node (lf 3522875) (lf 936859780147445834) (lf 3522875) (lf 3522875))) (node (node (lf 87046201075363972919820304) (lf 1116987273641459756) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172896167502018) (lf 1035944469373648980) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130857387475110) (lf 7969732118148251156512) (lf 130857387475110) (lf 130857387475110)) (lf 3441003))) (node (node (node (lf 1155085) (lf 126452897726560) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 8486340043499488362550) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465227) (lf 5903651734897633214476) (lf 5436465227) (lf 5436465227)) (node (lf 132507191877809) (lf 7453250308979743342630) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525670547) (lf 9150548916650155622428) (lf 117108525670547) (lf 117108525670547)) (node (lf 101167217803412) (lf 1116994970223116346) (lf 101167217803412) (lf 101167217803412)) (node (lf 12617996333166656897046) (lf 6789149498030877360148) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3244301) (lf 8191246182614638837816) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305635348) (lf 1117004865827602472) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12684992669) (lf 954873078608461896) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701855) (lf 7305739397988488773654) (lf 69825498701855) (lf 69825498701855)) (lf 3162443)) (node (node (lf 55528894341157) (lf 9150611975841031946284) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 9150566962934502342742) (lf 1646665) (lf 1646665)) (node (lf 57731139051561) (lf 7969822190140798730272) (lf 57731139051561) (lf 57731139051561)) (lf 3449251)))) (node (node (node (node (lf 9518817198302440800260) (lf 119856096297000) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 8486322024707295297670) (lf 1035926877187342388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118760746303684) (lf 1144034160576036954) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906726093) (lf 972865487422292000) (lf 15906726093) (lf 15906726093))) (node (node (lf 1302673) (lf 774704904257503260) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 9371864823832450269238) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 7010528436916257636364) (lf 53331750395977) (lf 53331750395977)) (node (lf 1761463) (lf 8781505954281794551846) (lf 1761463) (lf 1761463))) (node (node (lf 963857191810515078) (lf 900814488306286632) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524279136309) (lf 1053954470104891456) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901719) (lf 7674737328758622568468) (lf 8120901719) (lf 8120901719)) (node (lf 3277089) (lf 7969930293024530235454) (lf 3277089) (lf 3277089))) (node (node (lf 8117414155484147122316) (lf 1144040757645852712) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592305) (lf 9371981927318366765128) (lf 4362592305) (lf 4362592305)) (node (lf 53332689952801) (lf 8781623039076013375510) (lf 53332689952801) (lf 53332689952801)) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 981886982677020730) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 9371900851529957670964) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058123378647646346) (lf 1117021358502264928) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030076833839) (lf 7010555471708161441828) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473613) (lf 819740900531290140) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 1116992771199860790) (lf 35737416605737) (lf 35737416605737)) (node (lf 1080978823360086160) (lf 5903633724897170210836) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 69826438225983) (lf 8781505956480817807402) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 729145) (lf 963870381587218472) (lf 729145) (lf 729145)) (node (lf 136901614297269) (lf 1117010363385823296) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354006221012) (lf 7010483406417541988374) (lf 136354006221012) (lf 136354006221012)) (node (lf 3506485) (lf 999906876395864132) (lf 3506485) (lf 3506485))) (node (node (lf 14966579355) (lf 837764092986343468) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 9150611993433217990732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369535652) (lf 7305739400187512029210) (lf 15369535652) (lf 15369535652)) (lf 3391845))) (node (node (node (lf 1630343) (lf 139646432968715) (lf 1630343) (lf 1630343)) (node (lf 8633913990596238000266) (lf 9371972909123995729972) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713566560397) (lf 9372063014101892137072) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762366017742) (lf 7305793448880598712356) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1812127763) (lf 8633977032190565351452) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 1080966172667019322) (lf 3959873587) (lf 3959873587)) (node (lf 118761551593620) (lf 6789122476433113088020) (lf 118761551593620) (lf 118761551593620)) (node (lf 3195139) (lf 7305766438277950718008) (lf 3195139) (lf 3195139))) (node (node (lf 120409073901723) (lf 136347495432232) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399583387) (lf 1053968763756265536) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853205) (lf 6494001593950499291158) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 999917871512141912) (lf 3350935) (lf 3350935))) (node (node (lf 88521290514576) (lf 918828888426643500) (lf 88521290514576) (lf 88521290514576)) (node (lf 8412670172895966150788) (lf 1144030862041153620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 7969741125347505913888) (lf 57731273498665) (lf 57731273498665)) (lf 3285391))) (node (node (node (lf 80999653353768227677749252) (lf 136348770959456) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 954863182198341686) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 7969687071156861091852) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367919390896) (lf 7969786164642314584102) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117110136348821) (lf 1035913683048071196) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638441930791) (lf 9150620990736868098106) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384967) (lf 7010555462912068419604) (lf 14564384967) (lf 14564384967)) (node (lf 3211535) (lf 909828286778523704) (lf 3211535) (lf 3211535))) (node (node (lf 121506840682651) (lf 1053958868151468072) (lf 121506840682651) (lf 121506840682651)) (node (lf 69823350956091) (lf 963880277863219272) (lf 69823350956091) (lf 69823350956091)) (node (lf 105784551419033653416149022) (lf 828744801788035094) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375437)) (node (node (lf 99517413499013) (lf 9371981911925203976236) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436416071) (lf 1080981565830070358) (lf 5436416071) (lf 5436416071)) (node (lf 108807751488355205353373736) (lf 7231979448788838760480) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 837768490630152203) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 7822320306140008218676) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979623499) (lf 9371981937213971415130) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177901) (lf 6494001601647080685604) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433739) (lf 6715425576528734748700) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 8634031089679745056822) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 6789194529629104635916) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8120901689) (lf 891803992664358950) (lf 8120901689) (lf 8120901689))) (node (node (lf 188437) (lf 1080958476085461032) (lf 188437) (lf 188437)) (node (lf 3825655849) (lf 981901273039798336) (lf 3825655849) (lf 3825655849)) (node (lf 66526426865737) (lf 936830093333495828) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309867) (lf 8781623061066245931070) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 1144050653250650152) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 9372026963314640552008) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 6789122479731647971354) (lf 6913040483) (lf 6913040483)) (lf 3359067))) (node (node (node (lf 565253) (lf 109960223064128) (lf 565253) (lf 565253)) (node (lf 90068884532267569981440010) (lf 9371909858729212428340) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 1144050653250650208) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332299202606) (lf 792723701350400036) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 663569) (lf 837755296893321244) (lf 663569) (lf 663569)) (node (lf 91880723694654925561987088) (lf 9371981917422762115126) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107619411) (lf 7010438369321756573716) (lf 6107619411) (lf 6107619411)) (node (lf 140203773386943) (lf 7674674293757002055728) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85231410240267290920763402) (lf 1144014369366392872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16644513974) (lf 1144034160575987776) (lf 16644513974) (lf 16644513974)) (node (lf 52232909840411) (lf 7969714098252183502870) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424567) (lf 8191291226307494019142) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140627843104918) (lf 918828887084367916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311491) (lf 9371999943915899535436) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 855768598575562778) (lf 61029942616135) (lf 61029942616135)) (lf 3539301))) (node (node (node (lf 106507) (lf 981894679258415176) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 9371999930721760002100) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 7010429357724455305228) (lf 130306155323589) (lf 130306155323589)) (node (lf 9372026984762097385646) (lf 8781532974780047196196) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10403111059) (lf 9371864809538799108124) (lf 10403111059) (lf 10403111059)) (node (lf 1387137825643986964) (lf 9150503897146556252218) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106587207) (lf 7969714097152671875092) (lf 48934106587207) (lf 48934106587207)) (node (lf 3547567) (lf 855785091249979448) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539944263818) (lf 109957605818408) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855787295844155546) (lf 1080992560946430016) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832803997) (lf 7969741119849947774998) (lf 14832803997) (lf 14832803997)) (lf 3227973)) (node (node (lf 2885984291) (lf 8634031084182186917932) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106405347394) (lf 8855473099850629562452) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 66527500755017) (lf 7674638256163890004000) (lf 66527500755017) (lf 66527500755017)) (lf 3391859))) (node (node (node (lf 112710479126669) (lf 1144046255204073483) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486564) (lf 1035927976698970166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862223) (lf 7010483400919983849484) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 7305739406784581795878) (lf 811059) (lf 811059))) (node (node (lf 954862087519248530) (lf 1144000075715575836) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11437260579666835947558) (lf 9372062984415078187066) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 122609976533143) (lf 7231952420594004721684) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326223) (lf 8781587028970692018232) (lf 3326223) (lf 3326223))) (node (node (lf 121506572230797) (lf 1144031961552699432) (lf 121506572230797) (lf 121506572230797)) (node (lf 96114251522628260181950494) (lf 9371927884122838220872) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245099679) (lf 8191210135125922136086) (lf 122610245099679) (lf 122610245099679)) (lf 3539277)) (node (node (lf 810742502000967812) (lf 9372026947921477763116) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436416069) (lf 9371972927815693402198) (lf 5436416069) (lf 5436416069)) (node (lf 1630363545429098538) (lf 855771897110446112) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 900805696709787676)))) (node (node (node (node (lf 1335431) (lf 1116991672695062580) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 8633995059783214399540) (lf 3825541157) (lf 3825541157)) (node (lf 120410416455883) (lf 1035953265466703968) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855504637150434525356) (lf 747687705076613156) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1695879) (lf 8412526031313100505116) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 8855401025763917086774) (lf 16040452267) (lf 16040452267)) (node (lf 132505178595529) (lf 792710507210866700) (lf 132505178595529) (lf 132505178595529)) (node (lf 1941725) (lf 1071947978162110502) (lf 1941725) (lf 1941725))) (node (node (lf 729111) (lf 98960341893160) (lf 729111) (lf 729111)) (node (lf 4362543157) (lf 1053958868151468096) (lf 4362543157) (lf 4362543157)) (node (lf 8120967257) (lf 8781650059574266019860) (lf 8120967257) (lf 8120967257)) (node (lf 3178801) (lf 7969885260326791331908) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 8633886968994110799916) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 9150548943038434689100) (lf 13624713411) (lf 13624713411)) (node (lf 55531981545509) (lf 720660609754202138) (lf 55531981545509) (lf 55531981545509)) (lf 3490139))) (node (node (node (lf 10000375941) (lf 9060483136) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498147) (lf 1026919677798645812) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920104460) (lf 9150639028225121796196) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192090799) (lf 7305739405685070168100) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805715085) (lf 954848888547180572) (lf 10805715085) (lf 10805715085)) (node (lf 97318457409680) (lf 900822184887844922) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531270608053633044) (lf 675621314945531924) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040481) (lf 7969849220534656024624) (lf 1040481) (lf 1040481))) (node (node (lf 87421711769747) (lf 109955995140136) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576115739) (lf 131948912312384) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610379350219) (lf 6125057705276382412822) (lf 122610379350219) (lf 122610379350219)) (node (lf 3391803) (lf 8781623065464292442182) (lf 3391803) (lf 3391803))) (node (node (lf 6509830173) (lf 1026915279751872556) (lf 6509830173) (lf 6509830173)) (node (lf 125908377215173) (lf 9150548947436481200212) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208364209916567371846) (lf 936833391868379162) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3457383))) (node (node (node (lf 1155211) (lf 981902375839809622) (lf 1155211) (lf 1155211)) (node (lf 1351106279510409228) (lf 7822257256844736544822) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707854109071898132676) (lf 6051207673089068548108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856913457) (lf 8191327236412815376420) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5704491029) (lf 9150539909450900865052) (lf 5704491029) (lf 5704491029)) (node (lf 101716973625493) (lf 9150548933142830039098) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470535) (lf 7674584206371291693076) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293449) (lf 882806689014251576) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236565) (lf 1117002666804314152) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107373) (lf 1144046255204073536) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 6789167513528898502678) (lf 53332690034775) (lf 53332690034775)) (lf 3227975)) (node (node (lf 1351717) (lf 1026915279752134700) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 9150639019429028773972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227529) (lf 7010591498306157215776) (lf 62129454227529) (lf 62129454227529)) (lf 3539315))) (node (node (node (lf 6346382602072256233604) (lf 85768349745180) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 1144014369366474806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730831) (lf 7010501415318493364236) (lf 16040730831) (lf 16040730831)) (node (lf 2040039) (lf 8191183122324250886182) (lf 2040039) (lf 2040039))) (node (node (lf 1237015) (lf 8634112140179386712092) (lf 1237015) (lf 1237015)) (node (lf 12416639143) (lf 1035937872303685696) (lf 12416639143) (lf 12416639143)) (node (lf 48934106603593) (lf 7969822183543728963604) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522841) (lf 1071957873766760504) (lf 3522841) (lf 3522841))) (node (node (lf 103914654638221) (lf 136347495694376) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200551866543) (lf 1117002666804510792) (lf 140200551866543) (lf 140200551866543)) (node (lf 1004422578034032798) (lf 7674737329858134196246) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3293521)) (node (node (lf 8412526040113556504708) (lf 9150404814656219037748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 9371981935014948159574) (lf 7047094345) (lf 7047094345)) (node (lf 131407411765419) (lf 7674737335355692335136) (lf 131407411765419) (lf 131407411765419)) (lf 100064886702120))))) (node (node (node (node (node (lf 286739) (lf 117656804573224) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 954862082686713908) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013061) (lf 1026940568519573594) (lf 119311039013061) (lf 119311039013061)) (node (lf 130857655943338) (lf 936836690403262496) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 9961593105864873607178) (lf 6641602571436743295004) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 7449485359) (lf 918834385984782390) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 6789149493632830849036) (lf 16040714439) (lf 16040714439)) (node (lf 2089143) (lf 7969849215037097885734) (lf 2089143) (lf 2089143))) (node (node (lf 100615985488019) (lf 9150666010240467468316) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558581) (lf 112156629106752) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288983) (lf 8781505944386189901844) (lf 6510288983) (lf 6510288983)) (node (lf 3375389) (lf 8781541996272953114686) (lf 3375389) (lf 3375389))) (node (node (lf 8117288054694580748428) (lf 1144039658134208552) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1144019321196232862) (lf 8634112164368642523208) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332690018385) (lf 936831192845123606) (lf 53332690018385) (lf 53332690018385)) (lf 3473749))) (node (node (node (lf 1335443) (lf 100064618610742) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 8486457135990288580660) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8043708269824413548682) (lf 1080990361923141728) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856897071) (lf 7969759141945038684196) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187857) (lf 6863008536317934354460) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1035927976699232310) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 8781532961585907662860) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523735135) (lf 792726999885283370) (lf 8523735135) (lf 8523735135))) (node (node (lf 466977) (lf 837769590141796392) (lf 466977) (lf 466977)) (node (lf 66524816023593) (lf 1035945568885194816) (lf 66524816023593) (lf 66524816023593)) (node (lf 136903762026697) (lf 6125039690877872898070) (lf 136903762026697) (lf 136903762026697)) (node (lf 3391797) (lf 8191291225207982391364) (lf 3391797) (lf 3391797))) (node (node (lf 14966595743) (lf 7896026213243641315372) (lf 14966595743) (lf 14966595743)) (node (lf 55531042054213) (lf 1053954470105055308) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 7453232287984164061210) (lf 130307497435301) (lf 130307497435301)) (lf 3342687))) (node (node (node (lf 13221798021) (lf 136347495432203) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 1144013269855109172) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323595) (lf 9372063008604333998182) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203907735727) (lf 8781478931584518651940) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14027202705) (lf 1053928081825726492) (lf 14027202705) (lf 14027202705)) (node (lf 131953275011216) (lf 1026922976333267002) (lf 131953275011216) (lf 131953275011216)) (node (lf 121510330671253) (lf 693635713455046676) (lf 121510330671253) (lf 121510330671253)) (node (lf 925793) (lf 972874283515314224) (lf 925793) (lf 925793))) (node (node (lf 120409073885339) (lf 126450682822696) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814563866) (lf 1080989262411497536) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 999920078253801626) (lf 7969732112650693017622) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211583) (lf 972888577166475338) (lf 3211583) (lf 3211583))) (node (node (lf 88521290514576) (lf 1144008871808335916) (lf 88521290514576) (lf 88521290514576)) (node (lf 7822338331541218279556) (lf 1053958868151566420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243941) (lf 738678306798600224) (lf 62129454243941) (lf 62129454243941)) (lf 3457387))) (node (node (node (lf 42333143965709) (lf 128649974775819) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 9150422830154240180278) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 6125012663782550487052) (lf 5436465223) (lf 5436465223)) (node (lf 132507057660081) (lf 8191120071929467584550) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117110136283283) (lf 9371909845535072895004) (lf 117110136283283) (lf 117110136283283)) (node (lf 103366241058964) (lf 1144016568389992506) (lf 103366241058964) (lf 103366241058964)) (node (lf 122610110881991) (lf 7969741118750436147220) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260685) (lf 891813888269008952) (lf 3260685) (lf 3260685))) (node (node (lf 1279039888305635340) (lf 963886874261880872) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 851282596235411612) (lf 9150539933640156676168) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 52232909938767) (lf 7674674279463350894614) (lf 52232909938767) (lf 52232909938767)) (lf 3195211)) (node (node (lf 99517413499043) (lf 9371972904725949218860) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453701) (lf 1026938369496318038) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642281) (lf 8191183119025716002848) (lf 66528037642281) (lf 66528037642281)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 9060483112) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 1053941275965259828) (lf 26940786663461) (lf 26940786663461)) (node (lf 118761216090310) (lf 9150612001129799385178) (lf 118761216090310) (lf 118761216090310)) (node (lf 15906726061) (lf 8781623044573571514400) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433745) (lf 8633850931400998748188) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 7896161326730020814902) (lf 7449600047) (lf 7449600047)) (node (lf 62127843418185) (lf 7305676342096147333132) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144050660230742198) (lf 7674737338654227218470) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 963870385950048390) (lf 963864884028997672) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558569) (lf 1117004865827602496) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332425) (lf 7969885233938512265236) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457321) (lf 8191291221909447508030) (lf 3457321) (lf 3457321))) (node (node (lf 8117414157133615890572) (lf 1117021358502264872) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362592289) (lf 8855491107652069310536) (lf 4362592289) (lf 4362592289)) (node (lf 6510338081) (lf 999881587628425238) (lf 6510338081) (lf 6510338081)) (lf 3408215))) (node (node (node (lf 1089541) (lf 102261024309259) (lf 1089541) (lf 1089541)) (node (lf 58827831861283) (lf 8043744285419708792884) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058124478159274122) (lf 1144042956669141088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438291503) (lf 7305703376888051138596) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435957261) (lf 8633895967397272535068) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672361) (lf 1144014369366736950) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080978823225868432) (lf 6124994653782087483412) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114718431) (lf 8781532978078582079530) (lf 17114718431) (lf 17114718431))) (node (node (lf 10330573028833030750228) (lf 100062001020968) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 12416630964) (lf 1144031961552699456) (lf 12416630964) (lf 12416630964)) (node (lf 136354006221000) (lf 7231844335302459260950) (lf 136354006221000) (lf 136354006221000)) (node (lf 3522869) (lf 7969903275824812474438) (lf 3522869) (lf 3522869))) (node (node (lf 12819095703) (lf 9150422824656682041388) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115941660810297348) (lf 8855473095452583051340) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 129757741613220) (lf 7674674281662374150170) (lf 129757741613220) (lf 129757741613220)) (lf 3424613))) (node (node (node (lf 598057) (lf 954873081225707592) (lf 598057) (lf 598057)) (node (lf 8633913991695749628042) (lf 8634112153373526245428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793849485) (lf 6051198665889813790732) (lf 121509793849485) (lf 121509793849485)) (node (lf 9372026984762366017710) (lf 7674728330355460833316) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3422773267) (lf 918820092333621276) (lf 3422773267) (lf 3422773267)) (node (lf 1482805) (lf 1116994970222854202) (lf 1482805) (lf 1482805)) (node (lf 120960574849172) (lf 7010483405318030360596) (lf 120960574849172) (lf 120960574849172)) (node (lf 3350935) (lf 7453340390867895566392) (lf 3350935) (lf 3350935))) (node (node (lf 120409073868947) (lf 139646432968744) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 1080990361923141696) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 6789149499130388987926) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 8781650096957661364312) (lf 3547567) (lf 3547567))) (node (node (lf 10805821584) (lf 9150503889449974857772) (lf 10805821584) (lf 10805821584)) (node (lf 8412670172896167501956) (lf 8634103163766457532500) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642343) (lf 8191102054232423186464) (lf 66528037642343) (lf 66528037642343)) (lf 3309935))) (node (node (node (lf 81000833945388945089052676) (lf 139647037456480) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 963870381587300406) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 6051252709085342334988) (lf 6375989323) (lf 6375989323)) (node (lf 132507124760752) (lf 792724800862027814) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117110136283269) (lf 1053928081825988636) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638441930775) (lf 9371981919621785370682) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 7969786154746709934100) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244303) (lf 7969930289725995352120) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 1117009263874179112) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956087) (lf 9150548940839411433544) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424664121374) (lf 8781478923887937257494) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440973)) (node (node (lf 125906229502117) (lf 9150638997438796218412) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286983) (lf 1117010363385905238) (lf 5973286983) (lf 5973286983)) (node (lf 1925227) (lf 7674701306558673305632) (lf 1925227) (lf 1925227)) (lf 85770966990876)))) (node (node (node (node (lf 1597573) (lf 98960341893131) (lf 1597573) (lf 1597573)) (node (lf 3825541159) (lf 900818887963639860) (lf 3825541159) (lf 3825541159)) (node (lf 99739700883462732043010058) (lf 9150639022727563657306) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 6789149506826970382372) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695883) (lf 810733699129049116) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 9150539923744552026166) (lf 16040468655) (lf 16040468655)) (node (lf 101553901283135817486237712) (lf 7010555458514021908492) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1693419987324829752) (lf 972868785957175334) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 270359) (lf 1116987273641295912) (lf 270359) (lf 270359)) (node (lf 66524279136297) (lf 116554675683392) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385289) (lf 8191327227616722354196) (lf 5973385289) (lf 5973385289)) (node (lf 3375405) (lf 999903577860980798) (lf 3375405) (lf 3375405))) (node (node (lf 4228112411) (lf 810742495222071340) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 8634031101774372962380) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 7010483408616565243930) (lf 7181475939) (lf 7181475939)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 116557292929088) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 981883681256456244) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 8855473108646722584676) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090855) (lf 8781442902787499622436) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288604689) (lf 9371783744745506291740) (lf 3288604689) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 9150639002936354357302) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1744981) (lf 7305586274501646270484) (lf 1744981) (lf 1744981)) (node (lf 140203706269886) (lf 7969822198936891752496) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 85232590831888008332066826) (lf 102258876825640) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16644513972) (lf 125351037239360) (lf 16644513972) (lf 16644513972)) (node (lf 1558297154224275530) (lf 8191075027137100775446) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473719) (lf 936857581124190278) (lf 3473719) (lf 3473719))) (node (node (lf 1318945) (lf 954857684640202796) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 9150666036628746534988) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 7674728324857902694426) (lf 61029942616103) (lf 61029942616103)) (lf 3359079))) (node (node (node (lf 221195) (lf 109960223260744) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 9150666023434607001652) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 7969660049559096819724) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372022478413690945710) (lf 7674737337554715590692) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84672462880915) (lf 8412670146501176623132) (lf 84672462880915) (lf 84672462880915)) (node (lf 1387139475112755220) (lf 9371864826031473524794) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232775721031) (lf 8191075026037589147668) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 8781505964177399201848) (lf 3178761) (lf 3178761))) (node (node (lf 8043618171440365453450) (lf 1026930672914726952) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103366643761306) (lf 1117021358502264896) (lf 103366643761306) (lf 103366643761306)) (node (lf 14832738461) (lf 8191102048734865047574) (lf 14832738461) (lf 14832738461)) (lf 3342661)) (node (node (lf 11208532131) (lf 9150539918246993887276) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854519879) (lf 9150621005030519259220) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 66527500754985) (lf 7969786161343779700768) (lf 66527500754985) (lf 66527500754985)) (lf 3424627))) (node (node (node (lf 112711552868493) (lf 810733698323644444) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 1053942375476887606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448523) (lf 7305631306099873546252) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 7453313359374526644262) (lf 679987) (lf 679987))) (node (node (lf 954862087049461892) (lf 8634103132980131954716) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437260579666835947542) (lf 954873077803057216) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 999917878962077846) (lf 7305739396888977145876) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3277079) (lf 972878681561825336) (lf 3277079) (lf 3277079))) (node (node (lf 88521223348365) (lf 1117012562409111592) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309487) (lf 1026930672914923592) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202699612367) (lf 855766399552307222) (lf 140202699612367) (lf 140202699612367)) (lf 3178833)) (node (node (lf 1026919682631049378) (lf 819754092523339828) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5973286981) (lf 8634112172065223917654) (lf 5973286981) (lf 5973286981)) (node (lf 1630363545428901930) (lf 7305793446681575456800) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1053928081825431563)))) (node (node (node (node (lf 1597575) (lf 837769595577647158) (lf 1597575) (lf 1597575)) (node (lf 7046766629) (lf 9371864822732938641460) (lf 7046766629) (lf 7046766629)) (node (lf 120410282221763) (lf 1053967664244621408) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 8781397866791225835556) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 8486313007608072929308) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 9150548930943806783542) (lf 12819226791) (lf 12819226791)) (node (lf 132505178579145) (lf 7674674273965792755724) (lf 132505178579145) (lf 132505178579145)) (node (lf 1941693) (lf 6789194546121779052586) (lf 1941693) (lf 1941693))) (node (node (lf 5973155863) (lf 954862082686615592) (lf 5973155863) (lf 5973155863)) (node (lf 66524816023605) (lf 1080980466318344256) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901705) (lf 6125012669280108625942) (lf 8120901705) (lf 8120901705)) (node (lf 3211569) (lf 891820485338775620) (lf 3211569) (lf 3211569))) (node (node (lf 6375858207) (lf 9150395803058917769260) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 9371909871923351961676) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 6272640667264605274138) (lf 57731139018789) (lf 57731139018789)) (lf 3162463))) (node (node (node (lf 11074117765) (lf 6442975243) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 1035926877187604532) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495237412451287052) (lf 9371999957110039068772) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203907735783) (lf 7453313358275015016484) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11879456909) (lf 963856087936139292) (lf 11879456909) (lf 11879456909)) (node (lf 131953275027628) (lf 918836583665762362) (lf 131953275027628) (lf 131953275027628)) (node (lf 1531272257522401300) (lf 6125012668180596998164) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1040449) (lf 855780693203468336) (lf 1040449) (lf 1040449))) (node (node (lf 102815008792731) (lf 116553870213160) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 136347495694400) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733373595) (lf 6272631657866327261206) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440955) (lf 999907975907491910) (lf 3440955) (lf 3440955))) (node (node (lf 53328528777233) (lf 1035922479140831276) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907571875973) (lf 9371909876321398472788) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208364209916567371814) (lf 972862188887408666) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3309929))) (node (node (node (lf 1269899) (lf 117656804655190) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 7896044233139708969014) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 6272568601973985820684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856716849) (lf 1071946878650482724) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5704687637) (lf 9371900838335818137628) (lf 5704687637) (lf 5704687637)) (node (lf 103915996881045) (lf 9371909862027747311674) (lf 103915996881045) (lf 103915996881045)) (node (lf 47834326425623) (lf 7969732111551181389844) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 7453376419664914595896) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236557) (lf 954875276826345512) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107357) (lf 1144050653250650176) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034767) (lf 7969786155846221561878) (lf 53332690034767) (lf 53332690034767)) (lf 3260743)) (node (node (lf 29140078370853) (lf 1053936877919010860) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 9150666041026793046100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 7231952427191074488352) (lf 62129454227497) (lf 62129454227497)) (lf 3252619))) (node (node (node (lf 7526974222789667537028) (lf 1035913683047612444) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 7822320307239519846454) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 7305649320498383061004) (lf 13893198023) (lf 13893198023)) (node (lf 2040023) (lf 828753597881057318) (lf 2040023) (lf 2040023))) (node (node (lf 3691175955) (lf 9150620974244193681436) (lf 3691175955) (lf 3691175955)) (node (lf 12416639127) (lf 1053952271081603136) (lf 12416639127) (lf 12416639127)) (node (lf 66526426882133) (lf 828743702276407316) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162395) (lf 7674737351848366751806) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682637) (lf 139646433230888) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200551866527) (lf 1144024264971386952) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144036915530088606) (lf 7969885235038023893014) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3342673)) (node (node (lf 1026919682631049348) (lf 9371765743541136310324) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7047159881) (lf 8855491115348650704982) (lf 7047159881) (lf 7047159881)) (node (lf 130857723322570) (lf 7969885240535582031904) (lf 130857723322570) (lf 130857723322570)) (lf 102263909990440))))) (node (node (node (node (node (lf 548883) (lf 117657073008680) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 98962489475124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972891882211819716) (lf 1035947767908532314) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16175177963) (lf 8781587015776552484896) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187979) (lf 774704902110019612) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 8855355989767643299894) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 747674510937079820) (lf 16040845519) (lf 16040845519)) (node (lf 1892567) (lf 8191210143922015158310) (lf 1892567) (lf 1892567))) (node (node (lf 118208171532435) (lf 9372062967922403770396) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813353) (lf 1026932871938015296) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882121) (lf 7969876226739257507860) (lf 66526426882121) (lf 66526426882121)) (node (lf 3490077) (lf 7969903271426765963326) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615939732) (lf 1080990361923141672) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1144019320927797406) (lf 8855473093253559795784) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690018337) (lf 8191327228716233981974) (lf 53332690018337) (lf 53332690018337)) (lf 3490133))) (node (node (node (lf 1597587) (lf 102263910039610) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 8634031088580233429044) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 1117019159478976608) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574767) (lf 765702103586127908) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 139277) (lf 819740898383806492) (lf 139277) (lf 139277)) (node (lf 26941189365801) (lf 1053942375477149750) (lf 26941189365801) (lf 26941189365801)) (node (lf 8855378520966094717072) (lf 7969885229540465754124) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523735103) (lf 7010591503803715354666) (lf 8523735103) (lf 8523735103))) (node (node (lf 729121) (lf 100059853537320) (lf 729121) (lf 729121)) (node (lf 8120705081) (lf 1053959967663112256) (lf 8120705081) (lf 8120705081)) (node (lf 1117012018962530504) (lf 6493974572352735019030) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3424565) (lf 936856481612562500) (lf 3424565) (lf 3424565))) (node (node (lf 10671579287) (lf 9150404810258172526636) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 1117004865827766348) (lf 55531042086981) (lf 55531042086981)) (node (lf 15839568068) (lf 8191102050933888303130) (lf 15839568068) (lf 15839568068)) (lf 3514795))) (node (node (node (lf 1237127) (lf 136348770959424) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 8634103146174271488052) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793849541) (lf 9150666053121420951658) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203773485287) (lf 7969849213937586257956) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 936845490254913676) (lf 1116978477548437532) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3691421747) (lf 1035930175722225722) (lf 3691421747) (lf 3691421747)) (node (lf 120960776315076) (lf 6125039689778361270292) (lf 120960776315076) (lf 120960776315076)) (node (lf 925761) (lf 1071953475720249392) (lf 925761) (lf 925761))) (node (node (lf 102815008776339) (lf 128649974513704) (lf 102815008776339) (lf 102815008776339)) (node (lf 1414162721943142426) (lf 1117018059967332416) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120960977551514) (lf 8191093041535610290198) (lf 120960977551514) (lf 120960977551514)) (node (lf 3277119) (lf 972891875701358672) (lf 3277119) (lf 3277119))) (node (node (lf 88521290514576) (lf 900814489917128748) (lf 88521290514576) (lf 88521290514576)) (node (lf 8412634141899923931268) (lf 1080980466318442580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 6494001599448057430048) (lf 66527500755045) (lf 66527500755045)) (lf 3506539))) (node (node (node (lf 42333143932933) (lf 136348502524000) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739125925) (lf 900819985864589366) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376005711) (lf 6789095450437302304780) (lf 6376005711) (lf 6376005711)) (node (lf 132507124990160) (lf 6789194543922755797030) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 99516339626117) (lf 9150566931048665137180) (lf 99516339626117) (lf 99516339626117)) (node (lf 846777897163456660) (lf 9150611983537613340730) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14967054551) (lf 747678908983590932) (lf 14967054551) (lf 14967054551)) (node (lf 3326221) (lf 8781541992974418231352) (lf 3326221) (lf 3326221))) (node (node (lf 1279038238836817932) (lf 116554675683368) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 9371900862525073948744) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 7969822184643240591382) (lf 69825364451415) (lf 69825364451415)) (lf 3244363)) (node (node (lf 125905692565667) (lf 8855473077860397006892) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259987013) (lf 1035945568885276758) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 828750299346173984) (lf 66527500509225) (lf 66527500509225)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 139647037456424) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 1116991671687970868) (lf 2751782949) (lf 2751782949)) (node (lf 118761216090308) (lf 9371972930014716657754) (lf 118761216090308) (lf 118761216090308)) (node (lf 16175177957) (lf 999887085186564128) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695889) (lf 9150359765465805717532) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 954863183003811894) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 7969759128750899150860) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 7969885243834116915238) (lf 2039929) (lf 2039929))) (node (node (lf 963870386419851398) (lf 94564442800168) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362543159) (lf 1144026463994478656) (lf 4362543159) (lf 4362543159)) (node (lf 66526963769429) (lf 891794097059708948) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522857) (lf 8191327250706466537534) (lf 3522857) (lf 3522857))) (node (node (lf 4228128799) (lf 1117024657037197352) (lf 4228128799) (lf 4228128799)) (node (lf 35737953509409) (lf 9150639012831959007304) (lf 35737953509409) (lf 35737953509409)) (node (lf 6510288977) (lf 8781650060673777647638) (lf 6510288977) (lf 6510288977)) (lf 3424599))) (node (node (node (lf 106501) (lf 1053944574500093963) (lf 106501) (lf 106501)) (node (lf 90067113590792198824411146) (lf 963869282746941492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1117024657037197408) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 7674638258362913259556) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 270353) (lf 9150404801462079504412) (lf 270353) (lf 270353)) (node (lf 62126769446957) (lf 9150611981338590085174) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 6493929535256949604372) (lf 5839167571) (lf 5839167571)) (node (lf 17114718399) (lf 7010591507102250238000) (lf 17114718399) (lf 17114718399))) (node (node (lf 1269787) (lf 1080963973643681832) (lf 1269787) (lf 1269787)) (node (lf 136351858475188) (lf 119853210615872) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354006204616) (lf 7305631311597431685142) (lf 136354006204616) (lf 136354006204616)) (node (lf 3359031) (lf 909835983359918150) (lf 3359031) (lf 3359031))) (node (node (lf 14966579351) (lf 9371783753541599313964) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 9371981929517390020684) (lf 117111478853827) (lf 117111478853827)) (node (lf 129757741613220) (lf 7969822186842263846938) (lf 129757741613220) (lf 129757741613220)) (lf 3457381))) (node (node (node (lf 1188989886728896516) (lf 963880280480464968) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 1417261) (lf 9371981916323250487348) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 6124985642184786214924) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855513644349823500462) (lf 8191237164420267802660) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 8633995046589074866204) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112869924) (lf 1144016568389730362) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 990910679573102740) (lf 7305631310497920057364) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3449251) (lf 7674701319752812838968) (lf 3449251) (lf 3449251))) (node (node (lf 6862900449933387776138) (lf 918844280247222312) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466222637226) (lf 1117019159478976576) (lf 104466222637226) (lf 104466222637226)) (node (lf 14832853149) (lf 7010510428015306260502) (lf 14832853149) (lf 14832853149)) (node (lf 3178821) (lf 1071975465952804952) (lf 3178821) (lf 3178821))) (node (node (lf 10805805200) (lf 9371864818334892130348) (lf 10805805200) (lf 10805805200)) (node (lf 56630687899719) (lf 9150611997831264501844) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 747685506053357600) (lf 62129454243913) (lf 62129454243913)) (lf 3482023))) (node (node (node (lf 81000834017446539126980612) (lf 139646433230859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 100062001102902) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 6125039685380314759180) (lf 6375989319) (lf 6375989319)) (node (lf 132506990543024) (lf 7010591501604692099110) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 810733704834072708) (lf 1080949679992864796) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772698647) (lf 9150639005135377612858) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384919) (lf 792714905257377812) (lf 14564384919) (lf 14564384919)) (node (lf 3260687) (lf 8191291218610912624696) (lf 3260687) (lf 3260687))) (node (node (lf 103914386186389) (lf 117654187327528) (lf 103914386186389) (lf 103914386186389)) (node (lf 69823216705591) (lf 9371909869724328706120) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424395685918) (lf 7305766419586253045782) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3457357)) (node (node (lf 125905692565637) (lf 9371999926323713490988) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047028807) (lf 1144031961552781398) (lf 7047028807) (lf 7047028807)) (node (lf 61030076604459) (lf 7969849211738563002400) (lf 61030076604459) (lf 61030076604459)) (lf 85771235426332)))) (node (node (node (node (lf 1138823) (lf 1026919677798285323) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 9371846808334429126708) (lf 7046766631) (lf 7046766631)) (node (lf 99740291179273090748661770) (lf 9150666044325327929434) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 7010510435711887654948) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302663) (lf 7822230220953321111580) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 9371900852629469298742) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 7305703363693911605260) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16711884985) (lf 999890383721447462) (lf 16711884985) (lf 16711884985))) (node (node (lf 3825475607) (lf 1144008871808172072) (lf 3825475607) (lf 3825475607)) (node (lf 8120639543) (lf 1026937269984591936) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 972858890352525332) (lf 8120901717) (lf 8120901717)) (node (lf 3457325) (lf 1071961172301643838) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 7822230229749414133804) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 9150539935839179931724) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 7305631313796454940698) (lf 7181492323) (lf 7181492323)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 117656804573248) (lf 2483134469) (lf 2483134469)) (node (lf 129204361732267) (lf 8486484157588052852788) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388872717) (lf 9150621013826612281444) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 7010591500505180471332) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5436088337) (lf 900805692213428252) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849709) (lf 9150666024534118629430) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522516036) (lf 7674521155976508391444) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1040505) (lf 828759095439196208) (lf 1040505) (lf 1040505))) (node (node (lf 85232590957989897477251082) (lf 102261024309288) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 126450683084864) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275482) (lf 720658410730946582) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522871) (lf 8781587036667273412678) (lf 3522871) (lf 3522871))) (node (node (lf 53328528793629) (lf 963864884029161516) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111747322053) (lf 963886874932985940) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 882790196339834906) (lf 57731273252903) (lf 57731273252903)) (lf 3408231))) (node (node (node (lf 352267) (lf 109960491696200) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 7379535399074901999670) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 666609717644263436) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 7969885242734605287460) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 8486457122796149047324) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 9150539925943575281722) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 720657311219318804) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 7305793459875714990136) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539877081226) (lf 1035937872303685672) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155389082) (lf 1144042956669141056) (lf 104466155389082) (lf 104466155389082)) (node (lf 995415378645057692) (lf 747680008495218710) (lf 995415378645057692) (lf 995415378645057692)) (lf 3162439)) (node (node (lf 11476967587) (lf 9371909854331165917228) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504854511682) (lf 9371981933915436531796) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 57731273269289) (lf 792721502327144480) (lf 57731273269289) (lf 57731273269289)) (lf 3473779))) (node (node (node (lf 112710479093893) (lf 819740897712603164) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486540) (lf 1080963973643763766) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448519) (lf 7969714092754625363980) (lf 14027448519) (lf 14027448519)) (node (lf 203416228479026) (lf 7674674288259443916838) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 7822230220957683957892) (lf 9150611967044938924060) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11437233557518980268054) (lf 963880277192015936) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1777753) (lf 7453313349478921994260) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 8781623057767711047736) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638229) (lf 125351037239336) (lf 103914654638229) (lf 103914654638229)) (node (lf 105015911309471) (lf 1035937872303882312) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202699612319) (lf 7305793441184017317910) (lf 140202699612319) (lf 140202699612319)) (lf 3211601)) (node (node (lf 1026915284114751620) (lf 7822239241346715402292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047028805) (lf 8855473100950141190230) (lf 7047028805) (lf 7047028805)) (node (lf 1630361895557480490) (lf 7969876233336327274528) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94567328481320)))) (node (node (node (node (lf 1204363) (lf 100064618348598) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 7896161325630509187124) (lf 3825606697) (lf 3825606697)) (node (lf 129207314784459) (lf 1080989262411497568) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929895) (lf 6789167521225479897124) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695903) (lf 8633886960198017777692) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 9371909859828724056118) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 7969822179145682452492) (lf 132505178579089) (lf 132505178579089)) (node (lf 1810621) (lf 7010555475006696325162) (lf 1810621) (lf 1810621))) (node (node (lf 270357) (lf 98962489376808) (lf 270357) (lf 270357)) (node (lf 3825639465) (lf 1117009263874179136) (lf 3825639465) (lf 3825639465)) (node (lf 119311441764553) (lf 7010456384819777716246) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244337) (lf 7674755369545411149892) (lf 3244337) (lf 3244337))) (node (node (lf 10805829787) (lf 9371756731943835041836) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 9150566957436944203852) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339076) (lf 6789149501329412243482) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3244383))) (node (node (node (lf 13221601413) (lf 9328918592) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649251) (lf 1053941275965521972) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495239061920055308) (lf 9150666049822886068324) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192058063) (lf 7674674287159932289060) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14026940557) (lf 85768349941788) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026328720) (lf 954865381221597242) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121510599237829) (lf 6789095454835348815892) (lf 121510599237829) (lf 121510599237829)) (node (lf 991345) (lf 8781505959779352690736) (lf 991345) (lf 991345))) (node (node (lf 120407194837147) (lf 117653516058664) (lf 120407194837147) (lf 120407194837147)) (node (lf 32439015923739) (lf 139646433230912) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 6493992586751244533782) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473723) (lf 8781650087062056714310) (lf 3473723) (lf 3473723))) (node (node (lf 53330676293661) (lf 1053936877918748716) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377247941) (lf 9150566961834990714964) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208337187768711561254) (lf 6125057710773940551712) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3342697))) (node (node (node (lf 1400971) (lf 1035945571099918422) (lf 1400971) (lf 1400971)) (node (lf 103915728511147) (lf 837769592691966006) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854107422429315212) (lf 6493929530858903093260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454063665) (lf 6789167522324991524902) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 8043744272225569259548) (lf 46732801187861) (lf 46732801187861)) (node (lf 103366442524836) (lf 1026922976333529146) (lf 103366442524836) (lf 103366442524836)) (node (lf 52232641372183) (lf 8191093040436098662420) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 7674737348549831868472) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 112156629106728) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 9150503904843137646664) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701915) (lf 792716004769005590) (lf 69825498701915) (lf 69825498701915)) (lf 3293511)) (node (node (lf 55528357437477) (lf 1116987273641721900) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489772093574) (lf 9372062998708729348180) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738633) (lf 7453313356075991760928) (lf 66527500738633) (lf 66527500738633)) (lf 3375481))) (node (node (node (lf 7527046280383705464964) (lf 1080949679992406044) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 900819987475267638) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 7969732107153134878732) (lf 14966972619) (lf 14966972619)) (node (lf 2039991) (lf 8781478932684030279718) (lf 2039991) (lf 2039991))) (node (node (lf 3691241495) (lf 9371981903129110954012) (lf 3691241495) (lf 3691241495)) (node (lf 12819292311) (lf 1117002666804314176) (lf 12819292311) (lf 12819292311)) (node (lf 5973401685) (lf 7231979442191768993812) (lf 5973401685) (lf 5973401685)) (node (lf 3195163) (lf 7969885257028256448574) (lf 3195163) (lf 3195163))) (node (node (lf 103914386137229) (lf 1035953265466703912) (lf 103914386137229) (lf 103914386137229)) (node (lf 860289795624386718) (lf 8486529204579442917448) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1144036915530023070) (lf 8191246163922941165590) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3375445)) (node (node (lf 1368103) (lf 837768493180338228) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 9150639020528540401750) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857723322538) (lf 8191246169420499304480) (lf 130857723322538) (lf 130857723322538)) (lf 9060220968))))))
set_option maxRecDepth 524288 in
private def p26366 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b6029806c8833016420c47838fc61e0a3d3c7e30f711e3e3f1878e8e671f8c39947638fc61eb2374c7e50dd11d363f287628e871d343a1472d8e9a1cb238cc74d0e311c3e3a6870e8e131d3438446fb8e9a1bea3cdc7a70f351e463d387908f0f1e9c3c347718f4e1dc2383c7a70e0d1f063e787c48f771f3c3dd476f8f9e1dba3d7c7cf0f5d1b2e3f586ca8f7f1fac3e047b58fd61ed23a5c74b0f7d1e963a587a48efb1d2c3be47558e961d523d1c7a30f991ef63d187bc8f431f2c3d0470b8f961c2a005c7e700151d463f387508cef1f6c33b47d78fb219da3e8c7d70ced1b2e3e8867680171b2c0055001809240027e1c5531f853e9e02f8fa69f33017c7cc442580c21092041c05b010501fe02d807e84070124101442780c2109a215c0610855082e024820a840f0124103420580920812104c0490411093602f824c848b017c122424780be091a124c05f0491092e02f824a87b7012c1ed4109808e0422087c047021d0446023811080fb016c03e407b80b601ea040c05b01010436023810c8217011c085415180ba05420a7c05d029d055602e815487bb012c1ee43df80960f7a1ecc04b07b13e261ce8f889eb301247ac505f83423f560238fd4a0bb182c350505b8e521c5e3e78716a0b3181c33741858c2a1a820c1c1850d3e060a3a3c283016a0e2415945658ace15943a3837287c3012c1f050578a8e15fa82ac6370d69414e06184a68e931e8c3a447698e961da2828c49d08b51bf63f286fca09f014c0558257006e01aa826c2db0659412e068802aa09309e415d50478342028a388cc0b0d7a2cba119c7110465411614d8654a08706940e650418176073281fc1a103991bbe35d88c8810b1bbc04248b3818a11e405148a5914a0db4459503d87d640ee32e8494a0731d5c36a50378fa61eda81ac7590ecb1f9c3b2503380be0a3c051442980c210a215cc2b9014540c604781cc885b0184216502f87e6124a816c08f01420aea815c08f058540a6017806ea04f118c1cb902587d60f4a376c6ed0109408e3ba8494a0433f9c035501f893e028a376c6ed203b1b64027501b8d922cca379c6f301094066045809d05753db62c58f6ca02f1b643bc46e98dd202123f4c6ab0712405a3a3c74701091f4e3f487d30ced24961b58924a02f14cc599501580823e0a38fc6d90e3d404e2c584968e8f1bbc3e587469fb3002c0428fd90d951c4e3d18712a0230a5432a47dd814212aa3a9c7dd0ea5403e0eb82768ec31d2c3b04fe79fce02127edc1d703e51bae375808482670cf40428fdb02653db604284971eda1ba2806c2950ccd402e1d88f64a0131b64371422f867a08ba7ffc4b30ab614da7e6c0491f9927be4f786bd137d294e7ff8a528e771fa439d50078efa1d2c3735005918a1b0c4804feb80b602f41378feaa00703040e650018522080a386c7290f9e1c327e6c2911f993ffe35d8a3e8f2b1fa43ca4ffd8d7a1b2461646f18de202123c0c7e90f013fee16482d09ff30b241674c498d8631227fbc4870afd3fd616d81f28e2302147ec87108db31f7436c47398fd61ce27f9c0c303993fc65aa86b716ad3fbe0d181cc8dc31f9c3704fd19fa20ad27f6c5a11f0f19dc7c387a89fd700f403d4fe98fce1c427f3c6e90fca1b7a366c761010a1b343794fe58dda02123adc7dd0eb53f8e1cb84df07ad1c7637087e70e393f86030847501451c063e587009fbf06a41c24fdd82b2071237fc7e70dfd1d5e3f287569fb71bfc7ecc7e70dd5054e02e81529faf022c15d4fd5819e04227c3c7eb0fa107f60308f8683eb07d400981fc82af017406981569fa70acc7e8c0850e361f943744fcf80920a747e6c1d50405244e48986b9122d3f2e00a802903e50e0e02e815687030e0c04e83809f930edc39bc551098d1b4e36987369f8f04c40b147258fd21c92270c3cf09c13f1605085809f8714847e0c0eb09911cbe3f5872e9f7f12c425c4fbd8a9a1a827ddc10105e93ee616387d584020bca3c1c7d50ced1be63f187828da31b4437c4fb78f361e9c3a04fb58efe1e4e3f587929f67030415d46cf8f1e14d436787969f6314dc7d7c6770f2e1f8c3ea4fad8efe1e2e3f5878a8e4f1f8c3934fab8a0a3ea608084e29f4f0a6412244ad8c16153420f845a8947128c04784ac9f4b169c34d84c69f4713ec7d0c4af096d3e7e008802707893e760eb83549f370d441aa805f03ae0a641234f9983ae098c1224f69873a3da27cbc06108fa0e742164f9581de00940fc4f9386b60d527c8c08f013e071a3aec04b07b61a1c1ec46f58eba1f2c37a4f8f86b20b7a7c6c095013600aa7c5c68709ea012c23e83da9f13012c23e83d89f0f11fc2164f858cf219f42bc4f8385b603ba7c0c04b0cf619f41f04f7f93e20d6c5784f7d8cce19bc14a848701453dee619868317d93de616d80f88f3b1f943ce41cf819e03c20e4c1cf011607227bbc9c506b62b3a7bac9c306b62b327b9c09d03953dc606082c29edf124c3ab8f6d8fca1dd27b5c2950ca53da6030847d08493d9e030839b1ecd15f623b804b07fe0e641ed45798afa027c2bc4f67888211d42124f6583e207a40154f638aaa3d861b186a09ebf15543504f5d8fc21eae3f487aa9eb7104c29c4bb997722f1c27e8bea9773140c2878bb89eb3076414b820a9eaf156c7aac4b30a693d4e100830d0449) (q (ReplayFast.packedGroup 6 0x8446e75031813e40c28dcc44b236f0e6c21251b580f601fc8d9c35d1ebd04e62998138a363066c37851af8112021c1cd804300550f2e02183c70796130c20651ad86460c6c49051ab82de03e28d4c7c10be1469e3e08798a34b1efc39151a38d821afc3618b3aa3430124102802101453ec616581311f61467e2928fc8a33b0e948cdc5950b3d448e0d19122a3331a7434d8189030e00ec03f510ba166442c2fe51978b92164c2cf8439232b1dc43d850ff8b52169c02290fe8ce71c9c3b1867305a1464e2af8534a3230d8c30c807904ed463e1d883bd0055463601f8082a31715848bd51899ce20fa47395187862a080473e51858b4243f687e87b2a307016c02f861703da09e28c0cea91942094c75b4e1785da385a8bfc77f0f16138a302c0950126018402f867b0cf218128bec0db22b945ee7688d7305de3a1a8bcc021040545de04a809100c2017433c85810a9145d61d391738fae45c63c384b6a2df1e1c3eb516d8c1e1a828b5c55508b9181630186050c0e194a65fc6350cd131466658cbf02ba3142435c86b0e5545a62d091678f5e1ca28b2c2c701b20b42715c2c705a118ce31987a30de1325612a8251192931ee63d82531c55458e2ca85a0a2c3104c29a515f80c201742a58546a2bb12bc27f84b8a2b716541149159882617da8abc2d122ab1cb43c450a380b6007c007805d2146060a84ac0912129454e3e0873ea2a31ebc2cf4ccd83be444237ac46b0de931a602d805d18a731a46298ccd02be31ca6cac73b0e6131a66348d9490d71e1c25c483f8d8220fa423c8470d9221aa660c6370cd531a6660816118d1314e0ad815d18a5453e0af8c7692d30a5c0ec820492bb0a448a7495192d225741d18950a29f0754102514da2020d8c03e514b8b02022c254441988d60e5c1eb903508314526213842d228f15342a1514580b211b437451438442087c73e5141807602f4130807ea27f06a41a6814ea27b030489dc1a3014544e606081a5014544de24283dea26b0a3c12e913383ae091219fc33f0fa5087e10f82151cd944c68988c4b98961ae435e8b589897312c3638b5ca2631afc35b86c316b544ae023912aa25f16542d1512d8df21f0a895c04b09e9360e6c08d830b6a3542894c02f086601b2893c5330829449602080f4a02f405c24a512380be0a6405141d384fe074c1288230a24311c42d983d28e3b1c7415a511f834e034c088511d89ca446e24183dea20f11f4883511986c20b8288bc1a9069a0a641bf5115869a3e9a162c0bd00fd0af6162808d0579444e2aa8079031944462c985a0a21f12bc27c84b88f6b1ed43d44fed8b263fb207cc0d1029d03ce07c801101e5443614c8386a2170a6c7cc51098c0e1a82883c39d07b544163b187c2a207183c33750e983ce16a21e6d0e908790f0e1e180150799440605f807ea1ff0e6c1e250fd8e5a0b3a87dc54b099119ce339859e8ce31e043d5859f0ce212da87cc1ed05c943de0a2818aa1eb0efc26647158f7e1c52879c3bf0b5943c611e8f92a1df18842fa50ed8a9a107c2a050eb8a9e439a874c7bf0ed5439e0a285429f4b0eec7d242b9856e0ae2872c35b0d41438e32280a2a1c303ac17250df81be059a86ec3490d41436e39c8704a1b308f42ff50d7847a0d3a86ac2c9068d434e0eb8246a1a3016402b90caa19f1ac41a850cd837e0592865c5950bed43262588538a18f016c05d80a2a18b00440f950c38d3a1a7c22d50c18a9a151a85fc39908020f6281bd0370b7936c601f807c86e70cf41b94d2185b601040fc4d1f9a3e064c85f4d1f9a42347c0cd8db09a4306640ca819d1a4142fe0cb81951ae540e637087588deb0e5c1f783d32072013a081c4df0f9e1bd40814749806602c411083f7009d0dc614183890de21d241b850bd852a198c23d864ea177069c069814ea173069c08450b781a2067c0b4814ea0e307d41b082e103e913ce1cc84f320e142d60568039086e01ba859c6090c0542c62a08152a15f198c25550ad8d3a199a855c09d039908ce2a986a08013015c14482330de600243b083d0a15305d40e4413380ae0a2409950a786c20b7a119c05705120cf411950a588ee0f6a851c0f50aa60622850c40307bd427e3c1909d8f2e14d284dc293057542661498fb2a12f119c3745095803e0422849c02501dd4246804806ca11f182c301508d8c0e18dc300508b870a42261ae8354a10f0a5415d5047808e411a332c6650d4142160d19002a1070284252508186c6184c13c507f852606c4459507d8a3e3f2283dc39307a141e631c80a2a0ef18443505075819e0442839c6070c0541c624183d886830b241a0506f886e01b2836c551099141ae257902ea0d311dc1ec506780520f1a811c6e9204541967ce81f28c631e8c318506387320f82830c5510d4140f6242839907b540be365872284eb0e4c1e9427184ea1a741385029893a19ba812c7750925404e35982a1070d1e463c887d69feb1b4c33b4fe3817e115403f4f9582f605f43504f79832e1ba23f5c72f0e451f9e345810a8fcb030c25247e3817240f2117c057045d1f6e059902e8fb3119c80947cf88da3f8a3e6c0411f291f2e23290248f8b014c81447b980823fd23d6c0411ef101be029806e8463015c118413580aa04d209cc055027101ae029806a882f016420b413780aa04da20ac0590829) (ReplayFast.packedGroup 6 0x12da62bc1130019217e298857a909f18d42e1480983e616b2402c3e91e4d200e0b0815b18d51c7e66a871e850f0a1c1f983f71e691c7e006871f01ae34ba38fc11f001914068fe883a81530584054806c894f154c26440898aa21332006c00d07ee022402584a719aa3802253c00d07ee02240258047022a36021ebc25700dd0a1e9038f18801b012c0068089008e35dc08a91f281130fbc1f4800d008e022408a8d78811333546fc400d8a020f8c04d8089003a003438f8287078a130c1f583ef094a344a143c4a70a020f8c00e8019001a0a1c2619205079203d416d85a8850f1c7c8fc8047050e137c1f78cba850f200c8fc871f07de10bc23780471a2632ec22084550336344462b8397050e32b41eb4287814e01640248ce70132006c3ac875b0eca1b847f284170f8a0a1c2f6824f048e33a2401c3eb0e3f012c38f88031a1e342a401c50107c6130c90047ff86ba054238fc50107c6026c04484a523ea012c0238cb519aa045466744a787c647e4025801d001a1c7c3ff84a710060f14220880519ea20248f286a09013012c8f48edd0ab236ac2a28533101120363c4872d05a920168f783e32402200e280804b098647c23ffc50100961ffc2618cf507d633e23ffc50107c6200c3ff8cf890070fac28083e3009633d43ffc01d001a47d41e2471f87c6140402584bf0e3e480467a471f87c600740068501097e0f1422883eb07de3bc2280c71f0a0247e42ac912b07c6026c04484a508a21ffc427804b1a1a0fa468347ff8a021a6c1f1871f013602248fb84a48a03140438fd20b23f514068fc85010ffe1564895871f0092011c40283ef1d8a3a544018d88900b1564895871f07c6026c04484a5085e12ac32b804b0092011c00c800d1a1a3b046be8e8f1e3602c40cd82110502110422a8f2d194e01642369145005e3f4436f806d04ae05647c18e568fff012c28091f90ab244ac02480470ffe3b846b38e791d6a200e26f821110091ffe02591f90ab244ac024804707da358c7398eb109ae201238fc3e3109d1406280871f07de0fb468b471f8096011c65a811b1a1914068fc801b1006217c78e91e124121564895920b013202240258e8d1caa083c15d88050ffe20341b185010e3d217e02591ed0ab244ac1f1809b0112012c0248047241212ac33185c31bfa0fbc1f68e951b123d3c26f85b910bd37f6025804723fe0ff46fe81151af947fe02580471b0204547004f1d80963c741f683eb1dd93c7677083f91dbd3c6e8ff8f1b07fa3c728ffc3f523fd48361f483ef07da3ca2401c3e300961a844018f319e62482e1f683ef07d63d1a8f0c26d0f71129e04d808908a6478425352098032003416c817701dd47d626191f5240b130c902520787f63c72902c01d001a0f2430a83c4a40300740069200a40718548eb520187920f1430a91f4a3ff0fdc79c51fd8d86219a8fdc04b1e613a3602580491d1e0fe47464e559cae0fe472a4f319e620fe41fd8f389e633cc41fe8f34a3f347e48fd4d0f87f6343a8fdc04d101947e63fc8f50a3ef15448fac019001a03d48eb80f0a3e733546fa4cad995a335466b51f199ea47be1f78cfca3db47b41fe83ed1dc947b677083ef1de947ae1f48ee4a3d3012c0248e7323cf085c77251e5812e0064006816f23560d6407b4d2f8096011c6978113199d478e20f85fca3c3007400686110c1e0f1a8eac09b003a3a627ecc39708293d4636086c910853a663088607084d37fe39382ce9b9b183c2d340ff8b26167a07ec0ff01fa3f626bfd03900d9355630b86a0996340bc16747eda1fa444238fc7ed037e37f215ac71f056921c66a281151b851fe643887f890ab0b1c0f08fec909f215442e8519109d2156282850910a921c604d80970cfa21c23fcc7f91962011c6c380970112073408a8e089963046c0238097011207340938d3490c720944318201101921c633c8580906720cc0928115023e32c2419c8331996046465548338226048469447f98cf21fe404d809709ce160240fc1151bc9200e04d80890956184425247f98ff23354401480f8c22475a401c04b101e04548ea8e0f1bfe0fbc401480f8096011c6c68d7f1a6a0fbc41947f98cf2026c04b80890a4614942c0880f0ff2073443847f9812e026c2c0881f1aaa011c3fc82171b1921c602387f91a69207e40681c10ffd203e04b86790136148c2c08d550cfe19ec4388cd5101e080440f91d499ab025c04481cc8ff3025c0448019001a044c08a81cd23aa335407a832b0ff1355604b80890092011c6aa8115039a3732748cf511d2e3a442d98e989ea33d4479e85b51e7d3d462db85b91ea121c643886bb10c5444e1b19112903f20940e0881ea3bf1c941684cad809601240238115023e32b465a85b7197520ce42a81c11065477608a811f196d476e22886a0a3b30d6435051d786c23d7a6e3c2170442371a8eac0491b9a085c70751d384ba0aea8e8c54f0d41473e06e8ffb0e561e1c8ae51cd99de085c67047f9900a04043fc51cb8422083c714518b83da0b7a758c04b0f23084475844e18f2213827d6c4af23963eb47d5480f8ffe2014406809b0132025c02480470cfe19e43fc880f070e16041b6918aa397037488751c9849a091c8e3c35b06a147160d384ed0215470e2a7818ca383154c26351bf8926407680e8778a37b12141ed51bb9bae))) (q (q (ReplayFast.packedGroup 6 0x45ec8c9c6c10d86281a8bdca430d92283a506ca510d8628328a3c01503f1026e00e809b085944fe3c387b0a1ab120414d90d4a25b0e6c2d34bc5978a43be0eb85a8a1ab0934014842ca0470ee42d34fd39eae0b1c2cb8fae9f6b3d5c7da910e9f47030c2554f3fa25a12e268ac5671e7d2f6668a8bd89f1703141614f61a38e19fc1c34f3f879e3cfa68ac62317a12e1e3108629170d3436310862917a5341e258919299d712c48648fb5096d33962b3917a99bb02e48114c2d890219aa00cc01917d315347b04bc5849a2f0e1479210971b2e3435e86c918452e365a486bb16692e165c286bd0d922f2a5c2cb150d762c825bcc6c91785281650286c914412b865e286c91635006600c91468bf3165c31485f8947f1e0c3e185f693f328fc36386c913f128fe51f86bb0d722cea51fcb5b0d8a2cfa4ffcb2d0d762c8a49bd213148a1af450348ef970a2e3239ecffd0e7a2ce2406c3cf1a191d061828e2a8e7f0114230473d8d762d5a2fac30b1c550e3e3968e2a836f241406f8bdc82c71e0c3e14019836e44fc097854d0836018420891ff2176481c9048019240a17d4350825f04c6465c49b89ff101a089c51f8a4121aa1cf439f87410e4e1f04383816321de33720b1c2c911de2f1c6188b3b01be0dac1688163071e33aa520cae50d7a2b0a51fcc2d0d7a2ce24ffc6790d0a0cbc419493793fe281c49b86c3148524de51f8227082219e4522836b068a1cfc3e090ef1482203633784410b5d17d6030841b240e0064097854d083a089c208880d19ca17d449b844115c2341c5bc8d1495c3089c097880d2412481424e8ae116f2308c35b8c2096f316542fb87c90e86435457286b715c52b865e288ed185a30745708b791672037c1d2836b19fd24de113812f101a4824230839f07922fa468389371a2b308c35c8c1e926f16542fb87c30f921d8c3a1912f03c2435449b4d07985a1adc6154be9a052097c35045f5a41248142088227025e018420d920700322034672854d0d6a483430e86810d061a8412f866f0882127429385f515bf2f243618b148beb2fa42fa87c30f921d8c37c87431a0e2b7c1d2919d1f4617245f34d0796f61b0c57c4ced8d862ce2672c6790a9a106c67286a104be19ec822866897d323b460e8b7917d2037c1d284fb1a0d33964fc86b919bb1b1c59f49f998621af459d480d93fe28ec51f85950bee1f243a18347059627e4342867f237d083640684bc836f06dc10686518d921b0458f420d8cf21aec3648b20837b1adc58f41b7a3fe483c90392090ca24814030841b003242ec2a6841d049e482c3ae86a104be098c8cb9215037a3e2c10685270d9206dc36088c6841b1a0c36486bb0d822d720dec6790cfa486436492170dde06de06f8cd319ca34546808ced19ba34340de81b7051608342378fd2a43319f429452178a1a13e457b5215a42a1b243608a0ea42b19e4909c6c90d7628427c5c4f71f164802908c29b0cd1482e030841b240e006424e920b241a312a907c1d9052e0932625c6c11895483635a86810c9d482e33c86c50d761b245ad520980260044126809d029d481e046808b049a00940a746518a9a194435082630b51481606880f6a403143428784f916d9194689f854d08c21a8412f841b00c2006420e83c9240240a432852018d6a1a04814864ea3ff1534872513f8a9a44fa56fd0d515bd46fe52186b7148946ee43686b710cd44fe13486a08ca319448dd4019853244fc0d48019014546ee35d86c50d9219ac35a8b5a8ca30a6c3285197833e071a6e3c0b3237d04ce0ca8132992b371c8dd4c7b992a31ea8c3c5d5230d452e1d191969cab11e48a541038336040a1b9c28906e51f8e23487e2995b122472a43d78c1a32b201bc03707ad472e10a91ca9e37483478d510b8d3a442a09cc197027146b619391aca0df02b4837513d852644f28fec1a50b0140a63089028845f0a2411747d9816e1f628fdc54b21cd34be2318d2e9a1f06ac68740a9806a02a28bbc67d22ed47e60d0810aa38b034c8e251f78b8a4442809c1b12025453605f914ca173034c85c51838c1e16a23e2c0a70f89454e30485fc90cb0d7c8c1486180fa00fc8f0482d90c220b443291e522a64342040c6130c0e18448fb808f010201fc8f68015085547de30986070c2210a421391ed002a020a8f7d18b23de01fa8fac041099947ce1cd84cca3e310a4213802921ce092a8f7c013002a091c0508426a3db1a6c87351e9a3c201fc041808f21ce10a28f2c05500ae43528f0c03b0999462e046808f048e00a4213514f8536028a895c24705320d427e8c48309ca42fa7c1c6b90d8e212a7a7c1d504053cb606e915c9e3b0d641a74ccd8b96333278cc29104113b76012801103f13b160ea82069d8318242d44eb186b20d42327c481053617ec3274e958ae2150a746c04101ed395e1d3912e9007200c8a78d989cab0fac1434dfd970a2e2c30f8b90970b188c3108b849b570d5412e8f9a929f0e9c1d2894e9b032e2c1d18bae9afb075c0fb4d79873241a2697c39508621052687c47f0a7e15fa674c35f2315335615d86130585333e6678b1509fa2cf2667c4f90a062c7a65ac1ad070d19360ea820a8c97192c050864c995b08f41394ca7807e01ea62bc4ff0a0a142c5e4471f8aaa0632006cc570e3e00341f7804719aa047c69b4c6b8962) (ReplayFast.packedGroup 6 0x1b2460e8ba5074e2774034843d0eda2a9c39387408ceb0e9c034877289770d14354876b01be1a14208899b1366269450c83a714121ca43c284bb0cea12bc34182d303c626da50cc679161926ee8d48728934b1a1420889bb074e28243948785097619d4257868305a20b4c18281e3134928262ca876f0f824832439c8730be126ee33c885893670d1435486850ed6266c4d98679168d26ce3548685068a1dac06f899b136626ec03481590d9247fc2138029004e00540fd808301ee3134501c1dd12ed26ee33c89e2936719e45d5499b8d0243424cacb0914d226cc2e385f503c645a2383c0df14e226ec58385f500d21cac38390de8ed71a04208876b1037286c4cd8a47149a0e9c0348593087a1db43b1859f0b8e19e4528476b8d02018420892291412165450183a7132a01a421e876b0f7e17c430e86b50cce19a41bd837d0cf211d4062881b014526564ca86c91331280e50186c91431282650486c9147548a63618a03141226545058069074e171c21e8cd9a32a466a47cd1ff084d233601e80828d532e1487586a911a60d14918834521d61aa4914841119b2233447c859503c60e9c72b87a90f621efc3b8920d8be221cc21c51e58d9223ca66cc8910d76222a4e5c1e3058e0c2c87e8e56905f0b1c18582ce8d531cf41a29231241a479449b923b1396104406f8159105e1af458381e310320d148ff86a1084e00a400a80f703f6150c66f83490d52336291dc9cb082224dc91c882f80d220bc5c65239961e1b245d449cba41a272c8f2c69f23c948de0f0890e9a130c1c48749cb868a24dc4e580df02b248dc35e89bb074e20641a291ff0d42109c00a839b01ee150c68483490d5233fa91bc345246b2714919c6c913c11dce21e87730e12437e86f812f0a85272e4e786bb139520be0f183a7105d48c64048427245f11d4916c4810ccd20260148015101147fe050808f23fd48ae2cb86290be1240e06282ba91a7240c35d88ec919b234c35d88cc91f323e435d88e8a453228c35d8898a44f0a94244866e97672e9435d8bb2a44b078c16382d2a447267c35d8998a443287435d8a18a43f292c35d8a3aa41b0d148c5920d084e00a45e1cbc3048d483605091ff857620b2404c39b10110d161ad83450d42479629e8354a34b2f148a5c6c10d8622fa8a3c0df0d461b246138aab0b2e0b1c1828e2b0e461b2c2578f7aa1a3037c36086c314de2cdc16385f50b2e1c8c36584af0d062c8a7cec7b10f661cb43c38ced85a619d425d4a21817e01f2439c61d0912199a25ec787097920be72b919508790d161a28bde8ce728a43608a20868b08e41a290eb06b619cc35086790a7a20bc39e8227082224dc5c690cb0f861f1c37c877110e633b447986bd117d33b606f8411044e2e3486587c30e4e33b47b08a6f1c563e0e18389429ec31af43a08aac99db08e411a91c906ee3d82439c6c90d76232458780df074e21ca339c673068a08e44174c2d860e252a339c227068a43ac20885f90d021a143398be9a37e22de3608cec8ce745ec3398859116e037c5e2c8f10d92231a45bc8b7167a2aac61082c7060a432c8d282d0916f1b245a390cb074e1f0c3e386f90ee221ce25e858f8b1e10e242ccb0d0d922e9a339c6c30d8245ec59a88bf14de2cdc58290cb074e037c18585c70ce61f0a425c5b505e521068c785a6905f20bc2d4802704ba20b4213482f8b52169c0f7839b1f1a109a416c475185920660a68542902f078488848158916452a409c475084d0e3e06f838e8feb308427c8bf08fe30e9c7d0444d873a11f421343458a9a439c00cc01921ca111c2d34019803247fc2fb835b21ca113413c8edd06891d0e46083a5116d17de1ad834e868b0d1404f81a9085a3e748a3434582a20d520b2cb331eae2cb200cc5f717d200641a281651f0621cc35e884082cb059440c8345241a0a64877824c868b20645e28165803220643fa822702ca0d14416838d8d921aec42543458032206411387f502ca20b436486c10cf221120b2c05500a61fc440b881321a21f24384874302ca0d141c68814903347fc2fb47f580aa014c40c87f510b220bc86f90db23c9485e04592168bcf154422084c68ba7179c2e9897e9a2b18a468a51f380c200ac07791f2a43b06ec460521b813e0e1a825c061098e13241cd904aa42f054404780270859485600a839b242713344a9c0d101dd006600c85f79ec617da1a3cfb7068d24ee4a986c912752f1e5e386c50d7e2f225e3cbc70d822f722fbc5f717bf484c5c241bd97be1af40de4bdf96421b0c5ef52138cf248463288adea41f48244fc4c4b98961ae435b8c2e9897312c61886bf1865482633c8b3b96761b1c3618ff18d9230ba59dcff10d821afc59d4ff196b21b1459e45f7844e467490485f698933fc435e8c488bef1cf42fb85f98bf2482e36086c30d6e2cfa2fcc5f90d7a1b2461945f996ba1aec59e45f7882219f42fc86bd0d92302c258867b1852165c2fb87c30f060b1c33f8aac8bf327fc257920b167e2cbc2b385350f321f0433d85f9166d482e35d88c91666037c7da5209844e104433c86810d061a14903d2070d821b0c5378b2316722cdc16384af0b2e28fa903d1bf1fa61b246048c27155612c42cb82c7147d3f4e5988b4f167a2cac53c84b11fa548161638faea37f2d543648c2aa33b24dc8cbc67922f7)) (q (ReplayFast.packedGroup 6 0x1a0433c91ed0e0e1db480288b7176230ec33a89ec8edb206c44f4707801a18440b191ed0cf21a143078707232e20d43b688f711a222bc46381e31cae212e8b388ce8edb1b0c3b688c0906b184c41a91ed111d20d630987418d861b044dc470782c6003434d88cb106a0d9c30886790d0a1a043078613082245ec3a08707109619d442c484ba28e2d1a383c0df0d861c1c2ca867513291d0606f886b13c627344d389e9138616541d382c70e820c1439487230f5e1f04397919b109617c2435c6c30d06223241ac61123aa184c34e80610d6a0d3c24086452316028a2fac2272195058e006841123da058c46986110d36294c2fa88350cea2eca41ac60f187a1aec60e45f58c2627ba0b1c93702c617d441a81e3074e395c3d887b30f0e1cb406e8cec906b00343078b8c8beb003441a85f4909b12bc36548358d761af43088b048beb184491c44bd81be3e7489744bb897a1ec20b1c00d02c61aec35e86131371058e006861302c627121a2c1e1122d058e3099232801b12ec2a689b3141a18740b185f5001a408c3418ae10d0210441a28b1915ea2c442cb83cf0be21f0c3d385bb0bae24f21a2c6810d0a0d145bc84110b2e17c43e187271412233a1a2c41115222a3453e8597079e17c43e187a70b76175c494400d897615344d988cb0bea058c50686450c3a106c1a280610822003458b8b1b136a20d43a1400d897626cc2fa81630d0a1a041a2800d13a62f345e88a9303c6233c39487af199a25aa006c54d11962834322861d0d0a106c33c800c8e87407c435400d80c210443a18305109a221424e849f001a028a465c14b0a85221643586c3179d21ae2ca81e30be2441438a484d8d8627523a1c6c3152917d60b189b309761534506861d0d020d142088997144e28942cb85f10f861d8c3d385f51446408c5098683143e0f3c2dd85d7123917d63408a25199a24720b1c9b30976153487387432046058c42685f5118a1b0c33c89008beb1a0c34280df0cf221ac53a8afd164e17d45aa486b81be1b0c55a8b8f17fe1d0427d84af10d5058e2a68683141a187487386850d0210448cb8885119622f44618163114d232e3418a0d0c3a1a1434080df0cf2226c4568afb164a2d3c2fac4fb095e21ac2fa48ad858e037c2cb85f10f861c9c3c185f5095e2caa44dca7914e629b42cb84af09fa2932446c0df138626f44d189b70bea165c163906a910b15343418a0d0c3a439c34286810822221433c86c311fa22bc47181638b2e0b1c2578162910b1a143408679148d1d0e25d854d1366439c3428681068a266c3a1889f111a23d446288fb115a078c2c988cf0e521ebc38b85a10b4617241cf89cb11951d0e2a68a0d0c3a439c3428411110a29442ca85f10f861c9c3b1889b110e078c38a912f093a1d0a44dc6c91136222a528d0e711821b0c33c88f69137078c46788aa910b1a04208889b110a22742ca85f10f861d8c6668874933726cc25d83450822465c4cd867917d1266e2a68a0d0c3a1a1433c899a82c7058c2f84a4d9e7e17c24ddc2c70d95266e06f8681149a26ec2ca85f10f861c9c4cd89c3244a29e24ddcb47168229c42cb89bb0be929363408a478d86451a506c6b521ba150a426c67914190036006884c936726cc5c24a1b858e0b3a4d9c9b321d61bba50cd00d0cdd2816808866e936712ec4d99023126e17e406f8a05143619f435d8af90bf227fc33f84af09f629bc50c84b8943728142fc893701be19f459f85f913fe19fc8878a7b14331e24163872d05a628260ed85a8940b17e449b867d0d7a1b245be80df17de19fc25784fb10d63d824eec86b1c5526ce25d854d1366439c377c9dd0dde22fa4eec6bd23c927460608f730575272e24e902908c20a94031825a937f2aac45c89de8e2b1654897839f08c2199c33780630c3a0a942f8871504b526ce39e8345097624dc2a68411171a236443988d503c6037c20885f90ed60b4c1638a7b134b1aec53748738d7a1b244f081e30d921af42ca80df10e63d8246cc67f0bf11dae2ca87290f8217c430e87af225e0e9446c86bb0ed62be246ccb3f0e561e1c887867d13fd235619b86a11eee1aec4dc489983c616544be831905aa21ce39487af0f8244bc2f883a50c3a21ca444d1571e5921ce333849d16f91f4608087890df604b23b5c49d0ccd1aa65228629147912ee1a286a90d021a14875923109761dac44488d911ae22a445d88d5112e078c2cb88cf0e521ebc2d085c70cf2236a3b5c3450d5248c425d868508221dac3e889d3172a2a4c5e68b1b03c601a446787290e2e1dbc12d922708751f4634284110fa22c5c4da8b0314d6078c03482c710e61ca4167830712791f4634284110d861f4444c86c913a2078c03488730e522a3c467c2c7060a0b3a439c5950ede1f04439843a91730b1c18281e3059d226633c8b968fa31b245e0476b868a48c450284bb868a1aa487586850d0212ec3b587d1119e223447d88ad11ea23141d381e30b260b1c18290fd0b451f46875868511321f4433c88c68fa3104434290eb11321b244d2859511720e9c50486790d0622bc47182c7095e1f424d2d0eb11d122e633c88d091331b0c46088870edb22e44e588a68ed743ac44a86c9113112ee3548681068a10443b584bb0eda2c2c4df8b4316960e9c0f180690b261dce21e91950b451db6208868501be) (ReplayFast.packedGroup 6 0x12f68bd85350e2a10ac0138429013e17e4342868302221a8c39980150052003425e855306ba1a84309860f066207ec0fc884b0f4e1b2453c8b2b13860c242ad81e31c811e9e59e89df15563dec18287a68f8f26fc59e44bd885610a4013848108ea027c04d8151097a1f1a456c1e1113f252c44dc6c912f51f1e00a802700521f1c3b8480998121aec60c4715a2f614d4399800d0bf218442a886a121ca1aa442584110d0a07e42ca833710121c543648a791eea0b1c0f187070f2e3d5c44cc68316551c563088b3d13be2aac0f18714909730243648b30901314d400686112366154423a8f67085a13343eac027002a03ba3e4c03b017a01ea399c73322f51dc689583548e6714d400687330ee210a42158029004e00542fc8685013e1a0c088914b0aa60d7435086130c1e0cc40fd86c30d8210ec5378b2313720c2c3d3c10103c635023b8c6110e6646cc8a547338a6a10440ac87710f4e10a4215809f0902009c0a887c90bf21a0434286b506ce3e4c11390cb0d861b043e18b3714de250c39982c706161f523e4c5350f4e10ac01381590852027c0a8801500520034050809b048e0d543e3c69f23e51e9e00685510c221dc42ca85f90d021a1487286c30d822cdc4dc8a6f0b8e078c163830b23091dc60ac85350f4e10a4215809f004e0e6c0a887710c260d6c4168dab0b5a10ea3d3c00d0c22154487287718d5210ea383c7270ec60b4c38385a282cf1f243e387090ee2059a2ddc5950c5248ac1e785c90f861e9c2dd479b9eba1a523b9c54b098e43ec3a1c39b00860f1a33ac6c911e119ce4f081dd12f914d6339800d0a6a0efc6e64535801a19cc30792310c1e14d2339c00d0ce619d48bd879b0ee6152c2a1814b1012210c3a189c29013152c2a1814b0d92219c4ef87438836184403084110bf2283430e86450e851dce00691fb0cea2f14006854b23f620643cd85950ce619d48bd841110962c3459e89c300d2078c3b9839f23d213340e480ef03762022425c00d0a9647ec40c879b0b2a19cc33a917b08221b244ef8ba703c601a43b9839f23d213340e480ef037220260408c6c8f3707e433ac67322f61b0c21d85f90d821a0434289b9166e19d4537416780d210f40b38707873e035c26646738c26003429ac54b21c9096e619922b184d02062a5804523e90036040800d15c1058e30788088033183c333400d801a19e40408b84801b020400681630ce6212c58f85350c1e1aa400c825a8a6b02043428a6b058e1a0458c85970616003458b85c70a6a006438345359626104421484810d6a1a0c1b38b1109661f5c33b86cb0f361b4c3ef853505ea135c34a484b8102226238ac84b0e29226636188978d922f22339c0810379058e3398081810219e40b1488d858e32c20b1c16317d122168cd91710f611dae2578be2897b184c3334163810200340b186a9003219e425e46a98c1e1daa25ec08102c6183c342800d085210ac918809f105a009c00a839b06b6439434185ad0aae04441978dab01ea05ac4194163810219e4040868302c507e661086c9168d058e8bd800d0102058c00c86850d02104435481f90c3a162425e85950be21f1c3cd8885111a238c4788f5711cd223606f9147113622b45a74885a1a2452a354c61123fd162630891b283f310b41cd80290c22026c03086b506f60df412380a32366127c90b866b06aa02f434f84608033184400c416381021a14340800d082210a421580a10cf200a4341917b02c61a74309824706aa04bc25e859503f216247e986c918122aac25892052191162636086c309fa2c8a0fcc1f91fa6216436483a719d630220fcc6c10d862cbc0fc8b04897b10ec61086c91fa510ee36086c3166907e61d38cea82c7003404084290cf245ec2158029002a104441686850d0619e404780a10d020aec1ad90e50aae07e40b18279044e481a0b1c35b02e609841aa40818e7a003421d8611085610a424085f90cf6184c0508029048e005430781fb0736020420884bd02c61af435d8b8d166e26e4582862903c60e9c729416382c61ea435d921f2446488435483a71cae3ab412a8ca4897b1844215842909023e5c33d86130052005430781fb073611d42088589171a1844309923503c612f45d48c29074e392c72985b31ca112f63648b0f074e12f2439d01b181516262048716897b393c2c48e4c887712f421d91b30ddd21ae18382ce906b302c5d08b73102a304a40dc9e1139227ac40a89ce8edb2c0440a8b5082c71e4c3df81628e2f29145258a1d149e205450b40199ec60062338c3a70ce112f639e8717001a12f43b5c80923fe10b225ec43b0e2e24dc06f8411097a1af435d8b8d0bf226e40f1876b05a60b1c33f8a6e897b10ec38b8937001a10443b6849d171a48d446c81e310e612f41d28b008edb056420891ff085a00a4013801503f603dc06f8b8d246a078c66f8cdb0b12226459f471782b2003400c825a8877003412dd22f0851058e9158a371a0e28f2006c411001a184c307861102c610ec34086850cf247b438b825b112e1c1c46d4717944e1c1c5ed425b8d0219cc3838bd5152a2e5c4ea8bcf163e165c0f18069119e096c39447078d8626d458b8b1914d619d60f185c7058e0c2c3f6443b82c62e1212dc7170ede1f0412d843b0be20a94244861d0cd9058e00686110c1e184c34d841102c6)))) (q (q (ReplayFast.packedGroup 6 0x7621e8b3a8037294c21c8707063a0d7439e89f9170a45b42a78711096219fc40a8413003624dc00e812f1eb61e5c3cc87270f8219ca00ec01b14a627e4307835d096d006e00d8a530e7a10e41ae89f922da153c3888707102a104c307831d170a27bc33e88f5025e33ac1cf85a68037294c39e843906ba27e48b6854f0e221c1c40a867f063a2e14307801b246210f40b8801c8ce719ec46986731559205658286bd175100762098937102a0cb406e8cf680370d744f785131466050409e801b003a265a529c35d0cf20c2c59d916d087a05c4528c685149f0ccc1704a4790b222263618b0488730c745238b8508721c1c523888906161b2435d89370e7a21cc58784130cfa27fc06e8fb4949b12bc8b94a47887219e41854439863a29345c28a4d148e1b2435d87070e7a27e44398849161e10e42898b00949b1b24360831d149a19e458f4a4d8cf2291c36486c10e0e3d445f48b3b1096216421c851315fd291e1ae8a330d921b14383831d028a153c3b7843d142a1a843778e9501ae47b453b8b1d16521564080915d09f212bc8bf4a3d8a3214145b048f58a2a13fc5b5476f86ba05141aa854f0d4223d438b876f10c207343458a39811e160247ac54f0a8a47c48f7918b013e23d2444c35d028a43ac38b888910c127be758835d06aa0a647cd8f8f06560e1c04581a3233227ba51bc51916c9283604f84a4939b14d47ab451386ba2734307843d1b9a16a40a0900a84b7104c1d08a0d19d61e6428985070f821a1c12d49978cfe0d744e6802b132e02641c38f1c9467039c0f882e4944f486434c46f98f2e1be4635486b858e07744354a1d807e062a4e9c4b30ab63eaa444c67f061521861aa910d06a11aa606e88888ce70b1c339886b12f912de25b85a686170c2c3548b3a8edf0d7438b8189233202340478351211647bc82b46a98a9e0d748b6469388fe109a185d17b0616212c348c6c10b1f1b0c597430b8e0e0c2c348831d06ba194459d885917d212c421e8413025e3d6c3cc876f1b9a0e7c2c78cea8d2317e43428aab058e277c18e835d1676218421e812f143a274a21ec60f13dd0c2e18586930d221b042fc8be90d0a1c1c3618b3b160a1aa4209832f1dd50c2e2fc8be90d0a1c1c51386c30d822cec537830b160a183c16384130b4e0e7c21e4a2d8c86126c3334a278d861b0418e8b149447075c41a42f5858e0bd250fc60f0b5d28764bd879703ba37fa25bc5a9008a419221ec35d18d633ac3c28789025e1dbc396843d05a20b3c03180d703b6062c34d85a8887312c4209850d0742122c25b84390ede1e1250bc4b10a6d274e5d389d318123d6c6154a15830e062c05d807e942719445e44a0d89623d6a504c01300520f124fac6850bf127be7cd85a893d70c5c48c832513e92756288851516f5274e60484b11791273e8c38b36939711fc2c049b786162182283c5072402146c62b8bba8a0f141c4e789ca932f26dc4cb4507976e2f242838b62939f13f42898b6a939b0174010877091cf0c6c47349cb96f613ec5f649c982160c024dfc9bf1472156c51949bf8ac2157c51649b78132091a4dac35d11aa0d440d181869367017402f83529337021c04881cd2145265e1ae802b02821dc24cac50b0a3a2daa4b5c08f0af516464b58f0d0b2237c24b5c5870b0a37b249ecdef1e16162c787492980ba016c0c5491d86120c7c49348fb86ba0d4247ac1cd0311239e6168a7891ab061c820818a91970ac453c4815902a0c6c537486195560c1459e4835851e091a40dc1ab0e2d0c761ae8553063a45b49044815860a3e0a3b6c39b084d0c762a9835d0d42183c4fc430b86160c745374733890a0f6238bc1b106a11c1e30a91b28ddf0de41a846a58f2e1e3c7d545358f1e1e5a270c03b00f50036270800d0cf21cf2270c00d17d112f630990e482cf11d4896842681370aac6e8400d801a059c04d842908ea120425e869b0ccd12f60b3800d097a026c21580270852027c7cb867d0cfe0444240867b08ea00641cd8015005219e420886ef098e184c27b852503f6138429a8595099a035c38b86bb0e661c1c3cb87c30be248ac3528c071eaa2f9a383c2c70e4e1c1c16881e31a111c5e41a881b03c61c5c36488150eda2ebc6c0848b1c9920565418b6f0ab604046a3476d960220545874717975230a45f78b7d155a0f3c1d181011aed138690f84e10d762dd45f28c1b1a2a3012270cc0f17e630e45c18ab11846156c2598597058e138204dc09b0c2215448d986ef085a00a4013801523e5059e25e8679097a19ec0b345358e2e1aec29a45bb8202316229aca15147a16ec5174167801a152c2a1814b23f612f490a8535084e023c23a84810032113446581c70dde184c430867d025e10445c6876d0d7a1aec46989b9117e059c582476da46a2354364876d161d23565d48c2917de2df459f88f3079e01a40dc8c749197149420646efa1ca47fa29ac937097a19ec308800d0a9647ec25e85430d42467c20d8411220e19f433f88cb0c22152c3778535171a43948cf9213098e020434b81c911ce1b2435d88d514f6078c0dd83091b81239e47386bd13fe2cdc2dd8af891cf2fbc5be8b3f18520f3c2e481b91c01232e22088ca91a71af49158b369197281485647a783c648da399caa5153216ec53f4715852219a229ac6110a960efc2d780812425) (q (ReplayFast.packedGroup 6 0x5943b58bbe85eb233c3f582f4827f04fc2a14429905a10a2071c0e3028226d2553cb791ec928de5538a3696f303841704a5786d6295a492cb17124a249a5bac60f04962d848a94adf95be472c70a49958a362652112c1dd04492d9e0ee8ff896c3180c31d824496bf03840154b418c063f6c2d44b3386660b7a594c03f1fc52c9e046808f0ca92b7e10c8ade94ff29fc2ff4b1d88f21292584cb090cdd2c6e75e82111d112c5e1b6836f12692c4614f82049617145c28d8b629613129423d866895272a4c46a4a37959a0dbc53c49d593aa28dc5e44b0781d60b9a57ec40515ef1a6457ac67f0659297675b82111cf904ee09d8182860b0dac1b68a5c85eb0db418282f495c333c408f8dda947b144451e4adfa396399a446c88d235a0c7c4a54abf957e0c3c1918930957f29e4189894a94d72afc1b78a6a954f0db41b58a64843f088c10f4aa58442085c7334a93834a061a548c54f0a812a3e16482c714bd2a360e6818294ff0d8c30686030902169c1cd8a7f06c618347af4a7f8d42153c2124a7d92f6080461349c9866a2722383c3630c1a08f42ff8707028a153c2a1835305421acc0d8908a8e0f1c1c529c60d047a17fc3018481225a10924f5c32113d5291e35f8bb88a2b294c28a8a4694a72ef42848b6694a3294c28a8a5094a72c442848af494a313fc57b4a4789fe2dba519c483081927fe5ee84ff18011e3e22286a08d9f12cc20985670d9e1e3a4f0c08d01160e1a4e5c1e303c2245248ecab502022ffa12dc59304b5239e70f8e450bde38f2469c39907b91e3e2b3878e917312c42578be0901304046b3479785260e1a3c7c4b31f5114d61d385348edf1d943bb46ef9f0e47da29ac3a516bd096e3b788b882cb12c42598bba8037096c00d853502ca10ec61045a1a34e3d6a29ac6c10f2e096e0b28be904b620242d0853502ca165437786c30bf226e40f186830d862cbc4fa8b2309661e3a377c25b1012168429a81650bf21a0c604859517da27d425986ee910b18441db9050901347ec4428571101121363bf84b89013221434588088b4305945f4825b02ca16848bd84f70f37154c7e045a18b2a096c426816522f614d41ae80eb05ca076c17083030d86250c2f0879b0b41213629a8165148621342fc4899808a0f1c01481f6909b05941ae825b01d6294229ac6c10a6920261ae8145109a43aa29ac53502ca1aa634185f88a6b05944fa8165101214d45f4889902ca165459d86c90b122cac53c8859058e1aa244cc16522f522368d68a0e8a6b096c2a981650bf2212c0a28e950a6922160a28534909b15cc430453586ba0d448fd86b10a69202612d86c102ca2fa40b2835d01d60b947cd8145025e076c2ca85f90d92212c4a588090b421ea43c98fff113120262e58681169d1f1e42687a884b7059412d85f889770e9c25d8e5684b7096c00d843b04b61e5e00d816503f11e3e53789b71119096e341825a8e7b1b1460b47278e9a1b7a328c6c91385096e0b2825b0ca22fa456f917b0b2a1a144db87270d8626e45918a6f03c612bc446472797da12bc377caab0ede1f1a328c25b02ca19445f486c10d9245ec2ca8b2b138612bc0f1868514f20b1c33b872d11ce0b3a328c1650ca1096e0b2835d0dde1cf45f48b3b0b12291c56f87270d8630245f684ff04b51c9e59c8b23199e1c9a39ec6ef02ca0d7459d86510d821b242c48b3116562d545868ccf04b51bbe1ae8165028a3e6c377871786663e3a37bc2c70fad0d160f183448d53104c37b45f5858e0c2435441658036059433c8b8c82cb19f42fa8a5302ca19e44e5873d102a1c44209867f0e221c5c3c786bd09662c8a3c7c595126e1c4438b86bd164629bc2b3891c8e2f1e3c59f45f58cfa17d4442880914a61c5c0a2812f0bea1af40b2867917522fbc60589e112fa104c25985390f2e1d8c666867b185120262fa8809110b19e47fe48098bea1af4529816506ba29f433c8bef170a13fc44245f58cfa05945298b0516722c8c2fa8717025e051459784b308263d6c33c8799167e1f0433d88d28beb05945298b3906ba29f4404416580360d7435d86c90bea154c3508a330c3619e44e58b33161e1cf420981650cfa1aec36489c51422078c59989ff0af2156c00681f51cb105965998fc302c91bde25986f6946717d42a9835d146517d653e8a530d921aec1ae86790be929f633c89ca94a70d742aa8a33a0ee27be33c89f88ce70cac33949cb8cfa14d24cbc0850f4215aa48ec6f9213922166058ba904b62f2a3c7cc0b13c216545568bef0f1e2912404cb15164613fc393478f83c60b1c259902f119d1dbe163902e8e4f2cbc12d8b048e2f154c07589b485a3037416846f9858e1e0a37bcfaf1ead0d161a2899e8d4b155483b467381d60b820b2c35d161e2cb45ab85f5082612cc2ad80eb02ca0b843cb832b0f1e3eac53d45f5961e2ccc5ab8b210a22096a2f9c31b123916f62ca85f28a6b153c0a2835d21d6151c38b89ca8a271c9437b44e3840216f225bc1010966156c7ff853509c510f623f857a88731be450b431d828a151a185c1e31435096e20983a718d633ac3c2812f0f8217d41aa41bd8966156c3528ffe803b0e9c442401b86ba0c74383843914a6006c1858c490ede00740978c4b2376144c21e81bd096e1adc5d3825b16f512de5d4825b16f910f660586b71011) (ReplayFast.packedGroup 6 0x8b4032806701f9415e02f805d06b60d4a828c05f00ba0d641aa50418cf219ec32a503b8c2a16a22d7c49d0d3e1a741dc84610b5e3fac814502f8c2a169a811c6130d411be625984130df21f0c2f8501f804e430474f8540a03700ac0a68350a023009c11e8d0721663e4c240814d0849403602f806121650f5e11e835b07ae402e13c80bd00f940167c78cdb00823ea27ffc6c116453ed636086bf155128ee3608a6e94071b2455549db9f6a2fb24ccc91f1476077c4cc47a78f4e280c4ed4fb58d922caa7c3c5930b3f3e1c2cf4db1881610347da845588aa36c27fec0ad1a8a10cc6bf48a191b603744504ffb8d92309a7f1caab1fa71b2453c4fc18d92252a7dbc4a10cdd3ed605f840c9f5f18342ff4fa9847a090c0fb4f9d9c9a3c64334470d9cfa35ac1788ed2844b1c341124f9b86c608ca7cbc29d1f9e3e3c1bf4f8d8026419a7c1c03b01053dee30b85a8994b121c6524b4b84020b2c1794ac7937a2d2c1148ac6816302c4108820f1c6502c670d82191cd90216058827f01093dde34d869d03113dd61ae834e9ec3152c3504f5f807a44026c9c043098d331e25991608bbb331c2ee815f1b253d7606885429eb7154c2664d778c6a17f2663c1610bb9056e0b0815b18c9330e76585b71cdd32f65fc84ff17a9321e5a88ac706de29ca633c29d04053156053804e849b0a6c1264c4f840235da61ac47707bd292610f8ade93032604627498798aa330c0ae8cd2930332f40ae8cc68bbb31c40ad8c668b9b17342ee8983131e17144c445e5930624840f189148bb307740ef8a488b9b17942ec89810b9a25fa2ecc5c70bb2261a2f2c5d50bc2179461a45dd8bba30fc2e88c368bbb172c2ee8c428e4345e4051470b8422321a0e1c1c30e161c827aac127024a04546b34d5d824e04546ae4849824e212217dc2fb04113d46017806a9e5b18247964f3f819604d2796cbf311653c360d4834d21613b0e23f91b69977045465d4ebd8a6205421e3c3c7004e03ba756c3ff1af13a8e23a876c9cb7004472d434385960d0a74fc1ab029d3a760d7810e9d2b2e6c0808a889cb7009c1e34d3b9a820bac69d4e599cb239cc1788eca9cb30bbc1768e808eab1d54373493d91d6070446145918b2224f214bc1d9052e080a46ac209013a043a0c3c8d50342061a5e8c0d317a111f623e839d07c122f60e081bb117923ce4798b3f03762322479c1c1037223ca2d5c5470a8616ac72bc39b0d25394e30485fe9ca3107c8604e4f819e0432726c29f0411392e0d6810e9c8b03748ef42b581620ad40274e4188c6125271ec04503f538961ac82e49c4303ac88c4e1f88fe10926ffc55108c115a62b480849bdb089c1a04dd188461502382c2cb219a0da4382873906852e560228b948a6f3edc29b4047808e0d44069802a9b5716e42da8ee49b03090411a801a9ad3184430c82bc99db02e481d425f8bf635a4330829b0bf61204676824d049200a412f8fbd084d35a6758800c8fef017c02d82710fed3516235839707a132be2fe824890db047c08a8cae90cf18dc33448638c6e17fa42ec54b0a85212608a8d4490871fe47fd483b9c561fe68aa910e8deb029c37a45018c2e169a024c0490a021b243fc4837828a43ac1ae90ce8ff3012442187f90cf219f44248561106d20962a1869f06a1207e40f8d6885933b542dc8eca813317ec213409782623ffa025c2c90d95012628088670cfe20ec412850110ce19f442e87f90132025c0258049008e19e433d886d070e218c1b68e8109be353a6bbc2cb06d20bca6a3c63722a5140634785009a2b0d6c86b4d098a7617f2683c60d21b133de30783bb0b4d0dce0ca83729893181c624431d8a9e0c72280cf510a0122162a8888499db17ec86a4ceb8c2a43ca1ebc35b07ad00de05580368287153c0a14cdf8c2e43a266dc35905c1333e2a584c6997f033c8fc4009832a00221b8c18f06e132e60218f9f01e132c61af86a09953190c8714ca5852a44e2502ca050ccd326602d806108bd323e23685331fb12a3602e805b010e02445464c8b86ba017402f80910126422c4d94c89876a169a1c2c1b10709038e2a980e3005531fe04690aa98f7067c1c140f5808603d24dac9b516b931d60d1818298db00ac0a08350911b09e413d82b704990c8644691ad064131ae1948317124d316675881a310c1313631d8bf30cd50966114825898970ed42664c498c6a17fa61ec05d00be0d52616ce9d1c3e095c6444c2398f63a7c64582571c412e560308b94983b30747518c9904aa38c260ecc1d04a2095c6474c1d98fe094c7124c199cb632a412b8ec293430db41b589a0982711e42c04c0f810e024c15d49fd86d227f2605c5c30d0e3e220a1c1430a85301682b854497e70a3c14a85fe97cb183c2d4863517c744d42ff4be1a1fe454a5d8cbb123052f6e1478244941b022c5064bd1834e042a5a0c5a917422d025e6c60f197d2c9e5939086979700e48374bc183ae092a5d9c6bb15560c4c4bd4bb18c1e43fc4674baf804a43125d2cfdb174301142d34b95873600aa5c7cb8f19a6045465c4b8f8226047c6994aa786c22a9a5c1c29d04090c86190832912352de6150865495e7382c08a8d88936b2bcc1b48ab8919f183c8a9860303ae2d82416c325062224ca3b5c54f02861dac3f5c6930a8d1dae2a78a910a86109c0a18f8c82cb))) (q (q (ReplayFast.packedGroup 6 0x2eda640cd33193632041288c90996f315c5f68c570a222eea090cd35196e04846b24d358226046467c4beb8abe2faa21ec1ab0879207e40f8125023234d251bcf55146d03861af80e121f138ce2a68cb09c4f0d8487045ab9d8216aa70dc60904862102709c4fd0fe136fe29684c89b4f154c26484051eb536960ed912e9b471a046d0c67b0bf136760d885809af7183411e86029a9f03b40408e249a7f107c8474769817e01ea119c35d04651c0e233819d0dd11b96150913a826b03cc419400188ce02b42198533026a1c0c38087690dca1054000806c9a6734cc75282551c6534ce12b82531c4d31d60d48c749a3f02dc84b4d1d8c96194c24086028adf162c2b74d0b8d160422672c03307e602ca56cc03307e62b62670c28f0585337614791d287cb0fac059427588ca0f9413a4cab87de4482643c191228909362fd824c990719e41994b0b83222c2a637c3e520f531a626f83d498cb12141f04c5f835a044262dc0c1208d31462318395082d308e32e8cdc9617119c7b6418f831e0a0c3744aed80ae0a247f24ae9835e042a059c0b3009d2b1605c865f092d27562208ea28e8f19e419041c38e8e0e240c781c28a3b275428e8b0a956301040784a63887607e2328c65113bd17762ee8c5094c3321c5768369156526be5588b4906d22ba24d5c9ab14e20dbc56249ab86da0dac53049a3990e0db41b58a62934326844d189ab06de27124d0c9a113520da44d74a37946e378c08c8d32946f046c0958d28936b28dc4da4c0594de0dbc5614b218236048c0938caa91af0d6c46b4add95ba09541288c5e95bb316c1298d3e827f153c09f4ad98166407452f4a978726448207bc04301ed297e2188e4094bb401c24a4a5782963ac2528c9871c86083c73e4987842e087470a421b8436088c70d48d79f2606a41a7489d91ae037444e470b8e16085c1108c828e171c2c64d421f843e2a9452e48a381ba036c451492993161af44a2487b843a085c6df485b86d60db452f483f907e07040dd8878907f250c0dc887a905720ac36488398d7625322f5c57f0bd6028a418c2d70659209e06190428b0747342c1821119cd02c641380b09057250c411c6bd12f9204628a86bd14a1202e1b68a56900f2a5c56c83691641200e56e8a9f06d22cb2278c0510cf213c23fdc60717e618ec33444f18cfa11e47c28581141a06ac728405180a219e4143c28716021b245be42878d7a1aec57c40518c0e199c31a84f1050e0fbc30386670c6a13c414383eb0c0e199c31a84f11e621a5c30386670c6a13c4798880300a218e402486790cfa1fec04585808ff7181c3338639143219bc89c8f7d035e1fea401c6070cce18d4278828707de0fac40247fb9de2361408b8e0489e313c488d42878ff6012430386670c7228643378f31050e014489c8e010d2e04947724051801e008c806805107911fee3fd8f30900343fc1e147fb8092181c3338639143219bc00b91390cf20a1c1fd8dfb0ff61a8425f88010afe06bc08a8d7a9003153c2a68f9f07863b04022811f01e2342a3fec4470a763b0a3fdc0490c0e199c31c8a190cde005c89c83fb1bf60a1c3fd84c310011fee34f80490c0e199c31c8a190cde005c89c8dfb0ff60f0c40183c907361174014908f04d21ff2401c0431003047c68547fd8786181c1e4839b08ba2d8405e91b48ff7181c33786791d82011413687fb0c0e19bc760826d0cce07cc1ac9019119e2ec420f8ff68ff73b040f48a0909ce2d0420f85788fdf03ac1b0855312511d2e4018986802f005c390c6c3107d1b3602d805f2101005e00b88468c0b184433345eb812a0244030805d1809005e00b809500463e022c1c21704423382115c093010e0aec66a8cb081fb18647b14067805e17ac62a874b0db901966ed81151ac100861f78286802f211c33f8065002e019c01087fc80cf005c03280670fde1fec400809301220cdc1b4837f01fa08ac8268c688457024404381c481fb024c048833706fe005c40087fb06d20194043805b00be03f466a82bb04f20d7c19640678ff620040498091010e016c02f8a8d065a41441b082db06fe1ff41b4806701fb08ac3fb40178cf2005a033ccd52091014604a809122be14842bd4021a0a20cb200bc0170122025404380930e42003c010838700a2414482b82bb03e6209a028c091012a019c8bb80170122025404380930e42085c2c1838700c2017c02e80511b3a398c7308533105620e41b4882280a3005c0488095010e024c39082170b06425402e83871a3e018402d805101fa36946d18c651a3a368423683ef014e137c14486cd1a8903f684a809301220e1c10b8017012a021c390806101fa3a0c6a78e810a66137c33e885a8b07024c048838700be01747328e8701fa369a032c0170122025404380930e42018402d8051003e017c02e8679070e19ec33e860522ee0d5c08885830caa201c10b82231cbe39ec6a68e75190a367c7398e7f0b660192403c091012a160c00f811101260e1c00b80870e4220043fd88110ffa202c403836919c9209e10b8221043a384a40ecb6720b609623e7c05f00ba3e4a20cc15f18dd08b630786688457016c02f8c228273184c1ad82768207335433340fd867a209c40e836d1061019e33e858080cb064c065839708d6137c29981030f9e10643ac86ff0eca04e409a84150456) (ReplayFast.packedGroup 6 0x338269dc0cf02150bc60928d3685df0bc41778d3b1a850ea61c983a8a1ab07b47bd50d1895e1d52867c2111aad4336884801aa1930b6c5c74a4d8b26293242ac5cb10a903fe2e580fea18b182435050b18a96133264acd270236375243dc87b1b8a083c6e7470b992a058438550af8a6210927cdc07f03053c3e30b8f9a9d173c5c74585b71e0935ce0758f0e864b0c946b950ab86c601e430c827aa14703ac7ad4cb19f5217da176c61319610bae17682eb1aad267e4cf8e88a073137c6c54f35864a35c2656c24306a928760218a1c986f32b479a8c370bc62e2279ac5d70b962e02656c95b130617244c44805995a201479a50358d7e1b044bc500788223d5a7d2c6c515e117ae24c849f0bd53d4e2e58f529e1f154c2674f018a4a3e9251ac207145f07542d449bf88661f124cccde7022a35aa3d3c7a713311c664df8a2f1469096638c825898f3060c00d838294db094463c49f3a1023ea23ffc53f0ffe0e0a45ac58b116924ae3608c1e8e8b27cc1558b5a87ab11c41ea45ef8bde4252037c4630866124c803806e8dff0dbc5654325864a137c26b8efe864b3c0426c8f0e86230c941888b2b062a24fa188c311061a25c2192c92b153a0c94536429f853e080a1b9c19506e60cf43a286ff026d409655b8b5906d22bc27e3cfc7204a229c18a88c6a04b0c3419288ae9f8f21dc440831110f1143e2ab86a089fb13f4287896e9ef30e6c1dc8e53084d385e234865d092d38367c580a11b31374e6bd84811a0d2ee604f842493ff2ee44ff4dcb8c1a08ec2ff4c8782363832637c11b1b951ffe3ff83568133120404c4a4598de40e485a4a2980aa3de245ac463016e321c81248a5914a28a445a4a2f948a159c5174b6f8abe156c5b742ef85de385a4cfc2ef1ae90d161a2892303be07844cf4c2388d2308a0abc1832386055a02bc05704fe3f926ccc0c50955365e26889950a0a2dea235c46b206a35126b7c66f08ba02f422d45378c2e14da653c23d1ca52db64ca8b6d0a322fb25e2c4d509ae35ba22dc45d194e116a50bc363178916360988fc70b1a285a6cacdd91b2a313a659cd9707da3662568c6c915c528ae3618ac291bb202c568434386d20d0a451c11b1965210645188dd01b228aa29bccdf10810d0e09884b10a6e0d0a452c8a51453374c464836f114d228645080db01b228a2703c683140319f42fc49fd93fa28026ecc3690685374e1b5836911612ce666b81131a6d23b64768dd30cb6381a476c65f0cb23762145cecf1d5e197476a428985160a2472f48c5918a2ce40dc88eca13b264c35d897a935f3d64105829f1ca50b4e8aa82d2935726ac4d7509792a2151a82dc6c517693e167c2905a98d311bc634501f883a407a627c30d189d021602b808499db11a4676476b804a1daa7ecc7ef133531361088c4c88d711ac7ec4b7188062dc284ac43118a12ede0628bb698df11946374e338c3238ca62ac02f18a9218e3038862a117152c2a04e2b82ea38aa840c6090b4d35de3038d7682af069c0ab4455817e1152636c35d18d92d863038b60911b184c4464371816a0dc23b5c0110ed50d161668344989b0a948a145df8c0e31322e9c5df0ba52dce1cc84cc96e311dc3f24b6996d22dcc2b08b709af33e246bc845c9a5f17f43018485229d10f629f843c8edf03bc0798043199d11b623684310b1634bc3b787da9ea3094c7a8507986ba0d8c5ed47e7819e06b43f38fd4a0df14fc0fe4a97853617ec869471d81561c74035463387ce2a5a0cec19d0d5618ca835c29d04111e162c985c709fa1e12462c1bb03822312226c44d0a81419e3098f9aa0cb0c3c1b48e92a0b7416c00d4cd381b6334a82dc61923653eee1b38fba9f6f183c7db47858f0a3e8282bc40f20c61032826c36320453a4e1658fba86a70dec1a94d6d8c324392271c59309c5202628588088fe30e9c3f88785a2a21e1269ec5d704023a4a028c051140931766f481151ad92ede23d90ae96c70ee46e64a3d8c0617f414d865291eb28f447a8b630a122eda56ecd3d15ba3172824cbaf1d19410e08082f6a03b04042894ff784120a741a74f939b9204546a649618da625824e3c13103720da47e390db068519ce1b086728be3104c2d085f0936326c436489c69f0b182c8d94f738c1216b23aac2cb0fa500e601c83a90eaa01b2178ce151c6e0bc46a046618cc21a826acc4e91d3922ee06c80dd117525862c986768fdb171c3f64951829e05540d58540929f253c4a889609a7b018c56e8d3d04ae35626bfc0ad005e35fc8134f6d80c6094c6164f63802600940784f55811a3dca761c029141240ec1e4495192a2253c1d08954944b0b6c892494f929e254244ec89d01b603645124b0186d20dbc5804ea588ea1092751c46d224d3a1e020803d031533668228b79069d10fe1d185c919b210fa741c0d102a1288601d8a209c5702ec03ec03b00f9144e06c8309025a144c7154e6586560b82731c69f05c929461828a6c8bb7180c13c848123710b06303860d058117162ed85c50b9e25522edc9570bb625fa4dbc9b71485086e52882150435398630591e29c83009400881f69c3b183411e835b04f134d62a890769a67181c5d09182996f32dc74d820f1cb932de10b821d1c39315e0738c56993718ec83c4c9186be43e262bc1eb1c491ffe3ff834e8a2f315c65b85170a36)) (q (ReplayFast.packedGroup 6 0x20fc0dd8b1501b633f42fc8f630d02081c4e7488d8d8222fa168c1f1150507f60fe800c84530c5c3478333105e0b4471090d50036460c5e085d51dea3aa429586871d8a39f43618ac7040208a449a418183022232168c6c305a2006c2ea89eb0d2a1f84392868f0d8245ec4dc894316ce2b0a168c6c30d1e20bc1b1899b1c2e17544f583331f36153c2aa82d10a5e3bd2168c5d513d61a543f08725105e1a3c1998049004e10ac77582d116053e6e1b1916c9c2f0d8c2a9916c96273f3c14b8f1c960f2c1c0759070905f10ec361882f0baa0c5c34a87e10f56458c36089b903be250a417c82f06be1a3c19985d5062e1a543f087ab22c6076c16f482f8d8617544f586950fc21c94360868f22f610ec4a181e1105d2c0e581841316250b46168917a9a2f14ac77a4c37821a043c88f8e4b004a02748e4407180e2028a168c2c705a12c4668b811f1c1522ae087911f1c9e022c0d08f9a914f22ac453486590ca185c6448cdf1621230646081b9243a2cd20a3c01f028d14e629c8c36817302e470b4f51814e3d421ebc46707ad407e18491649edb153c86b4f2d8a9a407a3b5c0270ed5176e2ed85fe98470a146114e1b80be386a761c2a51ed935fe2198d7e9a3f004c761418f816a063a2b7c1911a3d0f5e0c8856e838702d40e14001832e000217dc60d07ad0a4614882fa808f26cc0234b418c122d0253fc60d14fd2a9e8068f2c91d32a9c85348c19182070447448ab838222aa783d0eb084e027c07c90ec9c8f0edc2964b0786c22c1a6c8c4b30ea9328e0f482e4925f0c5c49742c584de0b12497c329125d202618b88088deb3bfc7898e4719463c1c01885b30de9287e1dd8a1e836707240d9491986da2462387c4a10e1d29860a5854691af0ae412e88d6828f0d6c1a78351046a051c05149a38c26005c15c8ca90cd126060a380d48833268c530415b9302056c20c8d90a27b438c6e6513b829a1dc256acb0f06d22b52226c44d0b8524261b080e705c104ee0f48f6501ce04ea416c33319b511ce416894d062a29ea0cec473033908a6114890895630b7c1708e41156144e636088aa94771b0c51d495585962552895c6c111d5186630c9060a24f0fec1f78edea24b199c75685c285a70b1c16946b78d6e1b045564ae9819e2ba2817c6c315950ece1d9902e80fb02f403e512390f224d409889408bab482c34085d4a1fb3ecc87e45d58d861b044a185d5166d446e1df902e8ae315c42a05117813a022c15f4503811a028425444fd89fa140a588c0e519212aee5e88aba8e2b18e48db4205840a2c4438a510d98ca199a882c1b912794406349800ca1fb1f9488150f78ab630a2879c49f0932028a387c0170e1d07de014801503ed43b642e847f21d5174e21280290489171e2648405099914e62e985c70ba614e2657ccaf0c0143ae2a5909701a2151a3d3c6c10f4d28e60458a3892cf181c31a866692cb126c25080a28a072594281896686ef1a74334437586ea0ddc05150cd97a23ac2825cd932095039607680e4a19716040d58546a03b04546b24d939b2613226e1c69b0cd12dae068815496031b0461240e581ca00aa495c6bf12552aee067874a85a712bc06f82d309712a0e06880f094cf108c2fe48dd96d2157c2b38b6a9017202c533880b16022aea405c8dd06d2202c5414d719ae204546f74347859608a41a34d438ab63ec25bbc6790bd5144e0dc851295f72ddc57d4b7f8c6e181c34190551a860d4251fc55b09663ec24aac229147d168609884b30b4114e64aa8b7e868f104c2598131068e14e2691d0670aa6348a2d0c5a122b5348e1ae90cc95bb06ec282901c8f7f046c56e44b7826212da2dec7a90f7e16f23b7cf5d0edd328611490ca948b068408748499dca328477c8ef11ad6291476d446b9092370c08d8d22831b14cc235418b831a062a874c0eb19b537566ae8dd48ee71dcc8454aff86c62bfa0c3cbd1030d439e85c8186a1cb12bc37742e59ec60b927a9c1511d063904712470f8c260ae4337453783be333415587b30e1e3d4a024c0490a6d34be0248d2e9c37012470d4c9b8092326a7f0c0491fc12e560248b948dcb01243724f2d80923cb2654c049195132960248ca498db012463640e38092038a553c049154d412e024904aa1c701248c750e18092448a819c0492065437e0249138a1bb012489e42b980920ae2863c049218d41fe024907e916701244594f7d80923df27b2c0491ec9028e02480a28057012401550db8c6e341a846c53d211900762e5801c9cc318dc73050d9a0aa1a142a1911710c5406e1b091088ddf164c37742f985f2392a5bbc6c916ed3c860988d949ca3075c4314db78b2e45ba5c0c6370c222134221866696f718dc3334aff8c3201e413c4259999a077c15582590f65171e2f085c712ad25562ea89548bd717ac57f86c115f1213630386370bf917ae36486c316f512b606b884c87833cac79085331b6d0906024841f211e090c7288b8104820d2c1e083b3203509060248e51029643b420f854d0c0e12b424f85eb193609043004b819ca2107c1a6907296cb020c8c691e08a6b2d9429a8b809ba301246e8802aa1af0d7487b505d8c8e341a6cbc54d20b9350e21e85fc96db365c5b648678c0e219a63dc6070cd5063663d818c96bf067c0b481c4948b137c52240e78092039c5af4ce18182) (ReplayFast.packedGroup 6 0x14ac28b8b3b085a225e1148abf0a3733ec44b8c1e885b18dc2108e4103ee2d842168e21093a004c28d442d97c619aa210c63703d2394c77584211c250556199869f0d3a312c59d899504522afc2668e4102aa2af4216852d0a3214e477a442d910a3944321842c957b08a40e488cd068e177433a44cd899a0eec6df4995989618dc5b090f51ca214b455e85eb0a7226547988f67109939466f5849d1fd619aa5b0ce5116c1312e62581f69dd72d8471088630bbe44ca52bc37d14ad382e1768b3a9bff2aac5f68ae3167a419425782cb1fe9334e61390e517d921b64368b4697f323f45fc8c11012e309a44bc5170a56225c5728cd30ce9307e46380db163d28ce51990568b47145c2d14535a2122cea1c2cdff07090e861d0853493b7382c5da486d95ce0da455747b190da1b1c3648c1e8b473a0c2d187b124221e1c7d089da90db2cd43628b448e0b2eac57388f7155e308460689e300d21c1208cc347023221b2773cf630ee13aa65a38a79169e2c3458f8acd16622cf41d38593059612c428891729d0721641d392108b47168c897859318813a062c984af22e939ae61a8f1a8b7707244e188c714f216ec5864c639d4a199a2ddcb2b1be201a42dd41198232072433a8ae500d2318c42586c902622b8a731c6ad21152c865908b8e868f270c4638a79161a2cac5668b31068e2d52723c3691359349e3638b4e99933fec5a74c9994f204045954bb995c60da45554b598d5232e20decc21181a2fc40de8aae938f3fc45ac486d938626b44d3888f138e276214ccfa705320dfc0148bb88c9315dc09f4421884219242fe478585f600ec70e43e590da33240898d26806300c41f246a9876a039222dc68f0d821b0c9088a6316461aa43c28b36822f3bd40e781c9022d0f260118061010e326422d849d07910e167ef83850a852f6e015842320e5299e2ff805f14ce00aa5b0c6070c6e2d843358bdb10c5388624c88631c2744cc7d3809d17ef15ec82a4b619d4a2d825e9cbad17ee384c5e94dff85420a642ff488b8382222a602c6bf205d222e0dc888a95cb07040dc88f090b72b9442d8c049bab38846f881c111e11dc63b88dd51d0506a61aa81a91d0537c671088c69bd7184424e83b71bfd375604e8247035136de85c8861035a0d42695d0d3070d340e093811b1a550e1e1a7838703530d3c0d483548deb1bd47884cff875e0392657cb5506da2ad25feccff023e37aa438cc6110e2095c6ea4b91a26e30d4333438391ba0e0a55ed107195e00a45b04a6995f22e4252cc6bd166d0e0e681811f1be10dae85c8d5910b904a6094836f06da2af2094ca5906d629a208ec3830315045e08b811d025234da1c1c07f01160e0a5fac0a124352f6678b83ef1e092e5e2da85b31d012cfe40588051e252b965728b3f06d22ab2560c08d011e194a401c4af1f0d0c16182880294a317ec125430594a20dbc1828ac08c4318845ec84fb17ea188c5fe4a6b87f20fb479b470582621c1252dd00b04e50e865cb83a1179d201e4038a6b06d60db452d43a58c16423c6db85fc87430e841d28baa972f0e8c1d28b9696df150c2a4869b16de48b48a44e21837606e459e41179b12045c77a4b9f993617fa468cab70202300208cc11911a1049678583eb1dfd04665698a89173e271c586406580ca049408c8d2a995f0f6c8de9107014232ba5b0c60716c217f2377c6c517da2b8c5558c211812309c16584b30ddd38661228d1c9c170e9c5ee42f185e2266208bc1171c152e762ad8b9c9aa740f4798415b8bba08540ad4ccf9eca322434d8c4a9977006c47d81712035328e82c801a96db130c65c4b039606263259cce0507d638021fecb39023e32ea1fac3f507fa2db2385c70b0b0528f68db8a3c87eb2db41fa83f91e4d31de01383c8887f01a421f4c6198c2045463b4b6d99460fcc1fb8f4696d3154c2aa83c2960f2c1c498492f95561b1455b45198a322db245bc6bf125d201640288b6932b333c4ca851916d126565bb8b6d11ba15e47a54519932a1462095c12b1cf2046c6a6412b825604646a94be197c216d42db8ee697c339cc2d98e7e8a3717fc02f8d7d0a362f8270bcd7d0bfd37f673983eb1ced347668e85fe85f30be48664db785360912686c20102b5328e79483fb1e4530e661c820f042238c261cce6b043238625c9c6af0d192e4602183c896fb085c1118f9296df110c40942f182320bc25b4cf291e360fcc61a8f4695f3009c00a80f09447097451148dd91ba2da45b78b7c900b37f457c4021804220125c3c6bb187123be47783fb07e63b6a28cc5190a122fb25b3c3bf09452c568938ef107d63b92310c6211a1a18a427d8bf6960f04044b84b059776040454a4b0392c6104c4ba4af9970e2e4a563c1011555273e88784af059636da0e7c2df05c201040e7499b9dce39fc2db8efa91df3bc41fb8ed8916f23bc5c8450b8a160e6c2a347eba1f6391c85846a9960a0e9c58a44cf9cc6133a28dc3b31eca40ea285c7eb10b908a6114851b0a161b0c34786a9164508a611488b68fdf1fbc583493583c2286a114c229147522360dd89b8905f42ac6708afe8fdf428c3f783b511d108a68d186c304510b461ac82d0845308a441742d199463e3c66d82d10ee120be41786c1009a2be2417c6c1128508a6361882f0452175467b888d062e1a3c19981c91bce))))) (q (q (q (ReplayFast.packedGroup 6 0x745aa416595d62b6c5778ae715c62b5c569801d895e13e400e415581da2cec176854b02a9058676282de82630804693409781da18342d6809702620bb4730816102ca0d9c173830d1fc603fe1658a630872284c266858f074e32f42c980ff0f521cbc5a585cb095a167a2c7c5a3174d13361658439099a172c66444cd859610e450988591d0619c43988cc90596164c5a59173095b12bc1884439931225c44b684fd1d02258a173c0ed0262025c2d68e6102c2116a0b2c6371a1241520b0c1ed230504c607680970b5a163c2e6813102c2059421c84ad05ce2a52256ce33059627fc5e386c5149e309c5f683a7100510e63fa8bce82cb058409880ed012e16b42c7892f1c660b2c5e381650872310c60089db149910e63628a4f184e3a045f6416598421b1461f41618e0a04c62d68a471f6a1b4c60280ed0b5a025c2c785cd178e38cc34a87e10f021afc495867117a62e642c990d0812f16b4076835f0bd6163c2e686750e0a06f4266813109fa025c0b088f0812f133417389ff02ca025c3db87090d8a309c5f6859304023ec426a85be85cf276454e41318e0a13340b284390606241449782cb026230bc6138cd30b26076c36584ad05cd10e648280970e621edc49785cd0e121cec098c1310d8a3002098c7090262156c7d884390b26166c3778c428e770b2c4bd8c2717da08042c985bf05ee137c7d847098e7a302204bc79517f2164c3aa8a9d1546025c55544cd82ca2f545e488db152a2eec2668bbe8e0b3e9457146758bd616b452380ed0b5a17ac2c785cd180a24ac45b86748da70c5481a46758d2a1f845e386752256164c369875522711b4e25884af11bd19d634a87e10f2a1afc45c86750eaa2aa45508097153519d62c98b008bd716b407682ed1702155a2efc3331a2d163e0f68ec08b1b163c425858d0bbd163e498858f12e910862108ae28b5b03b4306835f1ec203b40aac11902aa06f418684211fa61084165884b0b1e16b42efc8c711c623f42598961189d16b6210884b0b1b1b245a7858d1655163e4c48971110216362c98a3e88432cf4604897b11e204c43f5430d95a22b320aac15514760b8c3608315061a28ac165858f0d862cdc45f8b230b26080425986771f621b4c26b82f6861b0c542f086950fc21f7c39d872f14560c342108b371646164c6c844219bb2313c09888ea861b2cbc6278c0685c71b04361894282ab03b4531811986be07b459940ed823203b41718b3b08420d0c0aa8e61114e1d2a0aac0ed05c605541998119167610841868343968e252c3e38b1e861b226c1868342884308a4730845a85c703b408c833302aa035c59d870504521d2c20382e31e5a2d8c1ee830d0a4e141c20382291dc21b242f58c27079e2fb2203c229167a29e45a78b2b159a2c7c4e78b5485c708a43a5830d04523e0c3a5867505c60aac42c86c900d22aac6138c9304023c6464242e3845219420efc609146903b608c833302aa393c0e48b3b05c603b40fc8abf0ca20d0c69a8e6105ba0d1c45381df1be237021a3cabf039220fc5838d28868719440e48e4f1f0621642dd867515ca01a463840ed82aa0ccc08c8b3b05c6393c2a580ed045218dc44b860721b2385c35886c30d8210ec4a189b914de077c17742e38392393c2a5860f22da0b7467b8ceb0b5a2db451b411996760b8c08c8a03068d04661718b3b02aa035c08c840704522d8c283884b24223efc3bf87890f261c241a18b3d118e163456644078c1e21342108f7310c611042ef8f630489046659d811902a90b8e59d833302aa046469a82dd0c2233ac2d08229157e0b8c1db849d1bd622143e4847d0cd6101c72684f715be265208ccb6b01ae3e0c14c8229023106f60de8c0d15ce04c447b4995932a25ea533cdc5022a3522501c5a11405229e11488a70ca1280e11492110e96298c1a187c78f8e270a186c30d1405276627c8aaa935b13e454a47c794f22d3c5958acd0596164c3e38ccc84b31b2412c89de914f1b24571825984b230aa44bc29710c513f627e897b12e213e44b6488f818a1292382c6371ca61fec38247eb9556309c6ca8ae28e9708a444f4705a266460a2d1c4f9173513362c98d42868708a41a142e3845217ac7ce8b9105c6252c53c8b4f0b462caa171c2e3113619d426687050d920966613825918411c165758a6515b6168e1e78d3c8b43184428dc63710ce199c8169019018a426c5fb4347853208a41a387050d92168214cc6070c6e218c2fe829920aa11fc70f857b005202741224343868619d456886c918122aac7908c26899b1334577434392ea25ec4b8855b068513362668ab4868725d44b6888112620d0c49c44cd982a3c8462042e3922a269c4f489ad111e3c844ec416189f2238a0aac15506660b84171869d0d3e076c59d81c9099a39040fb816104522afc0fc85a30fd614ac28b851a8b4708a42d190fb212e14b4516842682c339040e48ec50c6e398486c88cd0aee053c70b80810a56145c0b0874b1f8d133617082e303921a7c34e81e903e213342958517112e233c31b90d914ce3a7421e80d482c3072464f8e7919f6378c41f8161114e080449e4905920a1b144784a4fa0b62e9a0aac155149d16864ef8bed15c6302461588f10b422e9a4cac97512e224c444084b7127110b64bd8aab184e343447841558d3a0ccc17181c902aa) (q (ReplayFast.packedGroup 6 0x16b648f831b1285168e191831f112916862af897282af34ec0ab459f8d76248a2c7c7d516e503a62a980e9143a3d6a2c6c03d0ed114d67c48d7908bd149e11c8f7488c3027404f865484772dec2fc42379936199a03bc55500ee1cfa03cc07906c6182c2aa882f15fe42ac8898189046e08ec7c580d1058645ac8d78460885b153c0a1842c8a37432451b450f8906121435a431d883e0c7218ac31518d9142e85c88fa8a0f3c0c2dc8e88899b08f41c3431584860d3a171c68f037a1b0c4f5801d03b6464c360920b14de0b1c3f682e2803b07ac00e843a85c71a0459b401d88521a3c17184cd13d60c5400e86b689c714c47b444cd85c6178434784cd059a07841978e42899b1a3c90584bb831645ea1e3c4c91b260f1c26344b78a0a12da120d00d048112c62e584e2895b0c1c49a413b812204ea22dcf5302a50676146819c816f02dc585442d885a3742227c54b0ede43ea222cd7b1ba6109221cc81b0b0110b602e80610a8901be056806e83d707ac214c685241510863608888880f152c0a6850a877b182430187151ca5012e257804a874318a446243478b02109c84543438b02304c243866a86830ef41d88c6c865311ec82243278c6e394a188c7d51e0d0c361b3834085f70d6c11e85da85a31a7c13d42c585f600fc70e42998356028a13bccd9057219b212cd02d0cd5084e35d897683d73b0411441bd8bf2062e342801c82ab00842048b76823b05540c5803d02390596048816483532fc46068c3b198e2eaa0b2c05f010e024c04a91a102c90616171889e82cb005c02d816482e71c844234165990202c43fb4119813e109a04dc08b12d5025e2818f8a81130c9c635401d8d060072041d107237a180200ec01d012e20dc34080891676184c041801d012e295c04d8539145a1c3c4d1409b8136046411482988137022404b854b05da0464114808306661a0455f81c90b9a37546f34089810600741ac8165013604641148083003a025c52b83590e2e353c7208d7d0d0204441a786b11ec234d48458d690b9a1114224844f08fa022416d8abf2302212204dc083013600741ac816586662ac204dc01d012e295c04182c51c82044446681f71626046411483591a9e0ccc6be8681069e2afc3588f612116186c74c902d1f220d1c7c985bb15ca026c0de41198106025c00e835902ca18346cb817303d604620b9c7851c49059604b801d06b2365c0b286071675059600e809701060b144668b1306b205cc08c8041167644245bf837b0d02219c7d9845b113e0594846835482cb0d340b2842c823300741ac8fa9023105ce1ac8f6082330d3c2ff86471725045e2a681848107020c3078b3a8107007404b82c506b207b40418f6106660b42041c01d012e0d646cb801d06b2025c162811703e218247b0868103da2c4c52b8083167618dc5bf9153069a11f4416907505b614ac28b811906222afc19383291012249a08cc1c91cf2378c64f8ef71dc236bc0ae85b91279045e1a786af1ca5025e00e8359012e2ccc0ed8117023206a41148b3b0b12184c833817304ba10a41998c370a56145c55f8ee919b6359c12c80d71d2a247425d8b0482e7025c08c8b3b20ce184c176801d0b120d645998117035241441aa817304ee235c3408229145a084a12ccbab181a104c61d42138a722da4283852707423ca20d4c01d18ae41746838b931961046600e80971676006c303851a822f00741ac8097166607b459d860f0a36006a04bc259003a025c59d83591a6a04640d4830d06861c5c16d825d0452227c1ac81a9052e14ac28b8abf1d6a39e41098116823304641a1c01d16760d6404b8d3504b23b9c59d85a1012d0a6655f8298861b0074199900482cb1b240b242e78b7a458a04bc681012d0b1638b801c84b320b400e41f9894232a20dec9e90402269a0b2c8c7169e343453c4131961a2d542098b30812f00741ac83331f1e336c0b081a9012e04c411e825d045200741998cdb1c9e087c1a34131803a0ccc7c7835919b606a40eb80411afa1dc4307863722a627cc7b38666812f00741998cdb1c9e0d640d481611f1e025c0f6823d04ba17341148abf1d6e35ac73e8b0711a204c44654097803a0ccc7c78cdb06b206a40208d7d03ae1dc404b860920a227cc67f850e812f075c020905116b227ca00ec097003a203c59d41559d0e285204bc01d012e05542a78e0a82ab1a0400e80970a9e0ccc3f781bd02aa2cec80d8683113e05941a14155803a0ccc3f780970a9e0d848b6868302a906f600e8361012e153c29a8228830300f416240978d0206f400e82291676203c04b833305ce1a0c7548a13237e07e42ca86c91bfd059612c8164812f00741998b3b05ce203c0de822906c245b4423868111d205840148027227a14742978097192207b40c04097957e0ccc73c8097042e3bd2173d0670fdd0a6628b85de82ab14ac28b8154837b1a0c00e83611676203c303863705322ccc2ff825d10cd055644f8abf138e0ccc15e8651055a3ad207fc60719810076341801c81db1ed46664097931224c449c898d12da25d458189150b2e12c44aa401d8d02025c00e82291fc50076076809702aa1d2c114801d1c66108407f81bd061a0b2c2c640ff81da025c0aa82290e960074719842106be43e406b86c9080d0076114811902ca03fc1b4886d163e2c3459e8b4f1656) (ReplayFast.packedGroup 6 0x75c02f80e7068244d430d866c81cf031c03c860f00be075c84083b1008a445433386390cde060486e818301ce07ca03cc079018d0f168de90a50ccd031e00d8bc080f3031c03c855503ae0f1480d81f4878b17e48b6907910cd031e03c81d702d6006c69180c7210206f40fa438b8c0e17ec63140c79f3e2e5442685f880f3017c063860f02d6162400d8233210234cc33f90ff078a35dc7e5867d00f2289a063c0c703e905ae0eb8245226a2f0431d86070cd105961fb816481c32cdc35d8b50818f35f401e8041008a00541b08e6501c20e2c046808f21a644cc33d83db018e03040c1834d16fe008414340c7a0360d8406380ff02d631621c5c1d719ba328c1228bc10c7631ea070c0e119ba075c1c582451782028430391d709490e2e00d85890c0e2c22070cd7d00820d84732803d008a023424f80c50186434c89981830c0e401433d8233069a03842858683099e1b2c4a783e507162ff2267c6cb1072250a25bc35b194e08f41a782a10d5e133213ac4371ede09d21bfc08d01160dfa055c0ab00ad118e23184310fb5110e221878e870702741c1445b97de1af459143c39a0635c2192cbc506490e0e04582c2853b0ccc33d80e08497216c492822b8d9225320f8c297070e0a7478e416587de37d208ec0a120550386070811d151a0b6c0b28093010e303c36682c2823b0384048801f021a005c04381c507fa038408e82db03e21304115816483e30b6c0708093010e07c4161816483e30384828811d05b234d48af8095010e1294304882110a2214c4148857096e1fca08ec0870122071400f810d002e003c07883fc81c301e4070824b05ae0b6c0f886a50786419c2a988991c8242c4691811c83e30ccc34b838305f2092c16d81f087070ccc34b824b05b60b5c19980e100f2133c28a8d3521f6396c08683830cf20724284845a8a2b145408681f0899f092c16d84cb099d0e0e5bb880b07020e0a267c24b05b623d438281c916ee202c1c08def05db047c680424b8786389c199869703920f0c03c824b099e0bb4836845b9cb604345c742ed8786092c2678e25077a0ccc03c906d1cb6043433c8508849719ac61a81c907860ef419980e100f2393c16c8d35141a288433884c51f1a0bb48848665040e19e40588c13107e1dcc22d87711966092c89186c90c2a21c448746718cd630d478d83bc8cd70ef4304c3f511a63cc2284c3810c12142418246158a121efc48643c3877a038403c861506c21a941e146158c2a0ef403c81c90a5219ac28a810d164119ae2948704878714a41e187048c2b0ef403c8a6915f20f742948f1a8c13048c4514383839215e41c145a5870e0a4c78e451ba00602747b84515802231da1decb77050d0e96496810112dd03864f7833280f3320c39080790c1e03841b091d10d4a435435085530a5228247cf88f50b5204345ca82db074a1fec8a9863921fa146a1d2c5531f3e1c245948a0d18f20d1e81887e481c30ccc34b80790c1e1c8464185a905ae07a40f682db0d4203843fd83470b4a2ec422383a4868f07b41df90fb077a169489941f183922c82070c60f0d4216a40f6870913aa11440708f9f0e2a155c092ca0d029e304c2a440e183da333c87d871680f30ccc34b812506c21c84641879b068e145430488f503e207b403c80e1021a474430a41f1824a14541a3872119063b040f8879b0c1223d41b0920323a222ac30aca3d20622e3a28ac34719220d1c092879b06c21c844698c83003623d43388f311652128c38f90311f450d1e092879b0e42320c16d90d520763b0415e8d1f040e02c4469801b04960d1c798851516521cea092c3330d2e04921a3c381057a192c402880b1216392475582511d7d049686a81250c121c844698c83057a0d1c16b81e905b607242d28e19013a19ac08786cb127516960e48db716410d1e7608125868e32441a3872111a6320c30a812505ae169440886ef0ce23cc48ed84a28ce30e043258b3e8c431c2c452412599061c841a38615057a192c4698e25070219c4092845513aa347c103824b0162145460e89a10de914561c0864b0a2a18844928bd88e770af45048207049630e460e8912824b0e0439d8125114a1064403830501b6203239dc64b14d6188631085148ce30e04325880510163c4c0918d048c2b192c46983bf21f6128c2bc8f31100a237468d81231e990d1e16d8f7b0e420b641a38b67197218548ed434799061c8472782db068e40ec65c4347857a234c1da83bf098a2d9479889b1068e3c1c39d43478c96072439d85ab02960d1c0508209016220fc33889588e772014325857911ba306408d8d8e8e43320c6e689f88e2f283408780d502a61c56695870f811a420a384c019164e440a382ce6b07e91bbe6db8d2b1eaa2c82369c927020224fa365c3e504420ff235fccd1022634c235bc58f07b9146628c852d039237546f146b188f6194a237ce7308de39ea33ad1891cde0a24376467191da3814708865d1bad096661a83df226e09622d1c5a3131d19ae04680a109563cc2323c96917060d3a30dca5116e9183612a8ea08c17234c2d34603837223822f5c1fb1c7a47d2109c2131309176e33f81bd0bb508de30382368bc3264c2e58c448bbf037c4b645db8cfe0c822d1c31f14a90c6e2d18875063621e22dec6bd17dd16ee89f917c8b5b16b4191831f140d))) (q (q (ReplayFast.packedGroup 6 0x10ae22a83e5099a39da192c3e51cee39ec2338455014a023c02983251a9a066c37486f30eea1e94249842f086e10cc7388e751ed214c42b584d109ae42fc73c432587ca39dc73d846708aa0294047808d010e10ac6e48c5b1cce00bc192804f0dba1df4266cac51cf9129e0178e6700a60f9473b846708aa0294046843300de124c6e3824f04a61dd45248e5f14521c0c8998d9f069a39ba215c05307ca39dc73d8467085613442b7845507ca39dc052808f0eea124c21b8e71217e049c73c442b9cf6064402983e51cee119c22a80a50dd2265c3ba8531092610bc219842a88ab0f9473b844f87f639f2226c5c11cfd10ae7b48e7487eb2a5c72f43e5818637241cac1271cf23e4c045811f19c613bc69d438b9f26047c2748ae919c50da669d8ce2816b014c374871b0dd61b847338a49016a3852192cc4d1ccd0c760548ce2863737247c9811f1faa338a14fca2f053d0c068b38ff885fb0c7400d42fb85ea187c81242f584522d5455a836915dd0a862668d150542341a175cd5307e90b8645780df15290b161928f34850f0e5421a8ea30e4e01b207ac4c301e9004e009909284c72ce41f783fb1bf508de38682eb133d08963158416841b196424a41b38a6215e20d3c52f0a3a33ea0c1d0811af906062f281810bb2272c4ce4181930617644f141679f8619cc14e90e882b7185c383823d1ee60bec69f82c482930cac14e413d8cf2062a09dc5d1055a0804112886a81ef0aac0ee881c8147135426f8d8881032ee459e406780c2183c033912d010210ac212808f013e08da040c0672206183c89682ed01ee343c29e918301021a247e680a30c6a2f946248c0b1032386a051c42709021132040d18301ee14f41768d0f0c1e44b403080810286051409f8f65226a028c816842717e617fc7d98661235605bc46c8166814707bc0f3802a8103460c07b853d0c1e020413686a0810302048c180f70a7a028c80c860f225a04ec5d8813c8277183c89681492176053c07c813a8293420409ed02d084d04ee5d791350c1e44b481684271ef22fcc3308fb305ae20ca051c081230603dc29e82ed1a1e183c89680611032052c7b28e8d001a2fcc7d9816f1066020e196867f066902068c180f70a7a0bb4687860f225a019c0308081014620647b2802b1b9a33dc00681d7010604ec2648287126e04f40c18b14827b176c2f9413b89863cc414340a3a30603dc29e82ed1a1e019c030860f027642b450c84810caa183c50c826d226a020409e8bdb085a3d740a480d306ca028c16b80c1106504f63078a1904da07a47d9901906ca46ac2fc84a70cfa19fc34b911f106504ee07b853d22d903de30785a901ee1a7c09d8542820b39bc10b8ed281ef019c09e860f225a1204213896712ba3d8487f91d102760d440c082ed00c203dc02481ed057206cc08281a1019e0cb40d388a502b6092a0d3cc5306362b8207bc067027a183c8968481084e259c4ae8f6123a20a546e6835105da3ecc80c80f7004a2ebc0d380d50f720c04032824b16fa0bc20d3c0cf05c20bf4199867d021d03de0308f6501ee05be685810a81ef03dc0b741838d2e17e20b7c1670d1619fc4e44167865a20ca09ec60f00ce199a09dc53f0a7616ac3078067143245b41368fd708fe0bb45008580820f0d5c1b2406785da2364033407fa26a19a2033c16f0942183c0b38cf721021014760804503b611d48db813b05da01842cc820d00ce00940eb81e903ce394c5cf807f0c76198c09f80f7020e067c0d38b20820f04fc0308825036603ec82381830496314c43c888310ee0bd443a406787fe213c250840507c6011423a91b700c22e54216845504c620943fd89650716411c083868d0d1e019c3318be280cf033c32b818300ce201c18288a509fe2aea033c13d1be6019c63941838c42060a1c5c4f501aa1a343d6869884c705240f9420d9f9a07545e689ae82df183c0b390811d8211d48db813b10021c3c2a5885d02de07548258f4f0cfe1a2c296416f82de19fc17685f882df183c0b39081073611d476091b7100204ec42e875d109e152c3f282ed041a447c346916d02de130c34b883282df412c0f4885d21f605bc227422d9d1e135c6a8420d85da280209dc13b05da13c42fc413b827601840f9c7fb12c904ee23a9081236e14fc760804503b61ff41cd839f05da166404e81a5035e15cc506840519ee07cc1168635013245b48a688d90c9a1a3434c82d706ae04ec1e18305100e13e442d41839636088410b8e6882770c0c34783e30cae2bcc63082630306035c106813b00cd0836403885b0d7608344fe8a1084c703cc59041f3a1023b04022860f0cc619942ff82631f3243bc75881f285db183c17690550c6e11fc84086670cd246dc2bb8aa686830cbc28c42ed8c1e44b4213869309021ad2028c60f00a10ace1b0835f13a102d605a8257209e06e415940898bb6022455f416b927a44140dd8b36827b049c176413b9d76084474240e789da043203cc9790d92252203bc079007a184424e807716c635f2063cc11154608044ba403d80f2039c6be8041007a05ac0638d81002a3db409d860706ba011402f85f90cfa0e2c6bb834112ca04f463a835086834434204413b87162132073c07903ae017c0639081008a0ec40738f5f0942126c0b58d8106822594870813b03e5039e03c80c72102) (ReplayFast.packedGroup 6 0x397c141828d049e399c73f825f057d001673980551cbe0a240998aed0de2001c002875b0e2608bc1e8824f1bfa2ca48c44059867a01542b2833d00aa04dc1b987010ad100c67378245049e09841328e6714920e240e189410ab624fa001c0031cf204ac0918ce30116033c0b7400380de32141f28e77006239cc2328003011e023404380751b92437c7338059010e023c001808d00de01d46e490df1cce321422a8073085e000c0378c8507ca39dc2198e75086e39c472b8087011e023403a8dc921be399c3bc8085091e139c8fe80ff043e19e4360898e810b0f9473b80311ce6119422a84cc80eb06d4034406f800602ec034c38b1b9100c6001845507ca39dc7e884e51ce239f40188c85017a087c73387490cbe1b6c56c87bd1cea11f42d885d50bd100c604780031cfa3f4473884e508aa0f9473b80a5086e00c473380c100d201bc73f85c108fa39d43568a5f0cae3daa037c469041901a66e487770dc2133c18e403180063f4473883e51cee10dc73e84e5054a197c10f805915b211a42268e7480070f9473b808f0116023473d84670006162c6e490c701823214733803100b311541f28e77014a39f427a865f202d00c600180311ce6022c046808f07ca39dc73d858b1b92431c64285851cf210dc738805789d642fa018c08b011a023c1f28e771cf6162c6e490c7190a00bc0608e6708aa00c473a8057085e123c21b80591ce239fc1cd91b7050a109c0348c4d056901a673b84371ce2399c12b825300d2385472f804503ae10b410f866d10fd015e0188e750116023404783e51cee162c6e490c7190a014c0608e6708ce115402b824f04ae094c70a8e5f152e434c73f85ed050a197461187e30ac618c43bd40578116023404783e51cee162c6e490c7190a030473384550f8a01cc371403187ca39dc2c58dc90182399c045808d011e431c642846708aa0e5c2198031137e1b8c36f875b0e9a35142ad841480630f9473b843308aa0294046824f04ae094c70a8e5f21a617b420b87670e9a1b643ba8c55055a1252001c3e51cee39ec2338455015239cc0018c8500ae37240608e67005e00c473a8433094e01bc1538dc6806300bc0608e6700620f9473b846708aa029402c84931b8e1ddc52486e10f8a093c12983f480b30304733805307ca39dc2338455014a023c045842f086e01647388e5f073609fc21385ed00ea3fa438986eb2362065c6a68d9f01a605ba03ac25304fe08c40e981d11c2a2e5403980ab032e066c6cf80d31a9901ce36c84f480b310bc21b8099073639c202bc1b5072900fe7c9811f0636338c3458d3a80630f9473b846708aa029473f80311cce03046e4803f1cea0e5c2198493116a1de43bb80570eca089201fce7f0062399c0608dc908aa0f9473b808b007e01643ec87790eea015c3ce862d07ae3e4c08f84d106d101660188e67018237240c883e51cee119c22a80a5011e189431382751ce2015c3bc879f092615b42178531236d015e22a808b0eb60f5463484d11a9a047c1b4403f9b9239fc02983e51cee115405b86591cf900c602983e51cee119c22a80a501160a1405c87750dd21c0c514819b1cde367c6a680d305fe0422001c0a91ce639ec22a83e51cee02f405d8e671b92000c73a8059006239fc142865d016d00c673a83970176372405e8e6707ca39dc73d846708aa029430e803f1ce200c4217807308ae124c45a8777050609fc3b28e6f1cbe323c7868d9e807f119c01984630862371c3bc8777116a088410c87530eca09fc1d582e7212900c673a80590176372405e8e6707ca39dc22a80311cbe09fc05b865f1cf900c601f8e750176372405e8e6708aa0f9473b808d010e015c018826503ae46348698d7d00ee39f410f8b410cbe25641d88908806329240188e1480af01641f28e7708ce115405286d50dba1d5c0c7877d204e39bc24b85b10cae1abc5604003817637240c880bd1cce0f9473b846708aa029400186d50dba1b643ab877d00ae01d424980b91cbe0e4421780991cfd000e05e8e6707ca39dc23384550006133203ac45507ca39dc05e8e67017239fc23380a5092610bc24b8657017637240c8808f01160f443e584d109be16c46a6864f1582397c35180850f4215b42988425004e1a140884003817637241f28e7708ce115405287790eea1d6c03a856f1452000c7c98d9f07a213445e84075817a399c1f28e77011e0a0c142827f1cde39fc72f85fb00ea109c8c58029072209a412687cb0d5e16c466c4075817a399c13f8e5f050a39fc1f280751ced02a61f28e771cf6119c19280a91cea0e742748c85017a399c142827f085639fc72f877901321b6403ac07508962a5c7388a4919c913a673d83e51cee119c27486e70efa10ac27c44e99cf60c940548e7507ca39dc23384e909f3399c0608dc9099e047c67144e9873a1154142827f085639fc72f877901321b642178c55054e1f12226c44d08f9133e6e4808b09f102a61f28e7708ce022c26787790eee1b6437084e91cce02f40608c851b9210cc0548ce309f3049c7c98e7909da34ea274c455050639bc2748c8509eb313462a44e98176372408f8f930fce338a267c45507ca39dc05284930866321405e84cd1ccd0c961f28e771cf6119c22a8325190a02f405d8e67099a37241f28e7708ce02943ba8a29024e3e4c6cf91c51cf1)) (q (ReplayFast.packedGroup 6 0x2e24386b316f100268658578800f0044878807a800b14c47b3400381e603c40208f8e800300040028dc90256068400181cc800300146e481c9000239dc0038c85005e029c00181590012002c25584a308ee11d423d842f1ce639d473f806d072e1b8c3ad8cab1cf9002e0028dc9000239dc73e800b07ee0fbc7388e731d5a2dc427685550c2235340898ce302ee1a82005c00902b200146e480011cee001c642802f014e002c00b8b71085e1554308806d0a6a1b8c27686d91a9a13d40898e6719c605dc33240179cfe39f432b8007190a029c02980011cee00146e485c317c2255c10f90851cde06744138e7a8017001c642802f014e000473b80051b922edc23d8e670fca13d421790908013001c642802f000239dc0028dc900060f8c20184051cfa005c0048657093a126c00586630dca399c10f8e6f05060ad4127825304ae397c01e8e148017000473b849d0cae39c47398e7d07c605640038c85005e029c0028dc91cfe2f8423886330eb21d7c3b086e10f461b74036806b09ea315421a824f1cce261c73a909900ee3734737828903ee18bc2f688128013000473b84051ce2100c73983931cfa0f8c0ac80051b92001c642800909ea146c7334009800e321401780a7000239dc00186d50dae1d5c370912100da39fc217847b0951001e0028dc9000e00146e48003038e00146e481a11a9a044c8548ce2800300146e481c9000200146e48007800605d46718113207e3532000c00b1ce2000400f809f0256015c64280051b92007c0cf8d9f034a39ec73984891bfa00046a684df006239d40058e710256044c67184c30196068c73780330122001c04f80ad00a639f4016800902b205dc0bc81330cc2338472f40099cde367c0798f6315f23ac48a4824d0bda002472f403188660632016ce7f17c219640ce401f806600148018dc8800300cc01f8031000212246fe8e73000a372465f8ce3190a2f446cf815f0342042c00f8007006a043c0018e7d0baa00b473a803917c2170c33f8b8880630f8c0008e73000a372401f8cbf19c632145e88d9f02be00cc0d0810b003e001c01a810f000639f42ea802d1cea00e45f085c30cfe3322016c4331afe00b42e88030800300146e4803f197e338c6428bd11b3e057c0d0810b0192002c738800108020112000c4f31f1239ec0008e74807f00146e481a10d163f54671803f09da01160918e78807f32140028dc903421a2c7ea8ce3006a42e46cf815f0066042400f800709a202b42448e73007e39d46fe8ffc807f00146e481a11faa338c01a90b91b3e057c08480c9004a000c01f8e6f032a04cc72f828f00de142c0e2403f8342042400f90dd0d062fd201cc2950902411a019c44f00660564642802f1cce00e470a8a49209e4024059403980660564642800b1ce200bc73380ad008a00fc73a8061073613d436b86e11ea201ac72f824f007100fe0028dc9007e35340d08c85000610cc10f802c807f00cc0ac8c85001639c40178e67015a044c67180431cfa087c00b83fb01661b5c370904f22523d440358e151cea397c127839b0073075c4848fda806f033c07a4033800a07246e44031815a2974036402d805e02cc36b86e1015a3f74036400b87e632140028dc9001600b40489002805b00146e48007086e02b4016824f216a1b9c3be84950cae146a016c0051b9242147378007086e02b40298003005a05645e586df0dce1d343be84950cae0afc88b827d051e0a5437487031cbe39fc0cc81951cf617bc6a68d9f1cea034c3ff402d800a27446e4400b9cce321403984370dc61d9c3bc87c5006e33b412782531c2a39fc72f81d7152e0a6c1238e750bda3142003c46908ce39fc6528e7a800b06d408f81271f26338c73c80cf00d239ec00284ed01ce042c5e88689013e367c831847d07be39c473a84030a6611b473b4005836a049c73c80691cf6064408f8ce31f26033c0578e7308de01d46cf803f013a06b40028007096a130c42e8e71231200cc1c9800b01de1f5401d8c8502ba0a1c01c84371cea10bc7528e76801700cc0d68e6f013a367c02a8191019e02bc758800b05be076c0168feb203244d4642824f05120574810402d872600cc02a8191015e399c141818f1fca1bb43a7875b154a0eb41e883d309a2136c0868fed05d20cec1b8400b80060b741af84e10576321473382830169001e6cf8055019e000c07880f31ec6073c016804100863ac41af82450576292433a4005819e001407584ef021a19fc2954005835a23ec06780f51ce24624277810d0d0a0ba409f867f0a5639cc1c9803302b206b4737809f013a367c2378e7b032202bc0da84b5098200146428189000e0a1c01c836300b239d421785d2800b12d40ac81ad1cde02747398191015e001426d805900620e4c01981ad1cde027c02a8191015e075c04283d300161b5c0278a4904c24062005c1d71c2a074401483931cde01543a8800b07520eb4066842f0b3616742129141206e39d43f48e66810b1d643ad87511fca0ea4141842f2282399a002c4b51ce60e4c0198e6f032202bc83d80050eb21d8401887190ea21b740eb83ad009e078470a403f836a00fa03ac1b51f262f4434590b880b3397c144805880df014c122824d049e39fc035828d1fcd001e6cf8e6f005e014c73d8003050e41ec73a87590eb61b845768fe500d6) (ReplayFast.packedGroup 6 0x262c25784fb060e27720e1c8ff01be2f5a0d6c6bb01fd06a62c783d8831f07240c741a7a26a4014511419f81a242dc0b4800280b30c4c02c419d84022a120cdc525025506663638c24832f31bc69241959bee046c6964191990e34e20c7c93b107e098a0c6c88b111a221a0c5c2b70c8a19a20c0c76b06c905be2c984ad03c2172c8b4416182c200020b6c67b0d2e182c58a4165895e3e842cb87870ded057e35d8679045505760e4883f010305940404069a01a01a205bc0b7220104ee183813a81ef0c6407b415b8842216209fc0c3163904de0c98f3e82633f0c833829d0fdd04ae195867d053904160828223042a3a22085c35b0541034e2d6867b01a501fe03f8ec081a703fc1968cdf040e185c00080d302121a6433c867d2306169c0958131016a042c42d85f70267097433483290cdd02d61c08bf506b6336461e80b482631004305412b896e0e0442d807f0c72418c085c01f14b230a2069c2291d82076c25b80bd1ff21c8c39c80d3109a41cc42d8dec81a708a476081db210212dc05e8ff90e461ce430b868f01a6110411d40d380ce034c1c0410994fa2aaa083c1131b0903fe49b91930cf2290a069c637064e454c113830d05d901a6034815a819b1d144c840cb855a0abc4a640c99abe044c67740bd95861b0c5718679148102ee4d38e47138502e645d8894810338041f48df8807b149405d884b0a4a17e405e803d0a4a062c8bd808103b6287c4568a62810314946ea8089031645ec28f84f701721b2447880d905aa1cac368812d0d0a020205cc525031645ec28f8b3d1656231c56e80b8807b02f467b8d2320ce192406486850a4a0dac01e408199321b245638bec807b062c198808903ea350401e808d06fe00fc71b82ef1fa6020201ec1cd0079032605e906719ee14940c58180817b149459d40bb8a4a2cec29280bb0196032428f85250176032c5f684b3019a02f455540cd8a4a17e428f852517da04042a884f720ee1a046138b3d0a26285c67b89df04b63082065c8850822147c29286c901a62cac4e689d2817702ec06580cd01a714942fc86c90171033629280cd097614942fc40cd8a4a17e418485310a3e14940668bff0ab6274c56e878d12021c943ca8cf720ce286c0d481e313d90336364851f0a4a33dc3408cc9019a12cc59540cd8c6e181c0668bf110aa25c2066c9d30f1a1e5480385fc8197147c2928bed096633dc61080bd1556032c52183090bf21a04613859313761c8c80f830b11e2419c4ef40cb8a4a06f2064c1bd148502f629289f48177147c29284f701762e9c5f680c9017a27d455540bd8d9e30cc0c580bd14850326292859519ee308205ec2c7061212cc20986f9213e1f4c30e85590e623eec35a40bb8a3e14943648b2b0d761b2429280bb141e062c5ae40bb8d9202ec2f685310a4a04c44638f5720ce33dc691879913862d1c56687c1194102ee35d86c90a4a2b745ae80b98d0a29e205bc00b03f902d646b866881672e842d440af9206199a056c2e113f5024e04980950ca901fe303807f1ca502ae012913a801f33244b883cf12b5002e05586110a9a476400781f5015a002c006854080ab0154499400b8a9a003c055861123b20bf40fa800b015e440c7f5845c815f003c055854d0c22476417e81f522da002c05783bf0b5e02b424c80b30ae219e4342832104520d02059d049001219f4345832104520cb445081a6815f02bc861400b8a9a003c055861123b20bf40fa916d015a3f2c030841b20de02dc083800b06f21acc05a8666801736743438a05001602ca05bc1d7178502be2c6845e815b3984120402d805a0002007d183001d02a61a2898513ca0774525400f8c2215340578d3f01524764006841d20de106c055801b001e02b41ab837906ea127c3448a04815b18442a680af1a7e02a48ec800d083a41bc055801b001e02b41ab80b5a02602ce83f8668815b153430880af1a7e02a48ec800d083a41bc302901306ad02a605580af1a7e006c007854d14c202a2007c6110a9a003a054c0af1a7e1844055801b0a9a02cc24f90f3016a02a40e58681003647642a383490d12190433d822906420cbc0c08dc11c6e239c65780ac816b184405580af1a7e02cc2a6849d23b202dc8ec8541182619f434580b4816f1a1433c80b586420cbc29c82290302390a059c0af1a7e1844055801b0a9a35ba007c00f22be0f22057c54d0c2202bc1a586a0815f184405580af083e2f0c11f841d00be2dbc05986110aee43cc3568666816702bc20f8611083602cc6d08a04816702ac057841f0c22106c24f8da1178608fc82282bb0cd102be308854d0d420d2c86040ad96ba30cc0df890681570d6c054c6111f7901160228000814b0c4c03a4085814a0c840c580850626264a052c5db1765021e03a830f0626250a03ac5db00ea29bc191892c810b176c0c58473157101de364807280eb1b2404486790bb601ce35d8a7a80df036c06c89f680db027c04780a1012a33547be82c280d335ec0f381ef2022108c015403b807603440b680ee80b308040004057a05a40648194015805200540fd40558d7624b2029c35919ba1692027c2111d7101160168cc8807f1a04104403d822a370201cc7a7030100d615e821e8067062c19640318062088410c8e5c80633b1c10e8e34805b36ac4cd401f99863b4a00bc1ab1ef9)))) (q (q (ReplayFast.packedGroup 6 0x118466485b51da90126059806d035e06ac04f8091028204cc30b857902ca474408b867b016a012412080d480db050430b818b00da16020c5c67d02cb17e40a0c6811ef61a1433c80f2826704cc7bd406d88f201b41a141338c2e09b433784790cd2381c34f850113aa1ab400440f3845207ea059c0b306b6206c0798017187a185c343813308f20ae466c866882670d6c00b80b3187a03cc343881b0266121c00c413386b609da079c35b002e02cc61e86171472206c6098f7c816b28e458e8a04816702cc3458f7b01661a1c0798235002e0d6c30b80b5069d03ce05980170d0e185c099801706b60e1a059c01706b6185c2d48501016603cc0a0867b0d1205941cc83d90e6641a4050866d04ba0e1a0b2c32f04520d6c61e85c30c7e235c10f909c8283005c0a0835b0c2e16a4099834e8283050430b85a9002e02d20a0c01711b103ce1ad8cdf0c8e0d6c66f868918ce0a5c1a740b381e619ec05940f38c2e16a400b835b01e6322c024814102660d52079ccf716c600343e7804901e605342a440b3802e17e204dcf010461005e34186850452059400b86170a0216a434080b30d5e15f433340178a02185c2d4818b0d02005c35a864320c602ca00bc35b1366185c04d8351048a005a0b2c6830d0a185c0c58cdf040614040b2863d22490596280839f0c2e1a140c58cdf04060d6c7b0867904520c841978cc904b600040b28109038a071c7e941fb99920c84762832f000204247e982011f8107164fd8201124106fe0fe8cc90212080453c81bf115d024e80680928387185c808823d2166012487f4181964a1b245f3416395f6076c0b18bdf14162c9414d8a7305a6230a028c06d00a1058e0fd86bd03860712088cb970a0d03ce1ad8557204503361ae831481773c542c38df2801f1a0c022868504520604340802b027a003c3a3825a801f02ec6e6839f0056003c3c08fa117bd003e07980a5019a01143428229027a060400781110402000433c832e822319e47e9400f8e6203340078367008a1a14114813d01fe03dc33c8aaa81ef02947dc40f3808a1a141148dcd073e1a04015813d01ed0336022868504521a0433c8cc881771a1409e8681030201141148679065e0a82007c13d008a1a143408181057e02ec005816301e6183c3058dcd00563e7c06681110cf208a400740f38d021a143078a2d01e502ee01586850d0206040228229048e096c09e8dcd073e02ec07bc67902c902ee123813d0cf208a41978cc9020a000417a80bb040227ec53c80f714c9096e09e8679065e13f412d8000857f460c0228685045204f43408fcb0166143c1f04165999225c4498896d131a0594490425b9992042410089ad153907ae2cb85f083ab1d0432840af815e19a20c0c60f145e1a0410240f3827a19e41978321008a08a4341802b0c1e3e746648dcd20c600b435680f2818f04f406340f39522031a066c08b20322c22063c321066a03ca007c32f0642332412d80010212031c00783cf04022a02063cd631cb23f4a015c681008a1a141148cf70c1e32242d483c5005602ce340867919921a14341813d06420cbc762802d00021ab4063824c805733dc340860f19120f142d480b30b4e446c33c80450d0a08a4664813d22be3d84066802b03aa0c8419788f91cc600b2066c40703010116341813d0d0a18dc33c832f064e1a047ac83211a8e11f402283270c1e04f45d281ea810f021c37440cb819a032c4e282b1122d0aee0918cd6856f47ac76d42b58cfe06f2153cd5d19290a8612d8cc883bb3b140ee429b9632143459b42998dfe2d6a14ac13d0702278402941a79f1e069c78e428d81fe04f455642898abe159c54c428790e61aec38842858d2219e442542158d82085203fc63700fd054676e815083df07bc636428384a6095c711427f8bce109a12acc2d1d860954714427d8d2e0cca13ac2171a95060e0c190d284d309a475c865f1de509a632c865b1d650996132888084cf099c6be403f807e1a0433c8cc90ba20c1c342813d065e071c83582971c9a17dc7d78ed305f63bea01fc6810cf233243428683027a01e418f8ab718020804163832f038e41ac14b803f1c9a081c2fb8faf013a028435a8025005240945788c471d3e04441f082f31b523a9c2cb8d611d961cc426e833e81bf25c4440896d01be210c8878a65071e1e2210ac0ff151e0852132c5df1241098e6648aaf126227ec53281e10602073a063ccc9018e04242ad825a84bf1fe416a425b953a28c40e38970849b3be42db8ee2848f04f43a3424588f20a620e7c5cb102d03ce07981c91baa073a120c31101e508be0938190810f021c361822e84773224222406980d2294a118cb630aad058e0b180b6845f20f43608087810e21143648868810f19e41c6883d0d7a21ba042c0ff027a25f203ac07506120c5c0428087014a19e42cf4225a3ba1afa044c089066607246f38dd505c62302111cc2504022aa210ed00f04f5085616780fe841b087c477893a803b00740e483351baa00046ee8dc11bbe31c4107843512c507f64a58881037e25ea0e7c8a11995046e579811b039d07ee36480fe83df149c00d41e79b26254c26441e3996e3c6401841dd852e3c6413941d389063e020e8c08d0fb9073e0938d3680df01bc45480dd1125072e76e8a24838f08041838000838b2fec5598bd71716) (q (ReplayFast.packedGroup 6 0x68c7f942159b4a09ea0afd1fb018d012e025815e837f012c0df41c580960712084c04b021100f6025803c840b012c66441fd809617820fdc04b17d907b6025897a83d3012c4c941e580962d720e6c04b1865071e0258a648387012c49c41b78096252a0d8c5c90779050e6d98f150a663c2207bc143018d01a614b906b1ee9012e02580690d1e03dc8d141ab8356279c15889bc83570aac1568b4c833f1b245a4418b8a82031a0b6c85d018d0596174812915a9058e06d917d09fe1f420afc03d0a5905761af81e505c9055e1ac8cdb033e316208bc69b05a102b659180ad0d7619e459640ad9ffe2caa044d19f02ba02b47e484f7022e17540ab80750d2a1f843928089076e08a47b981db0429057609e913116c602b60ab80ad022d02267c2811702ae08a41db90810baa022208bc3b70aa241f408b84c682af467c4fa4153877a23bc15b84770351053e2a680c6828302948f3413b9a46128a099c5cf077904c615a829c81ef01142fc40df891a0ef2063c285050d02b6171843a80ff04ac34c4069885208a2025c43b08520b8a01fc685007e0b8c33c8a63007e1a141148679008a2cea01fc03f027a465a01fc6790d0233243428683009601fc32b80c701be2fb4555897b0276277c01f8ba701ee02f403480ad185620dc30f85970df2302201fc67912f61a1455580fd007d03de33c868317da04f434289b7239d037e362807e818f01fc32b8679178d01fe0258679018e2f7406f80458c6e0114653807e81bf19e4342813d00d9031e02586790d02332409886850d06031c03c8ab718020b1c25780df066e04cc62385970f061f4c3eb86770f861cc43c3872d01ee12e44358367036e27c47bf834f106e03f41138c1722b22ed2099c6790d0a2adc03c86811992077c01981c681bf19e409e85a30d0630048e78af0818f012c33c813d0d0a031c03f806d80da003a063c04b01be011400d8679018d037e3428679027a436c03640ad8cae00fa025c04b0cf2298a025c679027a02b419082c70cf21a04664859302621a14341813312f625c44b684af0282037c49c804b22e61c8c1d382cf12c603f44e541418cf225b4341897112f60b1c098813d0282258c7c282651075050633c86811d023322099c6790d0205bc66440ad8cf21a04664859302621a14341813d12622a545558a9d014a07842e587f1151202b47c28262815b2a54056825e826319e43418516824b160c08990cf0191045e01e852a820f30b412a8a6d192503ce0838d1281ab3d147a585331b79006633f80188127135481c4067845625f2024c2c50302044474540198c1e169c30785a90032024c024902d01aa0cb434c8067080a446c44740d58032024c024902d01aa223c22883bf22da0b5c03340d581260124607801901aa4064801867d080a043c59040d583d20b6c35480678d32101451340198126012480c800f0f2e19ec6078019164e03cc7608d3300ce2d0446780d503d232ec3548a8281e7024c024902d203200640078797164e3b040338b41119e336c33e869720ae0a72033c06707720efc2238a27106245b206acec100922d0475888ce81a7068c3cb40b596ae29d41b78ac881372c4409382ba8127183c3348049001e026c2d4867b0cfa1a64049867f0106169c0f482db053a438c7db9029016a326c06982f91301034e024838100ce233a05ac461021e0734590409b8c1e19bc06980b50d2e0124307800f0cfe19ec513911b0136278458440b58c1e19bc33f80b51b9a101414e8529077e130c1a38a0d021e20ca05ac0b50a461484513916d05ae460a05ac67d0c1e19a433f829f0cde0124007867b016a02c410f829d05b63edc202908108c2043c0e686ca816b183c33780b501a710142d340b58cfe19ec2948131186a24ec25f815c81370124007860f0cde19a423d80670e1e2d0432a405190ca02ca024c6170b52140406a80490d3e0d8c136866f0136014405a854113aa110433c838500cd02d6337866908f616a47b381532216027482040518136014430b85a9009209b4280866f1c0e1a7c06a81ed0a863d9c8858af70cde19a423d867b0a52446c33c870f0ca9026e028804909e204ca028c6170b520124136866f0a0207b457e40498cfe026c08b814101e6035430b85a903da14040698cdf00a219f433c83b1070219ec0338205024a00648818c65226a42cc0248a0516de3e4485d80b5081a1a5c0af8001042e2662092c6170a0216a40f680d501e6050404d811715fa01462d490ff1f3e19ec33e8679024a00648818051226a15248598461029d026e0a080f301aa185c2d481ed0a02034c33f8d550aae0ecc2288447220644d48598049013619e41c0409b80320a7c04d80b50b5219e433d867d078a28140b18f9102ae3cc4405859082af19f434b816d1016007a04dc09b0d41050630b86a10c2e140425f85a903da2bda06ac6170b5207b425e80d5016615442a5823a81e7185c079823301a903ce78786170b5207b428080b501a6337c33e867f065a19e433d8699144e081420280010032440c89a826f14fe118480181571332085c0af40d38c2e16a40f680d281ab12f430b85a90a0207b4059900d0386111c6bd40d38cfe034a05ac0a502be16b2036c5f90d0203cc7bd40498166337c0a0806d013a06c4024867d06421a2c11489b5065e080c0008ed30d0e) (ReplayFast.packedGroup 6 0x8c0fb8e4f032a426c80c8057210e34bc78e81e304960f0a0cac03f0cfe381c2658e4f0cf61a6c7ce80190aa6072433c80b1107e046c0ca846b0b3a084a0e3c03f0d32381c04181310aa6072405586790366102c26281c6822f00fc2a981c91c0e02ac33c81b30d32045c2628083026207740e3c00f000a046c5e881c7024603520eec03f0cf6381c34d8667081a121482b41979356172c12541918a0a156c704416f926e1aec35e8b3714de05bc4a14117898e1a7c34d8737099647041208a21048e091408b8097043a348413d4117807e091457a803f0cf6002c1238a2101561a7c34d8e07056a04c416d8e4f03ba072408b840b0cc6138c2fe81e3107e11ac08d8191032a065c2ce85b512fd078e0e4887b03c623cc1d0816a848f00fc78080190945091634c803e848300fc703867b081e19aa030c03f0cf619aa02ec05d00c100262a88e0702a200240a8818a81f302ac07c423f813a3f1207cc0f9047108ee11d814c847b06042b390f683f707540fd423b83ca07ac76b423982e61a4c06340ed81da12c2032cddb00ca047c7ea8cf0846b36ec7a485331e85046600580510e1e223c32a8dc281f303444a8811901f1089e0de8e2e829b3b640f88ede81d308d43d8406180c205ca071c35d1b020d4a038c35d1fb2154c05f8173195a03a40a680e280b7016c038422584d63dda102c0b3017e031a0fec0d11d79071e6888d190a6633120e2ccfd038a33cc46981d519e907160e381c519f230d467a41ed83da37ec0ea8e0483db07ac0ed8e0083d308940ed83fc839b327475982571c7d003e01f867b001d00e60ea8038831702ac0c5400f801e08140f68227001607a40fe81cd0776298a113c00f044e17320f6c00f040a1aec11c83bb14c6172c0f642398d76003c10281cd03d9003e11c823b0d761af40078b36847708e44f7800b047630a42e5897c847708e44f7800b0d922d442e5894c847327bc00c823580162e32118c0eb1b4d08be4f7822d801608b411781b1125108be00c800b042508b60e681cb0032306c0058b86845327845fa84aa844f0eec5b34215815613220c8c22f032204546c541fb83d63bc20d2c1a510bd07e623a90ae801b05440064185829e05440c241f187d20ef20f5c3eb0779079e1f683bc83cb0fcc1de41db87f60ef20eac3ef0779013602683bc839b175c1de41cb8bc60ef20e3c3f1077907161f383bc83870fdc1de41bf89220ef20dec3f9077906de1e783bc834714c42bf40c78a86031a0c2c545018d05ce2a380c682b7152406341558836031a0a8c41f018d052e0a580c6829b108c0634145883a031a09cc577018d04be2ba80c681eb053406340bf828a031a059c54f018d02ae2a580c681470b6c0e5405f827a017a049c47504fd012e09e804a810304f40f84045827a011203ec0a5169501b623b90a080bf0d6462c405180162812025c359070d01161ac85a4807f17e40058b3a807301f401c8c8d04a2325a01cc2830c1900ce78884d91ae9008601980390042360a01cc5b3014500ce0498d8309ae3cea015c6c91851008611684d70b6a3ce200ec0810779005e01083bc8017002c3428044801f172c4a1400b802e002c30986670d0612f4340800f007e12fc0aa803d1721005e341803f0cf2012c341800b0d0219ac0058683001e19b4340840d20ae023c84d850e801f1a04321905705d60ef2005c68500161a047ac800f0d3a3fda007c00b0d023e72005c00f06b6002c1be803f002e198c40d86b4802f12f42a580c706b6184c830837d21b61a0c34086690c3a19e41028be906a204bc0ad81eb0966017a007c679001e04f401f802b03ea02c40c2400f80160df433186b50122022c04e824500ae0d5a005c00f014219141bd86790d0600fc35a87fb0af62fa4005854b0e1e12f467b85c7002e19141bd86b50d0619e4342813d051e0d5c0fa8247007200cc21e88e6802f00fc67b800b1a46152c25e8b650ff619141bd86b50d0619e409e837705460d44055823f087a17ac19081e701ea0072007c681027a01b44b290f3077a02cc0078613002e12f40288b090cd202fc30e8139022e089c0ed8679040a2fa453185c905cd014634088b3217a19e402886b48167219c42680c51fc1003e33c801b00da25941de90f309121a041028be9001e298c0ea91a5087e056a036c67902e5011633c804480c71b24056405f815a1b240fd4045827a017c022806c80bf04f4531805f14c61a0410280b30e521ebc0319110816704f48bd8a6302a2029425680b282a3070c1238ff881673fe40e3407d9c4631f41298e2c80c7172c0c2405fa2f607840c240518346184c1ad805f0166054402885f906fa0de483386830c32018c139827914b601f4008803318be20ca031c35b0c263d8409e906706b6018a0a8d0db0bf1042624583bc80c705441aa405f837a018c0d1835b00be09841a681890aa602ce01f85f880c717e411e80b314c6017c1908a230472068c1bc8681006640041028001038a06fc0848dc10d9207840db405f80be1a8c2fc405f839a017c1ad8619007d017e02f835b0c2617e47b0803e80bf08f45f4805f03ca02cc5318595077a089c1ad8613018e056c8ac83a303f21f0c0318763042907e62ca841322b20e8c1e641e5827a07360e686c903c9017e02f86130bf219a4337837d03f1068e84286130cde))) (q (q (ReplayFast.packedGroup 6 0x120c0118e0720c6131a01fc22f007d006600c803e8243066c01f411d9e0200fa081c4f1007d03ee7c0803e81f3148c01f40ef8d2e00fa073c03f1f020284047811d090a040a072c03f0cfa28ca068c6bd00cd033e5f58c028197246448d40a9819a07ba040c2b506b20202053c2b50702278406240978d3a3472043c00300e901ae22c8f948083289c01f402f807e000c03a867f005d00de33f803e805f00fc01b8de1039231fc0ac806b193a01040178657003219ec1048001014e3acc0438096814f3ecc801904d034205e40904097993a000c75982810e3a093c0fa81cc808300dc6f0806b193a31fc28d8eb3010e0102035c1c902fa05d40bd90e7024100de01f8003024e047c80e8eed19f200dc0678e4f01ce148c0a64041807e01ac6b28a4520be33e40918eed09da148c020406b839200bc05380fb024205a46d68e0700d5021e62682191e9e38fa035c51b1d66064c0e4815920620e94369807905520abc03586df0dfa021c09b855d034a3bba028c14f012e0142052c09f011e028423c80a4812f032c0ab81c9012e00fc05584c7075e381c33d81d308fa062a04bc8f30156032c2638157075e022410a805d00ce052400182db01ca02a46d8840d10f6025c0ec82708197057c01f4051807e0144780815680a3053c0288149056a058410a8e071c9e02ac26383af00ce02a406582bd03920a9a054c00305b60b6415a80890156442407c8081039223cc43d4051807e053c0b082150156364c2638e0702620f1c07780d102e6055422481510bce02a433d8050815307d405480cb057a089c0a04161807e381c2928161026304c40014161807e07244798525025a019c05481f51b8a072c0cf414f807e053c10a815f8a4a055e0268066829f03ac0a74149829200fa0a7c03f00ce01340a4c52515ed01c6038801a828307d405480cb057a38c209dc5531c0e02fc0af8173211211fc8fe8224825b01344be406d9c720e7c09681e500da38fa096ce3b03e238e2095c3db047504162b3855f11c103c633c803e814b3f840c540859f0a04ea03bc077010a076c0e18f1f0a6636d2042c1db03863c9203bc3c103ca08d2029c22d007d012e0df80df12bd01060fd8ee503b63b7a001c03f0cfe010409e80030d7602941154041800602944a1813d1045000e01f8003027a010433d89288083012c09e80411f1e0e02020c0411e9e012c14a821e8097368c0258041041204ac000404b9b46000c09e8928803f3b2c0ea8ed28007010400185b10412012c0298e07003e234c61a80851d91007e001801e809700fc33e804a80cb00042d880f0809701042d88209027a0194122807700962fd4329404b827a01040968655020a17ec0258380825b04f45fa4105807e006409e865520e640141c04077800216c4001807701e3195c00f810508fa10040368ecd1d922b6476740778b62000c09e8653090a007a032c0410b6208240008003027a019465a812c80cb00fc02085b1041201dc34c85b10002000c03680f100ca04b676a85b51da50196000812d0b6a379c77890850cda087c0328eb6825b3bec6f49085042e19b4134807881e306d407885b518b903c60da82f080ef01042d882090059019632e8078808300fc0328053013a01dc09e8c7f07023e3c66d835910c236dc07a8041017e03c42928a3680a704f402983808257000c082c1ff0209019604e8064810b07947674077813a01dc096806598fe019203bc12b00ee0212096c09d1f2e0a4c10f412b813a028409e81a318fe000c768813d07020d646db881e80ef00fc63f809d027a01941c080530a4628dc1ac8db680cb0194001c03f0cfe00fc001813d00ee006412580a519d20af410f867b03fe0584762869d0b5104660a7817280ef04f4001824b009a01dc0a0803f027a000c12580a519fa19f4182885b0a0a3bd4292880701b644644524077807e04f4001867d060a092c42d80d7023204ac0758e4f100e13fc88784af0efe1e24397878b0df601dc05281011f56356c6b5812d0ac2070410b8acf0672410a095c13d0006092c052885b114a05040dd812a828300fc09e8003032e19ec20c412b8392379a08cc13d0006092c14b821b226a087a001c03f06ce3ac478e8f8f19b60d6402980d103ae01041228525000605c408c82670d410466029905121c604aa062cb5f00bd021609e80850b4225ba042c2cd0ab6159c0424055814a38dc10c8eae80a700fc703814919b60ad40a0805300be030c5af405380aa0314029883e80ab046402a801d03da114c22891d8823304640a0c0c500a601540c74119807e0d64703814905be336c02082b5027a128c38780190cf60e1c0ca900504ce1a84584808f023104ae84090d50035031601f867d007e0d6415a813d1b6e059c0a481570a5228da029c03f014a0ad433e814906b219ec0b0812b00aa020409e8141043e07ec0628052825700fc0958f8e80ab00fc095803f0cfa00fc1ac82df19b6010415a8081027a19ec1ef88d3226e30d4050808f013e2fd41c3805320ea060c10f820d0cda33a403c85c5046e01520cac35905be0ad414a81a680ab029415a813d00a9045e011807f9c9e1322011c03f0cf227e401f867f0d32008c03f832c8047077401f81170032154c0e4867f0cf619e434c80ab0aa2381c34d80831f3a04c424d84a1038e138c7568f810996) (ReplayFast.packedGroup 6 0x3ec1ce85fc80230ba400a87310e6a1f4c3dd85bf1c0e02b426e84b3095e134c0088bdf1b12393c10a404f859a0ba401640138026008c2644013875e381c6d1801320620f82003c00702c5000613e80008097028c000404782420002021c0071d25010680a8000807f03bc0004039800e0b52010c2db0001005600382f2802700d404483af023a004c1e580c3104e2d7c0b64013806a0ebc044801303f21032009c03501120ebc08e8023002603c41e5800f000200dc0618b5f104e368c041823105b6029c16c80c51eaa050c35082c1041202c41254013800200d404483af023a381c6d18015052203045af80f1197e368c1e58827217a00dc01080d300be471c1ab88fb002620d200ac03501120ebc715811d1c0e32fc6d180f10796030c007882716be035401b80390936072463f8d23029e03ac83386550286268400a82490f7d00e601b8827018603c47038cbf1b46192c0168231018a3d541048020806b010c7038131007200d400c83bf008205dc1da8da3008e19ac09f8005007d011e01190c5047101067038da31f22414c335403982d2254a01ace071b4619ac01a80c30882003c4138b5f0072046201ace070262008c3a183c702d205cc01a813f007f003c01cc0d503ce010201ace0700c100b61968000804f102400b40258b060494089822104e9007e40a855f1739006e01c8c80802300f45ef400786060002001c0ad117a180a000c037010e091401f801f01f204345228e4f1ab200f401a8da30016000c0008007047a03dc44e816b1995001e0008245007e007c07c810d004e0044087809f011602445228e4b1ab200d46d1800b1da2379420c816b028e033400d4001848a00fc00f80f9021a009401a8da3021e02741058001000e027c01383e1002202447258d5900160194016824d0caa011c06680f70ab6216a023c0350016091401f801f2172356407c8e4b021e04340138007004a368c04e820b00ca027c1f0802d0002093432a8047148a393c01e800300de23cc66540478ac2159c42d815b030a02641ab4007848a00fc07c801f021e027c01a8da3021a009c1f08025013a082c008808b012229147258e4f1ab242e40058003030201d4032802d00020c1432a824d008e0334003869f0bba031c08288e4807f381c01a80190006007c0868edd1b4623547258e4f010e42e400581c50436019c01f8925019623ec06c887706da21e201fcda3007e3b4a01ace07006901067978f3d0a6636e201ac01f021a009c0088025021e027c045809d148a392c72780f1223e368c105865307c201048e3835106ba01ec01a4041800601d4016841915c100d600f810f013e04340138da307c203c404e8653004a082c5228e4f223e0e0c001821f00ea1774016887c805f02cc826402980161b240cc401f9b46013c122801f01f200f40178029008202b45ef804b0d7600d2025cfad0d7629ec00586c514ed0106027801f0d9200a6122803d000601d407c80ff17be016402080290d7a012a014c181153200a4029402f848a007c01e800300ea03e4027802f01fe2f7c02a80590082018c0c080291531018e00180ff17be156403a8567239e081405e4059800603fc03a80ad166e250c53791cf00b201a405e4055848a03e4025805381e22fba025c003048a00f407f8bdf0bea03c45564041925a17d44b7402f848a007c07c802f008205240334041848a007c01e80f90d9202b45ef804101e229ea020c00300ea00d416381011c8a1cc407882f704022d4201ac00301e22842017c56100c500a6100836d0172000200fc04f003e00bc005882b009e007c0178019000600a40fa9067008100a60278087003e00bc00c821b0412081c050870f00523e34095402f810e128c017804b000203c48358f191c9a3b14034805300f20154094885a803f007c035813701e200d200fc04f0aaa18448268f851f3a002c1c08003003207d4043821b1c0e092c12c801e80d7013c04380f1006a01e40df802f1c1a08a403581d104121ac40008f8501fa092c16481511d5d01ae7038c34806b013c7c2804f0aaa021c1c080351eb23c641048ec5040e464404680a100aa00a425583db134208ec083845900d61a840bf8832806b03f401a4053805e06fc42d828a8097014c036804b037e06745d1406d80f22eb41008a8680a7042406f822300f1013e6d18003048a036c03a81c9007a381c027808d011e08241ef8053026a130c11d801d1c1a087c41f40538006036c03a8da3009e02341048001039200644198e07048a00f404783df000601d40e484c30f9a0074036820f107d013e6d18003048a036c03a803d1c0e013c09a84c30982014c0a94135839220ca027cda301b607244198003048a01d40e4803d1c0e1f54261813507ba08ec00e8e0d095611ec027883e826b000c1228075007a381c00984c30982080c04680a1035212ac11d40db8006072409a40b9a0d63c64762805480df2104037836d0172036c5ef4151835624444a282af00f1013e0b58001009e16e43c8404b8096128c017414f93c23fba00ac0150c9a0f840104129821204a2010c381004101260a781bd0091053e77e81e71e1501260f58efe8043012420c830500423a4204bc243012e0d3a09bc13700f104a60b28129151505362ad856702590526005814180f21b1409bc6c71285049e35d89428247)) (q (ReplayFast.packedGroup 6 0x2c0038e0700320ad40048e4f148a000404d4009801e002c00680190022381c0098017041e00241fe802314cd002600c800b1c0e003400982b500221a8c0e48c7f206247f400480c91f6600bc1448d1902263632004c00f03920d8406b802302f200243308cb6802f381c74d8e6d002e355c08a81131b9e339c0e482b302f2198200bc2b51c9e2914673811f1b9d004e15a82a50442084400480d7023e00945228dce8017006415a804c800b483c0078019056a000c3518e07000e003410086bd000a02b435d800b095e040459a835f0b26172c0228026801b004c093400b801e004435e86bb166a03b44dc400780320ad400180111e323b147268031002d000e00e800b003204f415a800d000a000c53d88c91c0e02b447980068007002c00c800d056a0b3400d8003040e007c364828c803f006409e80670b96080447981c91b9d006e00c813d000a019c00d8537112206e4703800713ad006e00c813d000a019c15a88b11352381c66685bb153d003600f800b0032006c09e8e07001a144428280208037002c00c8361027a019c2e58593003600145ad8e070d4a02b43f88b0e8037002c3648019027a30c4005801906c204f403385cb0b261a9400d8e0717de1fc45d4400b801604f40158b508017002c014802a801b001427f800d027a16f2013c85b017a0b2c7fa80428007000c0ae40238006012a010c0031779002e6d18019003e2d3400580e0803f195c90740198032007600780e880330064002401b80062e1200cd19d01ba467400c81cf233a00640f087b30e5a00e200cc141002f002c41540158d7a29c2009c00b01a1003e00c920e801b000c5ef84ff015900262c18021016100165ef80039b46483c00680151a4600240028e0700262f4400b800303da003c024811a8013381c0988b910d361ada002ce070012002c0d9800d000a30d47c488d300ed00167038009001606cc0068013002e000c0f68005001e383c70185331b35000e7038009001606cc00a8d2300320034001816b118205340db81b11e79005e00a8d230016006400680090026381c023801d02d606c4460400d80120054703803d004603c42638d93099200dc1d7800d20ae025404f8bf5015207f4078803717ea0054758802c801b004c01e80230992381c01b8e4f098e003c08d4009802a381c055805d001205b40c5814b08fa003401e808908160ebc078904b081a024c01b80a503e612a428189e1012d00367038009031611f400a816d01ea007c05580130262005c0138033006a0074020803b007e35b4221800d031a0d2c6cc801a807f00cc7038131006a00ec3ea8013003a0054213888f09461e14884818d0696006a01ac441048e1d0a019c03f0991009e703803f0cd5005e7038009031611f40b68013014a009c33584c317a207a2004c01f0026381c0048483014a04bc243801703da000c479816b036e00447a081db1e6d005e703803d1465002605580151c0e00cc34e835b00a205cc23e80f1147208fc2c08d9d035e002400b803d081628cc3b68e5506ae17ec05740179c0e11f4252866b002e00d4081876c801300541ac8009028a02dc4fc4051802a381c0a580f10b0100d601e911d0026128c02480168067005470380f10871007e0558013002a08cc1ae820500e202fc09d818901c604e4097805a802700547038da30392154c1ae8013007a40c404283df002e130c00f8205017e2a4a00fc0f103920054009803d010a368c703903107be0694019835d0aa6005c26181871f0a348c00f814d047a033c06f813301e5004e0e485531b46381c26384c90026234c01a4049898607a400783fc802b03c401b8014808f06cc00e8003029a3cf40f88f2a806700cc0ea81db1e6500ce7a481eb1e79005600a802d1c0e011c09880131ae6072200ac0151c0e00cc0d986bb00a100ce024803d002a0e040298055002a381c182855b006501560248381002a381c01e8059042a393c02a83050a0a015c7044059809200f41c08e07022e0f0c7038049007a045c00a83050a0a064402bcd87038204040394055807a014e2c8802300a6003c263405381763c42019c56100a1005642d8e0708b60e047038015009200f4011807f007a008c26383ff001e00cc78140499c0e04c401640158702381c4fc804900a6008c6d18055002a0ebc2648e4f058a3194073866c80ab27e46d18019171a381c098816f025901261c0804900a7011c01640499b46048c0248da301c9013e35d8a58809b1ae435e8a7680231af40084015807a008c2634011806e269435e8011009a049a008c04f0d7a0ba431486230b621a8c30e801116a601e4100801507020a64565807d0e621eac02981df040e2d146e58ccd1381014e2d8861d1d1204442e58b451c0e11f48a9401580f20ba41ac80811b6e08042d8861d002a172c2d98b451c0e454c056847d0202360a00acd570202381c0564011809e1af417486290d46006470380ad002a2d0c4a381010b2608042e5801106b20204022cdb71aad004617486a3159202d41658010802b0ba435180450d4e0052022c6a305d2013c30e86070cd2199c25080450b623e74703801900a602bc3558b17032e08fc1008e96808b042c02b8044809f013c0d640538b6218743038f9d015e19a414782930c0211f408840158c3a184c33385b11f3a042c1c0811108ee) (ReplayFast.packedGroup 1 0xda30002013c0014001801e006415a8003000a002c00680010b960052000c003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26366 : (runProg 6 (evenMask 217) (s26366,get4 s26366 0) p26366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h64 h76 h84 h96 h112 h116 h123
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s26366 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4140 u84 84) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,Z5339,Z926,Z926⟩,⟨Z1846,Z5814,Z1846,Z1846⟩,⟨(R Z2769 u125 125),(R Z7472 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z297,(R Z4919 u84 84),Z297,Z297⟩,⟨(R u7 Z1135 7),Z5452,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z6957 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u123 (R u121 Z3055 121) 123),Z7598,(R u123 (R u121 Z3055 121) 123),(R u123 (R u121 Z3055 121) 123)⟩⟩,⟨⟨(R u12 Z503 12),Z5052,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1388 u89 89),(R Z5597 u96 96),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2247,Z7141,Z2247,Z2247⟩,⟨Z3446,Z7779,Z3446,Z3446⟩⟩,⟨⟨Z696,(R Z5180 u84 84),Z696,Z696⟩,⟨(R Z1601 u96 96),Z5696,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2452 u112 112),(R Z7276 u116 116),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4324,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),(R Z5375 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1909,(R Z5841 u112 112),Z1909,Z1909⟩,⟨Z2827,Z7503,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z332 71),Z4950,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),Z5485,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2075,(R Z6999 u116 116),Z2075,Z2075⟩,⟨(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),Z7636,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 (R u4 Z560 4) 12),(R Z5086 u84 84),(R u12 (R u4 Z560 4) 12),(R u12 (R u4 Z560 4) 12)⟩,⟨(R u12 Z1410 12),(R Z5616 u96 96),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2271,Z7185,Z2271,Z2271⟩,⟨Z3548,(R Z7806 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z736 71),Z5208,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,Z5731,Z1723,Z1723⟩,⟨(R (R Z2582 u54 54) u58 58),Z7323,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4459 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1064,(R Z5400 u112 112),Z1064,Z1064⟩,⟨Z1951,Z5864,Z1951,Z1951⟩,⟨Z2858,Z7528,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z368 71),(R Z4985 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1232 u96 96),(R Z5512 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2175,Z7059,Z2175,Z2175⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7714,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z631,(R (R Z5119 u84 84) u96 96),Z631,Z631⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5638 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2342 u105 105) u125 125),Z7205,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3595,(R Z7832 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u12 Z777 12),(R Z5244 u96 96),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1757,(R Z5768 u112 112),Z1757,Z1757⟩,⟨(R u123 Z2656 123),Z7401,(R u123 Z2656 123),(R u123 Z2656 123)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4651 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,Z5425,Z1105,Z1105⟩,⟨Z1976,Z6913,Z1976,Z1976⟩,⟨Z2908,Z7569,Z2908,Z2908⟩⟩,⟨⟨Z472,(R Z5022 u112 112),Z472,Z472⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z5568 u112 112),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R Z2210 u59 59),Z7096,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3373,Z7750,Z3373,Z3373⟩⟩,⟨⟨Z663,(R Z5142 u84 84),Z663,Z663⟩,⟨(R u126 Z1545 126),Z5663,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2407,Z7248,Z2407,Z2407⟩,Z3651⟩,⟨⟨Z879,(R Z5297 u112 112),Z879,Z879⟩,⟨Z1817,Z5793,Z1817,Z1817⟩,⟨Z2681,Z7448,Z2681,Z2681⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4158 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R Z5346 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1867 u68 68) u116 116),(R Z5821 u112 112),(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨(R u126 Z2803 126),Z7483,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4927,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z5462,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z6972,Z2030,Z2030⟩,⟨(R u123 (R u121 Z3059 121) 123),(R Z7603 u116 116),(R u123 (R u121 Z3059 121) 123),(R u123 (R u121 Z3059 121) 123)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5060 u84 84) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u12 Z1397 12),(R Z5603 u96 96),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2251 12),Z7149,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3458,(R Z7785 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z702,(R Z5185 u84 84),Z702,Z702⟩,⟨Z1614,Z5700,Z1614,Z1614⟩,⟨(R u64 Z2462 64),(R Z7288 u116 116),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4376,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z5380,Z1032,Z1032⟩,⟨Z1921,(R Z5846 u112 112),Z1921,Z1921⟩,⟨Z2836,Z7512,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z336 7),Z4956,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1191,(R Z5491 u112 112),Z1191,Z1191⟩,⟨(R Z2080 u112 112),Z7031,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u64 Z3221 64),(R Z7650 u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z565 12),(R Z5092 u84 84),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u12 Z1414 12),(R Z5622 u96 96),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R Z2290 u76 76) u112 112),Z7192,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3568,(R Z7813 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z745 71),Z5221,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,(R Z5737 u112 112),Z1734,Z1734⟩,⟨(R (R (R Z2608 u113 113) u116 116) u122 122),Z7353,(R (R (R Z2608 u113 113) u116 116) u122 122),(R (R (R Z2608 u113 113) u116 116) u122 122)⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4466 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1073,Z5406,Z1073,Z1073⟩,⟨Z1956,Z5871,Z1956,Z1956⟩,⟨Z2865,Z7538,Z2865,Z2865⟩⟩,⟨⟨Z387,(R Z4990 u96 96),Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z5517 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2185 u105 105) u122 122),Z7071,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7733,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z638,(R (R Z5124 u84 84) u96 96),Z638,Z638⟩,⟨Z1476,(R Z5642 u96 96),Z1476,Z1476⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z7213 u116 116),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3611,(R Z7846 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),Z5257,(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1762,(R Z5772 u112 112),Z1762,Z1762⟩,⟨Z2669,Z7413,Z2669,Z2669⟩,Z3809⟩⟩,⟨⟨⟨Z267,(R Z4667 u112 112),Z267,Z267⟩,⟨Z1110,(R Z5432 u96 96),Z1110,Z1110⟩,⟨(R u7 Z1987 7),Z6923,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7579,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z484,(R Z5036 u112 112),Z484,Z484⟩,⟨Z1341,Z5576,Z1341,Z1341⟩,⟨Z2222,(R Z7116 u116 116),Z2222,Z2222⟩,⟨Z3382,Z7755,Z3382,Z3382⟩⟩,⟨⟨Z679,(R Z5151 u84 84),Z679,Z679⟩,⟨Z1554,Z5672,Z1554,Z1554⟩,⟨Z2418,Z7254,Z2418,Z2418⟩,Z3670⟩,⟨⟨Z899,Z5305,Z899,Z899⟩,⟨(R u4 Z1822 4),(R Z5798 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2691,Z7452,Z2691,Z2691⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4188 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R Z5351 u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z5830,Z1871,Z1871⟩,⟨(R u126 Z2812 126),(R Z7488 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4936,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),Z5468,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,(R Z6980 u116 116),Z2047,Z2047⟩,⟨(R u64 Z3088 64),Z7615,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z545,(R Z5068 u84 84),Z545,Z545⟩,⟨Z1401,(R Z5608 u96 96),Z1401,Z1401⟩,⟨(R u12 Z2255 12),(R Z7161 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3519,(R Z7792 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z714 7),(R Z5191 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5704,Z1659,Z1659⟩,⟨Z2472,Z7294,Z2472,Z2472⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4420,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1046,Z5388,Z1046,Z1046⟩,⟨Z1925,(R Z5851 u112 112),Z1925,Z1925⟩,⟨Z2849,Z7518,Z2849,Z2849⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4965,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1200,Z5498,Z1200,Z1200⟩,⟨(R u57 Z2089 57),Z7043,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u123 Z3256 123),Z7690,(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨Z609,(R Z5100 u84 84),Z609,Z609⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5630 u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2295,Z7197,Z2295,Z2295⟩,⟨Z3574,Z7823,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z751 71),(R Z5235 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,Z5748,Z1741,Z1741⟩,⟨Z2613,Z7367,Z2613,Z2613⟩,Z3782⟩⟩,⟨⟨⟨Z194,Z4480,Z194,Z194⟩,⟨Z1077,Z5413,Z1077,Z1077⟩,⟨Z1961,Z6891,Z1961,Z1961⟩,⟨Z2875,(R Z7544 u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z418 65),Z5010,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5531,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2189,Z7077,Z2189,Z2189⟩,⟨Z3337,Z7738,Z3337,Z3337⟩⟩,⟨⟨Z647,(R Z5128 u84 84),Z647,Z647⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z5646 u96 96),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u126 Z2391 126),Z7220,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3633,(R Z7852 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z811,(R Z5270 u112 112),Z811,Z811⟩,⟨(R Z1787 u3 3),Z5779,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2673,Z7434,Z2673,Z2673⟩,Z3833⟩⟩,⟨⟨⟨Z287,Z4706,Z287,Z287⟩,⟨Z1123,(R Z5437 u96 96),Z1123,Z1123⟩,⟨(R u7 Z1996 7),Z6936,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z7589,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z5040 u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1358,Z5584,Z1358,Z1358⟩,⟨(R u123 Z2232 123),Z7128,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3388,(R Z7761 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z685,(R Z5163 u84 84),Z685,Z685⟩,⟨Z1574,(R Z5680 u112 112),Z1574,Z1574⟩,⟨Z2439,Z7261,Z2439,Z2439⟩,Z3677⟩,⟨⟨Z910,Z5310,Z910,Z910⟩,⟨Z1830,Z5805,Z1830,Z1830⟩,⟨(R (R Z2740 u54 54) u61 61),Z7458,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4299,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z5366 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1897,Z5837,Z1897,Z1897⟩,⟨(R u126 Z2818 126),Z7497,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4945 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5474 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2059,Z6988,Z2059,Z2059⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7631,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 (R u4 Z554 4) 12),(R Z5073 u84 84),(R u12 (R u4 Z554 4) 12),(R u12 (R u4 Z554 4) 12)⟩,⟨Z1405,(R Z5612 u96 96),Z1405,Z1405⟩,⟨(R u12 Z2260 12),(R Z7170 u116 116),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3534,Z7798,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z722 7),(R Z5201 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z5722,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z7303,Z2560,Z2560⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4440 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,Z5396,Z1054,Z1054⟩,⟨(R (R Z1945 u46 46) u54 54),Z5856,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2854,Z7523,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z344 7),(R Z4980 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,Z5508,Z1224,Z1224⟩,⟨(R (R Z2159 u46 46) u58 58),Z7049,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7696,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z625,(R Z5113 u84 84),Z625,Z625⟩,⟨Z1458,(R (R Z5634 u96 96) u112 112),Z1458,Z1458⟩,⟨(R (R Z2320 u46 46) u61 61),Z7201,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3589,(R Z7828 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5240 u96 96) u112 112),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1750,Z5758,Z1750,Z1750⟩,⟨Z2632,(R Z7381 u116 116),Z2632,Z2632⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4575,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5420,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1969,Z6902,Z1969,Z1969⟩,⟨Z2884,Z7554,Z2884,Z2884⟩⟩,⟨⟨(R u12 Z452 12),Z5017,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1326,Z5550,Z1326,Z1326⟩,⟨Z2198,Z7086,Z2198,Z2198⟩,⟨Z3353,Z7743,Z3353,Z3353⟩⟩,⟨⟨Z652,(R Z5135 u84 84),Z652,Z652⟩,⟨(R u126 Z1533 126),(R Z5650 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2401,Z7227,Z2401,Z2401⟩,Z3644⟩,⟨⟨(R u65 Z849 65),Z5290,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z5783,Z1813,Z1813⟩,⟨Z2677,Z7443,Z2677,Z2677⟩,Z3840⟩⟩,⟨⟨⟨Z293,(R (R Z4908 u84 84) u96 96),Z293,Z293⟩,⟨Z1127,(R Z5441 u96 96),Z1127,Z1127⟩,⟨(R u71 Z2012 71),Z6949,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u123 (R u121 Z3045 121) 123),Z7593,(R u123 (R u121 Z3045 121) 123),(R u123 (R u121 Z3045 121) 123)⟩⟩,⟨⟨(R Z492 u76 76),Z5046,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1373,(R (R Z5591 u96 96) u112 112),Z1373,Z1373⟩,⟨Z2243,Z7132,Z2243,Z2243⟩,⟨Z3437,(R Z7766 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z691,(R (R Z5175 u84 84) u112 112),Z691,Z691⟩,⟨Z1592,(R Z5689 u112 112),Z1592,Z1592⟩,⟨(R Z2448 u112 112),(R Z7270 u116 116),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3691⟩,⟨⟨(R Z914 u84 84),(R Z5320 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u4 Z1836 4),Z5809,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2745 u61 61),(R Z7466 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4130 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4142 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R Z5341 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1849,Z5815,Z1849,Z1849⟩,⟨(R (R Z2770 u113 113) u125 125),(R Z7477 u116 116),(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩⟩,⟨⟨Z298,(R Z4920 u84 84),Z298,Z298⟩,⟨(R u7 Z1137 7),Z5453,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z6960,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u123 (R u121 Z3056 121) 123),Z7599,(R u123 (R u121 Z3056 121) 123),(R u123 (R u121 Z3056 121) 123)⟩⟩,⟨⟨(R Z519 u3 3),Z5053,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1394,(R Z5598 u96 96),Z1394,Z1394⟩,⟨Z2248,Z7142,Z2248,Z2248⟩,⟨Z3449,(R Z7780 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z699,(R Z5181 u84 84),Z699,Z699⟩,⟨(R Z1602 u96 96),Z5697,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2453,Z7277,Z2453,Z2453⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4340,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z5376,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1914,(R Z5842 u112 112),Z1914,Z1914⟩,⟨Z2830,Z7505,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z333 71),Z4951,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1177,Z5486,Z1177,Z1177⟩,⟨(R Z2077 u112 112),Z7005,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3211,Z7639,Z3211,Z3211⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z5087 u84 84),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R u12 Z1411 12),(R (R Z5618 u96 96) u112 112),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2276,Z7188,Z2276,Z2276⟩,⟨Z3563,Z7808,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z739 71),(R Z5209 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,(R Z5733 u112 112),Z1724,Z1724⟩,⟨(R (R Z2585 u54 54) u58 58),Z7325,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4462 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1067,(R Z5401 u112 112),Z1067,Z1067⟩,⟨Z1952,Z5866,Z1952,Z1952⟩,⟨Z2859,(R Z7529 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z369 71),(R Z4986 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5514 u96 96) u112 112),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2177,Z7064,Z2177,Z2177⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7727,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z632,(R (R (R Z5120 u84 84) u96 96) u112 112),Z632,Z632⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5639 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7206,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3596,(R Z7835 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z782,(R Z5245 u96 96),Z782,Z782⟩,⟨Z1759,(R Z5769 u112 112),Z1759,Z1759⟩,⟨(R (R Z2662 u113 113) u116 116),Z7407,(R (R Z2662 u113 113) u116 116),(R (R Z2662 u113 113) u116 116)⟩,Z3805⟩⟩,⟨⟨⟨Z247,(R Z4654 u112 112),Z247,Z247⟩,⟨Z1107,Z5426,Z1107,Z1107⟩,⟨(R u7 Z1981 7),Z6917,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2914,Z7572,Z2914,Z2914⟩⟩,⟨⟨Z473,Z5027,Z473,Z473⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z5570 u112 112),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R Z2212 u59 59),Z7097,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3375,Z7751,Z3375,Z3375⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5146 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R Z5665 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2411,Z7250,Z2411,Z2411⟩,Z3661⟩,⟨⟨Z882,Z5301,Z882,Z882⟩,⟨Z1818,Z5794,Z1818,Z1818⟩,⟨Z2682,Z7449,Z2682,Z2682⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4160 u84 84),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z969,(R Z5347 u96 96),Z969,Z969⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5822 u112 112),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u126 Z2806 126),(R Z7484 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4930 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z5463,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z6973,Z2041,Z2041⟩,⟨(R u123 (R u121 Z3060 121) 123),Z7604,(R u123 (R u121 Z3060 121) 123),(R u123 (R u121 Z3060 121) 123)⟩⟩,⟨⟨(R Z541 u76 76),(R Z5061 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1398,(R Z5604 u96 96),Z1398,Z1398⟩,⟨(R u12 Z2252 12),Z7153,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3472,Z7787,Z3472,Z3472⟩⟩,⟨⟨Z703,(R Z5186 u84 84),Z703,Z703⟩,⟨(R u64 Z1615 64),Z5701,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2463,Z7289,Z2463,Z2463⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4392,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1038,Z5381,Z1038,Z1038⟩,⟨Z1922,(R Z5848 u112 112),Z1922,Z1922⟩,⟨Z2838,Z7513,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z337 7),(R Z4959 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,(R Z5492 u112 112),Z1193,Z1193⟩,⟨(R Z2081 u112 112),Z7038,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3231,Z7659,Z3231,Z3231⟩⟩,⟨⟨(R u12 (R u4 Z566 4) 12),(R Z5093 u84 84),(R u12 (R u4 Z566 4) 12),(R u12 (R u4 Z566 4) 12)⟩,⟨Z1424,(R Z5623 u96 96),Z1424,Z1424⟩,⟨(R (R Z2291 u76 76) u112 112),Z7193,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3569,(R Z7815 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z746 71),(R Z5222 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,Z5741,Z1735,Z1735⟩,⟨(R (R (R Z2610 u113 113) u116 116) u122 122),Z7355,(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R (R Z2610 u113 113) u116 116) u122 122)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4467 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1074,Z5407,Z1074,Z1074⟩,⟨Z1957,Z5872,Z1957,Z1957⟩,⟨Z2872,Z7539,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z398 1),Z4998,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z5518 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2186 u105 105) u122 122),Z7072,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨Z3319,Z7734,Z3319,Z3319⟩⟩,⟨⟨Z641,(R (R Z5125 u84 84) u96 96),Z641,Z641⟩,⟨Z1481,(R Z5643 u96 96),Z1481,Z1481⟩,⟨(R u126 Z2380 126),Z7216,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3613,(R Z7849 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5261 u112 112),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1763,(R Z5773 u112 112),Z1763,Z1763⟩,⟨Z2670,Z7419,Z2670,Z2670⟩,Z3823⟩⟩,⟨⟨⟨Z268,(R Z4668 u112 112),Z268,Z268⟩,⟨Z1112,(R Z5433 u96 96),Z1112,Z1112⟩,⟨(R u7 Z1990 7),Z6928,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2928 u128 128),Z7584,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z485,(R Z5037 u112 112),Z485,Z485⟩,⟨Z1346,Z5579,Z1346,Z1346⟩,⟨(R u123 Z2223 123),Z7119,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3384,(R Z7757 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z682,(R Z5153 u84 84),Z682,Z682⟩,⟨Z1557,(R Z5673 u112 112),Z1557,Z1557⟩,⟨Z2423,(R Z7255 u116 116),Z2423,Z2423⟩,Z3671⟩,⟨⟨Z907,Z5306,Z907,Z907⟩,⟨(R u4 Z1825 4),(R Z5799 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2692,Z7453,Z2692,Z2692⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4259,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z977,Z5353,Z977,Z977⟩,⟨Z1879,Z5831,Z1879,Z1879⟩,⟨(R u126 Z2813 126),Z7490,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4937,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),Z5469,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,Z6982,Z2052,Z2052⟩,⟨(R u64 Z3090 64),(R Z7616 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z5070 u84 84),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R u12 Z1402 12),(R Z5609 u96 96),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2256,(R Z7165 u116 116),Z2256,Z2256⟩,⟨Z3524,Z7793,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z5192 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5706,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z7297,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4422 u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1049,Z5389,Z1049,Z1049⟩,⟨Z1928,(R Z5852 u112 112),Z1928,Z1928⟩,⟨Z2850,(R Z7520 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4966 u96 96),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1203,Z5502,Z1203,Z1203⟩,⟨(R u57 Z2095 57),Z7044,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3257,Z7692,Z3257,Z3257⟩⟩,⟨⟨Z620,(R Z5101 u84 84),Z620,Z620⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5631 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2310,Z7198,Z2310,Z2310⟩,⟨Z3575,Z7824,Z3575,Z3575⟩⟩,⟨⟨Z754,(R Z5236 u96 96),Z754,Z754⟩,⟨Z1744,Z5749,Z1744,Z1744⟩,⟨Z2619,(R Z7368 u116 116),Z2619,Z2619⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4484,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5414,Z1079,Z1079⟩,⟨Z1962,Z6892,Z1962,Z1962⟩,⟨Z2876,Z7545,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z424 65),Z5011,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5540,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2191,Z7078,Z2191,Z2191⟩,⟨Z3339,(R Z7739 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z649,(R (R Z5131 u84 84) u112 112),Z649,Z649⟩,⟨(R Z1497 u125 125),(R Z5647 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2393 126),Z7223,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3635⟩,⟨⟨(R u1 Z817 1),Z5273,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u3 3),Z5780,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2674,Z7439,Z2674,Z2674⟩,Z3835⟩⟩,⟨⟨⟨Z288,Z4727,Z288,Z288⟩,⟨Z1124,(R Z5438 u96 96),Z1124,Z1124⟩,⟨(R u7 Z1997 7),Z6937,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z7590,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z489 u76 76),(R Z5041 u112 112),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1363 u59 59),Z5586,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2233,Z7129,Z2233,Z2233⟩,⟨Z3390,Z7762,Z3390,Z3390⟩⟩,⟨⟨Z687,(R Z5164 u84 84),Z687,Z687⟩,⟨Z1579,Z5686,Z1579,Z1579⟩,⟨Z2440,Z7262,Z2440,Z2440⟩,Z3679⟩,⟨⟨(R Z911 u84 84),Z5311,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u4 Z1831 4),Z5806,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7459 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4306,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z5369,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1899,(R Z5838 u112 112),Z1899,Z1899⟩,⟨Z2821,(R Z7499 u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u71 Z329 71),Z4946,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),Z5478,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2062,(R Z6990 u116 116),Z2062,Z2062⟩,⟨(R u126 Z3207 126),(R Z7632 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R (R Z5075 u84 84) u96 96),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨(R u12 Z1406 12),(R Z5613 u96 96),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u12 Z2261 12),Z7171,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3545,Z7799,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),Z5204,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z5723,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2570,(R Z7305 u116 116),Z2570,Z2570⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4442 u96 96) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1056,(R Z5397 u112 112),Z1056,Z1056⟩,⟨(R (R Z1948 u46 46) u54 54),Z5858,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2855,Z7524,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z362 71),(R Z4981 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5509 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7051 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7701,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z626,(R (R Z5115 u84 84) u96 96),Z626,Z626⟩,⟨Z1459,(R (R Z5635 u96 96) u112 112),Z1459,Z1459⟩,⟨Z2323,Z7202,Z2323,Z2323⟩,⟨Z3591,Z7829,Z3591,Z3591⟩⟩,⟨⟨(R u12 Z771 12),(R Z5241 u96 96),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1752,Z5759,Z1752,Z1752⟩,⟨(R Z2634 u59 59),(R Z7390 u116 116),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4592,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5421,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1971,Z6903,Z1971,Z1971⟩,⟨Z2885,Z7561,Z2885,Z2885⟩⟩,⟨⟨(R u12 Z453 12),Z5019,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1328,Z5557,Z1328,Z1328⟩,⟨Z2200,Z7090,Z2200,Z2200⟩,⟨Z3357,(R Z7746 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z653,(R Z5136 u84 84),Z653,Z653⟩,⟨(R u126 Z1535 126),(R Z5651 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2402,Z7228,Z2402,Z2402⟩,Z3645⟩,⟨⟨Z864,(R Z5292 u112 112),Z864,Z864⟩,⟨Z1814,Z5784,Z1814,Z1814⟩,⟨Z2678,Z7444,Z2678,Z2678⟩,Z3841⟩⟩,⟨⟨⟨Z294,(R (R Z4914 u84 84) u112 112),Z294,Z294⟩,⟨Z1128,(R Z5442 u96 96),Z1128,Z1128⟩,⟨(R u71 Z2013 71),Z6950,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u123 (R u121 Z3046 121) 123),Z7594,(R u123 (R u121 Z3046 121) 123),(R u123 (R u121 Z3046 121) 123)⟩⟩,⟨⟨Z493,Z5047,Z493,Z493⟩,⟨(R u123 Z1376 123),(R Z5593 u96 96),(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨Z2244,Z7133,Z2244,Z2244⟩,⟨Z3439,(R Z7768 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z692,(R (R Z5176 u84 84) u112 112),Z692,Z692⟩,⟨Z1594,(R Z5691 u112 112),Z1594,Z1594⟩,⟨(R Z2449 u112 112),Z7273,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3694⟩,⟨⟨Z915,Z5325,Z915,Z915⟩,⟨(R u4 Z1837 4),Z5810,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2761,Z7469,Z2761,Z2761⟩,(R Z4132 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4154 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R Z5342 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1855,(R Z5817 u112 112),Z1855,Z1855⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z7481 u116 116),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4921,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1139 7),(R Z5457 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z6961,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u123 (R u121 Z3057 121) 123),Z7601,(R u123 (R u121 Z3057 121) 123),(R u123 (R u121 Z3057 121) 123)⟩⟩,⟨⟨Z531,Z5054,Z531,Z531⟩,⟨Z1395,(R (R Z5601 u96 96) u112 112),Z1395,Z1395⟩,⟨(R u12 Z2249 12),Z7144,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3451,Z7781,Z3451,Z3451⟩⟩,⟨⟨Z700,(R Z5182 u84 84),Z700,Z700⟩,⟨(R Z1603 u96 96),Z5698,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2459,(R Z7285 u116 116),Z2459,Z2459⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4342 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z5377,Z992,Z992⟩,⟨Z1919,(R Z5844 u112 112),Z1919,Z1919⟩,⟨Z2832,Z7508,Z2832,Z2832⟩⟩,⟨⟨Z334,Z4952,Z334,Z334⟩,⟨Z1182,(R Z5489 u112 112),Z1182,Z1182⟩,⟨(R Z2078 u112 112),Z7015,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u64 Z3219 64),(R Z7641 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 (R u4 Z563 4) 12),(R Z5088 u84 84),(R u12 (R u4 Z563 4) 12),(R u12 (R u4 Z563 4) 12)⟩,⟨Z1412,(R Z5620 u96 96),Z1412,Z1412⟩,⟨Z2282,Z7189,Z2282,Z2282⟩,⟨Z3564,Z7809,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z740 71),Z5213,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1726,(R Z5734 u112 112),Z1726,Z1726⟩,⟨Z2605,Z7326,Z2605,Z2605⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4463 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,(R Z5402 u112 112),Z1070,Z1070⟩,⟨Z1953,Z5868,Z1953,Z1953⟩,⟨Z2860,Z7530,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z370 71),(R Z4987 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5515 u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2180,(R Z7066 u116 116),Z2180,Z2180⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7728 u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z635,(R (R Z5122 u84 84) u96 96),Z635,Z635⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5640 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2345 u125 125),Z7211,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3608,(R Z7838 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5246 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1760,(R Z5770 u112 112),Z1760,Z1760⟩,⟨Z2667,(R Z7409 u116 116),Z2667,Z2667⟩,Z3806⟩⟩,⟨⟨⟨Z262,(R Z4659 u112 112),Z262,Z262⟩,⟨Z1108,Z5429,Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z6919,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2920,Z7575,Z2920,Z2920⟩⟩,⟨⟨Z476,Z5028,Z476,Z476⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z5571 u112 112),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2220,Z7103,Z2220,Z2220⟩,⟨Z3376,(R Z7752 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5148 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1547 u96 96),Z5670,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2412,Z7252,Z2412,Z2412⟩,Z3663⟩,⟨⟨Z895,Z5302,Z895,Z895⟩,⟨Z1819,(R Z5796 u112 112),Z1819,Z1819⟩,⟨Z2684,Z7450,Z2684,Z2684⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4162 u84 84) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R Z5348 u96 96),Z971,Z971⟩,⟨(R (R Z1869 u68 68) u116 116),Z5826,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u126 Z2807 126),Z7485,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4933,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z5464,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2042,Z6975,Z2042,Z2042⟩,⟨(R u123 Z3069 123),Z7613,(R u123 Z3069 123),(R u123 Z3069 123)⟩⟩,⟨⟨(R Z543 u76 76),(R Z5064 u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1399,(R Z5606 u96 96),Z1399,Z1399⟩,⟨Z2253,Z7154,Z2253,Z2253⟩,⟨Z3512,Z7788,Z3512,Z3512⟩⟩,⟨⟨Z704,(R Z5188 u84 84),Z704,Z704⟩,⟨(R u64 Z1616 64),Z5702,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u64 Z2464 64),(R Z7290 u116 116),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3718⟩⟩,⟨⟨⟨Z35,(R Z4395 u112 112),Z35,Z35⟩,⟨Z1041,Z5382,Z1041,Z1041⟩,⟨Z1923,(R Z5849 u112 112),Z1923,Z1923⟩,⟨Z2843,Z7515,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z338 7),Z4962,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1195,(R Z5493 u112 112),Z1195,Z1195⟩,⟨(R Z2082 u112 112),Z7040,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u123 Z3254 123),Z7666,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5095 u84 84) u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5624 u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7194,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3570,Z7819,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z748 71),Z5233,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1736,Z5744,Z1736,Z1736⟩,⟨(R (R Z2611 u113 113) u122 122),Z7357,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3778⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z4474,(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨Z1075,Z5408,Z1075,Z1075⟩,⟨Z1959,Z6887,Z1959,Z1959⟩,⟨Z2873,Z7541,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z404 1),(R Z5005 u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1288,(R Z5519 u96 96),Z1288,Z1288⟩,⟨(R (R Z2187 u105 105) u122 122),Z7073,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3328,Z7735,Z3328,Z3328⟩⟩,⟨⟨Z644,(R (R Z5126 u84 84) u96 96),Z644,Z644⟩,⟨Z1487,(R Z5644 u96 96),Z1487,Z1487⟩,⟨(R u126 Z2382 126),Z7217,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3620,Z7850,Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z5266,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1764,Z5775,Z1764,Z1764⟩,⟨Z2671,Z7420,Z2671,Z2671⟩,Z3824⟩⟩,⟨⟨⟨Z269,(R Z4670 u112 112),Z269,Z269⟩,⟨Z1113,(R Z5434 u96 96),Z1113,Z1113⟩,⟨(R u7 Z1992 7),Z6932,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7586 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z486,(R Z5038 u112 112),Z486,Z486⟩,⟨Z1347,Z5580,Z1347,Z1347⟩,⟨Z2224,Z7124,Z2224,Z2224⟩,⟨Z3385,Z7759,Z3385,Z3385⟩⟩,⟨⟨Z683,(R Z5155 u84 84),Z683,Z683⟩,⟨Z1560,Z5678,Z1560,Z1560⟩,⟨Z2425,Z7256,Z2425,Z2425⟩,Z3674⟩,⟨⟨Z908,Z5308,Z908,Z908⟩,⟨(R u4 Z1827 4),(R Z5800 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2719,Z7456,Z2719,Z2719⟩,(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4263 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R Z5356 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1893,Z5833,Z1893,Z1893⟩,⟨(R u126 Z2815 126),Z7491,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4939 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),Z5471,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2053,Z6983,Z2053,Z2053⟩,⟨(R (R Z3095 u58 58) u59 59),(R Z7628 u116 116),(R (R Z3095 u58 58) u59 59),(R (R Z3095 u58 58) u59 59)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z5071 u84 84),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1403,(R (R Z5610 u96 96) u112 112),Z1403,Z1403⟩,⟨(R u12 Z2257 12),Z7167,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3527,(R Z7794 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z719 7),(R Z5195 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5713,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z7298,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4430 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R Z5390 u112 112),Z1051,Z1051⟩,⟨Z1931,Z5854,Z1931,Z1931⟩,⟨Z2852,Z7521,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z342 7),Z4978,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1205,Z5504,Z1205,Z1205⟩,⟨Z2136,Z7046,Z2136,Z2136⟩,⟨(R (R Z3261 u125 125) u128 128),Z7693,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z621,(R (R Z5102 u84 84) u96 96),Z621,Z621⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5632 u96 96) u112 112),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7199,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3577,(R Z7825 u116 116),Z3577,Z3577⟩⟩,⟨⟨Z758,(R Z5237 u96 96),Z758,Z758⟩,⟨Z1746,Z5750,Z1746,Z1746⟩,⟨Z2620,Z7372,Z2620,Z2620⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4486 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5415,Z1082,Z1082⟩,⟨Z1963,Z6897,Z1963,Z1963⟩,⟨Z2877,Z7547,Z2877,Z2877⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z5015,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5541,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2194,Z7079,Z2194,Z2194⟩,⟨Z3351,Z7740,Z3351,Z3351⟩⟩,⟨⟨Z650,(R Z5132 u84 84),Z650,Z650⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z5648 u96 96),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u126 Z2394 126),Z7224,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3641⟩,⟨⟨(R u65 Z840 65),Z5275,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u3 3),Z5781,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2675,Z7440,Z2675,Z2675⟩,Z3837⟩⟩,⟨⟨⟨Z289,(R Z4905 u84 84),Z289,Z289⟩,⟨Z1125,(R Z5439 u96 96),Z1125,Z1125⟩,⟨(R u71 Z2007 71),Z6939,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z7591,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z490 u76 76),Z5043,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1364 u59 59),(R Z5588 u96 96),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R Z2237 u105 105),Z7130,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3427,(R Z7764 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z689,(R Z5170 u84 84),Z689,Z689⟩,⟨Z1590,(R Z5687 u112 112),Z1590,Z1590⟩,⟨Z2441,(R Z7263 u116 116),Z2441,Z2441⟩,Z3689⟩,⟨⟨(R Z912 u84 84),(R Z5314 u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u4 Z1833 4),Z5807,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7461,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4316,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z5372,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1902,(R Z5839 u112 112),Z1902,Z1902⟩,⟨Z2825,Z7500,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),Z4947,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z5479,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2068,Z6996,Z2068,Z2068⟩,⟨(R u126 Z3208 126),Z7633,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z556 12),(R Z5078 u84 84),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1407,(R Z5614 u96 96),Z1407,Z1407⟩,⟨(R u12 Z2262 12),Z7175,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3546,(R Z7801 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z725 7),Z5206,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z5724,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z7320,Z2576,Z2576⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4443 u96 96) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,(R Z5398 u112 112),Z1058,Z1058⟩,⟨(R (R Z1949 u46 46) u54 54),Z5859,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2856,Z7525,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z363 71),(R Z4982 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5510 u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7055,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7703 u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z628,(R (R Z5117 u84 84) u96 96),Z628,Z628⟩,⟨Z1461,(R (R Z5636 u96 96) u112 112),Z1461,Z1461⟩,⟨Z2330,Z7203,Z2330,Z2330⟩,⟨Z3593,(R Z7830 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z773,(R Z5242 u96 96),Z773,Z773⟩,⟨Z1754,Z5760,Z1754,Z1754⟩,⟨(R Z2635 u59 59),(R Z7393 u116 116),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4594 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z5422,Z1103,Z1103⟩,⟨Z1974,Z6905,Z1974,Z1974⟩,⟨Z2888,(R Z7566 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u12 Z456 12),Z5020,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1331,Z5558,Z1331,Z1331⟩,⟨Z2204,Z7091,Z2204,Z2204⟩,⟨Z3359,Z7748,Z3359,Z3359⟩⟩,⟨⟨Z654,(R Z5138 u84 84),Z654,Z654⟩,⟨(R u126 Z1536 126),(R Z5652 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2403,Z7244,Z2403,Z2403⟩,Z3647⟩,⟨⟨Z875,(R Z5294 u112 112),Z875,Z875⟩,⟨Z1815,Z5786,Z1815,Z1815⟩,⟨Z2679,Z7445,Z2679,Z2679⟩,Z3854⟩⟩,⟨⟨⟨Z295,(R Z4916 u84 84),Z295,Z295⟩,⟨Z1129,Z5444,Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z6952,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u123 (R u121 Z3047 121) 123),(R Z7595 u116 116),(R u123 (R u121 Z3047 121) 123),(R u123 (R u121 Z3047 121) 123)⟩⟩,⟨⟨(R u12 Z496 12),Z5049,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u123 Z1377 123),(R Z5594 u96 96),(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨Z2245,(R Z7135 u116 116),Z2245,Z2245⟩,⟨Z3441,Z7777,Z3441,Z3441⟩⟩,⟨⟨Z693,(R (R Z5177 u84 84) u112 112),Z693,Z693⟩,⟨Z1595,(R Z5692 u112 112),Z1595,Z1595⟩,⟨(R Z2450 u112 112),Z7274,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3696⟩,⟨⟨(R Z916 u84 84),Z5326,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u4 Z1838 4),Z5811,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2766 u113 113) u125 125),Z7470,(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩,(R Z4136 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4156 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R (R Z5345 u96 96) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1866 u68 68),(R Z5818 u112 112),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u126 Z2800 126),Z7482,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4924 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z5461,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R Z6969 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u123 (R u121 Z3058 121) 123),Z7602,(R u123 (R u121 Z3058 121) 123),(R u123 (R u121 Z3058 121) 123)⟩⟩,⟨⟨Z532,Z5056,Z532,Z532⟩,⟨Z1396,(R Z5602 u96 96),Z1396,Z1396⟩,⟨Z2250,Z7148,Z2250,Z2250⟩,⟨Z3456,Z7783,Z3456,Z3456⟩⟩,⟨⟨Z701,(R Z5184 u84 84),Z701,Z701⟩,⟨(R Z1604 u96 96),Z5699,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2461,Z7287,Z2461,Z2461⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4372 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z5378,Z1023,Z1023⟩,⟨Z1920,(R Z5845 u112 112),Z1920,Z1920⟩,⟨Z2834,(R Z7510 u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4953 u96 96),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1183,(R Z5490 u112 112),Z1183,Z1183⟩,⟨Z2079,Z7018,Z2079,Z2079⟩,⟨(R u64 Z3220 64),Z7643,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R (R Z5089 u84 84) u96 96),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨(R u12 Z1413 12),(R Z5621 u96 96),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R Z2289 u112 112),Z7191,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3566,(R Z7810 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z742 71),Z5220,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,(R Z5736 u112 112),Z1729,Z1729⟩,⟨(R (R (R Z2607 u113 113) u116 116) u122 122),Z7329,(R (R (R Z2607 u113 113) u116 116) u122 122),(R (R (R Z2607 u113 113) u116 116) u122 122)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4464 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,Z5404,Z1072,Z1072⟩,⟨Z1955,Z5869,Z1955,Z1955⟩,⟨Z2862,Z7535,Z2862,Z2862⟩⟩,⟨⟨(R Z386 u68 68),(R Z4989 u96 96),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u57 Z1239 57),(R Z5516 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2183 u105 105) u122 122),Z7069,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7732 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z637,(R (R Z5123 u84 84) u96 96),Z637,Z637⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5641 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7212,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3610,(R Z7844 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5251 u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1761,(R Z5771 u112 112),Z1761,Z1761⟩,⟨Z2668,Z7412,Z2668,Z2668⟩,Z3808⟩⟩,⟨⟨⟨Z265,(R Z4666 u112 112),Z265,Z265⟩,⟨Z1109,(R Z5431 u96 96),Z1109,Z1109⟩,⟨(R u7 Z1986 7),Z6922,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7578,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z483,Z5034,Z483,Z483⟩,⟨(R Z1340 u122 122),Z5575,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u123 Z2221 123),(R Z7105 u116 116),(R u123 Z2221 123),(R u123 Z2221 123)⟩,⟨Z3380,Z7753,Z3380,Z3380⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5150 u84 84) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,Z5671,Z1553,Z1553⟩,⟨Z2413,Z7253,Z2413,Z2413⟩,Z3665⟩,⟨⟨Z897,Z5304,Z897,Z897⟩,⟨Z1821,(R Z5797 u112 112),Z1821,Z1821⟩,⟨Z2686,(R Z7451 u116 116),Z2686,Z2686⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4186 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R Z5350 u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1870 u68 68) u116 116),Z5827,(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R u126 Z2809 126),(R Z7486 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4935,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5466 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,Z6978,Z2044,Z2044⟩,⟨Z3071,Z7614,Z3071,Z3071⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z5066 u84 84) u112 112),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u12 Z1400 12),(R Z5607 u96 96),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2254,(R Z7156 u116 116),Z2254,Z2254⟩,⟨Z3515,Z7791,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z713 7),(R Z5190 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1623,Z5703,Z1623,Z1623⟩,⟨(R u64 Z2471 64),Z7291,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4407,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1044,(R Z5383 u112 112),Z1044,Z1044⟩,⟨Z1924,(R Z5850 u112 112),Z1924,Z1924⟩,⟨Z2848,Z7517,Z2848,Z2848⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4964,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1197,Z5497,Z1197,Z1197⟩,⟨(R u57 Z2086 57),Z7042,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u123 Z3255 123),Z7688,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z599,(R Z5099 u84 84),Z599,Z599⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5625 u96 96) u112 112),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7195,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3572,(R Z7821 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z749 71),Z5234,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,Z5746,Z1740,Z1740⟩,⟨(R (R Z2612 u116 116) u122 122),Z7358,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4478,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1076,Z5411,Z1076,Z1076⟩,⟨Z1960,Z6888,Z1960,Z1960⟩,⟨Z2874,Z7543,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z415 65),Z5008,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5520 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2188 u122 122),Z7075,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3333,Z7736,Z3333,Z3333⟩⟩,⟨⟨Z646,(R Z5127 u84 84),Z646,Z646⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z5645 u96 96),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u126 Z2384 126),Z7218,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3632,(R Z7851 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5267,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1773,Z5777,Z1773,Z1773⟩,⟨Z2672,(R Z7421 u116 116),Z2672,Z2672⟩,Z3830⟩⟩,⟨⟨⟨Z270,(R Z4671 u112 112),Z270,Z270⟩,⟨Z1114,(R (R Z5436 u96 96) u112 112),Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z6933,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7588,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),(R Z5039 u112 112),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1349,Z5582,Z1349,Z1349⟩,⟨(R u123 Z2225 123),(R Z7126 u116 116),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3386,Z7760,Z3386,Z3386⟩⟩,⟨⟨Z684,(R (R Z5158 u84 84) u112 112),Z684,Z684⟩,⟨Z1566,Z5679,Z1566,Z1566⟩,⟨Z2426,Z7258,Z2426,Z2426⟩,Z3675⟩,⟨⟨Z909,Z5309,Z909,Z909⟩,⟨(R u4 Z1828 4),(R Z5801 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2735,Z7457,Z2735,Z2735⟩,(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4291,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z5362,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1894,Z5835,Z1894,Z1894⟩,⟨(R u126 Z2816 126),Z7492,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4942,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),Z5472,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,Z6985,Z2055,Z2055⟩,⟨(R u123 Z3107 123),(R Z7630 u116 116),(R u123 Z3107 123),(R u123 Z3107 123)⟩⟩,⟨⟨(R u12 Z552 12),(R Z5072 u84 84),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u12 Z1404 12),(R Z5611 u96 96),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2258 12),(R Z7168 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3531,(R Z7796 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),Z5198,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5715,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z7300,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4434 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1053,Z5392,Z1053,Z1053⟩,⟨Z1937,Z5855,Z1937,Z1937⟩,⟨Z2853,Z7522,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z343 7),(R Z4979 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1212,Z5506,Z1212,Z1212⟩,⟨(R (R Z2157 u46 46) u58 58),Z7048,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7695 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z623,(R (R Z5108 u84 84) u112 112),Z623,Z623⟩,⟨Z1447,(R (R Z5633 u96 96) u112 112),Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7200 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3579,Z7826,Z3579,Z3579⟩⟩,⟨⟨Z762,(R Z5238 u96 96),Z762,Z762⟩,⟨Z1749,(R Z5754 u112 112),Z1749,Z1749⟩,⟨Z2623,(R Z7375 u116 116),Z2623,Z2623⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4488 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5419,Z1088,Z1088⟩,⟨Z1968,(R Z6899 u116 116),Z1968,Z1968⟩,⟨Z2878,Z7548,Z2878,Z2878⟩⟩,⟨⟨Z440,Z5016,Z440,Z440⟩,⟨Z1325,Z5549,Z1325,Z1325⟩,⟨Z2196,(R Z7080 u116 116),Z2196,Z2196⟩,⟨Z3352,Z7741,Z3352,Z3352⟩⟩,⟨⟨Z651,(R Z5133 u84 84),Z651,Z651⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5649 u96 96),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2396 u112 112),(R Z7225 u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3642⟩,⟨⟨(R u65 Z843 65),Z5284,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u3 3),Z5782,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2676,(R Z7442 u116 116),Z2676,Z2676⟩,Z3839⟩⟩,⟨⟨⟨Z291,(R Z4906 u84 84),Z291,Z291⟩,⟨Z1126,(R Z5440 u96 96),Z1126,Z1126⟩,⟨(R u71 Z2010 71),Z6942,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z7592,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨Z491,Z5045,Z491,Z491⟩,⟨(R Z1365 u59 59),(R Z5589 u96 96),(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨Z2242,Z7131,Z2242,Z2242⟩,⟨Z3433,Z7765,Z3433,Z3433⟩⟩,⟨⟨Z690,(R (R Z5172 u84 84) u112 112),Z690,Z690⟩,⟨Z1591,(R Z5688 u112 112),Z1591,Z1591⟩,⟨Z2443,Z7265,Z2443,Z2443⟩,Z3690⟩,⟨⟨(R Z913 u84 84),Z5317,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u4 Z1834 4),Z5808,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7464,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4318 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z5373,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1905,(R Z5840 u112 112),Z1905,Z1905⟩,⟨Z2826,Z7502,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z331 71),Z4948,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),Z5480,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,Z6997,Z2072,Z2072⟩,⟨(R u126 Z3209 126),Z7634,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R (R Z5081 u84 84) u112 112),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨(R u12 Z1408 12),(R Z5615 u96 96),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2270,Z7179,Z2270,Z2270⟩,⟨Z3547,Z7803,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z733 71),Z5207,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,Z5730,Z1712,Z1712⟩,⟨(R (R Z2581 u54 54) u58 58),Z7322,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4444 u96 96) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1060,(R Z5399 u112 112),Z1060,Z1060⟩,⟨(R (R Z1950 u46 46) u54 54),Z5860,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2857,Z7526,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4984 u96 96) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1231 u84 84),(R Z5511 u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2173,Z7058,Z2173,Z2173⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7704,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z629,(R (R Z5118 u84 84) u96 96),Z629,Z629⟩,⟨Z1464,(R (R Z5637 u96 96) u112 112),Z1464,Z1464⟩,⟨Z2336,Z7204,Z2336,Z2336⟩,⟨Z3594,Z7831,Z3594,Z3594⟩⟩,⟨⟨Z774,(R Z5243 u96 96),Z774,Z774⟩,⟨Z1755,Z5766,Z1755,Z1755⟩,⟨(R Z2637 u59 59),Z7398,(R Z2637 u59 59),(R Z2637 u59 59)⟩,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4602,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R Z5424 u112 112),Z1104,Z1104⟩,⟨Z1975,Z6906,Z1975,Z1975⟩,⟨Z2897,Z7568,Z2897,Z2897⟩⟩,⟨⟨Z459,Z5021,Z459,Z459⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z5566 u112 112),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2207,Z7092,Z2207,Z2207⟩,⟨Z3372,Z7749,Z3372,Z3372⟩⟩,⟨⟨Z657,(R (R Z5141 u84 84) u112 112),Z657,Z657⟩,⟨(R u126 Z1544 126),Z5661,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2404,(R Z7246 u116 116),Z2404,Z2404⟩,Z3649⟩,⟨⟨Z877,(R Z5296 u112 112),Z877,Z877⟩,⟨Z1816,Z5788,Z1816,Z1816⟩,⟨Z2680,Z7447,Z2680,Z2680⟩,Z3858⟩⟩,⟨⟨⟨Z296,(R Z4918 u84 84),Z296,Z296⟩,⟨(R u7 Z1132 7),(R Z5447 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z6955,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u123 (R u121 Z3048 121) 123),Z7596,(R u123 (R u121 Z3048 121) 123),(R u123 (R u121 Z3048 121) 123)⟩⟩,⟨⟨(R u12 Z499 12),Z5050,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u123 Z1386 123),(R Z5596 u96 96),(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨(R u12 Z2246 12),Z7137,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3443,Z7778,Z3443,Z3443⟩⟩,⟨⟨Z695,(R Z5178 u84 84),Z695,Z695⟩,⟨(R Z1600 u96 96),Z5693,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2451 u112 112),Z7275,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3707⟩,⟨⟨Z917,(R Z5333 u112 112),Z917,Z917⟩,⟨Z1845,Z5812,Z1845,Z1845⟩,⟨(R (R Z2767 u113 113) u125 125),Z7471,(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩,(R (R Z4138 u84 84) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26366 ok26366)
