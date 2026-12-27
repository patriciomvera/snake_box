import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s25436 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94564442800139) (lf 57349) (lf 57349)) (node (lf 55528894275619) (lf 819754093060210740) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543875) (lf 8781397851398063046664) (lf 15369543875) (lf 15369543875)) (lf 974947)) (node (node (lf 106507) (lf 119856096346202) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 1026920777310109750) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843434573) (lf 7674593213570546450452) (lf 62127843434573) (lf 62127843434573)) (lf 3211529)) (node (node (lf 1812127763) (lf 8053686296) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 125351037239368) (lf 12282388627) (lf 12282388627)) (node (lf 53332689952801) (lf 828753601639006240) (lf 53332689952801) (lf 53332689952801)) (lf 3375413)) (node (node (lf 103914386186381) (lf 1026906483659112476) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823216672815) (lf 8855491124144743727206) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407411962027) (lf 7674755370644922777670) (lf 131407411962027) (lf 131407411962027)) (lf 3375473))) (node (node (node (lf 1597573) (lf 1035926879670681652) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 98962489540660) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 8191210127429340741640) (lf 44535120437257) (lf 44535120437257)) (lf 7986798647)) (node (node (lf 6346382602072256233604) (lf 139647037456480) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 9371972910223507357750) (lf 3288719399) (lf 3288719399)) (node (lf 14027440272) (lf 7453178242589612261398) (lf 14027440272) (lf 14027440272)) (lf 3326223)) (node (node (lf 10537312403) (lf 774704902646890524) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 1035947767908483148) (lf 1499191) (lf 1499191)) (node (lf 15504007331) (lf 7674737335355692335136) (lf 15504007331) (lf 15504007331)) (lf 3195205)) (node (node (lf 4228112407) (lf 1080949680529866780) (lf 4228112407) (lf 4228112407)) (node (lf 17114325167) (lf 6493920521460625080328) (lf 17114325167) (lf 17114325167)) (lf 62129856929895) (lf 3219847))) (node (node (node (lf 2483134469) (lf 981890277923356683) (lf 2483134469) (lf 2483134469)) (node (lf 1368229) (lf 8486484157588052852788) (lf 1368229) (lf 1368229)) (node (lf 44535388921869) (lf 7305586270103599759372) (lf 44535388921869) (lf 44535388921869)) (lf 69826438225983)) (node (node (lf 1695883) (lf 1026906483658555416) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 1053947873035124800) (lf 12819226791) (lf 12819226791)) (node (lf 6107586635) (lf 828759098526138390) (lf 6107586635) (lf 6107586635)) (lf 3277083)) (node (node (lf 819742003734659206) (lf 8043600157037493141532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 1053968763756265548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 130307497435301) (lf 7305766428382346068006) (lf 130307497435301) (lf 130307497435301)) (lf 3178833)) (node (node (lf 53328528777241) (lf 94563100852268) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557105825) (lf 7674521149379438624776) (lf 106115557105825) (lf 106115557105825)) (lf 140203907735787) (lf 98965106622488))) (node (node (node (lf 73735) (lf 6443073543) (lf 73735) (lf 73735)) (node (lf 10994736874783047434250) (lf 864791189114060854) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989319) (lf 936849886958714892) (lf 6375989319) (lf 6375989319)) (lf 17249067201)) (node (node (lf 3288604689) (lf 105559559241752) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 1035933475465379904) (lf 11879686289) (lf 11879686289)) (node (lf 69825498701915) (lf 6051252716781923729434) (lf 69825498701915) (lf 69825498701915)) (lf 3227943)) (node (node (lf 14698127515) (lf 1053928081825792028) (lf 14698127515) (lf 14698127515)) (node (lf 104465551409306) (lf 9371999951612480929882) (lf 104465551409306) (lf 104465551409306)) (node (lf 135805189808295) (lf 909831590682116158) (lf 135805189808295) (lf 135805189808295)) (lf 3391845)) (node (node (lf 1335331) (lf 1026915279752134700) (lf 1335331) (lf 1335331)) (node (lf 5570617411) (lf 7231844327605877866504) (lf 5570617411) (lf 5570617411)) (lf 9372026984762365821102) (lf 85766739034123)))) (node (node (node (node (lf 548869) (lf 819754091852234763) (lf 548869) (lf 548869)) (node (lf 10773132750418740527108) (lf 8412535051706494795828) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56629748359235) (lf 7305703361494888349704) (lf 56629748359235) (lf 56629748359235)) (lf 679987)) (node (node (lf 1155211) (lf 1080983766665396314) (lf 1155211) (lf 1155211)) (node (lf 130303739125901) (lf 100063611813942) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 855785094202769428) (lf 62127843418185) (lf 62127843418185)) (lf 3326217)) (node (node (lf 10403094675) (lf 125351037239320) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 139646433230920) (lf 29140480991253) (lf 29140480991253)) (node (lf 6913040483) (lf 828759099197227040) (lf 6913040483) (lf 6913040483)) (lf 3522869)) (node (node (lf 846764701413228692) (lf 85769960816668) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 96114251527134608588390430) (lf 1080992561483350122) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1071986469458690218) (lf 8191291228506517274698) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3482023))) (node (node (node (lf 1597575) (lf 100060390408199) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 98964100153396) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 8191237149027105013768) (lf 58829979623499) (lf 58829979623499)) (lf 2023655)) (node (node (lf 253969) (lf 1144039658134208523) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 1080963974181027894) (lf 4228243499) (lf 4228243499)) (node (lf 1522266157645053970) (lf 828750302432985110) (lf 1522266157645053970) (lf 1522266157645053970)) (lf 3293461)) (node (node (lf 12147990677) (lf 8412490002516081475612) (lf 12147990677) (lf 12147990677)) (node (lf 65424633159703) (lf 1144034160575987788) (lf 65424633159703) (lf 65424633159703)) (node (lf 1876069) (lf 7674728330355460833316) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 10805829783) (lf 810742496027377708) (lf 10805829783) (lf 10805829783)) (node (lf 35738356162593) (lf 7305577260705321746440) (lf 35738356162593) (lf 35738356162593)) (lf 62129856897103) (lf 3408255))) (node (node (node (lf 4630814725) (lf 1026926274868150283) (lf 4630814725) (lf 4630814725)) (node (lf 11879620745) (lf 1026919677798645812) (lf 11879620745) (lf 11879620745)) (node (lf 5436448837) (lf 828750301761896460) (lf 5436448837) (lf 5436448837)) (lf 141304358953199)) (node (node (lf 1433759) (lf 85769960259608) (lf 1433759) (lf 1433759)) (node (lf 35737416622125) (lf 981890278326222912) (lf 35737416622125) (lf 35737416622125)) (node (lf 12765570287405265141786) (lf 8781442895090918227990) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178785)) (node (node (lf 18143619751945) (lf 864776895194464284) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526455) (lf 128650914381900) (lf 12953526455) (lf 12953526455)) (node (lf 61029808136231) (lf 882806693443436586) (lf 61029808136231) (lf 61029808136231)) (lf 3293521)) (node (node (lf 53330676293657) (lf 94566053642284) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197630113) (lf 6125012661583527231496) (lf 141300197630113) (lf 141300197630113)) (lf 140203907735759) (lf 6442647559))) (node (node (node (lf 1122439) (lf 125351037075467) (lf 1122439) (lf 1122439)) (node (lf 15772000427) (lf 864791192066850870) (lf 15772000427) (lf 15772000427)) (node (lf 14027448519) (lf 7305586274501646270484) (lf 14027448519) (lf 14027448519)) (lf 3187075)) (node (node (lf 10805715085) (lf 1144019866924613656) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 6443073608) (lf 132503030833297) (lf 132503030833297)) (node (lf 12913153249393756454942) (lf 8781370839695903424538) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162411)) (node (node (lf 1286173) (lf 981870486714155036) (lf 1286173) (lf 1286173)) (node (lf 1548445) (lf 125352379449440) (lf 1548445) (lf 1548445)) (node (lf 1974503) (lf 909834889216999492) (lf 1974503) (lf 1974503)) (lf 3539301)) (node (node (lf 6644097059) (lf 94566053838892) (lf 6644097059) (lf 6644097059)) (node (lf 15235326147) (lf 8781370829800298774536) (lf 15235326147) (lf 15235326147)) (lf 62129856716849) (lf 85768349646855)))) (node (node (node (node (lf 286739) (lf 98965375254580) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 9371765743541136310324) (lf 12148056227) (lf 12148056227)) (node (lf 12027736546106405347334) (lf 882806691161735176) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1859763)) (node (node (lf 1155085) (lf 126452897726560) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 8634058111277509328950) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750363153) (lf 7674701299961603538964) (lf 53331750363153) (lf 53331750363153)) (lf 3260685)) (node (node (lf 12013756563) (lf 8053850136) (lf 12013756563) (lf 12013756563)) (node (lf 169328347742228) (lf 1144039658134208584) (lf 169328347742228) (lf 169328347742228)) (node (lf 7181492323) (lf 891813892027105312) (lf 7181492323) (lf 7181492323)) (lf 3309887)) (node (node (lf 1302559) (lf 8855464061865049227292) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 5903588682303826657288) (lf 12953575583) (lf 12953575583)) (lf 16175177963) (lf 3375481))) (node (node (node (lf 1597587) (lf 1026920777309929483) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1026919677798481972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314768067) (lf 8781541966586139164680) (lf 129207314768067) (lf 129207314768067)) (lf 25233924214)) (node (node (lf 81605370723245044590002182) (lf 1080992560946429963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 1035933474257174592) (lf 7449600047) (lf 7449600047)) (node (lf 2023647) (lf 6493992586751244533782) (lf 2023647) (lf 2023647)) (lf 3277079)) (node (node (lf 30238247673875) (lf 810733699665920028) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015777091751) (lf 131948912312396) (lf 105015777091751) (lf 105015777091751)) (node (lf 1603336999258325028) (lf 7305703377987562766374) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342663)) (node (node (lf 12819095707) (lf 819749695282135084) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421881) (lf 5682272789415183171592) (lf 106115691421881) (lf 106115691421881)) (lf 69826438324327) (lf 9059893259))) (node (node (node (lf 13221568645) (lf 9060319304) (lf 13221568645) (lf 13221568645)) (node (lf 1515697) (lf 98964100350004) (lf 1515697) (lf 1515697)) (node (lf 1695823) (lf 7305658327697637818380) (lf 1695823) (lf 1695823)) (lf 140204310257855)) (node (node (lf 1187857) (lf 1026915279751708696) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 1053947873035288640) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698496154) (lf 909828289865531414) (lf 14698496154) (lf 14698496154)) (lf 3326241)) (node (node (lf 1261025489527668744) (lf 8412580074508629049372) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12819259563) (lf 1026940568519573594) (lf 12819259563) (lf 12819259563)) (node (lf 16040911075) (lf 882806693846089776) (lf 16040911075) (lf 16040911075)) (lf 3162463)) (node (node (lf 106113677910173) (lf 1035922479140929580) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595480224) (lf 7453178234893030866952) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 131407411994799) (lf 125353386082328))) (node (node (node (lf 1122313) (lf 128649974611979) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 1026920777310076982) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 7305604288900155785236) (lf 14966972619) (lf 14966972619)) (lf 3318163)) (node (node (lf 11879456905) (lf 131948912115736) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 8053686344) (lf 3691421747) (lf 3691421747)) (node (lf 17114587355) (lf 7305703371390492999706) (lf 17114587355) (lf 17114587355)) (lf 3375405)) (node (node (lf 18143888187405) (lf 1053928081825824796) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058221) (lf 1080992560946430048) (lf 12685058221) (lf 12685058221)) (node (lf 61030076604459) (lf 999907981276201030) (lf 61030076604459) (lf 61030076604459)) (lf 3359083)) (node (node (lf 11476983971) (lf 8634112148975479734316) (lf 11476983971) (lf 11476983971)) (node (lf 1017924579749298371) (lf 8781388844198808289288) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 16175194349) (lf 1026906483658555403)))) (node (node (node (node (lf 1106053) (lf 98965106982964) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 864790090944610356) (lf 12148121765) (lf 12148121765)) (node (lf 1035941177349128326) (lf 1071957875511640072) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147495)) (node (node (lf 81000834017453136398098442) (lf 128649974775819) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709974640019669132) (lf 1080963973644025910) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901283135817486237712) (lf 7674737328758622568468) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3211535)) (node (node (lf 29139004497941) (lf 1144040757645852696) (lf 29139004497941) (lf 29139004497941)) (node (lf 846777897163571364) (lf 1144042956669141064) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15369789635) (lf 1071957877122252832) (lf 15369789635) (lf 15369789635)) (lf 3473729)) (node (node (lf 6375612447) (lf 1035913684256079900) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117023) (lf 5682263782215928414216) (lf 140200686117023) (lf 140200686117023)) (lf 16175177901) (lf 3473785))) (node (node (node (lf 1409359877) (lf 1080963973643681803) (lf 1409359877) (lf 1409359877)) (node (lf 12282290339) (lf 98964100186164) (lf 12282290339) (lf 12282290339)) (node (lf 1053962173196812426) (lf 8781650052977196253192) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2105533)) (node (node (lf 1433745) (lf 810733698323546136) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 981890277923455040) (lf 16040468655) (lf 16040468655)) (node (lf 2023575) (lf 828753600967917590) (lf 2023575) (lf 2023575)) (lf 3490073)) (node (node (lf 10256632915856673923078) (lf 8412526031313100505116) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 7010591510958326464662) (lf 1053967664244621388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 125909316706469) (lf 909828290939273254) (lf 125909316706469) (lf 125909316706469)) (lf 3195211)) (node (node (lf 14966841503) (lf 9371765739143089799212) (lf 14966841503) (lf 14966841503)) (node (lf 106115691323553) (lf 6493929528659879837704) (lf 106115691323553) (lf 106115691323553)) (lf 110620845065368920025317422) (lf 9060483083))) (node (node (node (lf 11074183301) (lf 131948912115719) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 8855473082258443518004) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 855785093665898508) (lf 7449747535) (lf 7449747535)) (lf 1153061708849987774)) (node (node (lf 5435957261) (lf 1026919677798285336) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 8634103152771341254720) (lf 11879702701) (lf 11879702701)) (node (lf 794701) (lf 7305793441184017317910) (lf 794701) (lf 794701)) (lf 3260709)) (node (node (lf 10671595675) (lf 9371810766343270563868) (lf 10671595675) (lf 10671595675)) (node (lf 104466222563498) (lf 119854821277786) (lf 104466222563498) (lf 104466222563498)) (node (lf 16040911047) (lf 7305793455477668479024) (lf 16040911047) (lf 16040911047)) (lf 3440993)) (node (node (lf 105563922088092) (lf 8412697176895033917484) (lf 105563922088092) (lf 105563922088092)) (node (lf 4765294659) (lf 6125039683181291503624) (lf 4765294659) (lf 4765294659)) (lf 140203773452463) (lf 139647037456408))) (node (node (node (lf 9740205138888510980100) (lf 8053686283) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 100063611781174) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 7305649324896429572116) (lf 16040845519) (lf 16040845519)) (lf 3514795)) (node (node (lf 14027202705) (lf 6443073560) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 1035947767908483144) (lf 12148170915) (lf 12148170915)) (node (lf 17114587295) (lf 909828290133966874) (lf 17114587295) (lf 17114587295)) (lf 3178801)) (node (node (lf 88521223397525) (lf 981870487116922908) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211759) (lf 139646433427552) (lf 35738356211759) (lf 35738356211759)) (node (lf 1630361895557480490) (lf 7305793463174249873470) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3162479)) (node (node (lf 15235113123) (lf 8855491092258906521644) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 7305658325498614562824) (lf 55530505183301) (lf 55530505183301)) (lf 17248952529) (lf 94567060308012))))) (node (node (node (node (node (lf 90117) (lf 94567328907308) (lf 90117) (lf 90117)) (node (lf 29140078338053) (lf 819754093328646196) (lf 29140078338053) (lf 29140078338053)) (node (lf 15369543813) (lf 7305676339897124077576) (lf 15369543813) (lf 15369543813)) (lf 974899)) (node (node (lf 221195) (lf 1026940568519524359) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 1035927976699068470) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 828759098391920660) (lf 53331750412361) (lf 53331750412361)) (lf 3227913)) (node (node (lf 3422740499) (lf 119853210615832) (lf 3422740499) (lf 3422740499)) (node (lf 1466531) (lf 128649974775880) (lf 1466531) (lf 1466531)) (node (lf 6510223393) (lf 7305658338692754096160) (lf 6510223393) (lf 6510223393)) (lf 3391797)) (node (node (lf 88521223348365) (lf 1035913683048071196) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823216672799) (lf 1053968764695822438) (lf 69823216672799) (lf 69823216672799)) (node (lf 131407411765419) (lf 8191264204709729747014) (lf 131407411765419) (lf 131407411765419)) (lf 3408241))) (node (node (node (lf 1138823) (lf 1080962874132037643) (lf 1138823) (lf 1138823)) (node (lf 15369281669) (lf 1035926877187407924) (lf 15369281669) (lf 15369281669)) (node (lf 1477224663142154308) (lf 7305793433487435923464) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 17114783975)) (node (node (lf 702640716170477700) (lf 139647305891936) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4228259887) (lf 1035927977907241014) (lf 4228259887) (lf 4228259887)) (node (lf 131955422773392) (lf 7674539171474529533974) (lf 131955422773392) (lf 131955422773392)) (lf 3195157)) (node (node (lf 12147925139) (lf 774704902915325980) (lf 12147925139) (lf 12147925139)) (node (lf 34638307680279) (lf 1053962166686400588) (lf 34638307680279) (lf 34638307680279)) (node (lf 15772442819) (lf 828753601907441700) (lf 15772442819) (lf 15772442819)) (lf 3227973)) (node (node (lf 6375596055) (lf 9372026939125384740892) (lf 6375596055) (lf 6375596055)) (node (lf 17114325151) (lf 828743704423596040) (lf 17114325151) (lf 17114325151)) (lf 69826572574827) (lf 3416479))) (node (node (node (lf 4630618117) (lf 981890281211904064) (lf 4630618117) (lf 4630618117)) (node (lf 12416589991) (lf 8634058110177997701172) (lf 12416589991) (lf 12416589991)) (node (lf 5167996997) (lf 7674521151578461880332) (lf 5167996997) (lf 5167996997)) (lf 1720444884563640414)) (node (node (lf 1302663) (lf 1035913683047514136) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 1080969471202000960) (lf 16040452263) (lf 16040452263)) (node (lf 6107521051) (lf 7231916392896497319958) (lf 6107521051) (lf 6107521051)) (lf 3293467)) (node (node (lf 18143619768341) (lf 819740900531290140) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 126451891093580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1062975421309026468) (lf 7305793449980110340134) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3211601)) (node (node (lf 35736342732817) (lf 981879282807144492) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115288670369) (lf 8191029983444245594120) (lf 106115288670369) (lf 106115288670369)) (lf 132507192090831) (lf 100064618266648))) (node (node (node (lf 188423) (lf 9060483148) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 8043645207327418089526) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 7674728317161321299980) (lf 7449731143) (lf 7449731143)) (lf 17248952513)) (node (node (lf 5436088337) (lf 1026926274868150296) (lf 5436088337) (lf 5436088337)) (node (lf 16174686381) (lf 9371981922920320254016) (lf 16174686381) (lf 16174686381)) (node (lf 69825498701903) (lf 6125039693076896153626) (lf 69825498701903) (lf 69825498701903)) (lf 3260711)) (node (node (lf 14698143899) (lf 1080949679992668188) (lf 14698143899) (lf 14698143899)) (node (lf 1581245) (lf 1035953265466703968) (lf 1581245) (lf 1581245)) (node (lf 9076870067985174806694) (lf 936853188446388286) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613)) (node (node (lf 2617548835) (lf 1035922479141093420) (lf 2617548835) (lf 2617548835)) (node (lf 6644359235) (lf 7305631303900850290696) (lf 6644359235) (lf 6644359235)) (lf 9372026984762097385646) (lf 85767007469575)))) (node (node (node (node (lf 155659) (lf 864790088797028363) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 8486322028001467220020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630151028807) (lf 7674638242969750470664) (lf 56630151028807) (lf 56630151028807)) (lf 1666396739890462770)) (node (node (lf 1269899) (lf 125353386082400) (lf 1269899) (lf 1269899)) (node (lf 130304007577765) (lf 1144014369366573110) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192781) (lf 891813891221798932) (lf 62128917192781) (lf 62128917192781)) (lf 3178765)) (node (node (lf 12013707411) (lf 126450683084824) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856932) (lf 1035953265466703944) (lf 169328347856932) (lf 169328347856932)) (node (lf 7181475939) (lf 7305703374689027883040) (lf 7181475939) (lf 7181475939)) (lf 3359031)) (node (node (lf 846764701413228684) (lf 1144000075715575836) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11732696719070564040734) (lf 1144042956669255786) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1071986469458493610) (lf 3359091))) (node (node (node (lf 1335435) (lf 100060390408203) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 1144013269854912564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 8781532959386884407304) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16577781943)) (node (node (lf 385035) (lf 1144039659006836836) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 105558217130048) (lf 7449468971) (lf 7449468971)) (node (lf 1613973) (lf 7305631311597431685142) (lf 1613973) (lf 1613973)) (lf 3162391)) (node (node (lf 12147925125) (lf 8486276978811053899804) (lf 12147925125) (lf 12147925125)) (node (lf 11437512784544503578662) (lf 125351037239372) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 55531981545509) (lf 7674737337554715590692) (lf 55531981545509) (lf 55531981545509)) (lf 3227975)) (node (node (lf 12819112095) (lf 8043591158634331406380) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028272) (lf 7674512142180183867400) (lf 175926223028272) (lf 175926223028272)) (lf 62129856897071) (lf 3441023))) (node (node (node (lf 9463472261) (lf 1053947873035026443) (lf 9463472261) (lf 9463472261)) (node (lf 1450149) (lf 1035926877187604532) (lf 1450149) (lf 1450149)) (node (lf 44535388872717) (lf 7305631306099873546252) (lf 44535388872717) (lf 44535388872717)) (lf 141304358887615)) (node (node (lf 1695903) (lf 1144000075715018776) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 8412697187890150195264) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610245001371) (lf 855785094336987158) (lf 122610245001371) (lf 122610245001371)) (lf 3211553)) (node (node (lf 1261025489527685140) (lf 864776895462899740) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953526453) (lf 1144042956669141068) (lf 12953526453) (lf 12953526453)) (node (lf 65427854647335) (lf 891813892698193962) (lf 65427854647335) (lf 65427854647335)) (lf 3342673)) (node (node (lf 87046200935750735069642768) (lf 1144008871808401452) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7121298999747529801888) (lf 828747002958528520) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 140203907735727) (lf 9060483096))) (node (node (node (lf 1237127) (lf 125353654517836) (lf 1237127) (lf 1237127)) (node (lf 15772016811) (lf 100060658991158) (lf 15772016811) (lf 15772016811)) (node (lf 14966989007) (lf 7674521155976508391444) (lf 14966989007) (lf 14966989007)) (lf 3195139)) (node (node (lf 11879456909) (lf 5100863512) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 125351037075528) (lf 16174817457) (lf 16174817457)) (node (lf 105785658228184424664121374) (lf 6494001596149522546714) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195179)) (node (node (lf 18143888236565) (lf 85768350040092) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559221) (lf 1144039658134208608) (lf 12953559221) (lf 12953559221)) (node (lf 1974501) (lf 936856486981271620) (lf 1974501) (lf 1974501)) (lf 3359079)) (node (node (lf 11476967587) (lf 1144008871808598060) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 828752500516749320) (lf 13624729795) (lf 13624729795)) (lf 202317723713616) (lf 85770967449628)))) (node (node (node (node (lf 548883) (lf 981883680853491723) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 864790089333997620) (lf 15369281699) (lf 15369281699)) (node (lf 12027736546106338197510) (lf 891813890416492552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16510632114)) (node (node (lf 80999653353768227677749252) (lf 126450683084811) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 1026920777310273590) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843385361) (lf 7305793440084505690132) (lf 62127843385361) (lf 62127843385361)) (lf 3293453)) (node (node (lf 801725406134829203) (lf 139646433230872) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 101716973740181) (lf 1053968763756265544) (lf 101716973740181) (lf 101716973740181)) (node (lf 6913024067) (lf 909828290536620064) (lf 6913024067) (lf 6913024067)) (lf 3350935)) (node (node (lf 2214846491) (lf 9371972895929856196636) (lf 2214846491) (lf 2214846491)) (node (lf 17114341567) (lf 7305541231908302716936) (lf 17114341567) (lf 17114341567)) (lf 15906726117) (lf 3408249))) (node (node (node (lf 1597603) (lf 1026920779927552054) (lf 1597603) (lf 1597603)) (node (lf 10847144912192639614982) (lf 1035926877187440692) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981897982089117834) (lf 7674755336560062316552) (lf 981897982089117834) (lf 981897982089117834)) (lf 25233924214)) (node (node (lf 1187979) (lf 131950456012912) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1053947873035092032) (lf 11879702699) (lf 11879702699)) (node (lf 1826967) (lf 7305649325995941199894) (lf 1826967) (lf 1826967)) (lf 3293463)) (node (node (lf 30238650343447) (lf 810733699934355484) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091735) (lf 8053850188) (lf 105015777091735) (lf 105015777091735)) (node (lf 1603336999258325028) (lf 855785095410728998) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457353)) (node (node (lf 14966579355) (lf 8043600165833586163756) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421873) (lf 5903633718300100444168) (lf 106115691421873) (lf 106115691421873)) (lf 61030076833839) (lf 85770966892555))) (node (node (node (lf 10000375941) (lf 9328754760) (lf 10000375941) (lf 10000375941)) (node (lf 1450121) (lf 1144013269855109172) (lf 1450121) (lf 1450121)) (node (lf 5436465227) (lf 7453232280287582666764) (lf 5436465227) (lf 5436465227)) (lf 140203773386943)) (node (node (lf 1140957193) (lf 94566053412888) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 105561170116672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 794715) (lf 936849887629803542) (lf 794715) (lf 794715)) (lf 3178789)) (node (node (lf 1269787) (lf 8486367050803601473564) (lf 1269787) (lf 1269787)) (node (lf 12819259547) (lf 1035947767908532314) (lf 12819259547) (lf 12819259547)) (node (lf 15504007367) (lf 891813893100847152) (lf 15504007367) (lf 15504007367)) (lf 3244383)) (node (node (lf 106113677893777) (lf 94566053675052) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933327044768) (lf 7674539163777948139528) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 140203773485263) (lf 126452897726488))) (node (node (node (lf 40133852274697) (lf 128652189450316) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131685) (lf 1035927976699035702) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 828750302298767380) (lf 16040714443) (lf 16040714443)) (lf 3350935)) (node (node (lf 14026940553) (lf 8053653528) (lf 14026940553) (lf 14026940553)) (node (lf 3557187603) (lf 139646433067080) (lf 3557187603) (lf 3557187603)) (node (lf 14967070879) (lf 8781442897289941483546) (lf 14967070879) (lf 14967070879)) (lf 3391789)) (node (node (lf 2214830101) (lf 1080949679992700956) (lf 2214830101) (lf 2214830101)) (node (lf 12685058205) (lf 128650914381920) (lf 12685058205) (lf 12685058205)) (node (lf 1630363545429098570) (lf 1071965575314260038) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391851)) (node (node (lf 12013854883) (lf 8855473077860397006892) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 6494001586253917896712) (lf 1613893) (lf 1613893)) (lf 17248952559) (lf 810742494416699403)))) (node (node (node (node (lf 1138821) (lf 98962489376779) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 8412580087702768582708) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 7231979435594699227144) (lf 44535120453701) (lf 44535120453701)) (lf 8121147447)) (node (node (lf 81000834017453136196747268) (lf 131950455947360) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709976289488437388) (lf 100063611977782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901350691461298487312) (lf 8781587009179482718228) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3244303)) (node (node (lf 83417800140907063963435012) (lf 1144042956669141016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 846777897163571348) (lf 139646433427528) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15369789603) (lf 7305766425083811184672) (lf 15369789603) (lf 15369789603)) (lf 3522881)) (node (node (lf 2080595991) (lf 9371981903129110954012) (lf 2080595991) (lf 2080595991)) (node (lf 12819292335) (lf 5903624711100845686792) (lf 12819292335) (lf 12819292335)) (lf 15906676909) (lf 3506553))) (node (node (node (lf 2483101701) (lf 100064618807350) (lf 2483101701) (lf 2483101701)) (node (lf 12282355879) (lf 1144013269854945332) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478159274122) (lf 828743704692031500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1941693)) (node (node (lf 1695889) (lf 819740897712504856) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 105559559340096) (lf 11745452199) (lf 11745452199)) (node (lf 135254830006422) (lf 7305658333195195957270) (lf 135254830006422) (lf 135254830006422)) (lf 3162395)) (node (node (lf 10256632915856606773254) (lf 8486313007608072929308) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 1080989262411497548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15906676933) (lf 936849888703545382) (lf 15906676933) (lf 15906676933)) (lf 3244363)) (node (node (lf 1318945) (lf 864785691287486508) (lf 1318945) (lf 1318945)) (node (lf 141300197744817) (lf 828744803935240200) (lf 141300197744817) (lf 141300197744817)) (lf 110621361578709332567638062) (lf 125353386082315))) (node (node (node (lf 13221666949) (lf 131948912115723) (lf 13221666949) (lf 13221666949)) (node (lf 58826892337187) (lf 9371981916323250487348) (lf 58826892337187) (lf 58826892337187)) (node (lf 5302214727) (lf 882806691430170636) (lf 5302214727) (lf 5302214727)) (lf 1153061708313116862)) (node (node (lf 2214731785) (lf 100060658843672) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 8855464081656258527296) (lf 106114751783085) (lf 106114751783085)) (node (lf 794653) (lf 7674728322658879438870) (lf 794653) (lf 794653)) (lf 3309861)) (node (node (lf 120407194837147) (lf 85767007830044) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466222563482) (lf 1144034160576036954) (lf 104466222563482) (lf 104466222563482)) (node (lf 16577781959) (lf 7674728336952530599984) (lf 16577781959) (lf 16577781959)) (lf 3490145)) (node (node (lf 864779649745649808) (lf 8486484153190006341676) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5033730115) (lf 6493974564656153624584) (lf 5033730115) (lf 5033730115)) (lf 9372026984762366017742) (lf 819740897712504843))) (node (node (node (lf 9740205143287027277830) (lf 9329115212) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351106279510458404) (lf 1144014369366540342) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8781650092566125297862) (lf 7674584206371291693076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3547567)) (node (node (lf 1543675923) (lf 125351037075480) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1053962166686400584) (lf 12148170899) (lf 12148170899)) (node (lf 1144036915530023070) (lf 7305793443383040573466) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3211569)) (node (node (lf 88521223397517) (lf 8412697168098940895260) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211743) (lf 9371981942711529554020) (lf 35738356211743) (lf 35738356211743)) (node (lf 131407546245347) (lf 7674728344649111994430) (lf 131407546245347) (lf 131407546245347)) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 9371999926323713490988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715013) (lf 7453232278088559411208) (lf 55530236715013) (lf 55530236715013)) (lf 17248952497) (lf 94563100622859))))) (node (node (node (node (node (lf 155653) (lf 1026915279751708683) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 8043600170231632674868) (lf 55528894341157) (lf 55528894341157)) (node (lf 125357547602052) (lf 828759097586614280) (lf 125357547602052) (lf 125357547602052)) (lf 811091)) (node (node (lf 352267) (lf 1026940568519524363) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 1053942375476985910) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434569) (lf 7305703368091958116372) (lf 62127843434569) (lf 62127843434569)) (lf 3260681)) (node (node (lf 5570224147) (lf 1035947767908483096) (lf 5570224147) (lf 5570224147)) (node (lf 1466515) (lf 131948912312392) (lf 1466515) (lf 1466515)) (node (lf 1585320401457250336) (lf 828755800662294560) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424565)) (node (node (lf 103914654638229) (lf 1053928081825988636) (lf 103914654638229) (lf 103914654638229)) (node (lf 11732417495893667069982) (lf 1080990362460094566) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 129207851638955) (lf 8191291226307494019142) (lf 129207851638955) (lf 129207851638955)) (lf 3441009))) (node (node (node (lf 1204359) (lf 1144013269854748683) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 1053941275965325364) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477224663142137864) (lf 7453367386077380771848) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 2089207)) (node (node (lf 774698310208405636) (lf 1053967664244621323) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485359) (lf 9371981917422762115126) (lf 7449485359) (lf 7449485359)) (node (lf 131955422773392) (lf 8781343815899115896854) (lf 131955422773392) (lf 131955422773392)) (lf 3227925)) (node (node (lf 99516339626117) (lf 8043555121041219354652) (lf 99516339626117) (lf 99516339626117)) (node (lf 30239992635415) (lf 1080983764853276748) (lf 30239992635415) (lf 30239992635415)) (node (lf 15772442787) (lf 936849888569327652) (lf 15772442787) (lf 15772442787)) (lf 3342661)) (node (node (lf 6375858207) (lf 1144000075715772444) (lf 6375858207) (lf 6375858207)) (node (lf 9371810785588483047582) (lf 7010429355525432049672) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 62129856929871) (lf 3359103))) (node (node (node (lf 2483200005) (lf 105562176749632) (lf 2483200005) (lf 2483200005)) (node (lf 1450151) (lf 8855419039062914973748) (lf 1450151) (lf 1450151)) (node (lf 42336231399437) (lf 828747003226963980) (lf 42336231399437) (lf 42336231399437)) (lf 1720444884563640382)) (node (node (lf 1433735) (lf 1053928081825431576) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 105561169952832) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 7305703369191469744150) (lf 52232909840411) (lf 52232909840411)) (lf 3326235)) (node (node (lf 13745439023113) (lf 8412535038512355262492) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 1144040757645852748) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892455) (lf 7674728331454972461094) (lf 1892455) (lf 1892455)) (lf 3244369)) (node (node (lf 53330676293661) (lf 94564443029548) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197695665) (lf 8781325793804024987656) (lf 141300197695665) (lf 141300197695665)) (lf 132507192090799) (lf 105562176487448))) (node (node (node (lf 319495) (lf 6443073547) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 864791190456238134) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 7674737324360576057356) (lf 7449862223) (lf 7449862223)) (lf 141304291786944)) (node (node (lf 5436219409) (lf 1053947873035026456) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 1080969471739166784) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701855) (lf 828750302701420570) (lf 69825498701855) (lf 69825498701855)) (lf 3309863)) (node (node (lf 14698111123) (lf 85769960620060) (lf 14698111123) (lf 14698111123)) (node (lf 1548469) (lf 1053967664244621408) (lf 1548469) (lf 1548469)) (node (lf 16175128805) (lf 1071961177267748926) (lf 16175128805) (lf 16175128805)) (lf 3457381)) (node (node (lf 2885984291) (lf 1053936877919010860) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 7453205256490795139080) (lf 13356277955) (lf 13356277955)) (lf 9372022478413690945710) (lf 85770967285788)))) (node (node (node (node (lf 286731) (lf 98961147199495) (lf 286731) (lf 286731)) (node (lf 10773348927598900822020) (lf 8855256909476329340980) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027628456416746422278) (lf 8781442887394336833544) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2023651)) (node (node (lf 1400971) (lf 125351037239307) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 981884780768084022) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418129) (lf 936849887495585812) (lf 62127843418129) (lf 62127843418129)) (lf 3195149)) (node (node (lf 10403111059) (lf 128649974775832) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856916) (lf 1053967664244621384) (lf 169328347856916) (lf 169328347856916)) (node (lf 6778806339) (lf 855785095008075808) (lf 6778806339) (lf 6778806339)) (lf 3522871)) (node (node (lf 846763051944411276) (lf 8486529180390187106332) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575607) (lf 1144046255204139120) (lf 12953575607) (lf 12953575607)) (lf 1062978719843958954) (lf 3391859))) (node (node (node (lf 1597579) (lf 981884780365135883) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 981883680853688372) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 7453376393276635529224) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023607)) (node (node (lf 647179) (lf 1080990363466727526) (lf 647179) (lf 647179)) (node (lf 4228243495) (lf 981890277923422272) (lf 4228243495) (lf 4228243495)) (node (lf 1605780) (lf 7674566193072293806102) (lf 1605780) (lf 1605780)) (lf 3211543)) (node (node (lf 810733704834072708) (lf 8633850931400998748188) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512784544503578646) (lf 126450683084876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 195719848542276) (lf 828755801064947750) (lf 195719848542276) (lf 195719848542276)) (lf 3260743)) (node (node (lf 14966595743) (lf 810742497369554988) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028256) (lf 8191020976244990836744) (lf 175926223028256) (lf 175926223028256)) (lf 69826572574799) (lf 3473791))) (node (node (node (lf 10000343173) (lf 1080969471201902603) (lf 10000343173) (lf 10000343173)) (node (lf 1515685) (lf 1053941275965521972) (lf 1515685) (lf 1515685)) (node (lf 5436448781) (lf 8781388846397831544844) (lf 5436448781) (lf 5436448781)) (lf 141304358756543)) (node (node (lf 1695919) (lf 864785690750451736) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 8486484164185122619456) (lf 62126769446957) (lf 62126769446957)) (node (lf 14899962058) (lf 882806692101259286) (lf 14899962058) (lf 14899962058)) (lf 3244321)) (node (node (lf 1261021641035644936) (lf 8043645193033766928412) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105565532897460) (lf 131949449314380) (lf 105565532897460) (lf 105565532897460)) (node (lf 13208400242012121219142) (lf 7674737340853250474026) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3277139)) (node (node (lf 87046201075363972919820304) (lf 981879282807177260) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602264933595545776) (lf 7231817306008113594376) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 140203773485287) (lf 6442647563))) (node (node (node (lf 1368199) (lf 126450682920971) (lf 1368199) (lf 1368199)) (node (lf 15771984035) (lf 981884780365283382) (lf 15771984035) (lf 15771984035)) (node (lf 16040730831) (lf 8191029990041315360788) (lf 16040730831) (lf 16040730831)) (lf 3227907)) (node (node (lf 14026940557) (lf 119852807815192) (lf 14026940557) (lf 14026940557)) (node (lf 8855301943827497320592) (lf 128649974612040) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12913288357932668928030) (lf 828753601236353050) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3244331)) (node (node (lf 18143888236557) (lf 1026906483658948636) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559213) (lf 126451891093600) (lf 12953559213) (lf 12953559213)) (node (lf 16108011748) (lf 1071964475802632260) (lf 16108011748) (lf 16108011748)) (lf 3408231)) (node (node (lf 12013838499) (lf 8634103141776224976940) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 7231862342004387381256) (lf 15235342531) (lf 15235342531)) (lf 202317723713584) (lf 85768349646859)))) (node (node (node (node (lf 548899) (lf 981883684142137396) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 864790089602433076) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893165251) (lf 936849886690279432) (lf 13893165251) (lf 13893165251)) (lf 2023543)) (node (node (lf 81000833945388945089052676) (lf 128649974775815) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 1035927976699232310) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192721) (lf 7674728321559367811092) (lf 62128917192721) (lf 62128917192721)) (lf 3326221)) (node (node (lf 1220629) (lf 1053968763756265496) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 126451891093576) (lf 99517816152213) (lf 99517816152213)) (node (lf 15504023779) (lf 936849888300892192) (lf 15504023779) (lf 15504023779)) (lf 3408193)) (node (node (lf 2214846487) (lf 8634112140179386712092) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117047) (lf 7674476113383164837896) (lf 140200686117047) (lf 140200686117047)) (lf 15906726061) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 1035927978913873974) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 1053941275965358132) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1053955576127045770) (lf 8191291192222633558024) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3080313)) (node (node (lf 1187975) (lf 139647037456504) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 1080969471201968192) (lf 11879702695) (lf 11879702695)) (node (lf 2023623) (lf 7674584207470803320854) (lf 2023623) (lf 2023623)) (lf 3326231)) (node (node (lf 84022336846697872777953286) (lf 8043591149838238384156) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 139646433230924) (lf 105015642841239) (lf 105015642841239)) (node (lf 195719848296484) (lf 882806693175001126) (lf 195719848296484) (lf 195719848296484)) (lf 3490121)) (node (node (lf 12819095703) (lf 819749696624312364) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389089) (lf 6051207670890045292552) (lf 106115691389089) (lf 106115691389089)) (lf 69826438324303) (lf 100064618266635))) (node (node (node (lf 11074117765) (lf 119852807815179) (lf 11074117765) (lf 11074117765)) (node (lf 1515657) (lf 8855464075059188760628) (lf 1515657) (lf 1515657)) (node (lf 5436465223) (lf 828759097855049740) (lf 5436465223) (lf 5436465223)) (lf 1153061708850118878)) (node (node (lf 2214731789) (lf 98961147199512) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 1144019866924875840) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 745549) (lf 1071957876451164182) (lf 745549) (lf 745549)) (lf 3195173)) (node (node (lf 10404098780955983101962) (lf 8633941003393546321948) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819194011) (lf 1053962166686449754) (lf 12819194011) (lf 12819194011)) (node (lf 15504007335) (lf 936849889374634032) (lf 15504007335) (lf 15504007335)) (lf 3318163)) (node (node (lf 864779649745649808) (lf 1144008871808434220) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9445602263833815416992) (lf 8781343808202534502408) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 140203773485231) (lf 131950455947288))) (node (node (node (lf 9739988966106397196292) (lf 131950455947340) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 1053942375476953142) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 7305631310497920057364) (lf 14966972615) (lf 14966972615)) (lf 3449251)) (node (node (lf 11879587985) (lf 139646433034264) (lf 11879587985) (lf 11879587985)) (node (lf 12282405043) (lf 119853210615880) (lf 12282405043) (lf 12282405043)) (node (lf 140202699612367) (lf 882806692369694746) (lf 140202699612367) (lf 140202699612367)) (lf 3440941)) (node (node (lf 2214830093) (lf 85769960652828) (lf 2214830093) (lf 2214830093)) (node (lf 12684992669) (lf 1144042956669141088) (lf 12684992669) (lf 12684992669)) (node (lf 1630363545429098538) (lf 936859785516154954) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3441003)) (node (node (lf 15235080355) (lf 1035922480349102124) (lf 15235080355) (lf 15235080355)) (node (lf 55530236715075) (lf 828753600028393480) (lf 55530236715075) (lf 55530236715075)) (lf 16175194321) (lf 819749693805658123)))) (node (node (node (node (lf 1204357) (lf 98965375418420) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 98961147363380) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 7305766411889671651336) (lf 40136939708425) (lf 40136939708425)) (lf 8523800679)) (node (node (lf 95118293082253) (lf 9060679776) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 1144014369366736950) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 6125012669280108625942) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3260687)) (node (node (lf 10182728842672787832836) (lf 131949449314328) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 846776247694688404) (lf 119853210615884) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15772475619) (lf 7305793446681575456800) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 4228112411) (lf 8855491083462813499420) (lf 4228112411) (lf 4228112411)) (node (lf 12819292319) (lf 6051198663690790535176) (lf 12819292319) (lf 12819292319)) (lf 1080994218402152620) (lf 3539321))) (node (node (node (lf 4630585349) (lf 105557948629003) (lf 4630585349) (lf 4630585349)) (node (lf 15503646887) (lf 981883681256456244) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921925) (lf 7305577262904345001996) (lf 44535388921925) (lf 44535388921925)) (lf 17181802684)) (node (node (lf 1302667) (lf 85767007469592) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 1026926274868248640) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 7674593214670058078230) (lf 1794139) (lf 1794139)) (lf 3195163)) (node (node (lf 12282159251) (lf 819740898920677404) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 125352379449420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15906676901) (lf 999900283486847014) (lf 15906676901) (lf 15906676901)) (lf 3342667)) (node (node (lf 53330676293663) (lf 864785691555921964) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744801) (lf 7231799291609604079624) (lf 141300197744801) (lf 141300197744801)) (lf 110621361578709332299202606) (lf 126452897726475))) (node (node (node (lf 13221798021) (lf 139647037456456) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 9372026952319524274228) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 891813890684928012) (lf 6375989323) (lf 6375989323)) (lf 1148553160883421374)) (node (node (lf 3288473609) (lf 100062001020952) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 9371972915721065496640) (lf 132503030849709) (lf 132503030849709)) (node (lf 630813) (lf 7674737329858134196246) (lf 630813) (lf 630813)) (lf 3162407)) (node (node (lf 10537361555) (lf 85768350007324) (lf 10537361555) (lf 10537361555)) (node (lf 104466222497946) (lf 8486529214475047567450) (lf 104466222497946) (lf 104466222497946)) (node (lf 131407143526599) (lf 7674737344151785357360) (lf 131407143526599) (lf 131407143526599)) (lf 3514795)) (node (node (lf 105563922088080) (lf 8634058105779951190060) (lf 105563922088080) (lf 105563922088080)) (node (lf 5570601027) (lf 828750301493461000) (lf 5570601027) (lf 5570601027)) (lf 9372026984762366017710) (lf 864776894657298439))) (node (node (node (lf 79174032212100) (lf 139647305891916) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068262641749675245580) (lf 981884780365316150) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 828753600833699860) (lf 1712209) (lf 1712209)) (lf 3383707)) (node (node (lf 1812111379) (lf 128649974611992) (lf 1812111379) (lf 1812111379)) (node (lf 1499315) (lf 1080983764853276744) (lf 1499315) (lf 1499315)) (node (lf 6510338129) (lf 7453376403172240179226) (lf 6510338129) (lf 6510338129)) (lf 3244337)) (node (node (lf 86322065875085) (lf 8634058096983858167836) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956087) (lf 9371999957110039068772) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407546245323) (lf 7674737351848366751806) (lf 131407546245323) (lf 131407546245323)) (lf 3309935)) (node (node (lf 1351717) (lf 1080958476622889004) (lf 1351717) (lf 1351717)) (node (lf 11953832472922519257092) (lf 7674593206973476683784) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16174948529) (lf 981879282806915083))))) (node (node (node (node (node (lf 286725) (lf 1053936877918584843) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 819754094670823476) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 7231916385199915925512) (lf 1630279) (lf 1630279)) (lf 811059)) (node (node (lf 614411) (lf 1026940571136852058) (lf 614411) (lf 614411)) (node (lf 103915460059277) (lf 1080963973643862070) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395977) (lf 7674638249566820237332) (lf 53331750395977) (lf 53331750395977)) (lf 3293449)) (node (node (lf 10134659219) (lf 1053962166686400536) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 8053850184) (lf 1482805) (lf 1482805)) (node (lf 1859683) (lf 7305676353091263610912) (lf 1859683) (lf 1859683)) (lf 3473717)) (node (node (lf 103914654638221) (lf 1080949679992864796) (lf 103914654638221) (lf 103914654638221)) (node (lf 11732696719620923834398) (lf 1144040757646000230) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1071986469458690250) (lf 8781587036667273412678) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3457393))) (node (node (node (lf 1335431) (lf 864791188308672523) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 1080962874132201524) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 7674728314962298044424) (lf 1663051) (lf 1663051)) (lf 17114783927)) (node (node (lf 139271) (lf 1080989262411497483) (lf 139271) (lf 139271)) (node (lf 3154468903) (lf 9371999931821271629878) (lf 3154468903) (lf 3154468903)) (node (lf 16107839632) (lf 6125039690877872898070) (lf 16107839632) (lf 16107839632)) (lf 3277077)) (node (node (lf 10537312389) (lf 774704904257503260) (lf 10537312389) (lf 10537312389)) (node (lf 34638307581975) (lf 119854821228620) (lf 34638307581975) (lf 34638307581975)) (node (lf 8634112179769926238370) (lf 7305766427282834440228) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162439)) (node (node (lf 10805829787) (lf 810742495758942252) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 7231790284410349322248) (lf 1581121) (lf 1581121)) (lf 69826572574823) (lf 3383707))) (node (node (node (lf 4630683653) (lf 105559559241739) (lf 4630683653) (lf 4630683653)) (node (lf 1515687) (lf 981883682867068980) (lf 1515687) (lf 1515687)) (node (lf 5167996941) (lf 7305604284502109274124) (lf 5167996941) (lf 5167996941)) (lf 1720444884563509310)) (node (node (lf 1695879) (lf 1080949679992307736) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 1144019866924712000) (lf 1450033) (lf 1450033)) (node (lf 50033349713947) (lf 7674638250666331865110) (lf 50033349713947) (lf 50033349713947)) (lf 3391773)) (node (node (lf 18143619768329) (lf 819740902141902876) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639157) (lf 1080992560946430028) (lf 12416639157) (lf 12416639157)) (node (lf 56631493189671) (lf 7674737338654227218470) (lf 56631493189671) (lf 56631493189671)) (lf 3260753)) (node (node (lf 53328528744465) (lf 1026915279751938092) (lf 53328528744465) (lf 53328528744465)) (node (lf 141300197695649) (lf 5903651732698609958920) (lf 141300197695649) (lf 141300197695649)) (lf 140203907735783) (lf 9060319256))) (node (node (node (lf 581639) (lf 9328918604) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 8412580088802280210486) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 828744804740546580) (lf 14027448523) (lf 14027448523)) (lf 3162371)) (node (node (lf 9731940489) (lf 105561169854488) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607917) (lf 119852807848008) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825364451359) (lf 7305631313796454940698) (lf 69825364451359) (lf 69825364451359)) (lf 3326247)) (node (node (lf 8043492070650799079562) (lf 1144000075715379228) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548461) (lf 1080989262411497568) (lf 1548461) (lf 1548461)) (node (lf 1892581) (lf 891820490707484740) (lf 1892581) (lf 1892581)) (lf 3506533)) (node (node (lf 2886000675) (lf 1080958476085887020) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 7674566185375712411656) (lf 13624713411) (lf 13624713411)) (lf 1974385) (lf 85767007469579)))) (node (node (node (node (lf 548875) (lf 98961147199499) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 819754096281436212) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 855785093397463048) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023603)) (node (node (lf 1663115) (lf 125353654517856) (lf 1663115) (lf 1663115)) (node (lf 130303739076749) (lf 8412697182392592056374) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 7305766418486741418004) (lf 62128917192777) (lf 62128917192777)) (lf 3244301)) (node (node (lf 12013723795) (lf 131948912312344) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 1080989262411497544) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6778806307) (lf 882806692772347936) (lf 6778806307) (lf 6778806307)) (lf 3277119)) (node (node (lf 846764701413179532) (lf 8634103132980131954716) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953575599) (lf 5534653800828964536328) (lf 12953575599) (lf 12953575599)) (lf 1071985919098699946) (lf 3252619))) (node (node (node (lf 1335443) (lf 100064618610742) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 98962489573428) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416439491) (lf 7674737322161552801800) (lf 120410416439491) (lf 120410416439491)) (lf 25233924214)) (node (node (lf 385055) (lf 126452897874022) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 1026926274868215872) (lf 7449468967) (lf 7449468967)) (node (lf 1827015) (lf 8781370837496880168982) (lf 1827015) (lf 1827015)) (lf 3227927)) (node (node (lf 1237015) (lf 7084360458003596869660) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 128649974775884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 195719848542244) (lf 828759099599880230) (lf 195719848542244) (lf 195719848542244)) (lf 3293511)) (node (node (lf 10671579287) (lf 819749695013699628) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 8781316786604770230280) (lf 175926222913568) (lf 175926222913568)) (lf 69826572574767) (lf 3539327))) (node (node (node (lf 11074084997) (lf 1144019866924613643) (lf 11074084997) (lf 11074084997)) (node (lf 1351817) (lf 1080962874132398132) (lf 1351817) (lf 1351817)) (node (lf 12248998395249496195084) (lf 828753600296828940) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 140204310388927)) (node (node (lf 7600842271574581133446) (lf 94564442800152) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695672337) (lf 1026926274868412480) (lf 62125695672337) (lf 62125695672337)) (node (lf 14899962010) (lf 891813891356016662) (lf 14899962010) (lf 14899962010)) (lf 3277089)) (node (node (lf 1261025489527685128) (lf 864776896805077020) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12684976283) (lf 139646433427532) (lf 12684976283) (lf 12684976283)) (node (lf 13208400242012121219110) (lf 855785096081817648) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391835)) (node (node (lf 87046201075363972919787536) (lf 94564443062316) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602264933595545760) (lf 7305604282303086018568) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 131407411994831) (lf 9328918552))) (node (node (node (lf 1630343) (lf 128649974611975) (lf 1630343) (lf 1630343)) (node (lf 8633859947400709554314) (lf 100062001168438) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 828747003763834900) (lf 13893198023) (lf 13893198023)) (lf 3260675)) (node (node (lf 10805715081) (lf 6443040792) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 131948912148552) (lf 1466419) (lf 1466419)) (node (lf 14967070927) (lf 8781397861293667696666) (lf 14967070927) (lf 14967070927)) (lf 3309867)) (node (node (lf 15944730714125) (lf 1035913683047907356) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 1144040757645852768) (lf 12953559197) (lf 12953559197)) (node (lf 1925227) (lf 936857586492899398) (lf 1925227) (lf 1925227)) (lf 3457383)) (node (node (lf 15235063971) (lf 9371972904725949218860) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 7674584199774221926408) (lf 15235375299) (lf 15235375299)) (lf 202317723467824) (lf 85771235885084)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98962489376775) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 8043645206227906461748) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503777987) (lf 999900281473581064) (lf 15503777987) (lf 15503777987)) (lf 8523817079)) (node (node (lf 81000834017446539126980612) (lf 128651921014880) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 1053942375477149750) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553310987325458780586000) (lf 7453376399873705295892) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162383)) (node (node (lf 29139004465171) (lf 126451891093528) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447573) (lf 128650914381896) (lf 103916265447573) (lf 103916265447573)) (node (lf 15772459235) (lf 999900283084193824) (lf 15772459235) (lf 15772459235)) (lf 3440961)) (node (node (lf 4228128799) (lf 8855473069064303984668) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117039) (lf 5534689829625983565832) (lf 140200686117039) (lf 140200686117039)) (lf 16175177957) (lf 3449251))) (node (node (node (lf 872488965) (lf 1080963975187660854) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 1080962874132234292) (lf 11745419427) (lf 11745419427)) (node (lf 1053962173398212746) (lf 8781587002582412951560) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 2105581)) (node (node (lf 1302673) (lf 774704900767711256) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 105561169920064) (lf 12819243183) (lf 12819243183)) (node (lf 1630359) (lf 6494001593950499291158) (lf 1630359) (lf 1630359)) (lf 3424537)) (node (node (lf 10256524826167014998022) (lf 810733701276532764) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135802505322647) (lf 1035953265466703948) (lf 135802505322647) (lf 135802505322647)) (node (lf 15369789637) (lf 891813892429758502) (lf 15369789637) (lf 15369789637)) (lf 3162443)) (node (node (lf 14966579351) (lf 819749698234925100) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744825) (lf 6124994647185017716744) (lf 141300197744825) (lf 141300197744825)) (lf 69826438291503) (lf 9060319243))) (node (node (node (lf 13221601413) (lf 9060483144) (lf 13221601413) (lf 13221601413)) (node (lf 828759099600830600) (lf 9371972909123995729972) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6376005711) (lf 7305703363693911605260) (lf 6376005711) (lf 6376005711)) (lf 1153061708850118846)) (node (node (lf 3288473613) (lf 98962489376792) (lf 3288473613) (lf 3288473613)) (node (lf 11216124835161333678096) (lf 8486529200181396406336) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 745501) (lf 7305766419586253045782) (lf 745501) (lf 745501)) (lf 3227941)) (node (node (lf 85232590831888008332066826) (lf 864776898415689756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12013887643) (lf 1080983764853325914) (lf 12013887643) (lf 12013887643)) (node (lf 16577847527) (lf 7305766433879904206896) (lf 16577847527) (lf 16577847527)) (lf 3342687)) (node (node (lf 88521290514576) (lf 981879283209945132) (lf 88521290514576) (lf 88521290514576)) (node (lf 1597507) (lf 6051252706886319079432) (lf 1597507) (lf 1597507)) (lf 140203773452495) (lf 9060679704))) (node (node (node (lf 79791760533807327459983364) (lf 9060679756) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 1080963973643829302) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 7674566191972782178324) (lf 16040714439) (lf 16040714439)) (lf 3482023)) (node (node (lf 14027071633) (lf 119852807847960) (lf 14027071633) (lf 14027071633)) (node (lf 1482931) (lf 1026940568519524424) (lf 1482931) (lf 1482931)) (node (lf 17114587343) (lf 891813891624452122) (lf 17114587343) (lf 17114587343)) (lf 3457325)) (node (node (lf 10477894764999764770828) (lf 1144000075715411996) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564735) (lf 131949449314400) (lf 1564735) (lf 1564735)) (node (lf 1630363545428901930) (lf 1071971072872398928) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457387)) (node (node (lf 12013887651) (lf 9371981911925203976236) (lf 12013887651) (lf 12013887651)) (node (lf 55530505150531) (lf 7231871349203642138632) (lf 55530505150531) (lf 55530505150531)) (lf 16175177937) (lf 864785690750451723)))) (node (node (node (node (lf 1335429) (lf 1026919677798285323) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 981883680853655604) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453641) (lf 7674701293364533772296) (lf 44535120453641) (lf 44535120453641)) (lf 8523800631)) (node (node (lf 95118293049477) (lf 8053850123) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 8486529194683838267446) (lf 3288719403) (lf 3288719403)) (node (lf 16107839694) (lf 7305604289999667413014) (lf 16107839694) (lf 16107839694)) (lf 3293455)) (node (node (lf 10182836931262867980292) (lf 7084324429206577840156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 846777897163456660) (lf 1026940568519524428) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15504007363) (lf 7674728328156437577760) (lf 15504007363) (lf 15504007363)) (lf 3178821)) (node (node (lf 6375596059) (lf 9371999917527620468764) (lf 6375596059) (lf 6375596059)) (node (lf 17114325175) (lf 6124985639985762959368) (lf 17114325175) (lf 17114325175)) (lf 1957999) (lf 3187075))) (node (node (node (lf 1409392645) (lf 105558217064459) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 8412697181293080428596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448843) (lf 7674512144379207122956) (lf 5436448843) (lf 5436448843)) (lf 2089087)) (node (node (lf 1433739) (lf 85768349646872) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 1035933474257207360) (lf 16040452267) (lf 16040452267)) (node (lf 6376087627) (lf 8781397859094644441110) (lf 6376087627) (lf 6376087627)) (lf 3244315)) (node (node (lf 12282224791) (lf 819740899189112860) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 1144039658134208588) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369543845) (lf 1071957877524906022) (lf 15369543845) (lf 15369543845)) (lf 3391821)) (node (node (lf 35736342732825) (lf 8043645201829859950636) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557171377) (lf 7305586267904576503816) (lf 106115557171377) (lf 106115557171377)) (lf 110621361574202983892762670) (lf 85770966892568))) (node (node (node (lf 1105927) (lf 119856096297036) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1144013269855305780) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 909828289194442764) (lf 7449731147) (lf 7449731147)) (lf 17249067249)) (node (node (lf 5435957257) (lf 100063611633688) (lf 5435957257) (lf 5435957257)) (node (lf 12953460909) (lf 8634112159970596012096) (lf 12953460909) (lf 12953460909)) (node (lf 1826911) (lf 8191246163922941165590) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 120407060603027) (lf 1035913683047874588) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366039781530) (lf 8855464095949909688410) (lf 103366039781530) (lf 103366039781530)) (node (lf 127008828350631) (lf 891817192172601406) (lf 127008828350631) (lf 127008828350631)) (lf 3375461)) (node (node (lf 105563922071696) (lf 8855419034664868462636) (lf 105563922071696) (lf 105563922071696)) (node (lf 5033746499) (lf 7010483398720960593928) (lf 5033746499) (lf 5033746499)) (lf 8855513644349823500462) (lf 864776894657298443))) (node (node (node (lf 1138699) (lf 119853210615815) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458380) (lf 100062001201206) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535523156041) (lf 7305658332095684329492) (lf 44535523156041) (lf 44535523156041)) (lf 3178761)) (node (node (lf 3422724115) (lf 131948912148504) (lf 3422724115) (lf 3422724115)) (node (lf 12282388643) (lf 119854821228616) (lf 12282388643) (lf 12282388643)) (node (lf 6510338081) (lf 7674755346455666966554) (lf 6510338081) (lf 6510338081)) (lf 3309873)) (node (node (lf 103914386186389) (lf 981870488727535644) (lf 103914386186389) (lf 103914386186389)) (node (lf 69823350956063) (lf 9372026978707803340900) (lf 69823350956063) (lf 69823350956063)) (node (lf 131407411962059) (lf 7674737355146901635140) (lf 131407411962059) (lf 131407411962059)) (lf 3342703)) (node (node (lf 29140078338083) (lf 9372026947921477763116) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953940561512800755716) (lf 8191102041038283653128) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 9445818464107209818288) (lf 94567060471852))))))
set_option maxRecDepth 524288 in
private def p25436 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ea09bc063026d04e60318138826b018c09a442b810e10aa04ac08101290266040809884c3021413046b78f2e1ada3b1c7970ec51cfe3d1873e8de71e8c37946c78f461b1a336c78f0cd91b5e3c786d68d4b1e3c352475d8f3e394a333c79f0ccd1cde3cf87788e3b1e7c39b471b8e3a1c6a384c71d0e111d6e3ae875a8e6b1d7439a476f8f121dda3b5c7890edd1cce3c487328ecb1e243b2460b8f4e182a3abc7a70ee11d563d3876a8e271c4c3bf474d8e261d5a3a5c7130e951c9638987248e431d543be46db8eaa1b6a254c77b09511b3e3bd86ce8cd71e8433546d58f421c82337c7a10da9182e3c5860a89531d3425440178cde005a336c66d002d19ae33580168ccf199c00b4e83833a0aa41c24dd3811a374a6e8c08d1ba10c5602c83148867023c2194435811e10d221cc08f087108fe036823e84df0234137441980de10620a0c06b0281028604480a082cf022c0b34e8180a236c26c5c06d1b15028e0c180a29cff0b1471d4e7d8d021a8e3d086a3023939ee29180349ccf199431e46f785021c1c3c486f69c5b014c70246fb81ba38b2377c36d05251bae12f86eb0dde1e843aa86fb0d260b4c04983a71ccd385670a86ea9cf3012c0738e048147022407480a29c3b022470e4e778bea129273ac36706b939ce26884fa9ce318e432c47118cbe196a1e9c7550e210f2e1e986390795334669c832719a11cf6389873c8d771e7c35d4e6f8102035c13c8041012536860288da08d3b0afc2f2447588ea158a118c065046102c634e80b09cdb389404b46a78ef61a9a735c41f093317a424c4e5b8e4e19fa339c061010e19cc72d4e698ad2128a733c16903a91db63c6876c9ccb1ca439cc7a10e710ba617480ce9c1f02c470781368877023c21d4e638842125a730c19d0106398221bc08f08e210da730c101064e38d272fc037012d396e229806107be396a72ec0611cb7107c2074e598e821262350c6a101611a5e05886970f3e19fc03c4e5780c2051c09b4da98a0236a272ac6830e89394e34b80b09bdb37b41184e51825212b23c6c7a30f1a182a727c0dd1b2d38660308e189c9b1a0c37e407b81b6018403d4e19807601d2372c14701b60a84372478780c21e1a6fcc50109391b960308e190eaa1b941178011000e37e270cc0610d0e1acc70c470f8ef61c3a6fdc0b11bf6073a725c6af0d7d37fe00b80b11bfe19aa724c7550ddd1c8e3c787229c8f07ac14b47318e261cc2712ce2501611a6634c80b09b5302c424e8da90d2d3916341868e84bb021412e4e438e961c4c34a4e418f2a1c5a338c6710e951d3e3d1874e8f2b1e5c3ca469f8d3e02c271fcde5061538f6384871d0f3a364a3d2c7a70f4a37a271dc46d019d38e623c84fa9c47039c71146e98f3e1ba2370c78f0dc138de36686838f1e1a0a716c0651c5938d603180b11c1e04ea719c30b1c6337943184e2f809a36c2716c03900e91a363d0868c8df31be416a40a581120292715c7a10dd5029607680a49c3f019470f4e29811e10da713c19302da02c404a8e258d2e1e7c3454e238112012c0504e0b809601340c649f393ee1b762d189f28ce71cc4338c0b10ce61a82334c6dd0dca19a4338867f0e5e382a34dc69b0161382e70580788e571e3c3954e218dca1d543974e1f83ce08c270ec2710149386e07b81dc9c3301d400281349c2f024c169868d1c2b1e8437d4e1388ce033a708ce0f0161383670680b08d5f1e3c3574e0f8d5e1e3c34d4e0d8d3a1ac409a46ff8ce21bfa705c009081d382604480a48d571e7c3554e0780c600ec06d81470f0f01d405887870cfd1b063bd86c09c0b02240514df59bea1b72701c79f0db91af63d086bc8e4f1e7c3934e0182ae02c435e8dff8f421a626fec6c9039537ee3c386c89bf304d403a8df78d5637d63cf867e8d971b2c6f9c7a10d4501f6025807c9be319c43724def8f521dce3d187729bdb1b9405886710d3d365e16986f981621be43c3c79f0d2d19de33b87868e1b08846e2467b8c2e365a0fac67b0e1907ce0f981f50c2519f633e87a49bd718643174de98c2e191a6f3c633061a37963c987038f461c0a33ac7950cea1c5c1d5467d8cfa1e443194de3858e0eaa6f0c1150619377e30b86329bbb07bc01a4ddb8c3e191a6ecc1c907591c2e3d3870a8e031e943d387008d730bc418646798cf21ae26ebc35b06ba0c0c13747058f2e1c126eac02f0062149a6e9c1f9057e09ba6e8c2bb04dd373e32185eb0f4a1e9c3c044a78f2a1e5c3ac449f893e02ec2534dcd8c3e0df41954dcb86b60d7c04681eb057a09ba6e4c39306b50c5618a810b025936961f58da49b8f023c23783eb087537161a5836b0631370e16a86dd0f3e1be26e0c36706bd36fe330836d0c7936f605d80cb03ad36ee0378629083136e639686b18ef61ac22adc4190aa7154c2ad86129b6f0d9417b83189b6b0304063803483df07b40f7861280fb01a407b807c9b6711e40674db181de36be034807c8ea31e7c3a841df816a030c0ed41d983be02dc0ec4dad88d612926d5c4970e4e36a63cf87409b4f0ae42f14da5811e11bc2194da3835a075a6d0c06901e601f26cfc3750c7936761b7863c9b3718c42978d998f261d863d187609b2f18c432287911b2b1e9c3d24d938c3618ca6c8c6331b1f180c1854d8d859a17ba6c5c1f1057608fa13dc2cd04f5) (q (ReplayFast.packedGroup 6 0x3ede1b3835a9f6b0abc1184e8f892e3a3c3a24fb38096039c6d74fb188a610f421583fd0e461cea23bc47708313b1632f8ec49f5f032c05d81dc9f5b02ec05c86530bc93eae1f384329f53189c32b4fa7854a035c34d4fa58336040409d4fa380c6068c34f4fa187de184a7cfc4cb1b490ad615a828303e209ba7cec63f0ca6307c1d483869d23066c080816b02863a427cdc1c91df33be431a4f9988e615fc1f784349e470d8c7914f978f261d842964f9586c618f27c9c62d0c253e46303830e9f1f142c2964f6f8c4e0e547b74f8d899a384425d4f8b87f214b27c4cf890eca14bc30086070c6237941874f898e0e1e6418786030c613cde0d58f369f0f0bec091831c9f0b168428885729f070df41d64ea9811e02347544f81858e17b26b9cd6d183210746b94f7f97ea34d420e8d368f0b34b469c85711a7d1d8e3b187849e23142c2978f110ed13df6044808d0b36089c14c4f7b998234bc1938d4e9ef312242f54f779b2a1912637c59f0c8930ee6398c6f02da30ea7bac2f102320c3271ec08901160632390ce3d061916f62de87210d3d3dce285852e9ee3023c04584d09edf198432c45518aa2184a7b4c3711ed13db633b85ea9ed716546df4f6984320a627b3c61b1ecd3d967b2832c9ecf0cb43198f6583ea1e720fcc0890116062a0fbc1f703f2184a7b1c61303f20d7a052c0a506ea3812333c06503c6199a7b0c3e508313d7e22f83df0a92104a7aec1011c1d3d6e043845d0eb93d6615681a50d3508260f182089eaf15bc1374f558c3a19127a9c1ab019d3d4607a81ad019d355e1e183b51aad1c561d687150e2e1c0c7a7c7951b213d360278dae8f4b1e943c84f4b8a16366a7a4c5351b3336643184f478a1614ca7a2c5ed1e8719dc3cc4f419df2364a767cecf0819163e219858e9e7f00dc22080949e7b13142154f3b8d16024a759c19b1d65397672e868e9e7337dc09b4f37811a0af40674e0f80c6383a79ac19b02aa392c09b4f3384ea079e0f3825c9e63147c797c62b0c25385614f82d31c2a0972789c29f03ca09cc12f42d78bd20b5a708c46f1e2531b663684af18d104e60ca8e1102713cb617a837306353cae2ba8f2986ee09641ac4f27851a03ac7044f258e0a1c5a791c38d1e430bf41ac4f1f8916373a78ec5090a5d3c6e10c83189e33168c3224f17857a0e9278ac5910c793c4e1f584189e231c241854f0f85ee0d7a786c2f706393c2e0b0818c9e1318b419e4f0785e20df41964f0586d618f2378c7570de13c0e1348dc08aef168c2bb4f018f2618ca77fc6630c79224e28d8519006921b643688929dfb0e4c1e642e9810e02142bb42dd85ba0ba277dc3670c793be672083ac9def0da431e4ef582520c7213fc2cd04fd3bce0b084ce9de309a42c44eef84d20d62776c1eb04dd3bae04380851dc121b626c886c9dd31e543ba4ee785be0f32772c65106b53b8e3ca86329dc3142c2bc472f8c4a1972006c0650e5e1cac6f8869b001a08c276fc08708be1d7276ec08901d2033a3b6c76d0a9d3b6e0768ed980ae381276bc68d0e51103e2078e5b9cb601e276ac17101253b4e28e85869da31a7c1e983849d9f396c03b4ecd89de133209ac1a1064e04d2765c0d90086112c04b4ea38b263a8a763c0571c1139ee0d48ec69b13149473d4d839b06115c2308d809b07362422a8d829d93149c3094ec787720772668c3ed0c250f266688d60878303f408e43bb87920f0431e43b387660eec31e4ec58b9219526fac1e31c3237d41174ec385ea0c62760c4570eb90efe1df863c9d7f00dc210844b00ee391404a4ebd803238126fec6ab1bf93aee2c885c10b153ab61d283691d593ae616f8e229d6f198432b4eb58bfa1292759c10102a93ac60ce81549d5f0e94756c2fd06bd3aae1ba859905310e461c880ce9b6706e46d94ea98a3a1632753c3d90819170e2e180ce9cff06d40358e7e9d2b11e474a4ea5866e0cd43094db3858a36ca751c5170b1938de71b81ca9d2b194c74a4ea18896025274fc16f02393a7609b86b1002d3a6e74c8e9a88d311a42504e9b81d2128a74cc5f90bee18f21dbc3b70c793a5e01984049cb31d7472c4e95858a178a749c02f04553a4609b8e4b02ad16ee39085ba8dd7037414f808504ea00dc3754e8f8d0601e2746c16902393a2e07481dc9cfb1bec01c8e7c9d1306ac743c3b503b93a161ec840e9cdb06d4735c10702810a561b4818c85230a5431d82909cc71d0424b4e618ca60b141d24e5f81d2382272ec68300e9395e01c8e539cfa01d2713c595052d37de6fb80749c431c6c1d64e1787d2184a147c19f0eb9015602a828f1c11192e162864b0749381e15087a181ae010413c87a09bf303dc2504ded9cfa1bea051c05301450d06316833a86730ce430783408f4f387416a4235846a1e8e710840e8f43020470b479f810239b23cbc0651bd91e3e06a8e268ab701bc2ad478b81ca39aa339c45b0ce519a603386688f130654703477f81be398a3bec4571bf11dee1568e608ef3065472b46e5832a1b923bbc4551cb91dc60408e5e80f3018403c407580c201d203bc06100ed05560418154845f019411740978102025a04dc0810135097e042825e82af020c0ab440f80ce103a049c081012510b6043842c881b019c206441380ce104a208c067082108ce0328232846b019411a413b80c6) (ReplayFast.packedGroup 6 0x1ade28287590d6e05443ca8b958c6a1f5a3d9c06d00d212ac5fb4105818e02d42d484a102091b8e31a84250dbf1cd43cd410580d22e6461a8c150956309c1ec8049020a151e0568251181502b60358069178206540368bfd03c603840568102820b01a404080830f622e545e981c102fa1eca081c2a100be1a6434f8fbb0cd637c42a5854702060414117860b02661e4431787d6815b01b40348bfd054201ac5e08195018e030c02f80ad08c6102c22d8c37046230cc36f86e30cd61c3c0808bd309963e7427d45a9973201b40358bed180212ac66685a9083a318c06d8fd11a8a336c0f181471c321ec433f82511c06356c1508789081608c23c7c0830f1d318e2558fd10fa3030c05a806d1a3e351461c81d70786060c6ad83a702d2381c63145a9818e030c05a806f00da16a43e884a51a8e34841288c3903ae060c6ae83a702d2339e7038c648fa3031c06180b500de3f446c28d21096230e40eb8c47078e0ed40bc8c250be2195c73945a9804a00642d487d10fab3fbc74c47d181b601bc0358cdd028e1f5c70c86350cfe15ac2b487910d561f443e987790a12186408181050c1516a606d80c7016a01bc036806b094a351c66e81e3028e1f5c70c87b10faa18d433f82510f32380c6ae867705421e2411885a90bd533365f68b99199a10741268ce380de3f446954ccd980212ac5cc8ccd1fa234a2666c24d17d931b63318f94988f30e47ea8efe987f1c0c1884c019732031c05a806f1802128464c4c0197da2e640148019083a3f4464a8c01080930e606180b503b930060368c81018602d4294853f18f600ec0f18c0104e2082c36b866f0dfa1a041288c8701ba0a841698075074e07240ee8c76980302d400c8e09187e300413c8251190d300626c87f897ff06546714bed9732031c05a8bed094232325fdc06f095630845f44bf3895633340a38d0e97db12ac0378b991fa22fa66b78be5883a35aa5ccc06f00d205fc5cc8c131fca3fa40bf806900de2e64609806b199e05147f64bdf816a3af25e4cbc919ce05bc6254bc982e205ac6234b99973210840bf8483090e1244247806f00d63fb45e48bdf095633640a38d1c97bf030c05a806f00da01ac014801903ae3f540ee8179078e0ed443a840519b2350c5eacd790ef633ea43ac63d0b2e21d25e4cfed173210840bf80c3016a01bc0358bc9178a3f540ee83c717be05145ea8cd897bf05fc5cc8fed00d62f245e280c3016a07741e38fd5174e2f567f38bcd8a7618f25e4c149028e31b25e2c06f00d632ac0a28c749787142c7cb8634976f185c3214b9980de05fc034806d17f201ac5df84830922030c05a850317c6075c0ee83b5183a068419382ad0ef62f3c0bd817917262ea404080fb1c6920d62b68251049a15146038bed0bf7078c7dd417f891e05fc243887482ff12442438483083e05fc33185f30bf6197c7e08b99106a12f406180b500da01ac034805f17fe2edc6008bf309960a945fd808707be10ac39e86a1032a07745ec4835906a132c5e24835818a030c037806b00d230e425d85490c5a18a41d28bc310692f1625e80c3016a01a40ee850317d22f941ef8f5f1cca10aa5ccc4910906107c20d817f0cc6197c2f98fc1097a030c05a806d00d601a45cc8bf7177a30ac5e682af03ba2f525ccc4bd018602d4035806900be12ac0ee8bc9178a0abc5cc8bb3172e2ec407e816b0106064c7004b99979201a45ea8bc71732065407d8143106d2f5606280c300d2017c041810103361dec7ae86991c6a1af41908157074a07045ef4bc580d601a45e28bd5175e3a445f44bc980da01ac0348bb717922e7c7488bd89f83031c06184fb00d201b45ff8c390a9201bc0358fc1178612ec316862910693f0606180c500de01ac1d2862d097505fe20d841f0906121c248848f018e030c03480251fea3044614817f09f612c47fe8bcd02ce0da47e084ad0c7a04a42f8834d0726195a7fec63f00d201ac5de806d17ee017c041819b0ef6306c3298c2b055e15242de417f80d230a40128019095a05fc2688c250c7a3fbe18b83690259309606380291fdd05fe25e806900da2fdc0128019099630941ef842b0e761cac7af8c2b0be218f418b817f02593fe61ef842a8273017c19382ad0f6a04e27facff5090e18f41b48ff89ff71c0c1854ff989b61f927fbc2050a693fd601480191fe714ec2024ff1818602d40ee8fda9fdf164421a48378f62383a207cfe51825005641b882e800f0054003840e9fdb121c3e34feb80d230425d3c06f174e107c2108c92974f01bc0348ba908362e9a7edc06b00d23f6a7f4c4ab19153f9e01480191bff10142564837891e20da099c133026237fa7f2c41f0842359a7f1c67f0e4e10327f0ced701293f7e2cd863c9c9b393416a4fdb9fb23f6c5d1806b00d23f760a18bba9fb701ac7ec806917b93f667ec81470292319a7eccc73028a32a27ebc14519a53f5606180b51fa707741b781d69fa3031c7e7c0b50941308606180b503ba075c1b780c71d3212925e1c06b00d22f0c1938c209f9b1c6c3d74fcb86d205840c44fc98e060c327e3c147029231aa7e2c3650c793f0e1c9836307a13f06036806b073e0bf41a14fbf80de01ac0348ccf1826051c6884e77818e02d473b4fbd8d0a1cb420f840d001201da006c2a100193eee15087968cd319a41184fb985fa))) (q (q (ReplayFast.packedGroup 6 0x115c06f806b19b21d340128501028e1f2a3a6c06f00da350c0358cd9018602d40ee81d7076a05e45ea45478f3218d20a6c0c7016a1294037806b0976053474c862d062f0c5c1a643e189d21d3435a4139883e10741df81391fa2325209cc00d09be107c20e8461077e01bc036806b1fa235ac66d8d45034612ec316862507c2017c06d81470f621f5c09c85470fb10efe00c8029080a14ec29f875900d212ac3c4800d09be031c06280b500de01ac25d84a10c5218b43128863069a0efc2b585e310ea2eac5d08baf0faa17a4456487588c201b4035841f18d6320463d8c871936068c0f180dd054215243de879690c7003426f806f00d600a400c84bb0c1e12ac202853f10330d9418e47d580da01a45cf8549175d0f1603580690332068c5d943bf878a0efa338c67109351e263ac800d018602d4037802900323f442558c990f121404247848718ea07747ea83c710ea10123c4c06f00d22ea440c806b18d2068c22b80df00da31fc02f80290032218c3ea869b0dae1b8420285290a7e31e401d81e3041a1e24117830718ea0c84193834d076a323a431c06f00d22ea440c845700d631a4014801910c631d4202853f0f721e2463c4863897a01bc0348ba9103201ac63481a308ae037c02f8863173b1a843a684e8972f078c1174863816a01bc00c8081010630f4638883582f6381240cc06d00de31fc150825119091f56063806f010e3eac64b47d18b4e15323d9c06f00d6183425d47a58b4e0df47aa46df8dbe108a3acc759001a01bc03584ab1916319c23081a30f4a308463947a580da31f40358c6700d22e8c06380b500be051c3d8854b1d6a320a3acc06f00d212ac5d18c8b083e3232387c60f0975152e06e82a10eba383c33f800500e9151e192867a88171e946ef43fb9fe618f21c4c61b03d338c435c414d8bee1ada099c16105fa0d6a082c0c7016a040e2fb84a2815b345420f8d10804b347420f8d1e801b04cc006806b113a07a405688910c3218bc3c987610206107c20e80250f962fec5f9402580d612ac3e5824d004a336c69481470fa1009606380b5004a00642528e990ad60c5c4458819025a14245ce85308207003444e80ad11221864317879b0cf207a43dc8133018e02d40368069004a00641fd84ab0f9605340a883890836040c5fe87d50949040e20d840b081201a42a481050092040c73b85471869040e0f18195018e02d40348c37094a17f460680e10205151e0348e770a8d0e260ca889d1122186431787911b2a1e64399840b0f7201a402f87b3185210942a480e31856094460382a101621c3c1c4864311410e2615081950c7e194c60d832707520e221fdc00d015a22440f4813300da01a45fa8549183239dc60a841b0eb102b609984ab001a04cc0f4854b018e02d403480ad1822106c7348c14815b003409981e90a9622743dc806b00d21f2c05687b3177a0fec61384550ad2226c24986350f3619e40a881950ace20d21fdc0c7016a39a2056c13300de01ac31484bb001a1f2c0f4854b113a15a431a879b0cf205442b3889d113618d43cc8677018e02d425283d908361ee4034888b07f609342f780ad17dd152e255841d083e031c05a806f00d615a42528be919b61f2c0a383e198c6093469441e9972e04cc1f0800d03d2222c2b587cb174a227406380b5094a226c31a87990cee2eb42a5889a83d31f2c5d28073113a1ee406380c3016a01bc036806b10c6129444d86350f261e643b08677175a10842428d4319b214b412881470a1207a46ac8d1d1f7607740d083b51af12eb606180b500de01b40358cdd1a8e17bc0a3824d1a42338c0eb81dd02d2060c1d38ce6974b01bc7f28bfb1f7d218e44e856911221864284862f0f261d847c58862973b08145cdc3750ffd2e5e1f0800d00de01a4611884511160fe4431484580de01a406380b50ad6129444d8c2f0a97122443143e1895604ce006806f0052006409983e119322e9c1f1c863080a12242b5889a87c30034099847d018e02d425285691122227430c862f0f321ccc211820387e612b2099c133001a3f4420f80c3016a01b40358c6b191a32043e5814718ee07741da834919220c9c4174133801a01a45d684b100d201b45cf806b172e2e8c061805f0f721f2c44e8fd1175611541f18c0117360c9434f8baf0dfe37c41f0854b081218bc3cd867902a209445d0824d173a04cc0f18845045e0ea41908e61174904ce3dc805f074e0d241a582d3105e20640ff820302650f863dc83e111212e6e06180b500d2038c0728b9b17420f0c0ee4c0180d601a45cb80c3016a06840ca8ba51d0e2e6a1f0c06917460f8c0368b9f00d62e5c02f832507c22ebc177855097e3132c7d543e380d201b45cf82a104a22e821f0c69b0e56104c00983e307c238d41948bec864b1524157869b0e56104c00983e307c238d4194832517db18bc30587908b530fcc28385370a5a222a006c0c7016a01a45cc85a9001a12845d5400b8e5a1cac358869b001604da006c5a917320034034806f17a73f4461746b7804a0064331863d1e0a0dbc096410580d21adc0348e77049a2fc2006c00d173216a408280691fa21ade1268bee801b2e642d486b7018e02d4036806b00d230545fa8bbb094a06542558e770bfa304460c8c0507b2118c2a480e1001a104a3acc4ab182104162d48b99020a) (ReplayFast.packedGroup 6 0x152415282d51c3e16e41388f571a910046050801100de00340358ccf028a3f446b780df01f601b469b805f020a35c40d18457041203fc6a982a10df619fc3ae80850106352c1aa8cf681ff0044050800d00d601bc667814501f600e407f8fd11ade037c0828d710346115c10480c3016a0ee40ed81691ca5083635186ac841301ac0378ccf00da34dc02f83391abe0ab419387b51c1906767208634820b0284006806b00de004466781451fa235bc26f8b990f95029605a80191d1a3812039c0c7016a00640528e9a8023003405080ff020a01bc0358fd1049a00440a2807319ba331465983c319ae08246208bdf033a05ec07e8c9e841301ac037806d028a32ec01c80b500be020413c820d02d204646d1820919be1b5c22b8f58841b09e40f182a10f42045c1d3868f0dae1b84104822f060e0c841a6419d80d601bc0368cbb05423f4466e80b500be00645ef817b041a327c36186c10106067437f80b1090a1e9a106c06b00de05a40bd8eb1193d045e13c80928023028400680ff020a01bc01c806b077e037c03a867f0d56045c0088cc501f604d46ab8c38822f01bc082803900da34c4035806f00da32ec06f87b100be01d433f83c31a820a8c0d0875d08fe1f1a008c0df0fae1ec40dd8039022a01bc03582a10df619fc34086870d56380c33786ff049a0044190861b0c5e1e643ce876b0e360ed41e281e30462045c66b80fb0cce144c2a683ad05ad045e70182a103c608c43d8806f00d6017c19384230a9a144c28486670416083407e8279022e327c620817b0f7d108e16b845906f61d721e2c06f00d632cc69380fb02690ed606180b5076a07541a683691e190046037806b0f8637d41178349068e32cc00887c50f8204d438a43bf814203fc03783bf1fa21f5c1f9810500da351c6ae8423054203743998799049a18bc695861b1be90f0e1da8c38877f0034192c11509590a9e16683ae820b0f0c61c40ff80de03fc688810504a2342a0e3c0b500323822082c00d00de01ac07f8cab01f601b4681811501422f1437d82a10cfe1ba435581351a3604140e38c4b17920d547998d06838f003405080ff038e0416037806b195603ec08a8bc500da39f468140ff801a028401c806f00da01ac0a48fd1064a0a9c08280af032a065c65d8cdd198a079c37d867f0d02380c6f9811d002203fc1178f6711390416050800d029200e4037806d00d604146a38cdd1aba03ec6f64105814200340a480db0072079c08242a7864a028406d800d007201bc03583bf03ce09441538cce877f0c947e880a1001a01ac0378cdd01f6052406d8e56864b00340b8816900de02d40358019064a3814620432582d200340b8806f016a01b400c83251c0a3142192c00d01f605a40508171029201bc5ef8c5d04a2315c37d867f0d561de2153c1950a9506060f387ea820702d400c81810205071e0b48bde814301a4037806b177e003460981c717c6065407d8143026e1abc3668fd1185e038c0f381cb02d205c40508b9283cf14045cc40a181c601a4037806b177e065407d8143026e1acc37f86b100da2fe405a805f0032028413881e718060c94141848f090a30243dc82a10161079e034806f00d62efc0ca80fb028604dc3568e2b00da2fe415381e6864b02d400c80a104e201b4037806917f20a0c60482a101c20b5218bc17101aa02520e3c06f00d201ac5df80fb17a630e4034806f00d62efc1da8c1d034201b45fc83c318120a8419381c701ca0c5c71a877b01022f3c0bd8b92862f01a4037848308a61214616889b184a311a0e3c0c3016a075a0a6c03f1d3d040e1b380a0801b031c05a84a102060efc0378069001a304c608841b182900361df8103029a003426f806f00da01ac034805f0be20f1437584bb0c5218b43128317038e30c46118bf9185e119415780e30a021ee444888a1108a169c44583f90ce1071e1df8103029a003426f806f00d612ec314862d0c4a0c5c2f886eb078a01b403484610afa071c20d850117ee30ac2a48890838f01b4034805f17fa30dc2a488910fa622bc3de81c706490c5e06380c50bca178c2c885f30d6e0c5c31e46eb80de01a4372cbe117ce106c5f145f1801a137c0358103077e053406180b503ba0ed40eb81791faa01bc25d860f06b515f60358069177a15c620d8bc0829b01a45d38baa82733d0c2f54103801a137c037806d02721bac21081031a6e31fc0a68d468207031c7e781030dd6108409c83bf001a137c06280c300de01ac6b78c9919ba09341288d5d0f6612ec2a186290c5a18942b686b7188e0e946908d7d064e1b922a5c147020b38dc03a41038dd6108409c806f0206152c0f18105049a34aa081c6eb08420efc06380b500de040c5f4454b8dd6108409c800d018e02d412885710206137c037806b00be33746ae8d210346051c3d887cb0a96138c25d86250fb115c63758421027201bc7e88d5d0dd61084035813900de3f4466e800d09be031c01480dd054215c43a685450ace08c46f885f11f4611742328d831b0e15f421a45f784f2025a2f8c7bb07f21eda2b8c0c5018602d40378019004e17dc2c885990be230942b8474d818e031406180b500de00a400c80270ada164c2cd84a3086a177c2b8c26f1c1236046c38d4d0ae23192375c139077e00340378d6719263f443a645718ae21baa3a6c06f1afe)) (q (ReplayFast.packedGroup 6 0x3e1239bc7b10e6e1eaa3dcc5a70cf51ede19e81af021a059a3dace3f0c691b5e1c986d68f67134c52347958f2a18d2375c2df0dd51ec630e85a70c8506760ce83ae8f4f30fc3c9478b89a629023c4c0e51cb11df6172829a8daf198436b477b8b46040a3b8c2df05351d662d1867a8e9b08a42a147378f2a377a38ac5a71ea91bf60d380ce818f0b9c06346fb843a150a378cee91bd51bae10e829a8dc7070447146db9dd215da36cc1c911711b5e32d86590c460832369ca590b622972361c2bf0bc11ade6c98a108d53037c747411781c2045a351c61d0fa119f606f8fbc8ce70f6c7d8467181023e9a16bc0e505ad19be0328f588cd311643c5466781be19ca014c5950051194607a8e7a829b03f40a645f7808217da2f8c0d91d4117760808f348bb700fc76a45b981b23afa2d4c0e30ef901ce229807280d706cc035417f836605fa18bc03f062d15f61be8dda8a97034c3b8453b86c637221dac66107690ce617b83388a270dc47be44a78b02374a23fc7ed09ba219223bce0500ae11da1e2c47f01020214400888d078a2262241c43507ce12b223fc801040a2232003c549000d11de02984ac884702e405d826f006610d2204c479057e033a1fdc60f06b10f8e1028280878b0a043788eea87870bf419d43bf9026135440743b9901e136440d43b5872a3ea219cc36506b10ca63128eb6860f3ba431942d38bde08c67a18634845f0bdc1b2835a841b11cc15f85830bbd001e0038668841711e40dc865309f507c627884ce83cf2d041fc8b12838f184c70b81818a4200d2081c617023d031e33185fe80e70f6c21e842a80df156423b406d83e23742035c471099613ea034c5db019a1772014c269052500660288dae802b18642848f970c6100462a48fb4801b01ac034806f002a00440148019020600340368bb31fa20ca41fd807280db01ac06380b50052006420f84a100e60834656400d80de0054008800d0302052406d841f007201ac06380b500da00a400c84a100e632f420285290a7e094465a8cc703c63864340868d0cde045c1058e1d18850606034806f00d600447e880731782079c014801907c5040e00a8fd500d601a40378011001a031c05a822f1766040c2508bc0820701a4037806b002a00340f3824d176a09445dc8181171e040c0e38bb106ea05ac3f5418183ce00340b8827917360602117cfd500d6045401c841f1fa2093465a8cad1f8e036c70c867f0d021a341178e0300d601b465e81e3054208c420481171886040c651808301fa199a08bc171022d08be1288cc680e701ac2be841d083e336a037c00d064a00341f9807300de050c3eb86e3001a01bc0a1819501f600e406d8f3880df003403982d3045e0fcc03784250e661e645ca406f801a00e4006807305a608bc03784a717290b4e19c801480df03ec3e5850500de0282117c0c7016a01a40a284a117cd077e267843a823f19f43214073801a047c0a18072823f004420f800d01f6005403481df06722e441288bdb01ca01a40368bd9054202d40148019080a382470285290a7e09c40b48bd7008a078c10586d30db21b5c70186a70dfa08bc08f82d306420c1c1d3834c867300a400c833883bf004400680fb002a00fc014801903be0ce67ea820d86520fea0efc41f00520064202853b03be0832194c3c71871083600c8029080a0244034853f04a22f5c14d8bdb04f21ffc24387f883bf14a4040841f00da01a47ea8bd90a7e09445eb8bdb03c60a8413c820b0da6380c3338409046105fe2658166826b06540708e0e820b02040438c52814b0a943ae406f89b6083202fc65f0c790056006805f00d2004403580151776107c7e88fd6802b003402f8145002a01a4006811500be3f6c0088feb0836308460a401580be003408a8ff100d2017c00681451fa230540148019080a14ec02f800d022a3f6c7ea8eff00da01a402f800d028a2fd408a8fdb00d63f5431e83bd0672303c193801480bf01a402f800d00d62eec07d8fd1182a004422a841b182201bc0d18135180a04143568df3014a00a400c84050a7614fc1dd8beb008a04740b481de826b01a40358bbb00da2fd415080e5106d01be02f806900223f4460a841b182201b45fa806f00d6305c0bf889d026a20bc19c837708162284329865118320cfc2a486110ac6224209ac89d00d2305c0358bbb00da2fd403783270652303c205862f11421e4c32986510ec230642a488910b52158a082c05f00d200447e88c1508363044006806b177603ec0368bf500de04d460780a1182e05fc44e840b1142194c3288c190a9222442b186110b520cfc3b2882f0f320ca431740a580be01a47e88c1517ba01ce0f387ca80bf017c06d80dd01a6004420f80a51aaa31540398d08814b031c05a8eb500de004420f8be900be034c630800d00d6334c07d806d1a7600e41258d2503c602d40148019080a3824052852904e21aa436d820a80bf003401c80750cfe1aac3408011083e0034036806b00be04147e88cd31a7603ec09a8d63001a004420f806b19a603ec6f9803900520064202853b023a05a40ef8209877a3e52082cfd1001a01ac33f86ab0022107c68a8cd301ff0654062c0fb026d02860d1813680bf004420e806d1a6a107c6b586870dfe19fc39b8e03018e031405a806f00d2009c2528e770bce17f46b98d5108c6) (ReplayFast.packedGroup 6 0x2e945ac856b16ae168c58e86170c662bd45fec79909123db25d2cb3510ba15ac1b48bfd09aa168c4e78ddf0cf630843c98c2306ee09cc3818259174a0c2a611c5a30f261e443b98d950aee12fc5db4c219e8a377a60cc5a70bd5305e6ef87911b2a12fc5d44c13891e04e609c8dde981b04e43194be384b22f8a602cde10959300e4eb84d5139d300654684d514fd2ff626a8b3094230e34791862d14212fee17e839f06b52fe612c8bed85fa0e7c1ac4be9840a185c5944b9987ce10e236bc3630dae19845cc4aa78c2e186c55347d38fa60c42594cddf1b361e4c3038ffa80bf017c5948be1966a2f3e26c8b9389a62c8a59acb5509aa2cba4becb3509b625f259acb5509ae2612594cef300be25fa593c5991df525fe58f897e95db13645764b1f89b613644b8497f965e13744c24935933e136c5ba48f789b2134c58f416389b6271202fc16300be217642e84d509a62cca42ecb5909b22c9a3d3c17d1d591c460be835c87f70fec5ac84d713110fee26984db12fd017e0b1805f1c5211cc1fd871106ee0e4c5fb878b09a613647cd88f68f1728bc26a8a3c87f7017c0b18427108a1bc42b483fa8bff01b41ac43fb8f16292a15ec35f06b60af413741e983d224dc26b8a3c83d3134c26d893480bf058c02f8e2908ce11cc06383fb087200cc71480cd08ce11cc063826f1e460f9c2b584ad022a031c0f488450c2e1e9c31982050f261c0c18682f10bfd211659a84d30b6b136459441e9978a185c0f483c59526134c547405f82c62f84714843907ce0f1432f885d1d8a11cc38883770c2a109c2da836900be16645fb84ad022a18cc3d38b930f261e74381871b061a0eac17882730bff26d426989b28b6b25342ff85990b2e2f3a1e2c16308720f9c1f78e29019603345f0842717f22fb45fb84ad022a0f142cc8be90c2a185c30d8613166a0bf426c8a8a878b0f1426984d91652273430b82050f4d0f162858529078a2cd430b86f10f4e16d410289b5108a278a59acb3509aa2d6a5f6c52900622fb45e7825906ce1ffa5fcc16317e52fde55c8abb09aa2b2255cc4d309b22ae25f4c4ad022a0da45c987a704b207f45f4829897e72fcc26984d90ad62c7a5f9c56b17df2cac26a8b5097db2f2430b8b92929b2534269894e972712b408a863317261e4a5f5c2fd1f252fa61b484ad022a05f4319835f0f260bbc7e44be182c62f825f1c37706b92f8626b84dd09b62c725efc61106b1058e0b18ef308fd11de26e8b4e82c7058c23b4bd787e62e820b1cef302c62eea5e9c3e7173f016c202416397ae133c0b18c6d173e165c2cc8ef30fca2f2430b8bdf09b2249c1028bd297bf142c4918bdb840a366a5ebc4cf02c631b45cf85970b323bcc26d84dd17ae2cd25cfc393173d2f5e3f284db09ba273c102861717a72f5c78044778ad611da5e0c12f0392052a5a2c6170c322d1223bcef308fe11dc7798bd317812f66314861297a72f4c5e7c7e50a162f6426c8bcf124d2f665e7892297af1d843818f4712ea0c425e9c7e50a16137426d89cf179f08146cd86030f6925d61f98324925f24bc26d8a1888ef3bcc23b847f88fe25d426c898888ff137426d8b3288ef2f0477984771296166477d865f1de6109c5e487e50a161bc45e7847f17a6250c2dac37d05e2364c3e28f670f261e443ce81950e061dcc385871b115a15cc6e683ab0b6a2f5607085fa97a7185c26e8a7f05e21f140b98de6979f136426d893f12db0df46c987c50f2213fc6ca8dda8fcb1f9426c84db12d9252e4a58abb09ba253a4a5c4d909b6252a23bc5991df6197c4318ef3084e2f2423b86f1179e13742b48982979f15a459647e5965613744c0447785fa16641b3808f084e136426d87e50de211dc4b74bc997922cd426e898a9793136426d8976978b2dac26c8b3e97833bcc5ddcbbb145e137449b4bbb89b2136c49947bf9462137449c44778c56211430984350a4202ec01a84770f7e2ee602e8059095922862d888a11bde3d52063c599018d17fe2ff8bb5858e19d633a8630975f0e941ac4bad85fa0d825d0cd991f1d1bc637888a08b9722846f78ba887f7197c1b183930cb60fec23985cb174210ea5d5cbab14f925f6269897c97570ddc7904ba98b6218743214ba785e22fb2448c23d11212e961778358974300cc13747ff82ce1ffc1ae4b9f984a166431d8637011e196c1fd84730b96108c0674b9b84b23b825ccc39307f51d563aa8790972b142430c8d9a97271c0c3b987d506192e461bb8de28ed31da43b287090f3236425c7c2eb07992c4e315833e94b308143f5c7eb1b25291e1788e32942301b41a483c2918b07140df88d6915f0814456c2f10615228628885b10ae5226e1b182fd071a0d6a448c62b0785222e0768e0490eb0fbc29345ff88ce11cc2ff486382ca133a29dc60f0a7521761cf86270cb1211617e8f30906f0fac2378434905f38843d74813843a0a4a37dc3e70df51ffe0b38eae87f70fec32c47f99b820d640d881668fd70bc471f47d98c4a184a3ebc1c5037e24223b8c36d0ee11e9e3d386328fab181c2bc47d39bca18d2371c6e312a11f4606583a48f97071446247c7801a21723e2c37d1e811f0e06581408f830bc418747bf85c60a6a3d9c7b314a11ef630f837d0c8919761cf865c8f77198432a47ab8a2218645f6465d8c4e1972183c619060e)))) (q (q (ReplayFast.packedGroup 6 0x28443ab8a1f196a071c422cc030ebf29646004757943e32d43ab4533943e1d7c2998b348ebf14cc50f8c030ebe142c0e388450c2e2f6a422c533143e300c3af8533038e287c52c88451801290e1028b28912f18a430981818a3e06023afca1f0a661d5e5998b588a673bcc2788532838f287c1b481c7149a04a418e8dcb02c22cd20e3ccb5143e071c3c5453386d20584645862d1a15071e0e385330c2e3c041b48129063a07f43b082031e8d14ce50f8c3506d22a943ab8a4d112e14cc5ba47578eae071c50f8c3f0a160da4094831d03fa346a3abca1f0eae30346678a3c8eaf32d45ad45338252331c18e41c7943e29441b48129063a372c50f8a4316f22dcc1b48129063a07f4285889d095a0fcc02e85330ebe36543ab856516da18a40e34a43943e0da4094831d113a30d45528cc6943f134c50f836916ee338c65a8ce7148627745b082050c2e291c5088a9094872ddc5088a429a37151c2974a438a16287c65a8ce71a3626cc6c987930ec227347c589c2943f2ddc5088ccf196a290c2858ce7140a364c3c98761145a3e2c50f4d1f854603946cb4d1d86922e3a683cd1b19212e3e3318b8e96ef339c66783691a0e18b464581611a3a2ddc64886171f26141c5ed4b7786d2341c3168c8b02c221165bb88449a3b0da43168c8b02c2047a68dca591851342e1b48cd782c2335c7794d0799ce341c6818c9109b2340c52c8a7c97af2f5c2564d07999e047c681c3691de605846068cd699f70b346c68503075d339e65a885c99c70e4c3128b4d065132d61b48161196a0af266fc39f0c4e17fa37bc2f10ded335e2798c6a999f0da4094831d049a0c6a666c16110b9331e65e84ad0c4a385a65ec211043e00d265dcd9b03fa371265ac16100663bcc631c4ef18c532ce28f8bd8995b390c24b4ca38e3a1a2a2a3c7650a8d326e1398c8c993303942f48c97854a1be25d3c61b174d32564f28a59152d324e55c80ce8f033ddc3c045ff85fa17fc1e14c3586d200bc61a4c9189b2273262ac2cd18a9071e0ae808b05ee04a40e384ac8def081437b4c8f86d2062461580c90356375a646c50b0ae91b762d886dc99173d8c15e4c87840a3c42642c7630bdd320e6ec8f250619320626c8aea98ff081478e4c7b82c2134238cc6770e3131e606584a098ef188c32b4b3389aa2cca60bc5a318411bc660b86f098eb3144638c057031931ae1af8f1706b531a616685ec969f0e4c5a74c67874a375a632c4710869318e21a84d098bb09642ba4c5798323d0c6f5425d83ca19b4376825c98ab07241d74c538c4a2a22628c1891cbe0632621c5151e5d30de16686748def1bdc1854bfd85e2186c19540238116008c5e64bcf98660d62552c08b00560af252fc6170c36186455242178a36084c2a140b5816a100c200836914be0bdc0948e3d063a085c61b8851801a214426c885694bf02d46218ef302c21344512c471179d283e245848f143902d61b480b505ee04a4110831c816b02d46068c428f6714442d08574816b02d41b487b31de6058425684df025212c459282bd05fa15ac5fe8c47141e28a4515877b1449283e2478a3518a2297c50785a30c3e373a628c77b1897136451d4a3589b228d2623c4d9146d2ff65fe8a508f6702d425681290ad61ecc08f8bfd945e29345298a4f1442168c5fe8dde988702d4620c11f0f1530fe26a8a2e987b0da4615835b0e0306ac0c4411f89b2134c51640b5823e1c0405a8ef302c213d45e784d0979b0d6c1ae808d186502d605a870106d2047c5fb86611799030e045808d06b902d61d38701080610041b4811f187218945928c37016a030c76381dd0956063a61cc0b3017a07740fc4c3786d230cc01a8c3582ba0af2619c303060a00d2617c51b03f51c0608f8c0d095a045408f8b77185e1c025a7c35d06b602343078b4e8f87371c71487c3097514ee29d8a88985f30bc18687090f3a21746c98c2898630e4c1e74c2f85e230a2616c48f1b1930ae0c48e8b031930a626c84d314f92dde1b482fd073e189c1ac8b7703ee09ba5bbc39f05fa0d645bb82bf09661972380c11f181a1c02613c2cd07553096159826e8e03217408f8701181b13c47794b4f8cc20e4c6eb835d057e195a380c369023e1c045a74bab87e200d25a7c11f06d22d3a380c4b30e022dde17e839f0c4e17fc1a14b4f969e1c0625681150e021c846004b4f85fa19741cf8627169b0d6425386128d97047436581ca951319841c986588e030bc4600411f86d2047c779816109a211c45e784ad0962045459282bd05de0bf43808a89169a13645a74b4d89b21c845454a8996f21c8454e4701823e05842688ef308e22f3c256836909622c9415e856b05fa0bbc08a84df16ee2eac5a48b4d0b4613643808a88969b13645a64b4989b22d225d5c2bd05de2eaa5bbc11f1de60584268847106d22f3c2b58b76979f0f9c21a4b7789be12b42588115164a0af417782fd17562dcc5bb8a9b0b461c0630f86430e020c325d5c6171bcd2e962d18bb6964b0c0c28d8612823f047c42245658a2216c47958f54823f21745d2856509a6185c5e78b250b46047c30b84fd18192c9626c8b249573074c1e846098c1230122b2c59718da15941b48bcf09a6185c26c8ab9164214442d886330f261e443b98d950aea19143de825917552e965d2884498470bbc1854ba5966a) (q (ReplayFast.packedGroup 6 0x4240d38c8d006a059c4c28431099909f64c486171a92261c4938a43126e32ec1a58d430f221c2c6ca87990cee1e4c3a786f30ec21fb4006859f0b4616b42d785a7130a260c28e8ed30b1209643898db704da09ac02c81fd0a5e181428784c90c8e22741c6894306560cb40d18797059e17bc06c827c913b0d2c6db859f045e092c1e58d4f1a1617a444e44c9884e1fbc00683770c8208bc0a98109099200d421889789977181c1778cba8edf253c6a489871312350c3c88d950f3219dc3c9876106da0b7c6a5876f005226126a6c7911b2a1e6433b85eb176e30f42f6476f8b461dba6a5c2710c2e253c3f687e903fa14bc7b98507130a09a43d18f230b3e250c2f58bb70c8a17b40d28381187935266a187930ec215a44ae89830a123e2c4b54d47840a35166db89369a87377c4c44345868a3b0a61ec0e508ae365a3b7c50b0eca1dbc61e852e9a830db4173866307a134c602e8aa49a5713c42664d278b3231b2692c26b04c602d2685c1a7011603dc709449981ca1262683c17d02cd1a5e030869694db29b42698a6e99cf116c1ef840c99c703f40c9815682ff04340bf46c38b061b0a66dc5170b1133662e08588999f0dbc6474cc78a3a1e8a65ac60f02c23bcc1b48ee4992b05840f1c36906b5004623181e30021323e3318f14990f160c21a4bbd85e22ef242bc4fd0bd50036006885698f33d0c3184c678c22183419f4c3f868e36da61ecc8d03fa09641494ba386ce3bba594c7a304d22f7a3d1c5951de11bae1b686ea822f00fc08b467d88aa19f216bc2a505ad03fe0a180fe8ef319845d1402986ce00a22fbc0d70bed176e06a85da8e270d94594400b80c6002a008c5490f460042172c421007a01da002c1470cfa107c35887790026001476742db85ca0b6c06746a1809a36ba2dfc6a10e2616fa61ac3711e3530c631185d90cad308e2cf85ea98170dc431e4be3843236da5edc1fd0a692ef608c8de687330ae47a8439787320e5c0674ba386c630c23bec4e11bb5178604e877c817b02e405d85e080470da4045808d017a02fc75680228487090c1a1433d8c22183419e4239847207ea35ec6bd0d012de626684d11d9a06cc0674a479866291a45ac4031169291e523803496ef00d40ae8bcc96e70bd47984b699fb22f747ee8ba296c310042564b59811602341af4aa5811e2a925a4c1b906b52cf617f8f92966b04543e942b385660ae42c44b33816e31e22f8c0430be12ca617b831a954f06bc0868140954b0f9c01a4a9185ce0a6a2f2c2c50bc9187e30f8f0694af302c6ad841d1ab902b60568bdc82bf057c63184cd099e10d40af8db482b7056c2674a478242057461e4a398c2e3d946ef42fb8c560bfc30942f985f20bec01a48b586e6100445a42ff85fe28e225cc4b90c2528e61808034943f11ac25048b5825222ca41dc83b185522ce7c3831d05f200d244ecd770c82358a43bc7031845042e0858612907706b40c447c7813a062a37dc3750a2e165413485890f8e1bec0b084cf06ba0b1432981b91d591f1e28b859504d216242c6808f0b3e0dd47918a110df60584267835d1b7e31b426f8db30f8e22d443b88b31076227430f8f1e8f8f28442cf837502c2133c1ae8dbf09be36cc08187c68df709a428b85950b1a162423986fb08650e461c7839094230dd404e82e5052d283628582051b36180c7884a0b86ee3c624fbc37d0cf527a666d8bbd083e33624eec3f31f1d26e62858f8a908b03b476347c38b4227da3c5c0b9016e0e923afc43d0d511d5e28585728e430814383c7b50c0e346a18cccbd0631172e1be83aa89df390c24d41c786fa20bc3de40b5823e02d40e38b6906d213bc17782f705fa2924549861b1bce04542568b2b09aa2d440b08a11031206340e98ec689df047c05a81c7196a2fba0e3c4d90b96071c08f80b511ee0bdc17e82ef02c23bcc60684d109de120c08a87070c2e379c518470794ae1c8455045cb823e02d465a88f68a67136451841c7816a047c26c8b3c823f071c17b82fd023e14cc5268c9516e514ce3c585cb0a16047c0e382fd0a661d7c4da861b0c661e4c3b089cf1f162712299c78b0eae172c08f81c705fa0bbc1b481611de6134426f84ef084e120c29981150e0d1e2e08f81c705ee1e2c08f81c705ee172c3ab82fd140e186c529836902c23bcc26884df084e291a3abc757181a172c08f81c705fa21123abc1c705ee047c606878a8b97047c0e382f714a21d5c4f44533936a2ca44f5411f823e071c17e85330b961f0c2698a9114b227723e1c2fd05de058477984d108e2120c08a8de7181a2a9a2e5c11f169114ce08f81c705ee28d208fc1c705fa14cc2e58a1f023d1ade2698c90823f172c08f4437886e1f0a2e5c533038e0bf417781611de613442778483022a172c0b084d1084e3bcc26f8c0d0a160da43838aa51372364c3c989cb13aa1d847c545cb86d23bcc0b084d1084e137c606850b05fa0bdc35b85cb14721dec6c982fd05ee282c2b48a0c8d6f1adc3c9876114563e2c51d4b299472364a552c617148f18cc51cc7930f221dcc6ca8ee117c637a250fc4d31a0d047e0e382f7023d1c1e1028707061d28461b48c3905fa3bcc0b08c0d09e6323c633812701720774704818a8a6714cc26c89d28a6714cc3abc1c705de321a383c7070eca3dca299c1c705ee136451c41c78a66) (ReplayFast.packedGroup 6 0x24f2433c089011a3da242fcf7110bd1bae2cd86ea90bf220443384d310bd220626a84d911013666044808d1d5500ae00d802b1b31368e1b981291c793666171822a9b0f022404686370c720a626c2c36316b1360e2ca8ea898db07f414845978b2e31b25d6c08d01160e7c5d64d8182da072a6bfc36d1dcd35de046808b1ce935ce046808b1ae30d8c1ae4b73811a022c1b28f0e95930dd45b9494d929a136c26b8ac89acf0d9c6ae8265179d357601a81651799356e28b803104d20c143d18ea31b8211cc0b284329aaf02340478ea28e9b166c201874c9a5309a41b380290532324e0758e04990b158c2b64c2381f602825e1c60706152dce16d8c92941b003448544a381da119c251498b84d23c8a117c22f13151c7e393871e8f9b036467384411fc11f2611f82568f07068406242e581be0b923b7c4410d511da627b8ec48ecf18ac1a1453b8b2a14742c44339835a069c29d411f8b421dbc7c2400d801a24342e6863f0a8a159c4848569121e047c4888339198e233a19cc7c90f9a1c8446b834706962374470861b059a18c43cc879d0cee1c6c1538d8d0bda0eac0cb80e308b20de42df400d8ace24242b4890f1222047c3b3866111c21da41a388dd0c3618c45d087990cee00344678d8d089223e2006c7670c72159c484850b1222047c3b4834711ba186c6cd81fd001a198447086310f261e7438d8ba10ee60ce412c878286730a4c5c883388ed3047c48887670cc20d3431c87690c69240e04e829a8ed32fb412c85671212142c3c987610ee61e0c29647678ace2424488811f0ece0d241a5890311ad1d9e2b389091222047c0068769068e235c50687668ed33f141a647679df6233a08fc9110c46047c486851d0ece235c3b488dd05ea184a3b4c76711ae003408f890d0b9a14742c48569121e1da430d82590c621e4c37982691b6e233c0fe827a8ecf047c48685cd0a3a00342c4856712121c8413488ce823f047c3b388d6823f047c5f188ce8ecf159c48487671207142c46e8c850c360bc43c987911742182c38188bf87e618223e7c66106da0e5477347838af2110c47c476991c21984782411f84e215bc2b389090c46047c45f84d712061da47a581fd040a36dc46b47698c3623741cf84f11ce217fa3b3c39f1121101e1328dc0801b244400683f3080e235c2b389090ece08144678595178624323b3c56712121da429a44078ace2424488800d07e6101c0fe805d0a6a10143b28b730f323212203c8f90ad2243c4778489122200341f9863b0c46354446e861b095618bc195831d063e1e642038611048e19dc61185628e6b167c1da453d803e3a5a006c6230f9e003429e801f0066148461986128a7b12b447c853d0242355a29ec4ad11f21f3c006853d006a049c6ab453d8ace24242b4890f0c46356c2ca890d0a1623e42a283d70a3e23bc24f83f909123e2c29e84171afe1d9c3b0859f0b4a104c39a87830ac6090439884250bde34a434480dd1c31356e2568909119e356c094812711ae08ac1028d2991f2243c477849f07f212246944d5b91f2355e26e88be9aab17341da4d53864a0c3a642cd9311b90e6623c83988cb3321429a44f98c4a13e432c4b4983662d226a6c0611a992f9e06e80e101ca2f9a6a6c06300ce2efa5d9c19b03262eca0e6c5010399352603080dd053e02c23d0c3a905461e82013c0330056009c00f8369179d1b2e07d81950d9532ee65d8c8c988b35346a48c449aa30d1c7614d4d82e23112003c463000d352e0698078988b31240b58c449a9305bc6724c7998f217ba6a3c0370125249626a89248203040409b4d458202055a5f8c47117e1350e2388faa9a3f0a8c6fd4d0b806e01da615c01d1855336e02e803508021d3a65dc1e504e63852615c031080925064a084d5127d2ede042829f04e6365a52cc7250d29230e4c188c30392254a474cc2b03520622465c8cb15aa23a40e089589197232c4c581bf1225232e0e481c51195282e2c98cda865f018c032832e929f3ecc12b46ef8b321bba321c6af0189138e2d684e30c851fbe06e8e4d00f11fb626989cc8ec718f42c880b48e9f017411546df89b6273a323c1291e59181623884328a7b12241fc85eb0ec614b2117c9890e9e260c117853d129e191c4c386050b2626144b58ddf0f261e643b986771f0a10fc60c46058e9e260c4a7822f0a7a191c4c385a70fda1fa44c086df069219ec3028deb12860e0c1c08d4c8dbf260432386df130d191e2cc85970b22249c4c089850c8e1fbc44ec7931bbd1d3e2b4894f045e14f43a747ef8ec2351c7b9474f930e262430b874f069624dc2b389811bbe290c3c98799124e1dcc33b8595130a25ac3cbc5a317421d5c3b7c43d0bd51d3e4c386df0ace260236fc9890c2e18ec31b8ddf0f22365436f892705be16541e68a0b13091b7e4c486171486351229ec1fd0a7a26044c486171e9225ac1fc895c8c8f0d241a5894314b224da302c61d069624dc52189888993069422b8ed0868b115c0d28d1e865b122460c432b8dbe18ba13ec36b068908be117898104fa15ac4c3427d9a8609f44ae87990cee17ac244896a84fb15ac4c385a70ace260a117c94f1312185c6a187911b2a1e6433b87930ee635244c3876f124e290c49b834b04fa2edc32285ed09be0ddc16383cb0fde003419c87131b6e08bc12c80590422))) (q (q (ReplayFast.packedGroup 6 0xda40994c9586ee3252788c45508190b2e1658f0482af10cc25e81569e1f086440c4ca1810e020c6504f0d8b36367a783c21906e514160e485049e0b18642d08b8a815302a403b4f0182521c4a77fc1990395302e2cc8c0a8f8f074c3e34ee984da0d7a638c05b18e1192e2ca82691e060d7430882fd037218f432587a29d1f0d5c3094c8586c60e4c0618e8e89eb13d426745a584823212242c5a5090a17aa2b9c5730bd5373e220854a8dfb022c37e400b9b9e003c0054dfb8a0237ea76bc463082133a61b38358995f11642f4849c995738c423987a2994f136426e822e993b2ad44b181c516091af667186bd00e92ffe0c9819b19552f1e5e381930336329a5e3cbff19392ec65d98bc7032a2ec2652cce9195e064c6524ce9833606546744e2786ce09a47134987930e25cc26d8b30990f11cc6434e639be23b5c7654409811a1022147c083051d37ee22980e31bf6398a2b9c43d0ae51ece6f58ee90f653bf602f84cc9deb21845ce478988b21e22778cc3318d53bbe29c840480eb00e406d814900e92e0e042829f0d3513ce5c184f29ccb3ad47328ce69dcf19841c98690905f20bc38a4ee58a123e2a76ac47308693b3626d8ecc9da7135c5a84ec189ae3b02768c5cd1da513e60d584f89d9f0bfc01a85251f25269606c89a49d9b134c26c89689d8b13644b74ec189aa25aa75fc47308653af604482909c830eb47208dde95ab083c10d8034934b1104229879e92b3256426d8ad488ef11dc4d2498789b213744c34c89991234340a18cca9d6f30ac25642ad8c362a2a154c2ad055234b264cc193193124363e58ad1130a06fc486423f9b1608fc1618a0a9cbf123c72f4d818326360255cc36f157135260428d488933116424c415f805e057a2f0c36f0bc13ad622d8ff89c3710f46f64df188aa37c2685c1a91c351f3e1a487ce8ddf034c68542e785ce1bba6a5c0371a951b0e23986c299c705ac6714cd98b223362011c02d00452a462cc8a90980b05e460247698c4a1da25bbc36916ed326622c8c9882bf00740af40238036008a548c36d15212d3e1b18b4e87c30f840624eb186c62f32757c0e91db120d607488349bbb01646ee4d8181aa3602080c19b0201351e13a8d469d57015c1f384049adf0afc2c18eec846b0abc11a45bd834a19042de440f881e35ba472c127024206023e5c7cb038207244aa47cb8f962392754c837099929362cc8d9e879f0d241e74a35946a2932750c7610a0e14b25c5cf450c61153620d85090a99204e2cd836d05be204a160c2c11b160d625c1cb83170a16c45c44b838b46169c5c144f3970e2e342d08b8a846b118c2a4823482b713cc0ad4e9f8b1a161c15f85e28f031e042f545158a2a2f6274dc26d03f53a5e4e289c189b227020a3cd011972051c5fa42c1858208fa748c1b10749058e0b189209387135c4e14e8f87260f3e1e78a889c1b164c7064e8d8cc20d8c77e4c6f881613fc77c4a5980860ff452c8094844b08141124bc3840a1d843818bc30a5d1806283860118de16220a7c06300c2053a745c42709992eae09384ab1755001622a80049d0f06540e54dd59ca6149c6ea801f02593a162eb86549c67186471943cf8cc20f3c1e683990cad39f62d18c8c9cf717041da4e7788ce10ca738c41d1ce139d622e8f3c9ce7386422a8fe29ce3396c67347f986ce09a46ad86fb0ff1395e34e85e506b1089e44982270a85354608481669117014c4454c058212069c0b34a8d86961c4a532c58d08e63eaa530ca6509b2298251ec59504d217161b38298844b1d843818f910a5d049609282248b8717142e142319cae186c546861916a608c4738856716a23ea431c86030c0218d468d879303fa1d843818d510a5a28f41f98c049ce3395c30d839f151939a60df8ef89cc30dd40c44e578c2e2d6a5abc635029619e43cd42318c2e08c45ad45c786e208646a842319cae171c5ab8af50b3e08c42f58e5f89122c7272cc97909ba2c72112c2251031395e30c8b529ca700c4010812c8c7718dc31d83cc9c9b244426c89009c97147428b856c9c87020414f82750df138fe2d085ea8a87166c2a14e3b8b3e282a1b9c3731de938de1688fba97b7038437c431d86e6183c09484ad063a0fcc5ed453b8b2a14ec149859f1f0138d61b786630ec538c62ca82690b1938a60958bb91031341e22b81a50eb91cf61628f528d8b0424683469186de0f42004c45701b2110426281570d8a1b0439e86910856002404a4e2181c63b0270fc0690bc611cc2c6481985ee2062276c50109d9387601e84211bc5386620f8de29c27115420d8e849c1b145c2a14e0781ee17d423684a49c070f940374e018b2a0a6a6fdc1991eb537d607c8df48ac311c4265843283bf15fc0ef455f8abe158430943619f6e01b41b04da9833236a26fac2b91c75002e005840c9be3106c7534def81be1a5a6f6c45307b610b23c4c5e90f1136a622b8da885ab17a416a4de9832e0a8c3ae4de5803a36c26f1c0df00f12c9e32f8b269bc30da40c74ddb9f4a392c75945518aae1542622c6270cbe0e7c1b286570b8217fa61dcc451875376625a86129baf133c6d24dd39b262a826e4c3671b91374632f84f8805700ac14c4dcf9c1e002c009840c9b9337040d883589b8f03cc3504dc5837e071a584cb0909b22bca49ec8eb09b223ba440ca6b09ba) (ReplayFast.packedGroup 6 0x22fe4c684dd166d220659b85651671218e171802890b7136c49c485993061374596485589b63b12415c363071a3472414ca3b0fc3136452947c187360e74067461f8256187a3dbc119037e31ca3bec4df1d1513fe27f8ace8d9714cc524467385fa0e343db889a8cab311c527461f824600d22ecc4d91675175e2ec85d7019d182e09080348b9f136447d44ff89b22af2264c38d0692224225fc2a31a0d0c76083833e83870d9c5944103838613fc0818b01063a2fa4700431d938227120e1cb01063a256a081c95b15de04cc27f8d6b0f3219dc3c987730ec22c0408181c30c2e168c3bd8ba11ee617ac3ab8049097d070e5768b028207070c27f8b01026635ac1d387990cee040c26485ce8ba3027c20245cf9ad61e4c381861705be174401481fd0ce63d244ba87c08993360c2e7410394ee20a44158a750bda19ec08185eb0546039426445d185ee0d2c61a45cf8b2a09a46638a110b9e17441c880cf02b235c227fc1c302662c4453d861b09fe28ac17887211ad6272c3c987910e061c1c0fe82df00522c642858ba1117e182a27fc13312ce070c273c1291519070e44084e709fe2bcc30d8ddf0f221e746ca870b0e361954365885b10b22ad4513896306fa1ef42be8a430c3e3e0c1d584650346070c64b46cb9292377c3ce871b0f221c2c6ca87930e06186c1be87bd0afa1e9478c8e410756167c23289a703321fac35c8bfd02e61f845ea4655961e1b2c55744ff89ce252444084e70caa377c3ce871b09fe32747c144ff9bbe1e7438d837d0816137c33d859f0b4e168c72085cb09fe0b343be886302c638a45b98f3916051df63be89c312411df63be84d715f2331c57d477d92be331c4b046cb86fa377c33d879d0b3e169c2d1871b16162c342e58cc7059a271a32acaf309cf29b450089af02d222043be86551bbe1e446ca861b06fa1ef42be84650d96216c42c8afd144e139c52186751c820a945ed46cb9bbe1e446ca857d0f7a11942cf837d0f3a1c6c385861b0f4a3c644d387eb0d96187c33a8bfd040221540d18e36934f288c6b489a68efb05841b4861b1bbe1e4c3b9877d156a284c5f489bb14e20ddc63d835d084e09641348ee1156529c66ef87911b2a19ec38a8f190b3e2ac46638ab28efb1e446ca857d09be3bca365cddf0f2236541be877d0e161e4c381861b0e0e19d435c861f1c82081c16881430d95288e5118cc7146929b617b837303fa04a450088810c3635d2092c2f7024a3c0c0ae8f38940326bc4408aaf06fa280457b8ef309be102a500c4d515d526be0998b08910322045388a77026629ec5368ef309be3c1c500810317d229d44d74f0785ee340a6bac2031e9129d62cf85a70b4629cc6638a7495e704cc4b3c96709ba2bca6b5c6311bbe186c53d4d69859a172a3b1c5cf0ba2033a0dbc2fd036e06cc1b0c3610685156e668855a826704cc32f8b270ec6256a302c65f0c09321632f8ae9949a1d8e1b48762826704cc4ad4aab8c4632124aec1bf054d256e4ad84dd09b62ba24adc95d09b2256a4a4c94909ba2aaa16dc15905b50a361c9828d05123b9c0bd8d7098bf35ac62dcc5f088210f462d4c5f9ad2112c62f4d6b98c235d42228d6a9d0b0a7c6964b4d8c4a13dc7424a6f86de0f3a27ac1611de631ec27a864b090504ce0998b011e863d1418ec6350f261d8417b831d06e607f468d85070c2504ce1b48f0716023d445f6826906d22fb412c839f026621743838635169a2f843c9852b0ee615e42218a6f15d13d466068f07160221745368f510b9a15b27a8c6350f261c0c5f08b4d0a163d1e1f98ba78c122e9a783ce01160b0bdc7834a6f89a62b9a535ca6f09b229aa4e2ca210e422712577caef09b22c127a2ce010e423a5a7a1caf109b22c1a700ca2109b22872640c375095a14f46988eab031e3ebc0ee848301ea3802580cc8116012d3631a87930ec23e3c58184d315f523a655388e88ce728a45ca8a22897f12fc339470183621c0236bc6d7099921460b383051699102642884088dfb214437e4c8590a23212767c8511d9d37764288ddc95ab214456a4eb190a23ac2778c8511de1239642888e4975721445d5422790a2089a0c0c8510301225e42888968b8721442e14d3190a234c239ec8510e792b264288ac89acf21446b342fb90a20bea6aec8511ab9224e428889299b7214466d4bcf90a22f3a16dc85105b50e5e4288396873321441cc4b7790a22dda5bcc85116f1291e4288a46954b21445524b3d90a22cf21c8c85107210be642882f8916b214445a48b390a222ca17fc85105fd32f64288cbc986721446194bcd90a22f3279bc8511e6d3b764288f5085bb214416e4db390a23b72556c8511b65033e42880ce806b214401a46058b8209a43024655955a2aaa302c6050ca92ab626a8aac9e7b148c3ec4f399b121e8a79ac65f1e293cce0fe8f72879f189c1e74ebb8cbe302a1e7c851072a0f3a302cebb0c0a336257ac4d915e9192e1b3864a97bf09a45ef8e309e5b21441b4816118f610c45e64f0b86d23c2a795cd890c253c9618282f7025936264288d888b9b1734663431990a20c621d0c3a10baa195a38cc2a70e3231a2302c5230c093c8604e8e269c77096471d4f1f8b2a18f26fac8510b2a389c1348e310b1618446e48df49e370f641fe401187b20042690c41d1a413c5e2d08c688267)) (q (ReplayFast.packedGroup 6 0x14240368a030a5901b651a804905e207f47194017802e186c098862f0f3219dc036820306260f744c3895b10aa0c1c78b8e3f087e123c4e74017802e166c036886706ce08841138403080212ac459406d8626005c1ee822d0262159c30d862f0f3a1c6c3c88d950f260d340f4806900da18e40ec88cb054e1f0c68c41e98c3618bc3cc8677029607a4178898712b6215471f83070f56130472f422d802e0c4c11683dc80db1c0c254806d09ba13d2116c61b0c5e1e643b58367043a159c024859b0f3a1c6c1a68987129e08b41638859075d13d635c8973023223fa1eec94b062702d409880170b360c4c1ee44a98da61ef452e43dd8cca367a189c3671872189418943a3891e38fa1b8c62502be056c69584f102822a02189c217164a100c2008a46826315ac00b4049869a2c2200bc017040604c402483130fca0dc45e489cb10a90dc630d8ba107e612b4091862502960d9417b8c8b06e2059c06480cb16920e8c2ef872e86e3189417b8a1d14450c4e09880b4829718944988aa703e104c60988b050fc904c630d862f0f3219dc3b587930ec2080c7c783f31ca204c408189870a9a2152098c2030c3618bc3c987611f1e0fcc728821906e22c2425683130c5e1e4c3c88d950ee62c9c42a8565179101b64d189cb132d012630d84ff0c5e1e4c3b08f8f07e639444a5401789ea0d3428280b5002e1efc30d862f0f3a1c6c3c987030dc61f1447d8f7512c624a44c982a709e23bf44c840178c3618bc3cd86790f261dcc38187610a163bac7c78f7307e614ac25686d903b207a408a8ef9097a005c46b84db1171005e024814b02a2053c0978131064e0c8c03881470f1a01b41ee84a91a0a079400b45058c3618bc3c987030a0a238c05a89508a0b186c31787930e0602d449788af0d72233408c891e89eb13d43f2861b0c5e1e4c38187611f1e14ac5dd44f58fae141430d862f0f261c0c1a686cb0ad2235426c8a3116761ae431c88f7022a13d459f48d596ce292431c86b917de2dac08a815f14f51b2e365856c8eb7123c59546cb86ce2c240fe87eb0d9514161b3861b0c5e1e6c3ad87930e061d841a68f8f0a5627942b48103137228dc5178a0f11aa28bc2828ab189be3bcc62049e59ee607f4584856c92a3286c7ba89508faf1f5c30d862f0ad2040c4f28a1515662af24f2c7930ec226e44f247d78c3618bc3c9876115861f5c5584ac386ce186c31787990ed61e4c3b0834d15b62af47b981fd045a2c245614adb86ce186c31787990ed61e4c3b0834d15b607f430d8f4b13c92b6e1168b0902063b9456d4b0985c616644a74b039b16095a4d7ca9709b22a124a0c9af12812b5e7c78966957f16847c2843f0bd5289e6148c951f35280e1f98e5092d3235c26c88d48a331d8450142178b3608742a184ad042e1464093860a916b088445a465f8cbe29324a7c2930536362c4a7417382e60a9a460ca2712d11f5e56b89b9157d08b628887b30b423c1412c854f058e0a44116894e844f0dc47c38227025612b2295c7eb07e614ac5d346e391821f5c3718ace8a9b16842a68e3e836f0e740db412596e604923e3c36d0f8d2bf60728cae95f7034c6a343ef88ae0fba0e6c0e30399001606d8004916b22d47284af986ce2f7a0afc03102bd2996532858895ef035c7214789854a1e22579c41f1ce52bb601e8e7095d7186c5de4ac981c237a2276c1991c410fbe0cc84ec8013067c00441df87de077a4c0cf711ab90abe2ca8d28800f0abc00341cd83320732113c513044d241e6bb8d668187030c5e743f587ea143429648c5831e06247d98aa716d223f47e584d5120d23064a888c10392260236cc8c50db224da55ac4891b19280e50489b914052ace31a87930e061d842858f471f1d2a361b38a8c916b368c45a498f89ba263a557c1bf1f052a366e48bae8407080c10c881916e604ac17b83711f0e225a540c837097529f65f08f8f14e129ee0ad8c811a55080e2b3820292ab2b0426e895494ef2dcc17b87130246225a53ac1230631080e3148b7306ca0bdc6458bd90c6a147c29087930c3e1d8440c8203197a05944b142038a0e147c290852d0c3e080a4b1c0b512c6134c26d897a92c73b4c4b149e589b22b3a496c9e509b624b245dc5590e5d13de45d84db11b90e5e19484f7072d13e67738661072613e45a68c31159129c647b8bee8c73168c4fb46378c6e18e41494a6d89b223fa4e0c9c11531290e4588eeb114d1b4e3698a349457136c4874a2789a625aa4a2c4db12891af626286bc944735446454a1d87463742509c1fd134f269c49f498d93aa13644f5493f931a24fa2dec4650b79280617b83651b6e250c7488dca92870bdc1b28db71dda0d6249fc93f09b2250a4e5c5b113ed271e0b08c74877b0dd40ae8b77031a37040c4809d077a3ebc79b49c589aa13645a949c3880200d23becba50efa15da428c1b310a1270626c8a8693772cfc26e8992935f137426b8a7c931b136c4c649a78fd62eea4c6c4dd14fd23ee47d88c092cf2a4c26c8a8091f7137447d46458c2e19124b1c0b51301258665e881892bf0bf430945d39432136450a443394163a8c2e98432929313544eb493189e23e32490c4d909ba260a485c96f09b62cb21dbc223042600d21d8c3b1076d0d86083810906c1230e50e84dd1261216646181bf038a242a42ac85510b1) (ReplayFast.packedGroup 6 0x1a452f86330f223654012859f12962f243de893e804b0be41a5805b049a095401288ae81930af40648d50804b164440c836505ee2dcc7c3812b0b16362413685870c3e0fac552843110a62ccc012847e8363239c0e08956804b07644ad8025119625044a6896d1d823962012c6e5004a108469040c9819209bc0d840698ad2016e3da83fb0442206417b83650696016c00b822715ca2e34554891d171201a42798b850f7a14443d48773038e317416c41c78f7a1ebc38d87a90ee60df45c489fd0aea071c12c83ab037e0d7c1398275134205f4626422787f622d41134429962e2bc42148afe844f089c02d834b002e11da113c57b07f608841b2834b00b6005c3da84f3044e10047c386c30f02187400b86d91f9a1c623c0c26505b11c6648b8aa3155e2662113c05b0696005c3da84f30af60fec11082270e32187630e837d105e251a38cc91713ea1c644cc461d8c3a1c543c087ad0cee31a44e4848913a51ed62b383fa8af70fec45a834b00b6005c56284dd12ad016e1a583fb0af6088440c83650a2e0bdc3da805b1aae048c4e142d98432206417b836506962a341af80b905b20a44459c17d1c5920be41788df0e3226da417c37d0f4a20bc3d681bf0cee31a44694719837e1c623e8c2f706ca335a3dace9b04da08dc1d2c359074a06c61ac81b106bd0fee1fd856c883b107446443fb85ee0fec58287b501690fee17b836516e60d2c5ec87b50a42147c00b861f0d86206410c8dcb02ca0fea361cb730c3e258205fc525017d07ee3618e1f046e07ea3e4caa70966133a17cc36505f102fe6c480bf011a162a18fc4151d3d0be678082f885872f7418f8d0e85730ae43e482c304ad1b4e0b0843109a1178e06687d08b032db426c8b428af7088470642ed817202ec2f140bf80d236242c0857b017e1b4a15cc2b905d91c3673c8b028db3005c2798b8715c21ef455141c1838206fc569441d92220714473431f883a344217ccb7317c60be4459834b0e26048c17b8a010192214c05c831f002e1b642558e990fae1c3400b840f162a2adc4b28a7916362c5c2d88dc491670be41a58db70442167473346d98c521b62457c01708fd219e21b83f085f336dc12788af1b6e087c10882f90b22148c43384310c7a17cc2c348678e260d2c17b85231bb2219a365c6cb17b9219e0188853166612ac43348af9b6e088410f8a770ad9214e0b38c6a8f930bb43e4470d9192137448046d38a46162c6da85e2885f056c2178b788ac73d2c78e891486d725fc4c3847f182e2f221a5c34b06d6093c6db44e7811e022462f885286d7139c1a5871306d60bdc091812b16e61c3444b856c86d70bac1b543d58c5206042b1436b86961b4c1b5834b0cc60f546de8df905ee1c4c6db8c0b1e2a372c60287d710cf103c4ad485991da23d427088ee8faf12bc7544437886e00c421c400981fa00223aac7d70eaa10742108d7c8faf35ec60d841f1af11f0e7d58e9e8f7f108420f8d588f6b14745ec47ab91e223ac24588ee8eab307420d8c1e891f123c487848911f110be21780ce8da712ac38945718eaa2fd218dc9e90da615c45df42f985f20c6a247c487091e23fa3abcdef0d2e034c63047559a6e107c69d472f9c3e1622380c58b1b4e387c2918db48b1716242c5808f1b111b2e3658d1484ef348c62782771a591b8e603841b1811073e06d81ce8da7108420e8cdc863f3d346d7812b063d103e20786d317ca305236ccb7305ee184c308851f0a420c6e30f831a8da73f9420d8c108d97108468746398eaa18c22f7c9c51642134c596454d89ea14ae460851989b6135c58e45138a26137449245139246135c4e6450587ba0f9c26842fb9e62060417d42dd941a244a14cc08d01120a62015c599011a022401582968557366416e8903019d097677587571dc20aac12e430796ee0c1c01a44ff86ee260227ac4dd09aa13644bc44c181be01da254c2590f6510fe2d18f7887bb318c26743458b3e31da189c1270242224a183c15d0e023bc2024c567043a166c4a74017802e26bc00b893f002e012472883f3116a18d43c9876115ad07a66148c00809302d41b38017009218d43cc8677069a07a410e859b0ace253c16389c11e0a17bc5398a95090e2a0a0f8c4d9153107a600b81e90092259c31a87930e061d847c783f3095a045408189b90a32236c53f830d05de289a024c65f0ad215ac31a87911b2a1e4c3b08367009207f47b98a0915422a4c54f87b517520bbc2708d03151d07a600b8a608263168c60b8759174a0d142f5406d854630f200bc01700da04c40f481f10c3618bc3ce871b121a0c1c153892c83e307c410c81e90262005c30d862f0f3a1c6c4868313044e144c20084030a6e0be47c187d917910c4e03681f1040615b2183cb7109b626720f8c36703d204c400b806d0c3618bc3ce871b0f261c0c1a68a35115a07f448683af0f8a0eb41638377060e07c42cd8567129d07c62b6862912fa07c42788aa7117612ea183c99f1eea246a0f4c1e9016908b61ec8af283d32c141b380170c3618bc3c98703069a28d435c8115118a2f847d7848318f504c600b8ad109b22b02036c01712fe02d409881e900da005c4868ebb0f8a24d20f4cb0502630d9c30d80170c5e1e4c3818a35115a07f42b4804880db005c4aa8569002e15ac56c83670c3618bc3c9876115be))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c3cc87910cee365428c8ca7130e089413882df0a56136c3f387e3026200a458f452b85be09c44c38ddf0f2236543cc8677074e21844328131005225fa112c7610a56136c11289228a571d844e78225844a25d47fb44f789ee146e39089ce8a3312141d38ca71a4e377c3c987610ad2146426d892318fe25ba28cc9cf18fe2cb227bc4db09cf1c844914485804a2eea217c02d085d10fe27a88c083bf11cc0ef440382422eaa1b0c2b10b790ce60718da885b30c141b040c78cc20e4c1318d41067236cc2e482d9018d070e2ca8029147a1784044809f03860e4465586111b1205747814123855e048c25643fb91320b6e26c8870838709a457c8d71038611cc16d43d18b2a09a43d18dc90ec61cba1d1c029058e09a46ef87990cee185c5278b8b0a76169c525436b8cc62ba211cc567022506c620784e68227044c1f081b104720dac1ba8c391e1a0c4c201840106ea2fb413283bc86d70dac05a81b086d708e470685170226355c1b5423983620f8408983a3047202d21d1c1b107c215ac1fd42398b360bf40118efb0626100c20083bd0a36099411c436b8c4e0daa1bfc4d916a90dae201840105fe184a0d8c11303620dac2958113036213d41b5c4f11a562fac168cf990cb90b2e1e8898683630f840d8856b087e18d43c88d950f3219dc4ad8987129625fc5e4836b09ee21541d182cb0f621214168837f0de2219477a44ff97262cba21fc1b10ad618d43cc867712b62f244c3843f12fd12e60b2850487c312e416f83e089ef261c4bf8759179113ce01a8417097512e627984b907c113ce08983e10b360db414d838d06920f2c75780a309590f8608981b107c210ce1b1838d0c5a17fa1f0c349022506c608985171c1a10046ab8403167901261ba82df0091044e0d88113002e12e40d880b5022506c6089856b036108de3308d9c8363383420184010a2e355c1b486fb18660f841368237036210ca25cc59b1b3e361c189840108060ef41328812877b30cc01a84ab0779123e35b8c0288ef09b452341b1986606c21fdc6650b263bda1f0c403080200d4255837382ba31d211bc5171d36159c11b43138a860c4c256436589e2314a156c0f1053509ce2e08a0a847f249c26e89ce845f12245078a208227044c2b589868227044c1178567102608fc12c897f0f66215211fc113045e166c2b387711026362c2b585171c1a1d3404484011db202ec6df823f0f8508be2b5898706ca0dcc08983a7004a0f841178ddf055a18ba117c7990cee09cc4b8822f12ee1dec2d1885684e71e446ca87930ee61c0c5dd8519179224fc1b5897f09b622b43be8273139d0f8608983a7194d0d961f0811307f60d9446043fb82260d9428c43e182260d9427a43d1957e24821e2ca3512e22a147ba88fc86e7159c2b581130a9a0d9411b811306ca261c70684030802145c6ab8113047f2f2442a836318661ee474d84fe846f164c28b8d8b047e08dc397436589e21b5a1adc5931f290d3e1c983630cc21de412883d0868f09a453243199abe358c20f8c0e855f0abc15cc0571479044e089801703f7145c3a682ae8227159c2b58113002e38346ab8401080630ca089c025002e0c6433285171c1a164c20184011aae12ac25c863d069a044c5058ea305da07ec00c82b88633005c28b87d8822709b41a7811300690c1e0d183e085f3385c15e41c5837e071400642d988da11ac32d421184d2084430242bd83de3b22155c5990555032652b87bf0dc500960128f01019108860598dae843f12243ad42198a4637fa012c34b05ee0d1c0128d03019108463068cd8804b009442e41c7895a14f470b8526819311fc012c34b004a171c00b821901920bdc40c8f0302fa28f2064c0250696171c00b82190192048e157805314790326787802480d3123c3d5402580d200941108c3e807700ec70c4069838e15a4012862d00d21c4c6db836505ea048c6e5810916e6087c10880351f42071c05a80c90bfe0ddc0fe8c45099a137c16c840b0c320af45a242d98c5e1e4c3c887731b2a079c17c89ba83cf18bc3c987610a6a3d2c78e81e6857b13645b742038b8616220e3c02505ea071c31582030477147430941c780d236dc0fe81c7004a191c17a834b024608ec1bb82bd0c32185c571899b1cd2246215ec3650c5e1e4c3cc87910ee619dc6ca82bd05f20b6456e423b85ea250c11d834085f322fc4408565131d0b665bd8b7f13de3c5c5be42bd8c5e1e7438d87930ec23d2c2b18f1d170227c44ca895d15bd048e034871316e636dc10f8123004a0bd46c48f92838f009417a806916e60d9438981c714e9089e7b88f2a838f3cf466f41c18b4e31a2034c347004b0d2c00b8365004a3cd403481c11032087c10882f716e600941a58f3d148d07060948068836332d43094069804a0bdc5b981b106ca01a41bb835b0e26042479e831883630bdc1b2806906ee0d6c1ac826d0362093440c41b185ee00940848f3d0d8501a603481b1130e24fc7cd861b1e8230dc0df8926836313dc30d812b186e28ac463412b919e136c45b40698696252a02dc1c1036207244c4402580b62c14012405b80b615ac01280b5004a0d2c1b282f716e6016c2c887d106e604a472881fd0422087c18383f307d2385c1f386150b0e167c42e86330f261d8429a86330f2236545e28bf70f7a0f12012c47f0696) (q (ReplayFast.packedGroup 6 0x13ea136ca1b03922362107c2b30e01080e1b38bfa82a305841af815109a107c617e82e30b32389c5d18f0304d202741ce81f10405080617e8ba3038a3c0c1cd81f107a20b8479041f18a4605746c48ad5013e28f20e1cfa10871041e18081070385079e17e8ba2838b0bf41cf8ba2838708f4589405980b208aa0dfc71f1e35009e132802682bf0e341e14131811a3af208fce451a95029e01280a68207198c52640a7814e071431a87930cc204bc08182df023e08dc2ca8393051a35cc098861b02bd04c63b98761150e2a147b981fd0522096464687b30b3e31dc541411f82060b7c09880a7038a18d43cc86770f261dcc3818761025e14a411b859507260a3408f87070d7207f408a82911e1609645f08a7d08863b820afc2df1dce07443308393157208dc146859518a613e4194840918da079a08fc66103e2136454b850b1f1e047c2b983451529040e05381c50c6a1e4c0988bc3025e0dbc2948103139e08dc2ce839304da1fb2081c1c50a52029c31a879302622f0c3cc867702be0e4c081832882bf13644f34131838a029c31a87930ee61d84330812f046e04c416f8595146a142c7b981fd02be28dc1c9828d052209642ba87b30b3e31dc519415f814e18d43c98761025e08dc0988595146a3e3c7b981fd0a160b7c3b9828d052209642218578826304bc0538237038a14a42ce836f07260b42081c2dd0265029e05382cb025e18d43c987610e0604c443e8a3b1516186c081836d169504c605382cb0fc2136409786350f261c0c3b088a3153a040c30d836d16e9040e2ca81c304d2083c0fe8a11072206fc29740a7825e07141658ddf0f2608043c88d950ec209c41d385290612136409880a705e60fec542886f07062d04439810309fe304c0b08ef318f6057c2cf87c707ba11c4257802107220f5421782bb1ae10e0e6ef87911b2a185c27187370b4e315c3dc81a5171612541c08d96826304bc1d382cb04e2377c3c987990cee080418487911b2a13643b0880d101e04c41798a34861304bc0e282cb1bbe1e4c3c88d950e061d8430b8309146e2a1c179836d168d0c2626c8201838a377c3c88d950f3219dc3c98761059609c41d3812f06120e8c100886510c204c41798b2e840307141658309074614a46ef87911b2a1e4c3b08271074e04bc10082f3152e0fec44a82f10706102c33d8a390b5e068c1d743838a5208040978ddf0f261d843c88d9505e622541fd8a9704e20e9c1c18381075f040c6ef87990cee1ccc30b83f909123de463c84250b5a393a1d1cddf0f2236543c987030ec2185c09782f307462dc2179c595038609a4179820e87472a641b6c50b1e8e2e82107c2df06de070c1348e2717462be4107835d060a34c40be84ac861307140978ddf0f2236543cc86770f261d8430b82cb05be09c41b783a7149e205c40d8131146a16541d182691c4e07f47a4852f07e6180425683770e2108066ef87990cee1e4c3b986170f2d029e6ef87911b2a1e6433b87930ee6185c60b8f4b1dd639f41008131014e3852179c1fd06ee180429742cb86120bcc1bb812f0816137c77982cb09c20db43908c9086db138426c8a2c86130c24625872113190c262958a5285e704bc1b780b504da0b2c097836f016a09b417987210d6d0bce097836f016a0b461368c4082a7054c5bb42cb98821c844a4851a84db0584796823b824e31c42564225954e050418281e2840f18a425d41c5825e198c5268e35025d06fe2838caa82ef09a41d2415384da030a0a8c4271735053e2cf8cc6825f0094509800c823312b402c8e930259031e29e874e801b003411c87e480f308f4293400d804a08ec16580c705fa2eec390814f00f205445e4894b12fe136c1cf89cf19d22c9c12c89870f66242c11e800d038a1d9c08c812f16ad054617e89770c4e10fc30984f105a234aa03cc70705fa185c6ef87930f221e6c3ce894b12fe1d8436387030ee608946ca86790e36142c5d0836707e61594304890b0f1a08f4179830902a2136c03c88f882a3377c3cd867912d631bc1bb8767178222f20a7c23b17761c8409186df06d901e63838201040e1c840df81191cd2053c1d7815106ee03747db815302ee02042a5868f0d0619b41fa807886db139c49942e797462e44014425d86ee2ed211dc025059608ec1cf82fd09b2137412e8bbb09ea25fc390892719d22c9c12c89870f66260c79884f11a563b5432e425d82462eec390892684770b2c17e84dd17761c8412e801504760b9c5d0861717910b9e4cf89951bbe18ac3c98ea10c2508ee17e8123125618ac11d425d8e0e081c39084dd09b20fcc1fb8443124e048c5e4897f0fd2185c6ef84ad0f2604543b98de705e6097216ec59f1ef10b2e16580c7004a005c5dd893f0c3618c43c9812304490b2e0638025002e2eec26c84dd0e42048c49340c784721f94242851909ee1f3c01280c70c6a1e4c3b08703127e0e247b58115078a277425640c789b213dc28c87cf0c7e031c2a28485059625ac53f8aeb05b90b2e28c84f7090a1f3c26e893f0c360e247b5811517ae2612063c4f706da14643e78661090a031c16588f912d62bac53f42cb8c6a1e4c3cc87730cee0b2c78f897e818f146427b82e7018e2a4227bc48509ee121431a8793178608fa27bc4d909ed146611c85190fc914ae39089ea8a332f2424283a71bbe) (ReplayFast.packedGroup 6 0x34f424d80731a720fac0858c4f01d611c2085cd3d093601cc69c83eb02162fd407884719a5e0a9414f84711a7d042e0398d3900ea34ec22b84751a5e03d40854475820a12543a284618d06352a085c0731a7202bc03a8d3b08ae042c33f875108c110ee0b68cec821701c4082810a80e701d469d8457020a10ec3a287430d061ce434680731a5e03ac07a80f1189e2fd4085c4a70ddd01ce08280751a760a8c152829f1a6634fc69684e7189e11042fb8d2303d601cc69a805d1a962fd4077810b08ea3402039c073098a03da085c0bb01660f9401a84191b76157408544e781ce2fd469f80751a76380c70e8d348877041403a8d3b01a2125c220843d189e34d40758d2f054a10ea24dc0751a7634f422b8105022e313c07380eb01d22fd4697849b15fa125469f8d391c060c2469a449b97ea340403a8d3b020a034425380610e8a1d0434184ed000601da24ac10500ea34ec068849d15fa179c69f85591f321f64176411780ea34ec69e8457020a034404084b71972018c0d1811688c3369425e84e88877380c69f436197ea00dc03a8d3b08ae04143b741178eba2e743a084bd092e11046d28d38820b10ec03a8d3b0176045c70185591a6a12dc25784611c2232e469e80f101ce03bc69c8c5b020a018c6978c4f1a0213d4345871d0ea213b470d83ef053e15bc31f869d1a59045e21d80751a76034405d8d3f092a34f424d8d351ec20f942a28553096e32e403181a3022e0d8469780eb01ea313c68081470a0212240b88dfd01fd0d860598361189e015c619436180ea34ec69f85e91a7a068c031845901a202041b08d3306a22bdc696411780ea34ec22c80d101e2039c0778d2f189e340415280811c4a045a24dc4951a7a01d469d845901a210845fa80f101ce03bc6978c4f1a0217a422584f50a0213ba24ac4af087701d469d80d10ae234dc07880e701de019c22a841b1a5e313c6808d350102045c345868d02fe34fc152869909da12520bfc0f11a5e019c03a8d3b08aa03bc68080e7189e020408b868b159234cc38e86e900a213e40bf8d3d087634e475a84bd041510ee0788d2f01de34040738c4f01022b2469983e709fe34b421d84e682ff03c469780e7189e014403a8d3b01de340408b868b0dd213e434a874b08aa034428081990936179c0bf44ff8b060d442a88fac88770104374808100ea34ec05d829f1e261e3c276856f19da34f4265843a89f301d469d80bb088234e427bc3e7190e10d42028d2d0ade14fc7898d22822f014427a84411a720f9c08b848889eb17dc273c24f1a4505fe03a8d3b08aa019c0bf84e71a71045e20281170a7e348a273c0e7189e02040778d0101e234bc1278d2304f2139c34585db0911139e1f380d10eba0a7c238cc871a5905fe0738c4f010203bc68080f11a5e01d469d845500ce034405d80b908820f7c1278d23008217dc13c868b0f3e1c74564829f085a34cc696856f0bbe0d442a8407580ea34fc2fa849e81ef0d54676407581e62fd40768c4f006e03dc068807509ce34f42388f7f02fe01dc231c4b3028d05fe2388d3708c6139c69e80f91a5e0a940798bf500c203b4627808101ee3404068867f02fe1d740c98cec89cf01d407c8d2f054a167c0798bf500c203b46278037010203dc68080d108ca0664338872b0d0609ac7bf878701e603dc253c4b7028d09ae5fa86ef028e12dc1358d3682ff1a04346867f00ea34d407c8d2f054a03cc5fa806101da313c01b808101ee340406884a715921d7469981951972138c2228d3902fe05a457d84e089c7025c13a84e186aa34b2253c46308be34dc7cf8d3880eb03dc6808075033212560ca8d3d096632e203ac4711a6e118c07c8d2f01e62fd403080ed189e03dc68086710d0601d4244c4ab18f911d618b8c7c88e303e469782a501e62fd40768c4f006e020407b8d0101a212bc25b8d3d028e11940cc878688c32fd469d857108423d8469a44539a022fd40a381491cd631f2169c5a310ae2e920bbc16102ed0676169850303390d0641b84d085ff0bfc1a041778c963bca092c17717460b14092415782de03f4041806708c60a9405886c102ad110e1ed84451cea328c04a443f9432293c16689ac884b009462044118d763aca1fbc5b308590cf612580b484d73a9c2088d6d0a9234d2125c24b071a0d2421283ca849720ac24f82fd06920e341258f091e4609ac44d81d30dfa0fdc4c5833d094e3e4a19ec4b3096e11ea125c36305fa36141e7882b07ee0d24264889b071a092c31d84430b0e0cf4259843e88870d241e581a705da075a125c47f0496003221fc60d099a19ca212c24502bd0fde791858517d5057e316815e87eb18943dd40498ace204c37582df043a012438641fb8df607ea1f8c2f106fa320a1e8c2210fd50f1600b8bf90f650ebe10e8238844307f411c401b803608821d1c36704d21ffa1cec229042a00d2121c60d0c22090c19e4383967a0502088c61303de0444698436d962a2c6c2d88b1686bf0a845cb4345814e005a02cc56b045601742b581eb004a0164256422b83d600941154329889636ac709431d81ae2e0a184c453087a1dfa180c91311ba0df447042f3956e259447987b714510b86729812d05fe0c7216ec1a10d2d0b4639088288597003423f42bb88f211d2159cd3708c234f2148c265185d0a361f884bb08e2))) (q (q (ReplayFast.packedGroup 6 0x1ac4080835319d9002e08f8d37001e041406880f101de34bc680819500160a7c0bac3511a59047e07b80ef023e340207bcbf5028a1222002cd33016602ec05c80051a023b7469782a301ee313c0778bf5006e020408280d109660b7465c40059a6604140688197000a2fd40788d2f054612bc2598d371972002c08fc1430911001603a80051a7503de03a8d3b01ce03a45fa8d01000b12bc0028d36816301d42268d3a80e73544676400f801e01cc69b80f7189e047c0588d3502af01d469d844b01e234bc08281571a7e12643a1868d09e9055e03380751a76115422581751a66055c105417581de34040788d2f01022b2434584f482af01d469d844b07b2041425e815719da132c7328d3882af01d469d844b01de340408280d102da2962058c11f01de34040788d2f01ee313c04080751a7601cc69b845500ce003c06880bb02ea110469c83e71a86158425e8ced0956064c63e8ce302ae1b0469f80b106523a120bac11f01e234bc07b8c4f00ea34ec0398d37020a05d469185f70d2a1d2c24c817f1a7d05d608f800f00a212c470b8eef0c25047e07b8c4f00e634dc5fa811f00ea34ec22a810501a2352c01b86810d121a343a5809509b6125a08fc0f717ea313c0828461001e03dc62780751a76110469c844b1a6a0f9c2b08ced144a02cc05d80b900e634dc08f8d011dba34bc22a8067096212cc3098cb90afe066c3388d3e823f313c5fa80751a76115408280d103760a1c23186cd0e8a047c69a8175092e360422081bd99da2fc469c417580ea140c69d411f82ea16e207bc00f020a039c0748bf51a02118c03d80751a76003c0398d3701ce03a423180f71a6a115408280d10cfe1a1c34486ff0e96047c0de849c800b12cc0028cb8837b1c9c374805701d234040758d2f00ea34ec08280d115de083469f81bd1a7215ac75541bd854a019c76f81bd05ad083608280bb09ee339c69c411f801e01cc0748d0101d634bc03a8d3b1a6e115403381050bce17a469f811f1a66154474a411f86ee0ea456483cb107903de0738bf51a6e0414068803d00ee19fc03a8d3b0e4e37c2039c4af001f02ec007803b1a6e12d42ad403b816e02e405d80751a7634f42808d011b66313c0778bf5006e03d4697810500e634e407b848b007634fc15287ef1a76112c69a8d2f04e209e413a8d231a5a017411540f780e634e405b80b9017601d469d85011a0236cc627808101de2fd403080f51a5e115c08280f704e209e413a8d231a5a35bc7768d3f0ade0a942f487890cd213942dd874881ef02dc05c80bb00ea34ec2808d011b66313c0778bf5020a047c2a5407380ea34ec2808d0101ea34bc05b80b9017636cc62780ef17ea115c08283df00e6373c347872b19cd01ce03a8d3b0882041405c827104f209d46918d2d1dda15bc21684610e75003e69e80731a6e003c62780f71a0203bc08583611a71042e0778bf5006e042c03a8d3b08ae0414354803b81ea34bc0778bf50102019c03a8d3b08ae041406880bb016e02cc22583291f3234d469683e7053e10d42b7820d0dda38ac72486830d323e8c01d819f19720174676810d0705083613a829f00ce097c78981e11a4634c4230831d033e068c676810d197103de085808100ce01d469d8457020a034405d819901ee13b434d86990e820a1c715849717ea110422580f11a7234d4697805109ed03de08580751a76115c1768bf501e234bc151829f1a6634b410687430e721a3419b8d3907be110473a80f6866f01d469d80d10172160c19485f71a463bb4138835508760262194c44b190e0f9c69a420d820a01d469d80d1092e127422085e7041a34e2176c0751a76115c08280d1050e1d142268496850f041403a8d3b0e561a0c377814918fa37c4135c4ab1a69042e03380751a76115c08280d11a7e042c69780f51a0209ac69c83df0882125c6fd87450e860a1c39c83f684d734fc0858d2f01e203d46808067020a01d469d826b05da16a43a28741050e1d442db83ee85db042c69780f51a02066403a8d3b08ae041406880bb0b5616bc1948d35050e1d4c27584bd1f550a1e082872b1dad09ae5fa8d010332020403a8d3b08ae041406884ed0d3619fc39586ef029231f4255826a8217020403380751a76115c08280d1016e0a942f48afd06721d143a187411a021a0c346875d1a0e0a3c077803b034634cc6768bf506c232e401b8d39021a138c22581411a6a0cdc0f78d30801f01cc69b80671a7a041403a8d3b01d603a46978d01001e34e4043810b1a7e0a942f48338821734e40738bf500ea34ec69e8105050e042c69a428788ae00f43af410b9a72021c0748d01033203ac69780e717ea019c03a8d3b020a02ec05c810b1a5a0a7c33383390a8a179c17685df1d4604ca085c0571a72039c03a8d3b021600ec142822b8a7e08aa01dcbf50076348a085c3df00ea34ec22b81051fc5003e0748d01033203ac697806700ea34ec22b810501a2042c24e8afd0bce34fc1068d2d053e2e0c007872b050d0836643820d0aae3e82007c0eb1a5e019c06880bb001e0f6434c8d351c56015c27b4287820a01d469d84570819042e0748d0100ce01d469d8457020a1d143a0872b021613b4007840c821703ac69780e717ea01d469d80bb05460a9414f8d331a7e34b42c1843508460f5c7d082870eee193c2a28e5680e7) (ReplayFast.packedGroup 6 0x340400081d703b206440d381ad03560e9c6768d3d1a66020c02a8e231d7209c40368d2e80ab003c6808001009e075c0d48cb9000a2fd4020c1450081013e01d8d3708aa019c002847d001e3404000818302f631f4676804f17ea15c40a28039197206a40ee806100aa34d41ec803915e501860cf84b31a7901561d38bf501be020c02a8209077634cc69782a31bdd015602b800100aa348c7638f27051234bc5db8d2c809f3ecc002403b800a3ecc002800f1a0200ec020c0a318f900ee01d8bf4800b00040028d35008232e400c80f68083013c020800f1a0206a45538141006200740008651044a3ac40ea404f989e001469a8041009e01bc0b48c7d007e0364040847d001e3404000801917ea018425b84b31a6e15c469e82b30f9a34e404783e700e2194469982ff034a0aa402e875d04ee3cea038c62d052a0d541e1406f801e34040d4800102be0752027c00504d501060028d35001e340474080051a6a095c29f805d17ea013c627800f1a0200042558c7d028a32e40d480410882055c2024041806e378c340868d01b2010404a404f88fa000400c8bf50ae212ac63e803b828a043a002cc4f01b2000422580050836108469b8bf5049e36bc1298d23004234bc13c85f700de1a4c69f86ff054a0b52002cc4f0896010c01d804f000a01c40478d3907b60ff2038cbf50896010c0078d0100e2387435486810d1a136c2f8400580762fd462787250009013e01d8bf51a5e313c230844b0d1e1cec3a2854b0bee126413882751a4634fc69681eb1ade0afc1378d390ade37b201dcc4f007600840278d230896010c1298d2f0bee1a3c34a87230e96126469f806f1e3634da038c45908ae34fc1cc8d3c808305a40eb400f801e32e40a1804118f9003e0078bf500e234ec00080191a6a12dc12782531a6e3ecc6918d2f189e09e4731407180e2022c0078bf50002093c6e38fb304a6348c63e8c4f1a5e020406a81710f4239bc699868b096e12cc73f8d371a7a0acc69f806703320292038c00f17ea00040208071003a36ba038c4b31a7a31f400080191a6a011c676816b1e9a3ecc6918c4f01aa110c69c82531a5e1e847378d330d1606d40a084b71d4a34dc15981df00ce0a3c1528d3e8083003c5fa804d007700046d7400f837601c40a384b700e206ec23182b31a6e052463e80db095634d47bf803d1cb63a9a005c4431a7100163448d4a800302cc05b800f0c1e00ec6808001189e039c5fa800b02d200140a4845318fa0bd402982e0800b000462780e717ea03ac69780051a7a00ec68080751a7604140688073008234b2039c0610332115c5c1868300f501060008c4f01ce2fd403080eb1a5e001469e803b1a02066403a8d3b0a02115c00786110c1e0344747835119da34cc04183a91a3d002e000800b189d00060028d3d0076340403a8d3b0a02115c08280d1010202c424b87430e821d1c34686cf00e6073404a8001008200dc2768d2317ea092469782c9013101ce0578c7d0076340404980b702d205b403940af80ea34ec0028d3d007634042808457020a034401f817101e234d40578cad012902be04980751a7602ec22080bc8077001469e80bb016e02e46d980f5189e34bc0578c7d00761afc077811f19da067c0b780fd02a903be01d868f016e02e405d8db3189e03bc5fa809300ea34ec7658dcf1a6a02f67d58d38807702bc63e80b7017202ec6d98c4f01de2fd40028d3d020a1cac34186ef028a32e425b8d370076339c08540af8126001469e8c0519da067c00780b7017202ec6d98c4f010203bc5fa803701ea34bc03a8d3b000a34f422b81050eae0a8c14f81751a65024e00284bd099e01d469d80051a7a115c00780b706a634cc1ab82fd034a34b40498c4f01ce03ac0748bf51a5e34046a4850107521b3c22981ce8127003c049816906ae34b404283531a660aa40028d3d034a02bc5fa80ef1a0205c463e804d1e4902be03a8d3b000a34f422b8105006e37ba049c0751a76001469e810501a2002c6278081017a340407780f517ea34bc0308037015e00ec69b8117096e32e40c98d4519da047c0bf80931a6612fc345419388c21afa0bfc353001d045e002803b1a6e34f40d1810f896e32e2057c0bd1a0203bc0058c4f000a34f408780af022e0d8469b810b821634e2087c0751a7604140028d3d08ae002c62780bd1a0203bc5fa84e908c21d4a05ec00b189e01d469d80051a7a115c007810501a202dc2808199017a34cc0878cb901e234d427487530d5e03fc24440f1889632b42f840bd800a34f40cc80751a7614040dd800b189e034405e81cb039a0ea469780f117ea051c25b82ed1a6d02f60028d3d033201d469d85010102115c08280d10d921b443a8874b09d616a424b863f0c82179c2208d3f017a34e42c182a9022e1d740338d36801701d469d80051a7a003c06880b701ce03ac0748bf51a5e340403085010016043c69983cb07520a8c0e686c9108e341a087c10f066a0502005c0751a76001469e80e91a02140407380d11972051c74386cd0d06002a0abc3e71a71047e00786110c1e09d408f4005832605fc0028d3501ce055c6274193800a34d403a8d3b17ea12bc69b803d0459001603a8d3b000a11540bfc4af1a6d047e7478d2c80172fd4082807a800b003c03a8d3b000a12bc2598d371972047c0058bf50cfa)) (q (ReplayFast.packedGroup 6 0x32e401e80610826013c3568739085a14442b78eb5097a1acc1e9868d0a8a004c6808001035a01142048d2d00de01b40388d3300e633b40b3801d00620d8c0614073874e167c0058d39098e3a0c31083230ed901c623c86530bc901be0b4807100de33b2038c169002634040078c7d011605ec1cc8c4f1a5e00fc06b809480df00142ee40459a6e002c69c83df08b632e401e80610826013c3568739085a3ad435983d3008e34fc3c285b30b62093c6918045098633b2036c0131a0206b400081da808b019c0058d39010e003c63e80fb07be011433580131a0206b400083551a66068403681db001e31f40228df30d1a004c680800502d205ec08d8c4f03fe026a036c3a7070d013e0058d391a6e32e401e83df08b6011c0078c7d01f6019c0438005014204043c18d3d19da34cc1278d23008a013c216873b0cda0794270404f8002022c556800b009d01860078c7d01f6002c69c83df08b6001400087290e5a1ce4358842d014204043c18d3d19da34cc0458aad009f0d543c24047997234dc0058d39001e31f40028bf50072011c0368ce6808f003c63e8bf5007200f465c80fb001634e469b83df08b6019c0098d01010e00142b88e071a7e01bc69e81a301423a7435686b503c21ce4398842d082615bc3c285b31c1e03740698d2f189e0a0c612403d801e31f465c800b1a7234dc22d8005007a34ec0278d35088a313c0308bf51efe011c753806d8e5a1cc4358868901520312030c01300fa3402027ccb9007a34ec69b80131a0201b4627806101a6003c63e80fb001634e422d8087000a000424f8a1f1a7a068c0278e0e80db32e401e8d3b0026340476d8187008100f60058d3900263404220843d189e34d402b8eaf106a05a4676803d01be01867408bf4807b11f40078c7d002634040028e8117ea15c401c8077082219fa009c005000200f40cc80131a7601c40718501189e018469a8ed902d2072c366806d007a06640098d3b0a0200140718071189e018469a80011db205a40e586cd0d5e015c7048375011206ec0078c7d07ca10147ef8e6100e603fc65c4073821a30cc1de839d052101b60098071189e34dc0368fb30ae101b60058d3907be1cac0098f111a7501860098071189e00f469d8501001634e400280611f662fd2034cca30855004e0348012809f17f42fa804e80d301a465c8073001634e4000806d189e211424f84a105c611b40274073807a01a465c800f18fa03ec0058d3908ba066404380051c1e04d406a8d2f189e2114171849e80d336845fa806919da06bc04580db001e31f401c800b1a7200f422e8199010e00140008787053a033c2368d3f093e0a942fe8d2e80d32fd40078c7d001634e435e803d9a7a12bc034807300e200f42b8407380de34f2034c0691a7901c60078c7d02e20062037c001143d01a62578d37001634e40078c7d0966339c65c8db901fd012e000804b001e31f469a8047000a381441a8169078233b201ecfb3189d002e0058013801e12b2005c0130016313a00ccd3b01b2003c63e803f000a00645fa803d1a72397479f403d801600f200cc03d0002006201ecd3b001e31f401f80051a6a17c4347872b0d4a04740078c7d01f632e425b8df11a6d00ee0078c7d000a12dc0344013800a3aac2b584a30075002e0078c7d000a0004005806f095e12dc69e8cb90346031435886850dde00f2005c013001634ea009c001002600f600c8bf4802703640388d3708aa003c63e803f07ce001433e80770d4e19fc393840d002601cc65c84b31a7a00f46808075029a33b201ec00f18fa05c4280803c80eb0f9c69b807101b200140078c7d007e01dc22a867f0e4e10340098073197206bc2598d3d00ce02040478001154e01d423980cf0e7a0a746838d3280eb34dc22a8005001e31f401f80d900ee19fc03380811a7e01d469982b11a0d01d6002800f18fa00fc06c80770d121d2c34186511d4a34bc29b8afd0ce204cc27288f480e7001433e86b10202028467685611a7901c623e8001003215c2037c4af1a7a375c23780011b4a12f403784a11a7501be0078c7d000a000422b84b719720c1c2488501090e01bc6808c4f02f63b62037c081001e31f4002800101f6068c70780c5053a1ab437e868d062e3402036c00f18fa03fc356868d088e0c5a034cc23197101861728e5506110156012812c807b034c00286ef007a1a1469e86cf1dfd013e69f82a51a5d010e23c80ce807b038c00286ef0d021a1434686cf1e7e36040de403b80d234ea01bcdf10086112c0df400f801e34ec01b800f1a7612ac69a803b000a000447786a117ea00f4172867f0d021aac36a8f1b07fa0ffc69b80130a5204cc25788f5096e34f42728137197100ee00084210d422fd201bc4ab089234d2007c005000212ac0058469093e128450f8d3d099a371c7bf876910b1002e0008467094100160078d010002001469d800b1666075a005c169001e34040028d3b00aa05e40c28ced095634d474c803b189e013c5fa803701a6001469d80011b5a129469e8467001501560078d01000a34ec0278bf518fa051465c8d0b06de013c5fa8c7d028a32e401d818d02be2a9a027c0051a7636846e384ac8077003c680803b030e001469d80419d32127a01dc00f1a0200040eb8e7917ea003c68081a9008232e2002c04f007634dc0338005001e) (ReplayFast.packedGroup 6 0xa4c06680bb019622cc0778c931d5a1da42b6400781fe18b417e83431f26319c001836701fa006425d81b90c7a0ec43268665000e00bc0fb85c50c6e0adc3d38054800f15a4293400385fa3e4c07f836700ba12ac316803107ae147c1f68fa10c7a020c63383430762015431682fd06860e6c25d864d0cca179c00c807103723534190836704e205a404a845108d63ebc171829306aa001c6ed80c90022021c055800301be1fbc5e840c9819233cc675823519e100465f380110df20a841528cee80232f1c5d8819501ba3382003cd4d19420c6c0088be701b632945e38007046a327a003cbb3000e2ffa008ccc9198633146588011196d036e5f386f905420a9465f408386ce0bf407f862d00ba3e4c1f68d4d09763e842558019064209c40128e5302d206dc03b810118f61b1404e818301b637047dc8a1f0812020c6ed82b5066233546548cc11932334a080c367048a0a6a06dc4d11f72080c27d83311f5e33e45e58cf719ea339406d8aec81ff03fc2598ef301fe049c25b84b3027e04f41b3829901fa0bf400c862d05f6367c0e1856d0bf217cc171847b0c6e349404a40ff8a9a04f417e862d06ce12cc2668fa101fe04b448383331d8503fe31682fd099a3e84267861301fa00641b3801f00a6149c2e2829b06aa094444840fd85fa3e4c29b82fd0a2a087408983670b360a64189847e81ef023c04482df069204c462f81fd10f621ac7c4881080330bf400c40f58b123afc2c6405d9f660ab46d7401981ea00647c984ad00ba026207ac0191f26148c28b8dff00320ae425640dd81ba0a846e1835e81e300d461c812c803318b40128f930a460062077c3b3048500662ca836716b23c0c1348109003237742e2405b80b61072075c7d31881009e01380b4808706b402140e984a2103a06fcbd119fe107c67e40d7804a1952069c0250029033e2568eab09a1030606081810575030e26c8014817f3dcc51a40bd86ea3c7a05cc025069901be30d8ee280db134c036806f06ea22743b9856f017a377c3c88d95068a0bf42b280b902a215a4482406f817a22743b0806f1ee501b62b7806d016a04aa05ec0b900da02f42b588d0817b0ebc2e740b99bbe1e643c886771b2a0b4c536406d8ade136c13884d900d902c60fe8076815f0da463d8ef302c20f9c632864b18e900f66ab803c806f106c01b40a9849610ca052c62909e5023604684768133145c10c409586ea0aaa049c595068d01ee28e80be802b294402c8015075e0264524400180b200545288001014e292410e83e08003000451a805913160052000c093149201ec00080588127159c5258059002a204c12c87b314a101ee02c801500f629245288567102612a4525407b80b2029c528405980b2292c03d8bbb00b2292c04a80150126293c5178a21045e0fe405280a90cb207f451e40a9802a0b1c71340a5945e28841fc8093149e08bc00a85951b3e0164525809114a219947688635084e1e4c39f844e812b159c524409380b215a452540598126292402c8a50812728845178ee50eca1e646f58a5080b30ebc00aca511776024c02c8a490132286404a89ad190a292c5248deb0f3219dc00a8a4f1b1a11245174059812a024c5258619135a02d42c98239046e07f450c8059149e028631887930f321bcc33b809b84f638ec634405980b209ca04ac0931496294c04a8a4f17762ac439b40998002029a04ac0931496186431887930ec215ac5248a211dca28ba049c9ad0ace29240498a07014e186c50c809514a60df461b8569149d025631f85690ace292404980a7143228bc1a2856f140e186c4d68545102e206c527843f186e31e45c5837906f6120424685be812701ec03ec51d17d501ee2b38a4900f628d2000ca51145e01f45298ddf0f261d8426e8001126d01f640e8a6f177500061b78a2f144226e451a8c8f14a214a4190807d149635545298ddf0f261d845178349047a0004049852d0a1e08cc37387311bbe1e4c3b08a4f0a5a143451787990cee185c510822f1ef20cac2d6841281270fe4510407d94922944527881d00fa2e540fe8a2f001a11245378c5714a501f600a8a5080f7142c5178a511442151c7c5407785be226c1c683490c760f2c3b880e902f6069c0eb403d807a07ea03acb35095901ce2d38c2080df07f4006406d816a22f2033c6611f85018612c8f22809f092c053404b87221f0400b4047962e10a44508b1a808b1d8c663403d8a2e38c410a82291ab610c401a403b86c6098c1c7835c8073092c51a401d8b4604e200cc053021205f409640138a7212b2005c6190c72153a002c39707e900060078c7d00262fd401c800b000a000469d80df095e34f46fb803a8003002c00084688027004c680800f1d0212b2005c0131a02002c00e81a900023f4c020400b9a6e002c69c800f18fa001469d804519ce1cc4344801917ea00e42604019807a05a400c8c4f00263404022800b1a7234dc67387291be63a040254045807a004c68081690032313c0c3817b0ae2382c6d8403d8026340400e81a90002075a00ec047007a003c63e8cb901f6002c69c8d3707be116c03380131a02021c02786ad0e721a3475a842d097a15bc00e8d3d098a33b4022816902f6313c01f809501ae026c3358d2f04e2078412d8c251a5901160098d01034e37940b3401d9a6e002c69c83df08b6)))) (q (q (ReplayFast.packedGroup 6 0x38b4445878b002212ac02a86cb1e4a04bc1ac805f050a36da008c0030171003e00180b9000e00140018e7903b2003c02a80110e2604bc17940118d960b0c0768468801f076473c8089185614f476d80571db23aac01a80b70f160fa41f2814116d224f418c80ad0602016c4658e3100da1f2a003c00306ce003c01384ad031a001c314801111d220ec25d809507ca006a008c003002201240078367004e063425683f300363aac06783e91c62007a008c00f06ce009c0c6809d03123a241e38d9f05120d72003c00f06ce009c0c6809d031200440038e89078e367c1448d70800f00440018049000e00460088027095a003c2828003004100460078367004e08ec2568e3d005a02546158010805b009c1b3800f0b2a3c7c0c4800307760f1c4a78027001e0d9c0c681891e3e0f1c2ca84ad0476026400182850b1a012475540119b1201340084027825204841b3800f0476000c016856b020600ac00880270a4638c41348f030c960fac1ae8e6d0e1d009e00783670476048409484ab005a040c2b5802b0022009c08a80050006005c019818b013a008477e8a1f007500ce08a801706ce15ac0158011004e3ebc6fc803b10b900b60908367001e08ec002802d0b2a3c7c03d8e3104d232ac332808f1ae21f1c1c8402d82420d9c007823b005a217c008402d8066127c2558367001e08ec0138129024204540028003005a00ec023802d0c52060420b886680770d0401d80b9081e017a01dc7c7007610ba019c49f0252003c00180170f8e00ec032842f1882127c032800f0066078c1bb804a8067003c00180170f8e00ec24f8065085e00b401986350f261c0c255811505de183c308830f086e07f42018543082e15b2032c4ab02420d9c007823b00060f74032404b8096001400186350f261c0c255802d00d6005c0538bc480d7048408a8367001e08ec18981fd008e0c3c17788968097000c007849f095604841b3823b0816137c2678065075e00b40018017014e12ac1b3800f0476009c580804b0eaa105c023404b8006003c2558017005a1f1c736804b082a081c0234065802e029c3e38367179a004421c808903f20824744859b18be21aa02fc93d156e2c6c5838a7907e228a2013ce2f1b5e039c0c54021802e2172007c00f011600840938121030200140018bd90116049c09081810c522a9c0b081591866105c255828c801f003c0458027008f085c2b6402789560082007c2e300421664094817d000a0d9c14b800f00d609a402f400f804216640be83670536011c14b8d270006367c002827104d202e41aa81270242022c01a817902fa2a9c1ab8cb30582003c2f980170172179c013806519aa3464193807080cb005c2c080b906da15240328d11049e3a641f286ca80cb019405c85e7032e01c47bd83c9064e093c74c808708be036a038ca6911be072454d402780ca332c62c8d611a9e34346b2819501020354150845f0df10086038836b095a009c1f483e5004200c40388003154e001404180ab0c5212ec0d98bd906a605841ab84fb01820b7c12386371afd02ae01384ad080215b2041c4ad004e0fa41f28401000600142b68aa70c5212ec0d981611c721692033c5d916cd009e01386fb00cd009e0ae807101160d9c041809f003600d42cd839d04ca009c1d98292810701c416f815d01160d9c0418ad50535020e0b084ad07e6166c00f4071800601c40414095800a3c342b586648107005c666407996d23932038c4ad000a0d9c78f86650ad6019c1f383e91c61019e256840500362ee451e4055825e016a002c00500aa017632f85cd0df615b202ac0050b9a000c091814b0422015472587d880ab18940f780050c220c1418a8e311a6212b2026c3e71c6100163128003009a005c00284f1151100162a68003009a005c02a8003009a005c3308f0d0cbe08dc1458067068a005c0e981d1000a223c26c886a800b001400b40558cc23c3432f82df0262019c0e981d1000b00142eb856c809b000c23f837110b9011e723829a805f00cc2ca852504ce03d2008c0351866101a003c1030ad9000e001824d0c5a006417e80fd0006001c17c80111f2607bc43a82bd07da141c0fe8367049e09042b68e99067e0cec32f840f09660ddc58084cd1a36011c2c04011800e000c07e82fd003218b47c982f9004a375425640078006086c17e8f310c5a000c0f780fd06ce10142568115000e37746da80b3094201546d180f71871001e17e8f31003204240908010800701dc00184ad05fa001c79880fd080a015c1f9836700320b2c0c78faf090631ec00fc85d0c6a1e4c3b08a7c80371744256401187ba1532003c00301fa0bf400c862d038e3e4a001c0fd000616642b6823d002203f400182fd1e622e7c0038f930b32154400f804d04aa006c08383d4803f127c00f80e904a206c4472895a803f04c447282ca802303f400f8002800f0094316801905fa03f47c98011000d007e2cc856c802333440f9855f0a4d001e316801905fa03f400185991f26334425b87d7000e0d9c1a180110a4215b2008c38d01e204842a64007824e1532001c003003e008400c80fd06ce014c5f58527053603fc2aa825118cd000e07e82fd003218b47c98003000e07cc03c40078006001c1b38299006a04841654007800e03fc31682fd06863e4c001836701fa14840fb84190b8a) (q (ReplayFast.packedGroup 6 0x1e4c31a4019804a00f40188019006200cc0fe803d0042007c01683a7001a05dc01d8632806700c401e8703007e00d44048033007100d6381803f003e22b40978035007900ee01e801f0c36001c01d403f807a00843818031003e07146ef86311b1e209201ec025008200f401086f30062007c01f80451bd618c4436861b0a3a2fac3fa4045805a0204042827f10460814453403f8de600fa020c6f3003e08e40fe8025007f011c0108703003e36443f9403d8042007c6f5856910d900e600f8005009900860128021077100d6018802d074e05dc1df40218e0600f401081fd064a0c42010c03d0072007c3798081010a08e4006803500920f8c01087fa806b0da4018807f095a05843698127024230cc7748034807b00e400f86f30102021401e8239007e0f8c022403d87e61bcc0fe80410a7e00f2020c7030616181c3b08530807b011c402403b905a135c3ed403980621c0c016801f00660d9c2ca87911b2a0e9c03f803902ee18f400681fd17720c2c30382ef0c063c0c5d1816506ee089c79c86490b3e19146cd88a8807300b43ce871b0e0600c401c81fd05ce0bbc308830d01260c9201cc0310e0600cc0248707003d00ce0fd81fd06160bbc01e87f880630fec00f80310f2a1dd2018c01f005a0e9c00b803110da18ac04380850af2141c4af4031810e02142888578805b007c31a802d0f261dcc018803b00820094693803306c6323c43484dd016a1fc2019c7730de6007c0408085014e3bac01983e30071013641888ad103d012e41580a68093221426a88688083007c453804f148500ee01287930ee61c0c01d8597003e208c02488388077092c4158823116200ec0fe8087010a1f541854031805a00c400f80a7008200fa024c2211159010600f83af0081011e04080850501010602080458ff6136440040418f261bcc0428081050207f400f80a7047200fe43484d9111900ee11c801e8063007c3c98773005a00c4775803b0e42009401c403b805a1e4c3b080310ee63bac019803b003e092c51a80b10e0d00ee17a827d03fa3c74297886d0a0e3cba019c01f009e201a018c793006200cc125889904960b6a01bc21d00ed00ce00f80850f66159c43640318ee6092c452803305d21cd4454402d805a00c43fb801f010202143908849007e1e4c3798044806300c401b4033803e021c04286db1bbd00c601d8033109a007c0438085007e1e4c3c887731b2a010442785771096079c1bb867b0e2a00c2020c03f0f261dcc1ba803b0066213400f82fd038a212c1e28eeb10da310c424403b805a209c00f8081010a01043fb803b109201bc37a804584420a02020c01f002e04bc41f817709aa2102019c01f008215ac424800500121fdc01987df00fe07c2020c84b007e1e4c3b98eeb0ad6212201fc635003d00ee04080850ded00de3ef803389ba20fa018c14f10d900be0b086d306d208ec0ad8ef0805b00944054027813a027c0bb815902ba09a40148045005e01ec107402189aa1ff200fc89f09b221e2002c529014e001400f8009014e04bc01089b50c3618c43c98703004a005426a86b913ae0454007402189b2007e004812f003e273c01084df1de61fb2010c12f0012029c00f89b1139e186c31887911b2a26f42be89d509a630344e6401f814e14a4002401b85ee0492004c02500360024168401b84e2006c053833d003d006e00d801f97d2121200dc271016a009400f86d30035007e13880b50012008c1b4801f024e0484619808d02a6362476783a50bc6340c162858e803f009425680af00372fa4620400f815e12b2004c721001e009431a87990f3a19dc38d8485001233ec64286548013002401285d2801318d40538721004a006c32a83b50b3e00243c987990ec21dcc33b85ed003e35540108b95104229bc49d402183fa029c1da80250b3e1c843c987610ee6006c32a87990cee17b400f85d5058e0e547b78661001a1a4455c885f0085007e51a8c9b017d006e0538721076a167c0128e7b146a18d43c9877300230184646400f804a1c8400a40098e42136c0694005800a001c0ec4005800602e4002800700060152002c009001e001c008895b17a63124002800304e2006c233849f094203cc16185691c21006e00d8d148023003c6248009000e001400182711a26007c68a84410022006e0108d111cc6006a010cd1501b202040108d0f0d963b2c34586a1096e12bc129878b1952345c6848d0d00c612fa010c3e5173d007e1b38040803712ac6874011825e2bc2004c00f000e000c13881d9017201546398c49007e002468880111a26116c1ef801b097a3dc400f8d151bea22ba00fc0d9088201a404b401b800e1532008c003000e01540ec80b9001e00246888c490022006c0188c2b1cee343c01b8d148037000c0038005002212b47d58b99019a032c1d14011817207643e484ad1d6e14f45528d3100a2003403c4009800e0764002800304e212dc25a84af001220dc6d28e110a3a12b42678111055d00266548d17034631cc07d8c490102344c22e800908d2034407c878b01e634246868b690546383a004cd131952345c0d18c7301f6018c624803f0012345406c89a508820a7404b868f0d5e031409d80111d223222008c38106f22b1a004cc3b18e6345468b8c4919ca0024689400f800e39e4002800306ce003c08a80530146) (ReplayFast.packedGroup 6 0x12b431a8127049e1e4c20787031bb212d40248051188100760318000803708e400040178ad600060028000802b27443908a3280030004012801514ce286c02b861b05e22b3c00e8de6802b259c00b8057002a001c4f08c0d0035005e0008057004a005c4b489090712007608a84ad015e006a00bc61b0c66015c00a8023190a1e6433b801716562ad45b340178f3a1c6c26c8c55167500560008021002a22ac02b8017003a2daa00ac021000200941be802705e2007c3e283891ece1e443ce81430e160052013c05904da1f12010c001002e2a4c4a28a9310660076017801a802b0e24178861b065e1c6c3e289f706fa102c51c85cb08ca0a940cc80e10c8600ea000c0a714e2000400a8389014e259a00ac34b002a0454256801d06de271a00fcddf1ba5007600680c7023100560268043014e2f1408180a700ce008c053821f003a00545958b391826167c2d38cc7166d005600e8ddf0f3219dc1968f790b3e13645b28cc716c50006053834b002a29542998000802b0d2c0538d27002a007c26d80b51271007e667885a8037134c00cc0190ad629c401a885d004e186401286310f261d847728a2d004e006c01a885d0c3218c43c987611dca017c00c801f0cbe1c844e6401b803215ac0108b5100322174032801b0ad60084565896d151d008642e80050037008417e885d0c6a1e446ca87930ee6017c1ba801b0aca009e2f785690031006e00d802180422174004806880432fcc00c401b8042006c01280190056017a010c3af10b9006e1bf8b228033017c003806110ba0094016801900660064444805f0402217400c802d000a2d7a00cc06510ba00fc00c802100361c8401489bf0062009c33d87b90b3e331c566402780ca210c31f885d06ee009a018c05f00ca217400c801b0e4200a44df8843040100a642e801900361c840108ddf0f2236543ce805b005226cc005807d13b500a601f805f06ea165414c820110ba008402f8375007e165414c86170c7e0194014825d004d006e42e80211bbe1e446ca802500ca285c0188039140a27dc3d2859f003500e60108031004a2054100805e806301940128a1710ba377c3ce871b0f3219dc4d582cd0382172c520807d14090086010885d00321c8402f801f00ba01a200cc02d0032007c0128a3f00ca2b2c2b7885d00be01744ec803100722a3a00cc02d110e217402f8ddf0f221e746ca804504020062022c85d1bbe1e7438d87990cee019456589d9059a07042e58b5d00fa2a3a01fc1fd10ba00b40328425007e1c1c565403f90ba00b402f87eb0e0e221c5478635007e1e4c37a87170e060c2c17783690402276413d8f29184d00b6012806510ba00b450b806d03fa01043f58a62805b217411c885d005a18d43c9870300be0ebc0128a451aae07f4188811506d22d842568373076d00b6022885d0a2e0ebc035806d03fa01bc01689b30c6a189c3c988770c2500b642e82cd005901be03681fd10ba011400f86170142217428b83af17d626ca036c23910b901ae1d78025135618d43c987990de619dc110809a808b21741d780250c3608e40fe804501421fac4d5404590ba0f44522401b998e290200cc05f06ea2a3c0328acb10ba011400f801b0f4a006451f40699922275a032c85d00d601940348003014d0196032885d00c2013c5ae8043003e377c3cc867716a201b45af873709fa3062036c061199e017a035c85d0992029c034ca7100cb109442e806504960f440f4406590ba017c031c3af0169018605a805e807300d431a879d0e361e6433b83211b1a31a41538c27185a116424982b1032e0e2c43f803880bf3b3472c4057864204ba013c01704d216541b3835d147a009c00640238046256c02ac0070169008e7a1805702662c0401180250012380438381fd00aa199400680bd1d2d01560278b008047015c7a1805500ae3d0c02f80231e86009458088c30e0e07f4431816280473d0c02b805f160204cc0278e97004607c2015c375005607c202fc0091601015e020805680b71e9400c40579e86009453580570f261c0c11c81fd115a380202bcf431b2629aa02ac0051601014e1818ee880a31b4c6198612808b017400b8043808a0ebc0288661072635cc544865700a602d41d0834f03a6010a029c04500a219841c9865715120d8c1b2885106b62d3a028c04506ca00940288239022a07f407540518c4601141b28661022612b42a08d9d0a99011602280a706ca29c2022c6350f3219dc1da859f00a20e541b783650cc21f3c1a483cf171e0f3402282c70bda134c444405180a200341268aaa80a301442b682eb1d190146126800c809b029c3f240198f7a15f4232837d05e21c6c38481f507560eb44568dcd01c2066400c403d8e6e06940398c1905460b3c22b80390709002e2d38509064218d4005873700e62e5433d879906be1dac33b86e10d46306422a80e5007901261778d52808f185c16680a1182e28d201cc3d3007101164018009111d010628b8bea807f1c147a74019803217ea01ec0190cdd00ee00c869a8073006434f403595ea2b9a019ca4513be1c845af40318032186c166872111061fac33a83890c622e2c63c81ff05620dec08a87930f3a1164379871b054e06ec071869f1c92098413f809102e237844bd402d814206741184021804a030c516401f8b6a2d6a00cc01f0032))) (q (q (ReplayFast.packedGroup 4 0xcf400040098022254c3ee80088023377c3cc867703820b3460b8994801318d43cc8677064200f43dc4005800a0024005c003025d002600380058012012c0024009800a029c264800b000a029c31a8793002a002402189ff0ee61b7400840158012001400580a7049627e2005c009000a029c021852900360054264800a802b00140218009014e18d43cc86770036005c00a85eb099227ca00bc0050086002405386350f261d841d385290a8a3c7400b800a802b002400280a7002a13244f14015804a0014053848b0992005200dc04f0009002600280a70c6a1e4c0218bc30012006c012824b146a168c2d084c914b5006e31a87931786035a004c6350f262f0c06b8005004a029c31a87990cee17b42f580e50f262f0c3b98761074e092c51a8cbb017d001600280090036007411f80050012006c247800f85fa003a00ec2fd09b2134c26d80191246003e0078121024e18b4113401b816a18d43c98761001a3ccc4bf40178c6a1e6433b87b31c7e3c140f280e51c29002e4f889f913da002c4fd4001803600040fe8025134d0006000801b0a7e005c000801d003e127c02185930a2e355c00d8023095a09340938121049e103c25b84af1bb212d40f680511bba02946d2831e803f000400e85171aae006c0fe8017004a008c05c849f0a7e) (ReplayFast.packedGroup 3 0x5c00082fd001e00341118003175a0e7c31386130a2e224c16c80128007003c4c3801700020bf400186350036310c005800f0f3219dc00880091336267c78b89588023007400b400b801618d400d800f001a07f43c9870309ba0c443ce871b0006136c55d81731661002e007800d03fa005c00584dd0021006e00b801b003b0104000401b802e002c0078025001a07f410985131ee2006c03a84b919b5006e0078484802f001400ac00f0fc9002e005800f80aa003c000800517d6145c538400f8002000c00740118006009432a8a151352011c51d4003800600041a480370151000e0088007025e000c008c0050fca)) (q (ReplayFast.packedGroup 1 0x2d4000885f06d2001411d8369000a0024029860b18a1002600484d1003100262188018800b058400c4001897a000442e400388fe000600280150ad6) (ReplayFast.packedGroup 0 0x3000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25436 : (runProg 6 (evenMask 217) (s25436,get4 s25436 0) p25436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h84 h93 h102 h106 h107 h108 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u100 := (R u108 (R u107 (R u106 Z2270 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2271 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2272 106) 107) 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s25436 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4227 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z873,(R Z5315 u100 100),Z873,Z873⟩,⟨(R u106 Z1746 106),Z6817,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4624 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5458 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2033,Z7102,Z2033,Z2033⟩,Z3352⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4857 u76 76) u102 102) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R (R Z5687 u100 100) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2463,(R Z7413 u28 28),Z2463,Z2463⟩,Z3563⟩,⟨⟨Z686,(R Z5036 u112 112),Z686,Z686⟩,⟨Z1571,Z5863,Z1571,Z1571⟩,⟨Z2758,Z7818,Z2758,Z2758⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4296,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R (R Z5356 u100 100) u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1831,Z6853,Z1831,Z1831⟩,(R u57 Z3033 57)⟩,⟨⟨Z294,(R Z4670 u112 112),Z294,Z294⟩,⟨(R u7 Z1135 7),Z5498,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z7182,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,Z3390⟩,⟨⟨(R u106 Z473 106),(R Z4925 u100 100),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1341,(R Z5727 u102 102),Z1341,Z1341⟩,⟨(R u121 Z2548 121),Z7469,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3633⟩,⟨⟨(R u7 Z722 7),(R Z5054 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1594 93),Z6737,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2826,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4439,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5392,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1928,Z6910,Z1928,Z1928⟩,Z3231⟩,⟨⟨(R u71 Z326 71),(R Z4745 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5604 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 Z2300 46),(R Z7238 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3446⟩,⟨⟨(R Z540 u76 76),Z4958,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1392,(R Z5743 u102 102),Z1392,Z1392⟩,⟨Z2605,Z7598,Z2605,Z2605⟩,Z3689⟩,⟨⟨Z771,(R (R Z5247 u100 100) u102 102),Z771,Z771⟩,⟨Z1646,Z6759,Z1646,Z1646⟩,Z2853,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4525 u102 102) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5432 u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1995 7),(R Z6996 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z342 7),(R (R Z4831 u76 76) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1220 84),(R Z5645 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2404,Z7293,Z2404,Z2404⟩,Z3501⟩,⟨⟨(R u93 Z635 93),(R Z4998 u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5834,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2659,(R Z7735 u28 28),Z2659,Z2659⟩,Z3776⟩,⟨⟨Z811,(R Z5292 u112 112),Z811,Z811⟩,⟨(R u1 Z1674 1),Z6785,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2875,(R Z4075 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4255,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),Z5321,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1768,Z6832,Z1768,Z1768⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4640,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R (R Z5462 u102 102) u124 124),Z1112,Z1112⟩,⟨Z2042,(R Z7128 u28 28),Z2042,Z2042⟩,Z3359⟩,⟨⟨(R u65 Z418 65),(R (R Z4883 u76 76) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,(R (R Z5692 u100 100) u112 112),Z1296,Z1296⟩,⟨(R u57 Z2509 57),(R Z7434 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3570⟩,⟨⟨(R Z701 u110 110),(R (R Z5040 u112 112) u124 124),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1578,(R Z5869 u124 124),Z1578,Z1578⟩,⟨(R Z2767 u125 125),Z7834,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4321 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R (R Z5361 u100 100) u124 124),Z909,Z909⟩,⟨Z1879,Z6860,Z1879,Z1879⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u7 Z304 7),Z4691,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z5506 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2105 u42 42) u43 43),(R Z7192 u28 28),(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,Z3418⟩,⟨⟨(R u106 Z485 106),Z4931,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1361,(R Z5731 u102 102),Z1361,Z1361⟩,⟨Z2560,Z7541,Z2560,Z2560⟩,Z3644⟩,⟨⟨(R u71 Z736 71),(R Z5197 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1614,Z6741,Z1614,Z1614⟩,Z2831,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4447,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1008 84),(R Z5397 u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z1935 46),(R Z6936 u28 28),(R u46 Z1935 46),(R u46 Z1935 46)⟩,Z3242⟩,⟨⟨(R u71 Z330 71),(R (R Z4749 u76 76) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1184,(R Z5625 u112 112),Z1184,Z1184⟩,⟨(R Z2321 u61 61),Z7247,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3469⟩,⟨⟨Z557,(R Z4979 u100 100),Z557,Z557⟩,⟨(R u84 Z1425 84),(R (R Z5748 u102 102) u124 124),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2632,(R Z7644 u28 28),Z2632,Z2632⟩,Z3694⟩,⟨⟨Z777,(R (R Z5256 u100 100) u124 124),Z777,Z777⟩,⟨Z1652,Z6766,Z1652,Z1652⟩,Z2859,(R (R Z4021 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4531 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5441 u124 124),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2010 71),Z7046,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3318⟩,⟨⟨(R u71 Z362 71),(R Z4837 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,(R (R (R Z5656 u100 100) u102 102) u112 112),Z1224,Z1224⟩,⟨(R Z2423 u43 43),Z7306,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3517⟩,⟨⟨Z652,(R Z5004 u102 102),Z652,Z652⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5841 u112 112) u124 124),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7742 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3783⟩,⟨⟨(R u1 Z827 1),(R (R Z5296 u112 112) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1695 65),Z6792,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2888,(R Z4093 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4272 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),Z5326,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1790 u43 43),(R Z6840 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2962 121)⟩,⟨⟨Z247,(R Z4654 u112 112),Z247,Z247⟩,⟨Z1123,Z5484,Z1123,Z1123⟩,⟨Z2048,Z7140,Z2048,Z2048⟩,Z3376⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4887 u76 76) u112 112) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5697 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2518 57),(R Z7446 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3611⟩,⟨⟨Z705,Z5044,Z705,Z705⟩,⟨(R u93 Z1582 93),Z6716,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u126 Z2800 126),Z3858⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4347,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R Z5367 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1914,Z6868,Z1914,Z1914⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z317 7),Z4711,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5593 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7204,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3427⟩,⟨⟨Z496,(R Z4940 u100 100),Z496,Z496⟩,⟨Z1372,(R (R Z5735 u102 102) u112 112),Z1372,Z1372⟩,⟨(R (R Z2584 u52 52) u58 58),Z7581,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3651⟩,⟨⟨(R u71 Z745 71),(R Z5211 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1633,Z6748,Z1633,Z1633⟩,Z2836,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4470 u100 100) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5401 u112 112) u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1977,Z6964,Z1977,Z1977⟩,Z3256⟩,⟨⟨Z334,(R Z4778 u76 76),Z334,Z334⟩,⟨Z1202,(R Z5634 u112 112),Z1202,Z1202⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z7251 u28 28),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3475⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4985,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u93 Z1484 93),(R Z5817 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u116 Z2640 116),(R Z7689 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3750⟩,⟨⟨Z787,(R Z5263 u102 102),Z787,Z787⟩,⟨Z1656,Z6773,Z1656,Z1656⟩,Z2864,(R Z4026 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4539 u102 102),Z141,Z141⟩,⟨Z1076,(R Z5448 u100 100),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z7061,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3326⟩,⟨⟨(R u71 Z366 71),(R (R Z4846 u76 76) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5661 u100 100) u102 102) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2439 107),Z7346,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3527⟩,⟨⟨Z663,(R Z5008 u102 102),Z663,Z663⟩,⟨(R u126 Z1544 126),(R Z5847 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2735,(R Z7751 u28 28),Z2735,Z2735⟩,Z3801⟩,⟨⟨(R u65 Z849 65),Z5303,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1706 u105 105),Z6805,(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u116 Z2905 116),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4286 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),(R Z5345 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1814 u100 100),(R Z6847 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z3020 57)⟩,⟨⟨Z271,(R Z4659 u112 112),Z271,Z271⟩,⟨Z1127,(R Z5491 u112 112),Z1127,Z1127⟩,⟨Z2053,Z7153,Z2053,Z2053⟩,Z3384⟩,⟨⟨Z452,(R Z4897 u76 76),Z452,Z452⟩,⟨(R Z1336 u122 122),(R Z5704 u100 100),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2541 121),(R Z7452 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3617⟩,⟨⟨(R u7 Z714 7),(R Z5049 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1589,Z6732,Z1589,Z1589⟩,(R u126 Z2813 126),Z3862⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4359,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),(R (R Z5371 u102 102) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1922 u102 102),Z6882,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z321 71),(R Z4735 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5600 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7217 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3437⟩,⟨⟨(R Z518 u43 43),Z4946,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1388,(R Z5739 u102 102),Z1388,Z1388⟩,⟨Z2596,(R Z7591 u28 28),Z2596,Z2596⟩,Z3663⟩,⟨⟨(R u71 Z751 71),Z5221,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1640,Z6753,Z1640,Z1640⟩,Z2848,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4501 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z5409,Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z6992 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z338 7),(R Z4793 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1209 84),Z5639,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7265,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3493⟩,⟨⟨(R u93 Z628 93),Z4990,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5821 u112 112) u124 124),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u116 Z2645 116),Z7705,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3760⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z5286,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u1 Z1663 1),Z6780,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2869,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4547 u102 102) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1088,(R (R Z5452 u100 100) u124 124),Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z7088,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3337⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4852 u76 76) u102 102) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),(R Z5682 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2446 107),(R Z7356 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3545⟩,⟨⟨Z679,(R Z5029 u112 112),Z679,Z679⟩,⟨Z1558,(R (R Z5852 u112 112) u124 124),Z1558,Z1558⟩,⟨(R (R Z2744 u54 54) u61 61),Z7769,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3818⟩,⟨⟨(R u65 Z856 65),Z5307,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,Z6811,Z1724,Z1724⟩,(R u116 Z2921 116),(R Z4210 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4228 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z881,(R Z5316 u102 102),Z881,Z881⟩,⟨(R u106 Z1758 106),Z6822,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4625,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R Z5459 u102 102),Z1105,Z1105⟩,⟨Z2035,(R Z7118 u28 28),Z2035,Z2035⟩,Z3353⟩,⟨⟨(R u1 Z401 1),(R (R Z4876 u76 76) u112 112),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5689 u100 100) u112 112),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u46 Z2469 46),Z7416,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3564⟩,⟨⟨Z689,(R Z5037 u112 112),Z689,Z689⟩,⟨Z1572,(R Z5864 u124 124),Z1572,Z1572⟩,⟨Z2761,Z7820,Z2761,Z2761⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4303,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z906 84),(R Z5358 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6856,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z295 u102 102),(R Z4672 u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1137 7),(R Z5501 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2079 u100 100) u102 102),Z7183,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3413⟩,⟨⟨(R u106 Z476 106),(R Z4926 u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1353,(R Z5728 u102 102),Z1353,Z1353⟩,⟨(R u121 Z2550 121),(R Z7491 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3635⟩,⟨⟨(R u7 Z723 7),Z5055,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1595 93),(R Z6738 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2827,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4440,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1001 84),Z5393,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u46 Z1929 46),Z6912,(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z4746 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R Z5605 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u46 Z2304 46),Z7240,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3447⟩,⟨⟨Z547,(R Z4959 u112 112),Z547,Z547⟩,⟨Z1393,(R (R Z5745 u102 102) u124 124),Z1393,Z1393⟩,⟨(R Z2611 u122 122),Z7605,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3690⟩,⟨⟨Z772,(R Z5250 u100 100),Z772,Z772⟩,⟨Z1649,Z6761,Z1649,Z1649⟩,Z2854,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4526 u102 102) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1051 93),Z5435,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1996 7),Z7011,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z343 7),(R Z4832 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1221 84),Z5646,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2409,Z7294,Z2409,Z2409⟩,Z3503⟩,⟨⟨(R u93 Z641 93),(R Z4999 u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5838 u112 112),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2665,(R Z7736 u28 28),Z2665,Z2665⟩,Z3778⟩,⟨⟨(R u1 Z814 1),(R Z5293 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1675 1),Z6786,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2876,(R Z4077 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4263,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),Z5322,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1771,Z6834,Z1771,Z1771⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4650 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1115,(R Z5463 u102 102),Z1115,Z1115⟩,⟨Z2044,(R Z7130 u28 28),Z2044,Z2044⟩,Z3372⟩,⟨⟨(R u65 Z421 65),(R (R Z4884 u76 76) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5693 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2512 57),Z7437,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3572⟩,⟨⟨(R Z702 u110 110),(R Z5041 u112 112),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1579 u29 29),(R Z5871 u124 124),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R Z2769 u125 125),Z3833⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4323 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,(R Z5362 u100 100),Z915,Z915⟩,⟨Z1893,Z6862,Z1893,Z1893⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z309 7),Z4692,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R (R Z5587 u100 100) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7195,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3422⟩,⟨⟨(R u106 Z486 106),Z4932,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1363 u28 28),(R (R Z5732 u102 102) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2570,Z7547,Z2570,Z2570⟩,Z3645⟩,⟨⟨(R u71 Z739 71),Z5200,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6743,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2832,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4455,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5398 u112 112),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1937,Z6939,Z1937,Z1937⟩,Z3246⟩,⟨⟨(R u71 Z331 71),(R Z4750 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1191,Z5626,Z1191,Z1191⟩,⟨Z2336,(R Z7248 u28 28),Z2336,Z2336⟩,Z3470⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4980 u102 102),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1431 84),(R Z5749 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2633,(R Z7645 u28 28),Z2633,Z2633⟩,Z3696⟩,⟨⟨Z780,(R Z5257 u100 100),Z780,Z780⟩,⟨Z1653,(R Z6769 u28 28),Z1653,Z1653⟩,Z2860,(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4532 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1064 93),(R (R Z5443 u100 100) u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2012 71),Z7048,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3319⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),(R (R Z5657 u100 100) u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2425,Z7321,Z2425,Z2425⟩,Z3519⟩,⟨⟨Z653,(R (R Z5005 u102 102) u112 112),Z653,Z653⟩,⟨(R u126 Z1539 126),(R Z5842 u112 112),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7743 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3784⟩,⟨⟨(R u65 Z843 65),(R Z5297 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z6796 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4094 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4283,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R Z5340 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1791 u43 43),(R Z6841 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z268,(R Z4655 u112 112),Z268,Z268⟩,⟨Z1124,(R Z5488 u112 112),Z1124,Z1124⟩,⟨Z2049,Z7145,Z2049,Z2049⟩,Z3378⟩,⟨⟨(R Z436 u105 105),(R (R Z4888 u76 76) u112 112),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1317,(R Z5698 u100 100),Z1317,Z1317⟩,⟨(R u57 Z2521 57),(R Z7447 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3613⟩,⟨⟨(R u7 Z707 7),Z5046,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1583 93),Z6724,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u126 Z2803 126),Z3859⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4348,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u20 20),(R Z5368 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1919 u102 102),Z6869,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4722 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5594 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7208,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3428⟩,⟨⟨Z499,(R Z4941 u102 102),Z499,Z499⟩,⟨Z1373,(R (R (R Z5736 u102 102) u112 112) u124 124),Z1373,Z1373⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7588 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3656⟩,⟨⟨(R u71 Z746 71),Z5214,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1634,Z6749,Z1634,Z1634⟩,Z2838,Z3899⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4472 u100 100) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5402 u112 112),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1981 7),Z6965,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3257⟩,⟨⟨(R u7 Z335 7),(R (R Z4782 u76 76) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),(R (R Z5636 u112 112) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7252 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3488⟩,⟨⟨Z599,Z4986,Z599,Z599⟩,⟨(R u93 Z1485 93),(R Z5818 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u116 Z2642 116),(R Z7690 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3753⟩,⟨⟨Z798,(R (R Z5266 u102 102) u124 124),Z798,Z798⟩,⟨Z1657,Z6774,Z1657,Z1657⟩,Z2865,(R Z4030 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4540 u102 102),Z159,Z159⟩,⟨Z1077,(R Z5449 u100 100),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z7072 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3328⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1245 57),(R (R Z5662 u100 100) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2440 107),Z7352,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3528⟩,⟨⟨(R u46 Z665 46),(R Z5009 u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u126 Z1545 126),(R (R Z5848 u112 112) u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7753 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3803⟩,⟨⟨(R u65 Z851 65),Z5304,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z6807,Z1712,Z1712⟩,(R u116 Z2909 116),Z4191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4287 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),Z5346,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1819,Z6848,Z1819,Z1819⟩,(R u57 Z3022 57)⟩,⟨⟨Z272,(R Z4662 u112 112),Z272,Z272⟩,⟨Z1128,(R (R Z5492 u112 112) u124 124),Z1128,Z1128⟩,⟨Z2054,Z7166,Z2054,Z2054⟩,Z3385⟩,⟨⟨Z461,(R Z4900 u76 76),Z461,Z461⟩,⟨(R Z1337 u122 122),(R (R Z5707 u100 100) u124 124),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2542 121),Z7454,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3619⟩,⟨⟨(R u7 Z716 7),Z5050,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1590 93),Z6733,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u126 Z2816 126),Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4362 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z948 84),(R Z5372 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1923,(R Z6891 u28 28),Z1923,Z1923⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z322 71),(R Z4736 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z5601 u102 102) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z7220,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3441⟩,⟨⟨(R Z519 u43 43),Z4947,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1389,(R Z5740 u102 102),Z1389,Z1389⟩,⟨(R u116 Z2598 116),(R Z7592 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3665⟩,⟨⟨Z758,(R Z5235 u100 100),Z758,Z758⟩,⟨Z1641,(R Z6754 u28 28),Z1641,Z1641⟩,Z2849,Z3951⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4503 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1030,Z5411,Z1030,Z1030⟩,⟨(R u7 Z1990 7),(R Z6993 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z339 7),(R (R Z4802 u76 76) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,Z5640,Z1210,Z1210⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7267,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3495⟩,⟨⟨Z629,(R (R Z4991 u100 100) u102 102),Z629,Z629⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5822 u112 112),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u116 Z2647 116),Z7707,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3762⟩,⟨⟨(R Z808 u112 112),Z5287,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u1 Z1666 1),Z6782,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2872,Z4063⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4548 u102 102) u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5453 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2024,Z7090,Z2024,Z2024⟩,Z3339⟩,⟨⟨(R u1 Z389 1),(R (R Z4853 u76 76) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5683 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2451 u112 112),Z7370,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3546⟩,⟨⟨Z680,Z5030,Z680,Z680⟩,⟨Z1559,Z5856,Z1559,Z1559⟩,⟨Z2746,Z7771,Z2746,Z2746⟩,Z3823⟩,⟨⟨Z859,Z5309,Z859,Z859⟩,⟨Z1728,Z6812,Z1728,Z1728⟩,(R u116 Z2922 116),(R Z4211 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4231,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,Z5319,Z882,Z882⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6829 u28 28),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4627,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5460 u102 102),Z1108,Z1108⟩,⟨Z2036,Z7121,Z2036,Z2036⟩,Z3355⟩,⟨⟨(R u1 Z402 1),(R Z4878 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5690 u100 100) u112 112),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7424 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3566⟩,⟨⟨Z690,(R Z5038 u112 112),Z690,Z690⟩,⟨(R Z1574 u29 29),(R Z5866 u124 124),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2764,Z7824,Z2764,Z2764⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4311,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R Z5359 u100 100),Z907,Z907⟩,⟨(R (R Z1844 u44 44) u52 52),Z6857,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R Z296 u102 102),Z4679,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1139 7),Z5502,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2081 u100 100) u112 112),Z7187,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3415⟩,⟨⟨Z483,Z4929,Z483,Z483⟩,⟨Z1355,(R Z5729 u102 102),Z1355,Z1355⟩,⟨(R u121 Z2551 121),(R Z7526 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3641⟩,⟨⟨(R u7 Z725 7),(R Z5056 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1604,Z6739,Z1604,Z1604⟩,Z2828,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4442 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5394,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1931,(R Z6922 u28 28),Z1931,Z1931⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z4747 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R (R Z5606 u102 102) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,Z7241,Z2310,Z2310⟩,Z3449⟩,⟨⟨Z548,Z4960,Z548,Z548⟩,⟨Z1421,(R Z5746 u102 102),Z1421,Z1421⟩,⟨Z2613,Z7607,Z2613,Z2613⟩,Z3691⟩,⟨⟨Z774,(R (R Z5251 u100 100) u112 112),Z774,Z774⟩,⟨Z1650,Z6763,Z1650,Z1650⟩,Z2855,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4527 u102 102) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1054 93),(R Z5436 u112 112),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1997 7),Z7017,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨(R u7 Z344 7),(R Z4834 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,(R Z5650 u124 124),Z1222,Z1222⟩,⟨Z2411,(R Z7297 u28 28),Z2411,Z2411⟩,Z3505⟩,⟨⟨(R u93 Z644 93),(R (R Z5000 u100 100) u124 124),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5839 u112 112),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u116 Z2693 116),(R Z7740 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3780⟩,⟨⟨(R u1 Z817 1),(R Z5294 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),Z6787,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2877,(R Z4078 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4269 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z888 u20 20),Z5324,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1787 u43 43),Z6838,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4651 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R Z5481 u112 112),Z1118,Z1118⟩,⟨Z2046,(R Z7132 u28 28),Z2046,Z2046⟩,Z3373⟩,⟨⟨(R u65 Z424 65),(R (R Z4885 u76 76) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5694 u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2515 57),(R Z7444 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3579⟩,⟨⟨(R Z703 u110 110),Z5042,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u93 Z1580 93),(R Z5872 u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2770 u125 125),Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4339,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z5365 u102 102),Z917,Z917⟩,⟨Z1894,Z6863,Z1894,Z1894⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z310 7),Z4698,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1146 7),(R Z5590 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z7197,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,Z3424⟩,⟨⟨(R Z487 u76 76),Z4933,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1364 u28 28),(R (R Z5733 u102 102) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7568 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3647⟩,⟨⟨(R u71 Z740 71),(R Z5201 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6745,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2833,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4459,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5399 u112 112),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u46 Z1939 46),Z6958,(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z3247⟩,⟨⟨(R u71 Z332 71),(R Z4771 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,Z5627,Z1197,Z1197⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z7249 u28 28),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3471⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4983,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R Z5750 u102 102) u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R Z2634 u52 52),Z7668,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3703⟩,⟨⟨Z782,(R Z5260 u102 102),Z782,Z782⟩,⟨Z1654,Z6771,Z1654,Z1654⟩,Z2862,(R (R Z4023 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4535 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1067 93),(R Z5446 u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2013 71),Z7050,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3321⟩,⟨⟨(R u71 Z364 71),(R (R Z4841 u76 76) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1232,(R (R Z5659 u100 100) u102 102),Z1232,Z1232⟩,⟨(R Z2426 u43 43),(R Z7322 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3521⟩,⟨⟨Z654,(R Z5006 u102 102),Z654,Z654⟩,⟨(R u126 Z1541 126),(R (R Z5845 u112 112) u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u124 124),(R Z7747 u28 28),(R (R u116 (R Z2713 u100 100) 116) u124 124),(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩,Z3786⟩,⟨⟨(R u65 Z845 65),Z5299,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),Z6798,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4095 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4284,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R Z5341 u102 102),Z897,Z897⟩,⟨(R u107 Z1802 107),(R Z6843 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z3018⟩,⟨⟨Z269,(R Z4657 u112 112),Z269,Z269⟩,⟨Z1125,(R Z5489 u112 112),Z1125,Z1125⟩,⟨Z2050,Z7147,Z2050,Z2050⟩,Z3380⟩,⟨⟨Z440,(R Z4894 u76 76),Z440,Z440⟩,⟨Z1322,(R (R Z5700 u100 100) u124 124),Z1322,Z1322⟩,⟨(R u121 Z2535 121),(R Z7448 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3615⟩,⟨⟨(R u7 Z710 7),Z5047,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1586,Z6726,Z1586,Z1586⟩,(R u126 Z2807 126),Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4350,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R Z5369 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1920 u102 102),Z6875,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z319 71),(R Z4730 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5595 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7210,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3430⟩,⟨⟨Z514,Z4944,Z514,Z514⟩,⟨Z1379,(R (R Z5737 u102 102) u112 112),Z1379,Z1379⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7589 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3658⟩,⟨⟨(R u71 Z748 71),(R Z5215 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1638,Z6750,Z1638,Z1638⟩,Z2839,Z3915⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4483 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5405,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1984 7),(R Z6982 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z336 7),(R (R Z4788 u76 76) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1205 u20 20),(R Z5637 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7256 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3489⟩,⟨⟨(R Z620 u29 29),Z4987,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1487 93),(R Z5819 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u116 Z2643 116),(R Z7692 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3756⟩,⟨⟨(R Z805 u76 76),(R Z5267 u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1658,Z6778,Z1658,Z1658⟩,Z2866,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4542 u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1079,(R Z5450 u100 100),Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z7075,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3333⟩,⟨⟨(R u71 Z368 71),(R (R Z4848 u76 76) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1265 121),(R (R Z5680 u100 100) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2441,(R Z7354 u28 28),Z2441,Z2441⟩,Z3530⟩,⟨⟨(R u46 Z667 46),(R (R Z5010 u102 102) u124 124),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 Z1546 126),(R Z5849 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7754 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3805⟩,⟨⟨(R u65 Z853 65),(R Z5305 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1715,(R Z6808 u28 28),Z1715,Z1715⟩,(R u116 Z2910 116),Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4288 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R (R Z5352 u100 100) u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,Z6849,Z1822,Z1822⟩,(R u57 Z3029 57)⟩,⟨⟨Z287,(R (R Z4666 u112 112) u124 124),Z287,Z287⟩,⟨Z1129,(R Z5493 u112 112),Z1129,Z1129⟩,⟨Z2055,Z7175,Z2055,Z2055⟩,Z3386⟩,⟨⟨(R Z462 u42 42),(R (R Z4901 u76 76) u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1339 u122 122),(R (R Z5725 u102 102) u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2544 121),Z7461,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620⟩,⟨⟨(R u7 Z719 7),Z5051,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1591 93),Z6734,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2821 u102 102),Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4423 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),(R Z5390 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1925,Z6894,Z1925,Z1925⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z4740 u76 76) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z5602 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,Z7222,Z2295,Z2295⟩,Z3443⟩,⟨⟨(R u107 Z535 107),(R Z4954 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1390,(R (R Z5741 u102 102) u124 124),Z1390,Z1390⟩,⟨(R u116 Z2599 116),(R Z7594 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3670⟩,⟨⟨Z768,(R Z5236 u102 102),Z768,Z768⟩,⟨Z1642,Z6756,Z1642,Z1642⟩,Z2850,Z3955⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4510 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1044 u29 29),Z5416,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1992 7),(R Z6994 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z340 7),(R (R Z4806 u76 76) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,Z5642,Z1212,Z1212⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7273,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3498⟩,⟨⟨(R u93 Z631 93),(R (R Z4995 u100 100) u112 112),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5823,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2651,Z7713,Z2651,Z2651⟩,Z3763⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5288,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u1 Z1668 1),(R Z6783 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2873,Z4069⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4552 u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1099 u54 54),(R Z5456 u102 102),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2030,(R Z7097 u28 28),Z2030,Z2030⟩,Z3341⟩,⟨⟨(R u1 Z392 1),(R (R Z4855 u76 76) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5684 u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u46 Z2456 46),Z7377,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3547⟩,⟨⟨Z683,Z5032,Z683,Z683⟩,⟨Z1560,Z5859,Z1560,Z1560⟩,⟨Z2748,Z7777,Z2748,Z2748⟩,Z3824⟩,⟨⟨Z864,(R Z5310 u124 124),Z864,Z864⟩,⟨(R Z1734 u42 42),Z6813,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u116 Z2923 116),Z4223⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4239,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,(R Z5320 u112 112),Z884,Z884⟩,⟨Z1765,Z6831,Z1765,Z1765⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4628,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,(R Z5461 u102 102),Z1110,Z1110⟩,⟨Z2041,Z7123,Z2041,Z2041⟩,Z3357⟩,⟨⟨(R u65 Z415 65),(R Z4879 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1288,Z1288⟩,⟨Z2507,Z7427,Z2507,Z2507⟩,Z3568⟩,⟨⟨Z692,(R Z5039 u112 112),Z692,Z692⟩,⟨(R Z1577 u29 29),(R Z5868 u124 124),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2766 u125 125),Z7826,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R Z5360 u100 100),Z908,Z908⟩,⟨Z1871,Z6858,Z1871,Z1871⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z303 7),Z4683,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1141 7),Z5505,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z7189,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,Z3417⟩,⟨⟨(R u106 Z484 106),(R Z4930 u112 112),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1358,(R (R Z5730 u102 102) u124 124),Z1358,Z1358⟩,⟨Z2556,Z7532,Z2556,Z2556⟩,Z3642⟩,⟨⟨(R u71 Z733 71),(R Z5196 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1606,Z6740,Z1606,Z1606⟩,Z2830,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4443 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5395 u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u46 Z1933 46),Z6925,(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z329 71),(R Z4748 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R Z5607 u102 102),Z1182,Z1182⟩,⟨Z2313,Z7243,Z2313,Z2313⟩,Z3452⟩,⟨⟨Z551,(R Z4964 u124 124),Z551,Z551⟩,⟨(R u84 Z1422 84),(R Z5747 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2629,Z7613,Z2629,Z2629⟩,Z3692⟩,⟨⟨Z776,(R Z5252 u100 100),Z776,Z776⟩,⟨Z1651,Z6764,Z1651,Z1651⟩,Z2856,(R (R Z4006 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4528 u102 102) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,Z5437,Z1056,Z1056⟩,⟨(R u71 Z2007 71),(R Z7043 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3317⟩,⟨⟨(R u71 Z361 71),(R (R Z4836 u76 76) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1223,(R (R Z5655 u100 100) u102 102),Z1223,Z1223⟩,⟨Z2417,Z7300,Z2417,Z2417⟩,Z3506⟩,⟨⟨Z647,(R Z5001 u100 100),Z647,Z647⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5840 u112 112),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7741 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3782⟩,⟨⟨(R u1 Z823 1),(R Z5295 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z6788,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2878,(R Z4079 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4271 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),(R Z5325 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1788,(R Z6839 u28 28),Z1788,Z1788⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4652 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,Z5482,Z1121,Z1121⟩,⟨Z2047,Z7138,Z2047,Z2047⟩,Z3375⟩,⟨⟨(R u65 Z427 65),(R (R Z4886 u76 76) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5695 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2516 57),(R Z7445 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3610⟩,⟨⟨(R Z704 u110 110),Z5043,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u93 Z1581 93),Z6714,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2771 u125 125),Z3854⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4342 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R (R Z5366 u102 102) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1908,Z6864,Z1908,Z1908⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z314 7),(R Z4702 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5592 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7201,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3425⟩,⟨⟨Z493,Z4939,Z493,Z493⟩,⟨(R Z1365 u28 28),(R (R Z5734 u102 102) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7578 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3649⟩,⟨⟨(R u71 Z742 71),(R Z5210 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6747,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2834,Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4467,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5400 u112 112),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1947 u54 54),(R Z6961 u28 28),(R Z1947 u54 54),(R Z1947 u54 54)⟩,Z3255⟩,⟨⟨(R u71 Z333 71),(R (R Z4777 u76 76) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1198,(R Z5632 u112 112),Z1198,Z1198⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z7250 u28 28),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3472⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4984 u112 112),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u93 Z1481 93),(R (R Z5752 u102 102) u124 124),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2635 u52 52),(R Z7688 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3735⟩,⟨⟨Z783,(R (R Z5261 u102 102) u112 112),Z783,Z783⟩,⟨Z1655,Z6772,Z1655,Z1655⟩,Z2863,(R (R Z4024 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4537 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,(R (R Z5447 u100 100) u112 112),Z1072,Z1072⟩,⟨(R u71 Z2016 71),(R Z7058 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3323⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R (R Z5660 u100 100) u102 102),Z1235,Z1235⟩,⟨(R u107 Z2438 107),Z7331,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3524⟩,⟨⟨Z657,(R Z5007 u102 102),Z657,Z657⟩,⟨(R u126 Z1542 126),(R Z5846 u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2719,(R Z7749 u28 28),Z2719,Z2719⟩,Z3789⟩,⟨⟨(R u65 Z847 65),Z5302,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z6801,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4096 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4285 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,Z5344,Z899,Z899⟩,⟨(R u107 Z1805 107),(R Z6845 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z3019 57)⟩,⟨⟨Z270,(R Z4658 u112 112),Z270,Z270⟩,⟨Z1126,(R Z5490 u112 112),Z1126,Z1126⟩,⟨Z2052,Z7152,Z2052,Z2052⟩,Z3382⟩,⟨⟨Z446,(R (R Z4896 u76 76) u124 124),Z446,Z446⟩,⟨Z1326,(R (R Z5703 u100 100) u124 124),Z1326,Z1326⟩,⟨(R u121 Z2538 121),(R Z7450 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3616⟩,⟨⟨(R u7 Z713 7),Z5048,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1588,Z6731,Z1588,Z1588⟩,(R u126 Z2809 126),Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4358,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z944 84),(R Z5370 u102 102),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1921 u102 102),Z6877,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z320 71),(R Z4734 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R Z5596 u100 100) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7216,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3434⟩,⟨⟨(R Z515 u43 43),(R Z4945 u112 112),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1386,(R Z5738 u102 102),Z1386,Z1386⟩,⟨(R u116 Z2589 116),(R Z7590 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3661⟩,⟨⟨(R u71 Z749 71),(R Z5220 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1639,Z6751,Z1639,Z1639⟩,Z2843,(R Z3931 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4486 u100 100) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),Z5407,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1986 7),Z6985,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z337 7),(R (R Z4792 u76 76) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u20 20),Z5638,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7258,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3491⟩,⟨⟨Z621,(R Z4989 u124 124),Z621,Z621⟩,⟨(R u93 Z1490 93),(R Z5820 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u116 Z2644 116),Z7698,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3757⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5285 u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1659,Z6779,Z1659,Z1659⟩,Z2868,(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨Z163,(R (R Z4546 u102 102) u124 124),Z163,Z163⟩,⟨Z1082,(R Z5451 u100 100),Z1082,Z1082⟩,⟨(R u71 Z2022 71),Z7077,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3335⟩,⟨⟨(R u71 Z369 71),(R (R Z4851 u76 76) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5681 u100 100),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u107 Z2444 107),(R Z7355 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3531⟩,⟨⟨(R Z673 u30 30),(R Z5011 u102 102),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1553,(R (R Z5850 u112 112) u124 124),Z1553,Z1553⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7762 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3806⟩,⟨⟨(R u65 Z854 65),Z5306,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1718,Z6810,Z1718,Z1718⟩,(R u116 Z2916 116),Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4291,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R Z5355 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1825,Z6851,Z1825,Z1825⟩,(R u57 Z3031 57)⟩,⟨⟨Z290,(R (R Z4667 u112 112) u124 124),Z290,Z290⟩,⟨(R u7 Z1132 7),Z5494,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z7181,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,Z3388⟩,⟨⟨(R Z465 u42 42),Z4924,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1340 u122 122),(R Z5726 u102 102),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2547 121),Z7463,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3632⟩,⟨⟨(R u7 Z720 7),Z5053,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1592 93),Z6735,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2825,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4427 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z5391,Z969,Z969⟩,⟨(R u46 Z1926 46),Z6896,(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z3211⟩,⟨⟨(R u71 Z325 71),(R (R Z4744 u76 76) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5603 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z2297 46),Z7226,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3445⟩,⟨⟨(R u107 Z538 107),(R Z4955 u102 102),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1391,(R Z5742 u102 102),Z1391,Z1391⟩,⟨(R u116 Z2602 116),(R Z7596 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3672⟩,⟨⟨Z770,Z5239,Z770,Z770⟩,⟨Z1643,Z6757,Z1643,Z1643⟩,Z2851,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4524 u102 102),Z88,Z88⟩,⟨Z1046,(R Z5417 u124 124),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z6995 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u7 Z341 7),(R (R Z4811 u76 76) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1219 84),Z5643,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2401,Z7275,Z2401,Z2401⟩,Z3500⟩,⟨⟨Z632,(R Z4997 u100 100),Z632,Z632⟩,⟨(R (R u93 Z1498 93) u125 125),Z5825,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2655,(R Z7734 u28 28),Z2655,Z2655⟩,Z3775⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5289,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u1 Z1672 1),Z6784,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2874,Z4071⟩⟩,⟨⟨⟨Z194,(R Z4621 u112 112),Z194,Z194⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5457 u102 102) u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2031,Z7100,Z2031,Z2031⟩,Z3351⟩,⟨⟨(R u1 Z395 1),(R (R Z4856 u76 76) u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1276 121),(R (R Z5685 u100 100) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2458 46),Z7383,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3550⟩,⟨⟨Z684,(R Z5034 u124 124),Z684,Z684⟩,⟨Z1563,Z5861,Z1563,Z1563⟩,⟨Z2757,Z7798,Z2757,Z2757⟩,Z3825⟩,⟨⟨Z869,Z5311,Z869,Z869⟩,⟨(R Z1738 u42 42),Z6815,(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z2928,(R Z4226 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25436 ok25436)
