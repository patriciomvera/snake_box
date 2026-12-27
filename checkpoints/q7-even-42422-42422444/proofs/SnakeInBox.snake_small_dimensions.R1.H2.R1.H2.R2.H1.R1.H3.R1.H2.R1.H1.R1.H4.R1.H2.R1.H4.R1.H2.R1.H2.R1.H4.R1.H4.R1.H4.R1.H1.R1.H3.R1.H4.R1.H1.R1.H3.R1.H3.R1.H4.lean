import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s11636 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 125907840311429) (lf 3408231) (lf 7305793449980110340134)) (node (lf 10403111059) (lf 132505178579089) (lf 102262634922038) (lf 10403111059)) (node (lf 11208532131) (lf 14832804045) (lf 126451891093576) (lf 11208532131)) (node (lf 1564847) (lf 16175145169) (lf 7674728314962298044424) (lf 1564847))) (node (node (lf 11074183301) (lf 57729259987013) (lf 3506553) (lf 8560181070686570725444)) (node (lf 14295408773) (lf 1531272257522516036) (lf 126451891093558) (lf 14295408773)) (node (lf 125905692565637) (lf 7181492323) (lf 1026937271326900308) (lf 125905692565637)) (node (lf 12685041813) (lf 8121032793) (lf 7969687071156861091852) (lf 12685041813))) (node (node (lf 112711552868493) (lf 57729796874249) (lf 9060679744) (lf 112711552868493)) (node (lf 50031738724379) (lf 999917878962176150) (lf 116553870278720) (lf 50031738724379)) (node (lf 7046733833) (lf 127558718603428) (lf 1026940569861783642) (lf 7046733833)) (node (lf 1548475) (lf 3375389) (lf 8191327223218675843084) (lf 1548475))) (node (node (lf 1695903) (lf 121510062301381) (lf 8043744272225569259548) (lf 1695903)) (node (lf 121506840682651) (lf 14564376788) (lf 8053850176) (lf 121506840682651)) (node (lf 1351106279510458404) (lf 8121098345) (lf 6493884492663606050824) (lf 1351106279510458404)) (node (lf 14161600707) (lf 3391829) (lf 6272613645666841002010) (lf 14161600707)))) (node (node (node (lf 1204363) (lf 1026932878448541828) (lf 3441003) (lf 7674737338654227218470)) (node (lf 7748434236364146507923) (lf 5839167571) (lf 6443040822) (lf 7748434236364146507923)) (node (lf 11476983971) (lf 1826911) (lf 981896877006602316) (lf 11476983971)) (node (lf 132503030833297) (lf 811091) (lf 7969885227341442498568) (lf 132503030833297))) (node (node (lf 1122439) (lf 44535120453641) (lf 85771235622940) (lf 8560262135479863541828)) (node (lf 1237141) (lf 121510599237829) (lf 102262634971194) (lf 1237141)) (node (lf 6912663591) (lf 15504007363) (lf 1080980466855444564) (lf 6912663591)) (node (lf 103366039732372) (lf 1827007) (lf 7969732107153134878732) (lf 103366039732372))) (node (node (lf 7527046286980976582794) (lf 58829040083011) (lf 119856096542810) (lf 7527046286980976582794)) (node (lf 120409073901723) (lf 1777753) (lf 112156629106752) (lf 120409073901723)) (node (lf 102816082665643) (lf 15504007367) (lf 1080989262411497568) (lf 102816082665643)) (node (lf 1548445) (lf 3522871) (lf 7010456383720266088468) (lf 1548445))) (node (node (lf 10805715085) (lf 990904631520952460) (lf 1026906485001322524) (lf 10805715085)) (node (lf 8117288054694580748428) (lf 1558295504352788506) (lf 131949449314368) (lf 8117288054694580748428)) (node (lf 95119232770189) (lf 199018786078794) (lf 8559955857719852957704) (lf 95119232770189)) (node (lf 8338874188302428700867) (lf 3490135) (lf 8191327230915257237530) (lf 8338874188302428700867)))) (node (node (node (lf 1597603) (lf 56630687899719) (lf 3391859) (lf 8560262118987189125158)) (node (lf 10537312403) (lf 14698586323) (lf 1035945568885194806) (lf 10537312403)) (node (lf 15235113123) (lf 14967038159) (lf 1035940072535146572) (lf 15235113123)) (node (lf 3959873587) (lf 1728691) (lf 8560262102494514708488) (lf 3959873587))) (node (node (lf 79174032212100) (lf 48933703852101) (lf 9328918582) (lf 8560262142076933308496)) (node (lf 1319061) (lf 990909030104334484) (lf 963872582892437562) (lf 1319061)) (node (lf 1035923583015338118) (lf 8634112179769926238370) (lf 117655798022230) (lf 1035923583015338118)) (node (lf 11437512780695877238806) (lf 991297) (lf 8560036924712169029644) (lf 11437512780695877238806))) (node (node (lf 1302673) (lf 8634004080183119200394) (lf 128652189565034) (lf 1302673)) (node (lf 8043618172539944263818) (lf 53332287348809) (lf 117654187327552) (lf 8043618172539944263818)) (node (lf 8633859947400709554314) (lf 7047274597) (lf 128650914381920) (lf 8633859947400709554314)) (node (lf 12819325103) (lf 3473723) (lf 7969714097152671875092) (lf 12819325103))) (node (node (lf 14026940553) (lf 13893198023) (lf 94566053494828) (lf 14026940553)) (node (lf 12819112095) (lf 999920078253867210) (lf 116556286296136) (lf 12819112095)) (node (lf 846773498580074636) (lf 15772442795) (lf 8560009900915381501960) (lf 846773498580074636)) (node (lf 55531042054213) (lf 3473755) (lf 8560081971703559094304) (lf 55531042054213)))) (node (node (node (lf 13221568645) (lf 1035945575865442438) (lf 3375481) (lf 8560172052492199690288)) (node (lf 1220741) (lf 14430134467) (lf 119854821228598) (lf 1220741)) (node (lf 11611185315) (lf 6510338081) (lf 963886876543598676) (lf 11611185315)) (node (lf 12550824099) (lf 8121147447) (lf 5682272791614206427148) (lf 12550824099))) (node (node (lf 1400971) (lf 48933166948361) (lf 102263910498362) (lf 1400971)) (node (lf 1777825) (lf 103367511432038939215151174) (lf 1026922977675739194) (lf 1777825)) (node (lf 3288653833) (lf 1603336999258325028) (lf 1053959968602800214) (lf 3288653833)) (node (lf 1414162721943142426) (lf 3195139) (lf 8560081960708442816524) (lf 1414162721943142426))) (node (node (lf 1433739) (lf 1495239061920104516) (lf 85768349941788) (lf 1433739)) (node (lf 15944730714125) (lf 66526963769429) (lf 125351037239360) (lf 15944730714125)) (node (lf 26941055131685) (lf 7584161893) (lf 1080989262948466788) (lf 26941055131685)) (node (lf 13624713411) (lf 3440973) (lf 7969849205141493235732) (lf 13624713411))) (node (node (lf 7674638256168252833928) (lf 1695943) (lf 981879284820557868) (lf 7674638256168252833928)) (node (lf 14966579355) (lf 999919527894007962) (lf 131948912312392) (lf 14966579355)) (node (lf 12819226795) (lf 1974503) (lf 7674593206973476683784) (lf 12819226795)) (node (lf 125907840311491) (lf 3391845) (lf 7969759141945038684196) (lf 125907840311491))))) (node (node (node (node (lf 1204357) (lf 125908377182341) (lf 3457383) (lf 7674728331454972461094)) (node (lf 14161207443) (lf 114912791199888) (lf 6442975286) (lf 14161207443)) (node (lf 11476967587) (lf 14832803997) (lf 954875279242330188) (lf 11476967587)) (node (lf 4362477613) (lf 16175145137) (lf 7969876220142187741192) (lf 4362477613))) (node (node (lf 13221666949) (lf 40136939708425) (lf 3219847) (lf 7969903274725300846660)) (node (lf 1237015) (lf 1531272257522515988) (lf 128650914381878) (lf 1237015)) (node (lf 15369281669) (lf 15772459235) (lf 8855473099850629562452) (lf 15369281669)) (node (lf 1548453) (lf 1693419988264484952) (lf 6272613637970259607564) (lf 1548453))) (node (node (lf 112711552966797) (lf 57730333745161) (lf 9329115200) (lf 112711552966797)) (node (lf 102815008792731) (lf 972895731106496662) (lf 117653516124224) (lf 102815008792731)) (node (lf 7046832137) (lf 125909249589412) (lf 1035947769116541018) (lf 7046832137)) (node (lf 12685107373) (lf 3522861) (lf 5682272796012252938260) (lf 12685107373))) (node (node (lf 1695919) (lf 121509793800333) (lf 963856090218020892) (lf 1695919)) (node (lf 121506572230805) (lf 1558297154224275530) (lf 125352379449408) (lf 121506572230805)) (node (lf 1351106279510458380) (lf 8121032777) (lf 8559919828922833928200) (lf 1351106279510458380)) (node (lf 15235342531) (lf 3424597) (lf 7010483408616565243930) (lf 15235342531)))) (node (node (node (lf 1335435) (lf 1026937276495052932) (lf 3457387) (lf 7969885243834116915238)) (node (lf 1220629) (lf 6107603027) (lf 8053653558) (lf 1220629)) (node (lf 12013854883) (lf 53332690034775) (lf 112158239883340) (lf 12013854883)) (node (lf 97318457409680) (lf 1666396739890462770) (lf 8560181037701221892104) (lf 97318457409680))) (node (node (lf 1237127) (lf 57730333745223) (lf 85771236081692) (lf 7969930297422576746566)) (node (lf 1319063) (lf 121510330671253) (lf 102262635036730) (lf 1319063)) (node (lf 95668720124038) (lf 15504007331) (lf 8855419057754612645974) (lf 95668720124038)) (node (lf 34638307581975) (lf 1818814) (lf 6272640659568023879692) (lf 34638307581975))) (node (node (lf 7527046286980775231620) (lf 58829979623499) (lf 128652189450336) (lf 7527046286980775231620)) (node (lf 120409073868947) (lf 53332287348821) (lf 112158239719488) (lf 120409073868947)) (node (lf 102815948431523) (lf 1908841) (lf 125352379449440) (lf 102815948431523)) (node (lf 12684992669) (lf 3359035) (lf 7969687075554907602964) (lf 12684992669))) (node (node (lf 11879456909) (lf 990906280989720716) (lf 1035913684256079900) (lf 11879456909)) (node (lf 8117414155484147122316) (lf 122610379350171) (lf 112158239719496) (lf 8117414155484147122316)) (node (lf 846773498580123812) (lf 199018786078762) (lf 6051252706886319079432) (lf 846773498580123812)) (node (lf 1613893) (lf 3359067) (lf 6125057710773940551712) (lf 1613893)))) (node (node (node (lf 7158066364012550996100) (lf 963883583311200390) (lf 3424627) (lf 7969786166841337839658)) (node (lf 14295408787) (lf 14295916739) (lf 1080981565829988406) (lf 14295408787)) (node (lf 1351717) (lf 14967038111) (lf 1080976068808933452) (lf 1351717)) (node (lf 1532083) (lf 15168323762) (lf 6272559594774731063308) (lf 1532083))) (node (node (lf 221195) (lf 57729796874309) (lf 9329115190) (lf 221195)) (node (lf 1220745) (lf 52232775721031) (lf 981886981401952314) (lf 1220745)) (node (lf 3288653861) (lf 55531981545509) (lf 1026938370838528086) (lf 3288653861)) (node (lf 34638576050203) (lf 925793) (lf 7453250294686092181516) (lf 34638576050203))) (node (node (lf 1433745) (lf 8634058124478226456714) (lf 774704905868115996) (lf 1433745)) (node (lf 8043618171440365453450) (lf 66526963769431) (lf 117655797940288) (lf 8043618171440365453450)) (node (lf 8633913991695816810634) (lf 7584161895) (lf 131949449314400) (lf 8633913991695816810634)) (node (lf 12819325087) (lf 3506491) (lf 6494001592850987663380) (lf 12819325087))) (node (node (lf 11879587985) (lf 14966972619) (lf 837764096744439852) (lf 11879587985)) (node (lf 14966595743) (lf 999920078253867162) (lf 117654187327560) (lf 14966595743)) (node (lf 11879702699) (lf 129207851638955) (lf 7969732104954111623176) (lf 11879702699)) (node (lf 55531042086981) (lf 3490139) (lf 7969885240535582031904) (lf 55531042086981)))) (node (node (node (lf 10000375941) (lf 8486466157489704943750) (lf 3408249) (lf 7969885249331675054128)) (node (lf 1745045) (lf 14430134419) (lf 131948912312374) (lf 1745045)) (node (lf 15369281699) (lf 6510288977) (lf 981901275053113428) (lf 15369281699)) (node (lf 12550824083) (lf 7986798679) (lf 6125012663782550487052) (lf 12550824083))) (node (node (lf 1663115) (lf 57729259970569) (lf 116557561364544) (lf 1663115)) (node (lf 1777801) (lf 122610110881991) (lf 1035930176930496570) (lf 1777801)) (node (lf 7046832167) (lf 128108474425509) (lf 1080981566367072342) (lf 7046832167)) (node (lf 855787295844221098) (lf 3514795) (lf 7969849200743446724620) (lf 855787295844221098))) (node (node (lf 1695883) (lf 1495237412451287052) (lf 85769960554524) (lf 1695883)) (node (lf 18143888187405) (lf 66526426865737) (lf 126450683084864) (lf 18143888187405)) (node (lf 26941055131661) (lf 8121032805) (lf 1053968764695822438) (lf 26941055131661)) (node (lf 14161584323) (lf 3457357) (lf 5903651740395191353366) (lf 14161584323))) (node (node (lf 1812127763) (lf 1712209) (lf 94566053838892) (lf 1812127763)) (node (lf 12819095703) (lf 14832853205) (lf 8053850184) (lf 12819095703)) (node (lf 1433771) (lf 1974479) (lf 7969741112153366380552) (lf 1433771)) (node (lf 125908377182403) (lf 3424613) (lf 7969786163542802956324) (lf 125908377182403))))) (node (node (node (node (lf 1335429) (lf 1026937276964839618) (lf 3359083) (lf 7969876236634862157862)) (node (lf 12013756563) (lf 131955422773392) (lf 8053588022) (lf 12013756563)) (node (lf 12013838499) (lf 14832738461) (lf 8855401037858544992332) (lf 12013838499)) (node (lf 3288702993) (lf 16174948529) (lf 8560172030501967134728) (lf 3288702993))) (node (node (lf 13221798021) (lf 48933703852103) (lf 3416479) (lf 7969930296323065118788)) (node (lf 14429642899) (lf 1531270608053633044) (lf 131949449314358) (lf 14429642899)) (node (lf 1026915284114751620) (lf 15369789635) (lf 1035944470581657684) (lf 1026915284114751620)) (node (lf 1548437) (lf 1810621) (lf 7010483400919983849484) (lf 1548437))) (node (node (lf 6346382602072256233604) (lf 1663051) (lf 112159515148364) (lf 6346382602072256233604)) (node (lf 102814874558611) (lf 999917878962077846) (lf 6443040832) (lf 102814874558611)) (node (lf 1400875) (lf 13208400238713586335782) (lf 1053962167626055770) (lf 1400875)) (node (lf 12685107357) (lf 3359031) (lf 6125012668180596998164) (lf 12685107357))) (node (node (lf 7600842271574581133446) (lf 936861435992506508) (lf 1035913683048071196) (lf 7600842271574581133446)) (node (lf 121506572230797) (lf 1558297154224275482) (lf 126451891093568) (lf 121506572230797)) (node (lf 1351104630041640972) (lf 15638249700) (lf 6124985639985762959368) (lf 1351104630041640972)) (node (lf 14161633475) (lf 3473749) (lf 7969714100451206758426) (lf 14161633475)))) (node (node (node (lf 1335443) (lf 8412670172895966150788) (lf 3482023) (lf 8560181054193896308774)) (node (lf 10537312403) (lf 6107619411) (lf 116554675683382) (lf 10537312403)) (node (lf 15235080355) (lf 14967070935) (lf 1026932873280389196) (lf 15235080355)) (node (lf 131953275027600) (lf 1859795) (lf 7969930263337716285448) (lf 131953275027600))) (node (node (lf 1368199) (lf 48933166964745) (lf 94567328907308) (lf 8560226107782356140102)) (node (lf 1237129) (lf 990910679573217428) (lf 918836586618650682) (lf 1237129)) (node (lf 126455045701766) (lf 15772442819) (lf 981902374564741206) (lf 126455045701766)) (node (lf 11437512784544503578662) (lf 991345) (lf 6494001588452941152268) (lf 11437512784544503578662))) (node (node (lf 81605370723245044590002182) (lf 120410282221763) (lf 131950724382816) (lf 81605370723245044590002182)) (node (lf 6862900449933387776138) (lf 48934106603593) (lf 116554675683392) (lf 6862900449933387776138)) (node (lf 129205167038635) (lf 62129454243941) (lf 1080990361923141728) (lf 129205167038635)) (node (lf 35738356244535) (lf 3391803) (lf 6272613642368306118676) (lf 35738356244535))) (node (node (lf 14026940557) (lf 14027448519) (lf 1053928082765594652) (lf 14026940557)) (node (lf 8117414157133615890572) (lf 121510733373595) (lf 963886874261880904) (lf 8117414157133615890572)) (node (lf 846773498580123788) (lf 199018785882154) (lf 6125039683181291503624) (lf 846773498580123788)) (node (lf 46734412161093) (lf 3391835) (lf 6494001599448057430048) (lf 46734412161093)))) (node (node (node (lf 9463472261) (lf 1035941177349128326) (lf 3506547) (lf 7305793455477668479024)) (node (lf 1286293) (lf 14295916691) (lf 117655797940278) (lf 1286293)) (node (lf 3020202019) (lf 1004422578034032798) (lf 963886874932985940) (lf 3020202019)) (node (lf 1466531) (lf 8121147495) (lf 7010429357724455305228) (lf 1466531))) (node (node (lf 1155211) (lf 44535120437257) (lf 102263910301754) (lf 1155211)) (node (lf 1777813) (lf 52232775720983) (lf 1080966172667281466) (lf 1777813)) (node (lf 2617548809) (lf 1603338648727339076) (lf 8855473100950141190230) (lf 2617548809)) (node (lf 1414164371814629418) (lf 925761) (lf 7969759128750899150860) (lf 1414164371814629418))) (node (node (lf 1695889) (lf 8634058124478159274122) (lf 85768349859868) (lf 1695889)) (node (lf 18143888236565) (lf 66526426882121) (lf 119853210615872) (lf 18143888236565)) (node (lf 8633913990596238000266) (lf 8121032807) (lf 8855473108646722584676) (lf 8633913990596238000266)) (node (lf 105015844126878) (lf 3522875) (lf 8560036929110215540756) (lf 105015844126878))) (node (node (lf 14027071633) (lf 1695947) (lf 94564442964012) (lf 14027071633)) (node (lf 10671579287) (lf 999920078253801626) (lf 117655797940296) (lf 10671579287)) (node (lf 12819243183) (lf 129207784521898) (lf 7231871349203642138632) (lf 12819243183)) (node (lf 46734412128261) (lf 3514795) (lf 8191327234213792120864) (lf 46734412128261)))) (node (node (node (lf 11074117765) (lf 44535120453701) (lf 3449251) (lf 7674737355146901635140)) (node (lf 10537312389) (lf 14698569923) (lf 8053850166) (lf 10537312389)) (node (lf 11611185285) (lf 6913040483) (lf 1080980466318442580) (lf 11611185285)) (node (lf 1466533) (lf 7986798647) (lf 6272586616372495335436) (lf 1466533))) (node (node (lf 42334217805837) (lf 57730333810761) (lf 9060483136) (lf 42334217805837)) (node (lf 972865490509791368) (lf 122609976631495) (lf 1053944575440011322) (lf 972865490509791368)) (node (lf 7046750217) (lf 125909316706469) (lf 1035947767908532314) (lf 7046750217)) (node (lf 855787295844221082) (lf 3547567) (lf 7969876222341210996748) (lf 855787295844221082))) (node (node (lf 1695879) (lf 114912724082829) (lf 918820093944234012) (lf 1695879)) (node (lf 1279039888305635340) (lf 66526963769417) (lf 128649974775872) (lf 1279039888305635340)) (node (lf 24741897609229) (lf 7047258185) (lf 1080990362460094566) (lf 24741897609229)) (node (lf 15235326147) (lf 3490125) (lf 7969714098252183502870) (lf 15235326147))) (node (node (lf 10403094675) (lf 53331750395977) (lf 1026915281094344748) (lf 10403094675)) (node (lf 53330676293661) (lf 14832853197) (lf 1035953265466703944) (lf 53330676293661)) (node (lf 12819226791) (lf 1974447) (lf 7969786148149640167432) (lf 12819226791)) (node (lf 125908377247941) (lf 3506533) (lf 8560262117887677497380) (lf 125908377247941))))) (node (node (node (node (lf 1597573) (lf 954875284410613892) (lf 3391851) (lf 8560172046994641551398)) (node (lf 14161240211) (lf 1728595) (lf 116553870278710) (lf 14161240211)) (node (lf 15235063971) (lf 995415378645057692) (lf 963882478497087564) (lf 15235063971)) (node (lf 132503030849709) (lf 132506722107568) (lf 7674737322161552801800) (lf 132503030849709))) (node (node (lf 188423) (lf 57729796874311) (lf 3383707) (lf 8560226106682844512324)) (node (lf 963857191810515078) (lf 1531272257522401300) (lf 102261024358458) (lf 963857191810515078)) (node (lf 3691372583) (lf 15369789603) (lf 1053958869091172436) (lf 3691372583)) (node (lf 1351829) (lf 1802428) (lf 7969714092754625363980) (lf 1351829))) (node (node (lf 7526974222789667537028) (lf 58829174317131) (lf 119856096346202) (lf 7526974222789667537028)) (node (lf 120409073885339) (lf 999917328870719638) (lf 8053653568) (lf 120409073885339)) (node (lf 58827831877675) (lf 108203214755541699262988326) (lf 1080983765390327898) (lf 58827831877675)) (node (lf 1548461) (lf 3408183) (lf 6272586620770541846548) (lf 1548461))) (node (node (lf 9731940489) (lf 990906280989769868) (lf 85769960816668) (lf 9731940489)) (node (lf 6936696433977169445004) (lf 1558297154224209946) (lf 128650914381888) (lf 6936696433977169445004)) (node (lf 97318390292645) (lf 16108036326) (lf 6493920521460625080328) (lf 97318390292645)) (node (lf 15235375299) (lf 3490133) (lf 7969849208440028119066) (lf 15235375299)))) (node (node (node (lf 1597587) (lf 1026937276964839556) (lf 3359091) (lf 7969930279830390702118)) (node (lf 1220755) (lf 14430150867) (lf 116556286296118) (lf 1220755)) (node (lf 12013887651) (lf 14967070879) (lf 8855473095452583051340) (lf 12013887651)) (node (lf 1466419) (lf 1859763) (lf 8560226073697495678984) (lf 1466419))) (node (node (lf 1630343) (lf 57729259986953) (lf 94567329103916) (lf 8560262136579375169606)) (node (lf 1777815) (lf 972894631594852500) (lf 954865383637680186) (lf 1777815)) (node (lf 126455515504774) (lf 15772442787) (lf 1080981565830070358) (lf 126455515504774)) (node (lf 11437512784544503578646) (lf 991329) (lf 7453232280287582666764) (lf 11437512784544503578646))) (node (node (lf 1187979) (lf 120410416439491) (lf 9060679776) (lf 1187979)) (node (lf 8043492070650799079562) (lf 66526426882133) (lf 116556286296128) (lf 8043492070650799079562)) (node (lf 129205167055019) (lf 57731273498697) (lf 126451891093600) (lf 129205167055019)) (node (lf 34638576148527) (lf 3440955) (lf 7010483405318030360596) (lf 34638576148527))) (node (node (lf 11879456905) (lf 1712335) (lf 1080949680529866780) (lf 11879456905)) (node (lf 2080595991) (lf 122610245001371) (lf 116554675683400) (lf 2080595991)) (node (lf 846771849111306380) (lf 1630361895557480490) (lf 6493974564656153624584) (lf 846771849111306380)) (node (lf 55530505183301) (lf 3440987) (lf 8560036935707285307424) (lf 55530505183301)))) (node (node (node (lf 11074084997) (lf 1035945575395639430) (lf 3539315) (lf 7969876242132420296752)) (node (lf 14295474325) (lf 14698602707) (lf 1080983764853276726) (lf 14295474325)) (node (lf 6778363941) (lf 6510338137) (lf 8855401042256591503444) (lf 6778363941)) (node (lf 1466515) (lf 8121147479) (lf 7969660049559096819724) (lf 1466515))) (node (node (lf 1269899) (lf 57730333745221) (lf 1053944576715079738) (lf 1269899)) (node (lf 1319049) (lf 52232641372183) (lf 102262635233338) (lf 1319049)) (node (lf 7046750245) (lf 1603338648727339044) (lf 1035945570093285462) (lf 7046750245)) (node (lf 1414164371814629402) (lf 794689) (lf 7969786150348663422988) (lf 1414164371814629402))) (node (node (lf 1302667) (lf 44535388921869) (lf 85769960472604) (lf 1302667)) (node (lf 18143888236557) (lf 53332287332425) (lf 119854821228608) (lf 18143888236557)) (node (lf 8633913991695749628042) (lf 7047274569) (lf 1035953266674679908) (lf 8633913991695749628042)) (node (lf 13356277955) (lf 3547567) (lf 8560081965106489327636) (lf 13356277955))) (node (node (lf 14027202705) (lf 14966972615) (lf 94566053576748) (lf 14027202705)) (node (lf 12819095707) (lf 990912328639266970) (lf 126450683084872) (lf 12819095707)) (node (lf 11745452199) (lf 1974507) (lf 7305658325498614562824) (lf 11745452199)) (node (lf 117111747289283) (lf 3375461) (lf 7969741127546529169444) (lf 117111747289283)))) (node (node (node (lf 13221601413) (lf 48933166964805) (lf 3473785) (lf 7969885260326791331908)) (node (lf 14295474325) (lf 14698569875) (lf 125352379449398) (lf 14295474325)) (node (lf 15369347237) (lf 7181475939) (lf 116556286394452) (lf 15369347237)) (node (lf 1466517) (lf 7986667575) (lf 7010456379322219577356) (lf 1466517))) (node (node (lf 95118293082253) (lf 48933703852041) (lf 9328918592) (lf 95118293082253)) (node (lf 1269787) (lf 999917878962176198) (lf 1080966173204283450) (lf 1269787)) (node (lf 3288637449) (lf 128108474179749) (lf 119854821277786) (lf 3288637449)) (node (lf 846779546229620890) (lf 3211535) (lf 8560199054298754662412) (lf 846779546229620890))) (node (node (lf 1433759) (lf 112713566560397) (lf 954848890963263516) (lf 1433759)) (node (lf 88521223397517) (lf 14564384981) (lf 131948912312384) (lf 88521223397517)) (node (lf 26941055082509) (lf 66528037642313) (lf 6124949611188743929864) (lf 26941055082509)) (node (lf 13624729795) (lf 3375445) (lf 6125039693076896153626) (lf 13624729795))) (node (node (lf 14161191059) (lf 132505178595533) (lf 1035922480349102124) (lf 14161191059)) (node (lf 88521290514576) (lf 14832853149) (lf 125352379449416) (lf 88521290514576)) (node (lf 1433767) (lf 1080992568866095278) (lf 7305793433487435923464) (lf 1433767)) (node (lf 117111747289221) (lf 3539301) (lf 7969786164642314584102) (lf 117111747289221))))))
set_option maxRecDepth 524288 in
private def p11636 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xac22ecc1c1037506be1a881ae8203040409645d7832607040de45cf852e0c3415f45a7861a19aa2d2c1f30cf116862d285e681ab03542d385e480cf08a411d401580ce0052195c29105e503be1c981dd00f70cac00940338066133416784e080670b2c16984ce800300cc03d80ef0001113e18082b081bf037c023444185160a8206ac0db01aa1682120c441087908ee1208235047618b2120c61d0482188221ec44f087917361c682b08b8b089c2e24385845608dc2bf4285870a0a12121c5cd0c3e090c31045cd847208ec31745c9844608bc11686288b8f162c10f8584889f0ec422743bb87760e8a2e2c2210b0111061d783b7088115f618e8334826704cc09a857c8b870e7421045bb839218e22b7c56d027615ba2cfc13d028617b22b3c2ff074d0fa62eb8567027a174a15cc39b07d20ae22cdc279005d16662f881390bdd16560e286388b270a64226c1e70725112e20583f0888f0644060864a88870a3c1c9443b83e20f7618f8334869f0d3c18e833504b20f741fe420f863e083c1b44435832e024c0d4443187ee10141b443bf80060efa00fc01f009510b601a8039023e05ba214c349058d103e0f9825184a206ce1f382a081cf0f9c12840a38146111c0d98035006e039c22340d9863e0cda051c0390146103c06b80d90b99103e05180350072164c06a85a2835700ec01b82fb03550f4618f814704960dba0d5c29105ed039e20781ab0b86176c06d859880130f4400480e700ae01640ea844d08550f4600483d10869103e01a80370bbe171406d859a87a310cc0e68442836b051c0dc836b08160f420d7c1170cdd028e01a8039006e16742f080db0b8d002621a8009075e1722004c0e7085210d4004844d081e028c1bb843a814700d41d2803902da10c40518191073206d41e381ae836b0f340da83af085a051c225444d815202ac223c035006e16542cf4009815e002221dc3af075a1132004c0570012029c340843b088d16962ec80d90b7516562ca85cf01b216922f1c3cd078d10ee02b8009014e02a432c80e7086a10ec21480c101561a0a2cfc59f0bc51a0e01a80370b96179406d85a0888f0ebc2234429876210a2340c03b006e0a5c17b4431875e10c221dc3b108760b6421f45c9887e073421840e7806a00dc05580a901cd10d621c83af0869167e2e480db0b3d165606a80d70b29169e06c85a68223015c02780fe821f043c08883928cff0e4c08881be8cfb0bf4335467b84f2084a0f1c29903c60e4a329c2970ca519e618f83388693078c1a4802e8cef0094009467586520e4a339c0f50102029a338c277042519a613886688cdf0c7419b466d85120b2c151466b852e0bca334c1df005d083e19a83d7081108161028007041d199e1c783428ccb0bec14882ac8cc7064c0df466187c20fe419a83890541197e14882b08cbb047c0d4465b851e0aba32cc28f0559195e0fe83428cab053402e4653818e0bca328c327064a004a324c29105e10ee60c383b88c7f0df4032463386460d0230dc3db07e1185e081815081bb03f406e4615863e0dba213c28b05d1109617e82f6883b007c0234417882e186c11c8614882f088c1168616802b0054023432f81ea0204066401980de006431f40e9865e03a2198c3310725105618183a683c3078c0f0839282eb05d40c5440f81f605d40ea440d83ba082a1fdc33b07250fd618083a683af09e40eb4181830207521f4c3e904a107760ee81db07250fce20e83f287af10741fd43d587ae0f521e1c3d707850fa61fa83e887cf0fd41f343dd87ea0f72205c40d0815100e206840287b710341ed4219884e0862202c42708090e2e20b838a84a310541c54219881e0e2a095c0390c91012e01a804a805b00b4095421580760942098c02d026104b6016812c825f00b409741578072055a0a8c03902a1055601c8154805f00bc10a40a78056029a023c035008d012601a8048810f00dc04340cf806e033a066c0370199034e01b80d2842f00bc10b4213805e0862018c02f0425005e00b8030882301c4211432d805a18ca074c32d0025039e07483a501cd086e017821a877f003c10641538072054a129c03b04a50ee60c4806484ab00ec12a404d884a10441c54001800201341df83b88c9f0a3418582e4879b10941e643bb87760f9a1f6c42507d90f8621283e0808b019c02243cb884e0f2a210c38b08420fda022c035002a0112211c0170c7d0efe21183be81a300dc068463d80a2062a210c427081d101e2128406879300b40be810102550ef600c863c821b0ef41e4410b821604341c943bb8776108203ac07501fd0ae61cd821105710f1621383c4812f0a3c16f8303012e0ab2209c2fd074d0fce209838a87c710741f143d387e60fd41e943df87be0fae21383ea8c9b01cc0c5464b85ca0e2c1f7841d08251926088817b02a1191e14482a0820b041408181be8c8b06f40df8039020605e40a8405d838606fa02dc05b00ba004a083c105020e0e4a321c0f30629190602f80fe806300a403780308c7f00a401841d7805e075c10a463d805201c4018463b8246046c0094639860a0e9a0a9c17b02a50db6125836c8c6f106c1fcc42507f114be12582e8810f021c06745178a2e1474167852e8a2f0b4c16c85168c6b0a4c14a80128c6704240bb81308987130c16982d50989130e26182dd09a1) (ReplayFast.packedGroup 6 0xbcc17b81e7040d03760c880dd039a0f041e581b6857b0f4c172414f829e0524005410f857a043a085c10b02590cae17d832a87f3030432743eb8446189a1b4c191039a06b21a6c3f9080e19bc1b58113028a05aa021c04306990c5e17f831684e7072413942d9838e0e9a169c37b0c7d09de01a803b04d1062e01b803b05ed0586121858307d61642046c69f00260234062829b02c1061e13b836882df0c9c1694161814a022209ac5fd0b2204d4308415782de05c40c3815682bf051c0b0415d83f60a4c158415b80760b620acc1590c2616dc0ae85fa82b3056c0ac815f0b69056e2d4815b0bf1013e027805903150fc602885e087df0d5427b42dd80be18f216cc1d900250b4e00280110d1500ae01580fb010617bc053427785a60b7416c402f84ee00ba1f5c2210b110f9610382f6806700cc296851a85b3121c24482d909150f8e035838681230d041c78325064e06a4048801287bf06540cb8012874310d40d4819500250da6266848e85b70b5426384cf05ae138216ac2d505b60b64262434d860a09a219bc3ad0a2d0ca633980bc862f031c17b42e785160a2429542ad83e60ab20dec4210699030e0e281d3018606f2156c1f109d500ce145828d0a31002e019800b0d4a1a3c2a54219889614ba019c1930065027e1b4844b05cd01ee1c9832900f500ce31c8033062e0f7c1d082c9063e0c0c1d88219038a027c0d48665055a044c143833707ee0fac0e28645017e13542ca852f0b790f7e18f8033062e08640e2809f0352044c1d8848307320d6c31b833683ef07dc158436f804a082418dc01102490c5e10c81c50066027c0d48645018e14fc05f81130aa2025c298828d062e0fdc1f5852f0b2a142a18bc0d906ba13ea10cc033075e18e40e2809f035219140638113063e0edc11e85950996092c10c8431066d08661ae84c6842b08641fb4179853219d2019c03302f2002c34741798066002c348403386360c5c01984f302f2064c0e2863907620c7c2ca84d50b7a0f9414581f30742085419a808b07ee06a41f5869b0c890c6e0bc85de862f05e42a8831f0a3e00cc279853f08f607142ca85bd049607cc18b80bf084e0fbc1f883d70d190c5e0c984c10aa206fc322814503520dbc045840907c612320bcc03302f21662171c3b30a8d05e61d7817884b30edc23b4179832613cc0e28639076e08f42ca828b099605e412581f3062e0c6c12c82e2806707140c986a3081618e42ca85bd0bbe00cc1d8847b012a06a408b86450b4a02fc1fb83eb0a2900ce26e84d100660f92151c3f907c203641ef82a288171a8c0c981c50b320ebc1db859509ae134c27384cb006605e212cc61b04b10f9626a817909910f7e045811303510dae18f836a854b19fc11b4257873a04a41a24215854a17b41ee41b3842a17620bcc24b03e611041ef83e5017e102c30a81be81cb077410440e385ae10ea070c1f30365002e0e2819304e6002c35285950d3a0ed41d3817905fe038c07080e5018a06a408d843d09ea004c2e483db0ce60b8416680bd002e108c02a807104a60e1c19f85bd04ae177a2dec6830762132212bc1ed0c4a188c12b85bc8d4f0a2412846a5876e0ebc34e84cf0d460edc1d785950c7208f434182a1098d1a8e0e28193018e1914350c09503511786030828287b70a641c94273813a048c0d4421587de0f8c220420784e608520bcc1bf037a05e410342a18516092c16b81ed04fa0a8412c83db07c9176614582e48a2b142c260853f0a5e1542103c5e102a20014008820689eb0c9c19286a089e70c342ec44ef83f20d0a266c49d05ae122a16ac2d50999130629f828b0a3d1236152851e85ab0b7426042d3891a0b6c24442cd859a13d416986a2859b0b5427982cc85ab145428f82d509dd13ce16782db09e5002e01b800b046d0b3627d82cd0a611a8e28c82d109e11a860e2869f0026031411b469f8332066c009417382e6054234ec1c5082904ae0dd812b07251a6e05f852e847b14fc1db84d6846f06fc0de817902a108ae11e82370456187231bc63707451a661db84668bc317840a8469784ea094a34ac3b70a3d1a4e145843a836706cc1ee443b83e210ec0d9c1b307f914b6144852c8d23152c1db84e28d1f0ebc1d884d88d1b0f6c20585a50d1a096a2f0c3270bc119860f9866080c70154031818a8c2b051430a421985120862346c15d0c29113600e804a83cb0794226468b840e0d0a344c01d008d1a1e1d783b108b118e631c859f875e167a342c467076e116a341c4cb076e142a340c275042919ae2a582cb0a65194e0f986468c97077c13882148a3b0f4c0dc44e989d20ecc1d6851e89d314741d7852889bf16642ef43b589be0ed41d883b70aa5137e27483af075a137a274c4e90766138231cc4e70be30edc2a845ef8532004a2f6c3e707f903d622582e8810303d404080ce8bcf07ac1a144ed8b2609520c6c07703190b4e16982dd09d90f7e145842707be0a820bdc17b02ad17961f9840906dd178608183428243080409083428bbf147c1d884cc8b9313ec1d884c48b3f0ec426e4599876e0ebc26744f585ae0b6416584f4869f167c2cc427b83de0d3a039c07301fd019e13d80668b8b08bc2e242438b92090a1a6c34d0cdd176617f865281e703cc03a442d832617621b8c1c7085904ae1b8812a8bb7094c10a829103b2)) (q (ReplayFast.packedGroup 6 0xcd4268837909b60c8414941998332052c0df805d00f90cae14883e5065507ee0fd83de852704a4108834684f30f24016842c84e70c4c1f4402786e20d041c78273004d03fe32b827701fe0f4a0fbc1c7086a08341a1838f03ed024e13c834880cf0e44049401b8036019a0bbc2fd02ed037e14980de87df0dc420a420d86e2108a011c023041903960fb80e487830e4406f809283ff0a3407c412b875204aa049c195012607fc1ef40f181e20eaa1cbc0f908350e5607d83aa86d7047404c806e836b0c840da435983a60d621aac39506a90d8e1d7845486bf0ec41e0435783220daa1aac3970732124214dc3af08c904960928363075e0fba14ac09b00dd08ce14a8428845f08bc2e2857f0466161a036c06d0d110a061d784d8824b0eb4092837906ad04961bc83af024909fe14d8428824b0d7c1b184f881ff0c94193809281af17042f480d70be901d61f8807480c30a0413f806480ab015403080fe81430044003812480370d6c1b18354800b00140e3811d0352006c0ab40938142024a21dc3af0a99024e049801286a70eb41a942e98322051c17444378616111a202c31500410f46185828d088d0dae0a385e484330304146821886ab0d5427e42e984960a34060851d05d1086610c83d085630fdc202836a835b071c15881ad052a0a4c08e81190025014e029864087d30c44032429f819e01f41f4806e80d701ac024424184820a7a14ec241053910561208414874309041d0440b8482102a211c241084501fe120807e80f7090403d42ab84820aaa0e5c241039510c6120865085a70904169408d84820232013c241004d056e120815a87bf09041ef40ef848203ba1dcc241077110a6120863a80cb090403240138482004a206c2410c69095e200825681c30d4407043ff8b9e02bc16343f38c960be20dec31d073606f21e7c0c105e1057e1f983cf0371039e19080e6822f06bc08b818302be0ffa1f9c19107320fca19ac335098e0ebc2624335876e0ec427d420f849607cc107432d8496083a0cdc3350322170a052c19b014a0cb2156c4f1055a13fa074c24101d10fae16f866485830c34160435d8446180a0e7c28901f106b61ae81a8824f064409381cf03590e9618e86a682830d442be413b85f6197a06dc14101b604ea1aec391056104fe09f857a86af0ebc27c406780ce155c1ae850080cf0d5c1a884fe807700ec2c783eb0c5900ee033803b0b1508861d984be80170ddc005415f8786057a01cc22100710d9e314862f043a18c21a9c3af0a910a7e1c9829d853e0a7400943458a2e154c29d82cb0a510cb606582d1853e022215cc2d1051a0c2c15c432386ce18ca178c24d0bc609b215ec3b7096d09d61bc83b484df0ec4253426b86460e4a078c0f1004106de060828b057a06da126c1cd036d021614b83a5061a169c04282f104ea0cbc2144085852e0c342d383ab072603dc04240cd819a0bda11cc3b30a2500ee113803a82ef09340bb420780ee09aa0fbc1c7040d037e18081f681230bec324402783920242000c027000101a603480de838708e40e1822d044a087c2c0423984de0cb411c82310b0d0cb630e823f0afd09be137861e859f026c16742eb861a0bec2e7864b0c91063e1ce8352809b063c026428586ae04a4306426f85d618aa098c131065a06ea135c26f05090956201834482fb04bc0be81ba838b07140638236826305f409840d3821a034a07cc1910099034e18e839b0715033606680d301f20bc2018c1e100610606011840c81d709ac17e825504c900860c083aa803b008400e80ea884f03c407f805303a901fe03f85ee8847194408f834280fb01f40674421807a051c09485aa882b047c155c3a50556199c0d4440b853e0a7431d43e9801a000c092434b824601ba04ec09d06950e860e383df03510cd60f9833483ff07fc2274375876213521a7c1c70cb90d2e08e806e85d7070c11a8588859f0b7c32c42ab83f6080c15583a084e30bf416c4259859e194a104c14d06e9081e08e80a1035101be0c98206805300a403780648397077433b40ed839600fc07641c38386160c114862483870874111858c82871a3c348413d84b211ea02ec1c300b90096012820c819303242eb405d80ba03dc0dd413b841204f42b0813b0abd04f609e81430b5908262dc82090ac5034607c82eb01a105061a7856f0ae104de09b85eb027a15aa09bc141026e15b211dc3e9047615a409c85d4810b0214066423b847604ec2b2403b845208742c24039846618aa01ac147007600d401c8037007a16cc2ce824b018210da06ac0d504e109de18081fd04ed08ee09e81430ba508be1a5822f0475102602c805703a9101e01c80370382198a1e9c30103fa173432b4177801e0a74212817705e1011e035804687970ebc1d6849a87830ebc241438d8a620edc2694389863a108419a436d876e153a1b4c49d01eb0edc242409f813e092c1b6838901e9027e125809e86c3072c20a435986260eaa1a9c129032206b2179c2fb074d0b961d2816c84db0e740948368842709b410942718b2e172c06b85d08437086c1aa835b06c2155210dc21b0ab20d4c2ab421b86a20d642ae4209827216c2041c083014d04260018108836f06440db417781f20332084c00f041100b608481770059077e13881df043505fe0bf812e840f07040d441e7871a) (ReplayFast.packedGroup 6 0xb840bb8217009a1a640258045015a035405f82ef050603f42fa85f30bba0adc29b849505e212c2025c0bd00960cbc06a404b84ba097c09f400d85fa003405e804504d20ef4133400d865e0bdc17a830f0105001e05b80530c9a04bc0994001876a01d434282c1076a01d40068377000201ac0ef8681000e0c940ec824f00960d0c17082cd00e2068c1d382ed01aa02dc21381c30b42122c0e684aa8003133c23b848509ca134c25484cb09c2139c0a38191073a04a41908289059600f41ab838b04a2092412383c3021a0f540fa816502c6049c0d881b9022a0614000406b85820ed403a800d059a0b041da8075001a0b84035844d02ba0b041da8075001a0b84035844d05220ed40d183a7058201d400681110156014c32680f301a203c2079c40b02460b4417c8431085219c407981e904260e1a035c16f025a01ac00a815d816e057406a406b82660b74039806b05230ca406a415d817e0b0a006c2fb0276057400f8377065602fc340868505f60a44066800d02aa04b41618477090a139425484cb0842139a161c3b7050712742a782f1096d01d61bb804c80e301d414180d500e20ca215dc2cb0a0d0a9623d849d0a9e0a942854285863a10da11fc04d0575074e24284e503a6134a08bc54f022e152a108c4bb090212c40e9c211050903761bb804d047e03741db81d285830ed41bb804d04470aec26b848509ca134c25484e1098e088c27342bb8d320af41db853f093a0f3c2a740a7814e02f215cc4bd0a8a0f3c2ad42ad88e211fc2398453079e11e206dc0b90176036a153c2cb08c50a96094803d0b590a8e28d848f0a4a0f3c257428788de0ecc23342398472142a10cc32106ad074e23d8531096e14fc2a884670432142a064c1d301910a060e083f484ff1a54267427d847a1a4c31c425b832a0f04096825a84ab095427140ff8a8214cc07f830b0a9509ee23585370a860fe42a740ff89c6095407f415386ee054a0f6c1ed05590966341823d0c721394270827d049609ea11ac2350a25095625c81cd093d08ae0a1825904aa0ff426f83e70c8e0e3202ac055045509de29b85250596153a06ec50d097211a424f854b0a8211f401e80dc806b11442158439085e111401a844884770ddc1da4085861a0a5c042802107560b1c07b823a84b70024204842b0872028c219409381260b1a0f3c2ff018e06fc0f3814b0481096634181f309bd095619c8679063a156a121c31d0512103a11fc47708b6121426584d30952135c17484e684630db4272422b8c8603c2113c3b70a9508960f8844283c7049419a40918a1e14d412c8522810b0c340428395004100be3348091005e078c338421f846e017c03e4203837e07ec03e405f80be05440fdc1bb01ee06fa0f8c20303f507be1448388807300e411581ef0c4e0894310403986ce00e431282270c3d07be118821f0c59037606080dc83db07bc29081ed03e214320f7c1ef03e2140a11dc2bb07e506f61d98531096e12742a5853f0a9e064414681bc81ff03fc290423583e614a2119c1e1058505861c983db04fd04960b08243070a049206dc0db047508be1818305040908b61938342845312741d984a4827f070c19a4133827e04cc2b981390bf504fe2ff813f0bed088e19081910571084e19f8212843b08742bc82250aed0876116823f0c1106de2bd860b0452183a0afc15f036d084e18d820a83fb18a42c88161046a084c31841eb882e04e430282230c1506de2bc8575043a15da0afc15f046a08a4300415f86ba182201dc22f0075049612185c681ff11a425c849f036e1502073c66d05120e7c0c880e6809b01341af40df84ee026c06f40eb816a02a4042c297058101362cf83b1076a08cc0f580ff04aa0134129812509be0ebc3438475094e0de40c8814709b60c8412d84a70732021416d84d507460a2c1cb404d876a013412a80ff046607ac12981930382101c1cc812509be0e9c1bd835905fa0df4030806502be191404380cf0726003c19e833b07c603aa0afc2db077607f2026c25501fe08cc0f58253009a0a041438085063e0ebc34384df08ea129c26a8191028e057a143c4df075e1a1c3478475094e0c7c0c8814704b70e9c17e84d502bf0a2c060815e809b095407f823303d6064c0e08253024a0d641d382fd053e0a9414381c10732137c026868e84ab16ec0f540ff846607ac1298125038e0954090839905b60e8c20d83e101fe137a090c11f035204841c784ee81ff022c04c808f01fe0a9a090c11f06e206a41d0838f0241095611981eb04a6071c1cc8125075e137c347827109aa0a2c026c2db0746106c18f804d0545094e18082ce805700ac16241eb8762095416d82d506260494119825505920ebc22c8475087e132401e83b505d60dec26a82530496026c167865b03d6007c12d85bf07b20f5c1ee868f067e0aaa16ac3b10466095416a82c9013607dc1f5865b03d604941d784c909b20cb426a431387620954119809705a909561d8825485270c4c1dc4255873204941d783b506f20e8c26d841f064204a412a423387620a4a0fbc09b03ed07f6203806f0116026404782a70862179a0ccc11f06e2071c1b5806f011e08340fc801304e2066207fc1eb0419037e0fe80ff01be08cc22741f787de0dc408f81f7069e057410183de85270ed4092839909860e8c20f8403075e))) (q (q (ReplayFast.packedGroup 6 0xddc0b940258002008c0378101089a0edc23d846703060edc152402384760132010c3fb070d00660c981c1037e07ec14f400d8996139c12584d6800f041c1984001800e00040e48566801305840d4400780020ed42dd800d00120d8411d804d06f2001c27284d70952121426584e3099e0d4418e828b0335001e00381430d06137c1b681f302820fdc1db83c504da1272003c4ad097612bc25984b9000e12f2006c3b5000202540e48009069e047c0ca837702f6009c1c1816a801300041da81c9074e0c0c1bc85bb06ee013400484e509ae12a424284cb099e11dc27383210516092c1ce8356801300041da85bb03920ddc02683a706060de426f86390d0608f41db828b0496127425b854f0032086423d400180020ed4004830d06ee0eac01080f7001900261da837904760134000800904a6014c1da80450046009401a833500360b5c13e402585b2071c1bd83710242047c04c808f016a02a4106826303ae05c414982c4804701340228071009e00bc02d80f5032208f41db80c1036a1392004c3b504760134022800900a60c1c16c815300e200bc027802301ea00940278309004203c40288049028e024401e83190b4500be0268684804b008c07a8147012208f4060809e804712b425982a10955002611d804d00020a3c04d810b0046015c02c8009022210e4219842b03aa028a011c00105be026c32d82cf047601340228023006a0cd402683b704b1008e155833d0449003607d867d010900160118025035100061da8379001a0004026836880030004006802f076a01340028271008a011c07f803703220152023c001001a00bc1da804d000a09c402281c70242022c1db8082803f04a40db4005809a0014053801f039a095426784cb09c21394269804709cd029e25d84b1097a12e425b84af095a011e14482cb01c100160e3811f02de055c0968015059a0b840998189008e10743338004812312b422e851109960f3c2844075863e0d3412b401f828609fc00f807503e609dc0a083f7078a063a03ac2bb0a15007e00f806786a208c200fc27f0d0619841e3818f046100361bb8001014e00bc033821b00ea007c04880b9017e0334006848e819b09c40c8834509d20ecc11c854f0a6207cc0f740bf8cd6148205cc09100ea007c00080a7005e019c1148271032213a405c80bf0aba14ec11a83a4817f0ecc11c854f048614c205cc54b07661562048c0b900eb00bc19b83cb00ea0d54000802f014e019c10d84e904e20e8c20d83e1075a0d4c33080910a0a0c740e740a7805e00041bb80670436029c05c80ff017e034c06682a708cd033605f800d068a007c01980cd080203441d9854f0a620c74094844705660d1a006c00d0929034e05c80bf00660a1c06683c7080208a400f821b01a2034c06a83b30a75035600f80d101820c2c22381b3063a0ccc0de855c81a706442a7853102520c741a381b1056e111a068c2e30a7d033600f83ed04f60c7407c849509320fe424e40bf803e00cc292851f08be123c28c82850a3502e611084b6814f0ddc0178337000200bc1bb8067043601d41a983550746106c27480a705360c7405c80f906c502e6145828908c1029e1aa83a308360fb41d682e7014e03e424d849707f2124a053c31d087501d61d683af0969019e08f832280a7014c2674055847a019c00f805480b70edc2544045808a12da017c001038e0bcc00081f7005e00d401b804501ea064411e805b00cf116c231846b051a034c136405b803e011411e8055876e1394269831d07a10116270853f08ce03041414037857a12a201ac541097211a42ab849f01820bc4271402f805e0d7c1d78355006a09bc0c883750762136c22c84d1063a04a4146838b088e043415a81b0806b0d6c1d1841b08320f341e2826f006a00dc26d84d1063a07fa01bc24d04da0304232403589aa09b429e402f800207dc0a1401f803e12541cd84a0803f0e741cf8536803312741ce854e800f0d441074001800e00041c880190476013400f82fd02ee062c0338044803f0004003801904760ed4026802f00aa0fd40d0825a8033001c000823b009a0ed400c837b008a065c1c882fb019a026c2ed4019876a0374003c001000e06740cb8195071e0e441a1820103f2056c1ef805b006e015c2128404800f00040ce8001032e06541c780b902aa00d41a182cd05c2007c0cf800700ea056416e8019014d00d6026838f068607c40d5803481730ddc19140b78a721544165852681070134270848509ca134c25484cf01ce139a03ac04d027901c602684a309ce0ae423640538546117a027c2ad08ed0006000804f034a02d4059809b00a60ed41d382fd005f0ddc017406b8a9611a407e84e280a70cd400d8365059a08140fe404f800206941da83a706ee013402782fd0445013e000809b059a00040d3809b034a0e9c0b7812d060e023c04c80b3016a04cc0278431048100be02684df028608fc017847680970dbc09d400d85961272000c2c1076a00041bb804d001a011626f813d02860114017c48509ca134c2548191073a0c7410a81ae800f02e4003400d809a00bc19a836502fe08440e983b7001a11ea022c3b7096e003608b855080030ed4160800101be0bf41bb83a7009a0b8416681a3000e00341228045099e11dc24284e509a612a4273839d06420a241ab4045859a) (ReplayFast.packedGroup 5 0x5b40398016802b005403480bc804b003c11d80230066044c0a28024805f008c1704025809a0094115402380020a04002800d05f6000420380330232003c0c981a7035a04240e540058002070400284130019001613a8001001e00cc01181c10142064c0028365003600ba011c00d001e008c019c3b506f200040c981c1006600b40be403384760134007800100de02c40598033026e019c0354033801e00040378295016a02cc0194035870201e41694023834e012a007c0010326101c006800f0816048c0e0811f0046191406584310725008e0008193080e0034007840b04d5003e000840700de02640478431001a02d40598295032607041da8379074e0d0417e82cd02de04c41c18132801b00040c981c1001a1a840078023006a01341da859505b20d841bc801b045e0b34170836503da18a201ac119000202740c984070caa031400980e903ca0822011c00100160032007c0010382064c00686a1023e002e00583b4801b0ed41bc800f000200340e080230326080c0d381c107ea00b405a80b3003600ce1b282cd026900a604780990025008e0068001033200041da8379038200341d383f50326003c101802d0476013410f82cd05c20044081822d042e098413180b1016604cc16e806300fa0c54011845b09a6135c270830b01ad008e17082cd00430edc19a849d003e153a007c275000201bc0c981c1076a00840118377005206fc02e80cf010e003c00340298042006c000806f028a00340e083b507ea0ddc02680330042044c01484e7099e138427180e3066900a61bb85f10052089a012c0b7005202fa011c001076a0084037801902060ddc01240218002070400683b507ea01bc0c984070332046c1bb823700be008c04082e1006a06ec0e880610042193400bc017017900d61be8616805f0cd410b82e1005e104401c402f866a0b3417081fc801b09d4006402985620362013c1930382101c1df800503b603ba012c1930382009c11b4023846e017c043400d801a008c04d830705b1008e000800d06d6064c0e0840700de0d3c0808119076a0b641bb804d060e10340128029055e02ec19a801b0cf600ec011820701b611a422b846b00ea11b2014c193069e0b64183819301c900960008193069e0d92011c01500da00ea006c0010382003404d8307074d0036000806f02021134011802904761a5c183802508b6132c272848508ee003401e81290b5d00a60e083a6804f017c14f402580460004037810103260704203802505ba01cc0318027037e06ec04080cf03a205d41d3800f005201dc10b80bd05520edc19a849d0a9e04a40af402780020ed4012806f0206)) (q (ReplayFast.packedGroup 4 0x1bc08c830d052e064c20380a5002607841ff4003800e001400081930382101c00481bf03760174101808103a2033c00183b506f60b641dc806502da010400a82df060d002600380050002064c203814b00120dac014807f016a02a411940098002001c0a4814d000a064c203806f069e04740b483b506b20dec16c84ed00220774004820a80230044183806104c900261a7825301ca0042003c005001203ac0008193000a002414b83930382003c0df80cb047601bc00b80a104ea001a00bc407069610c2004c0010382064c00781fb037e001420382030032020404380090256024a008c2df0cb5003e1da8379000200141da835906fa08ec30b806f02a202cc05480b500220a54007810f002e00040c9833506ca060409240178c2e01340a88295005a101c0b78061002e061c16d83b7066a153c094821c802f013401084c7090a007c272400f8b360b12006c02b057d001600081930382101c00680050d42031c17f81bf020a0074120829d062e0dcc2ca81e703890016006800504e2003c11d804d0066008c0008407000a04740068119053a09e40648193034e0ed400b807b004e0dec19a82cd05c207b401880cb01120ee40f580ad0b05005e007823b009a050c0338001000a00cc0d3811d001a03240c981c1005e00940df8673002a) (q (ReplayFast.packedGroup 2 0x6240c6813e801702bc1d482c6801300040058002800f00140018001032607043508279012e025406184070206053c007809d069e05340b38169011a01340bc82990b2607840ee8043000e08cc15f80ab015a0c441bf803503c5001e05d81ed00360d94303861902721612001c0050002001c00180eb06d6) (ReplayFast.packedGroup 1 0x2101c0e08193000a000c04a86a1000e06fc0dd80c503a2002404e81190396023414c81e1001608cc00680ab015a09cc01f80ed05ca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11636 : (runProg 5 (evenMask 217) (s11636,get4 s11636 0) p11636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h90 h92 h100 h112 h118 h119 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u55 := (R u119 Z2825 119)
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
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s11636 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z1757,Z3786,Z7605⟩,⟨(R u65 Z424 65),Z2072,(R (R Z5429 u91 91) u124 124),(R u65 Z424 65)⟩,⟨(R u65 Z840 65),(R u126 Z2391 126),(R (R Z5700 u100 100) u124 124),(R u65 Z840 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R u119 Z2910 119),Z6858,(R u119 (R u71 Z1175 71) 119)⟩⟩,⟨⟨(R u65 Z69 65),Z1821,Z3863,Z7801⟩,⟨(R u90 Z486 90),(R (R Z2157 u46 46) u58 58),(R (R Z5501 u91 91) u124 124),(R u90 Z486 90)⟩,⟨Z909,(R u57 Z2518 57),(R Z5777 u124 124),Z909⟩,⟨(R u90 Z1320 90),(R u64 Z3088 64),Z6928,(R u90 Z1320 90)⟩⟩,⟨⟨Z289,Z1837,(R (R Z4462 u96 96) u124 124),Z289⟩,⟨Z609,(R Z2238 u123 123),(R (R Z5588 u96 96) u100 100),Z609⟩,⟨(R u20 Z986 20),(R (R Z2608 u118 118) u122 122),(R Z5826 u124 124),(R u20 Z986 20)⟩,⟨(R u126 (R u90 Z1533 90) 126),Z3451,Z7031,(R u126 (R u90 Z1533 90) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z1961,Z5021,(R u71 Z331 71)⟩,⟨Z682,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z5636 u96 96) u112 112) u124 124),Z682⟩,⟨(R (R Z1098 u30 30) u54 54),(R u20 Z2684 20),Z6720,(R (R Z1098 u30 30) u54 54)⟩,⟨(R u65 Z1700 65),Z3708,Z7295,(R u65 Z1700 65)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1761 u100 100),Z3805,Z7613⟩,⟨Z436,(R u57 Z2086 57),(R (R (R Z5447 u91 91) u100 100) u112 112),Z436⟩,⟨(R u65 Z849 65),Z2401,(R Z5730 u124 124),(R u65 Z849 65)⟩,⟨Z1224,(R u57 Z2945 57),Z6865,Z1224⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1825,(R Z4072 u96 96),Z7813⟩,⟨(R u92 (R u76 Z575 76) 92),Z2173,(R (R Z5519 u96 96) u124 124),(R u92 (R u76 Z575 76) 92)⟩,⟨(R u20 Z926 20),(R u121 Z2547 121),(R Z5786 u124 124),(R u20 Z926 20)⟩,⟨(R (R u90 Z1339 90) u122 122),(R u127 (R u119 Z3257 119) 127),Z6955,(R (R u90 Z1339 90) u122 122)⟩⟩,⟨⟨Z297,Z1877,(R Z4644 u124 124),Z297⟩,⟨Z641,Z2242,(R (R Z5601 u96 96) u112 112),Z641⟩,⟨Z1051,(R u119 Z2651 119),(R Z5840 u112 112),Z1051⟩,⟨(R u126 (R u90 Z1545 90) 126),Z3579,Z7059,(R u126 (R u90 Z1545 90) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1975 u118 118),(R Z5045 u124 124),(R u71 Z362 71)⟩,⟨Z700,(R (R Z2320 u46 46) u61 61),(R (R Z5650 u96 96) u124 124),Z700⟩,⟨Z1108,(R (R (R Z2740 u54 54) u55 55) u61 61),Z6746,Z1108⟩,⟨Z1706,Z3722,Z7392,Z1706⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1773,Z3835,Z7628⟩,⟨(R u90 Z472 90),(R u121 Z2115 121),(R Z5476 u91 91),(R u90 Z472 90)⟩,⟨(R u65 Z856 65),(R u127 Z2444 127),(R Z5745 u124 124),(R u65 Z856 65)⟩,⟨(R u57 Z1248 57),(R u121 Z2963 121),Z6879,(R u57 Z1248 57)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1829,(R (R Z4344 u91 91) u112 112),Z7844⟩,⟨(R u92 (R u76 Z584 76) 92),(R Z2187 u122 122),(R Z5557 u124 124),(R u92 (R u76 Z584 76) 92)⟩,⟨(R Z969 u91 91),Z2556,(R (R Z5800 u112 112) u124 124),(R Z969 u91 91)⟩,⟨(R Z1365 u28 28),(R u64 (R u62 Z3277 62) 64),Z6969,(R Z1365 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),Z1920,(R Z4716 u124 124),(R u71 Z320 71)⟩,⟨Z649,Z2247,(R (R Z5618 u96 96) u112 112),Z649⟩,⟨Z1072,(R u20 Z2670 20),(R (R Z5848 u112 112) u124 124),Z1072⟩,⟨(R u127 Z1594 127),Z3594,Z7078,(R u127 Z1594 127)⟩⟩,⟨⟨(R u71 Z367 71),(R u71 Z2016 71),(R (R Z5220 u91 91) u124 124),(R u71 Z367 71)⟩,⟨(R u71 Z739 71),(R Z2342 u125 125),(R (R Z5670 u100 100) u124 124),(R u71 Z739 71)⟩,⟨(R Z1128 u118 118),(R u119 Z2758 119),Z6791,(R Z1128 u118 118)⟩,⟨Z1726,Z3738,Z7442,Z1726⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1816 u100 100),Z3858,Z7710⟩,⟨(R u90 (R u76 Z480 76) 90),(R u121 Z2123 121),(R (R Z5486 u91 91) u124 124),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 Z895 90),(R u64 Z2464 64),(R Z5759 u124 124),(R u90 Z895 90)⟩,⟨(R u121 Z1279 121),(R u57 Z3022 57),Z6901,(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1833,(R Z4416 u124 124),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u76 Z591 76) 92),Z2210,(R Z5575 u124 124),(R u92 (R u76 Z591 76) 92)⟩,⟨(R u20 Z976 20),(R (R Z2585 u54 54) u58 58),(R Z5812 u124 124),(R u20 Z976 20)⟩,⟨(R (R Z1472 u30 30) u61 61),Z3319,Z6990,(R (R Z1472 u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z1945 u46 46) u54 54),(R (R Z4984 u96 96) u112 112),(R u71 Z325 71)⟩,⟨Z657,Z2254,(R (R Z5632 u96 96) u112 112),Z657⟩,⟨Z1077,(R u20 Z2679 20),(R Z5860 u124 124),Z1077⟩,⟨(R u65 Z1692 65),Z3674,Z7141,(R u65 Z1692 65)⟩⟩,⟨⟨Z386,(R u119 (R u71 Z2022 71) 119),(R Z5290 u124 124),Z386⟩,⟨(R u71 Z746 71),(R Z2347 u125 125),(R (R Z5690 u100 100) u112 112),(R u71 Z746 71)⟩,⟨(R u71 Z1169 71),(R u127 (R u119 Z2856 119) 127),Z6813,(R u71 Z1169 71)⟩,⟨Z1744,Z3776,Z7508,Z1744⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1758,Z3789,Z7607⟩,⟨(R u65 Z428 65),(R (R Z2078 u100 100) u112 112),(R (R (R Z5436 u91 91) u96 96) u112 112),(R u65 Z428 65)⟩,⟨(R u65 Z843 65),(R u126 Z2393 126),(R Z5715 u124 124),(R u65 Z843 65)⟩,⟨(R u20 Z1193 20),(R u119 Z2911 119),Z6859,(R u20 Z1193 20)⟩⟩,⟨⟨(R u65 Z70 65),Z1822,Z3868,Z7804⟩,⟨Z493,(R (R Z2159 u46 46) u58 58),(R (R Z5504 u91 91) u124 124),Z493⟩,⟨(R u90 Z910 90),(R u121 Z2538 121),Z5780,(R u90 Z910 90)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R (R Z3095 u28 28) u58 58),Z6934,(R u92 (R u90 Z1325 90) 92)⟩⟩,⟨⟨Z293,Z1838,(R (R Z4464 u96 96) u124 124),Z293⟩,⟨Z628,(R Z2239 u123 123),(R (R Z5589 u96 96) u100 100),Z628⟩,⟨(R u20 Z989 20),(R (R Z2611 u118 118) u122 122),(R Z5830 u124 124),(R u20 Z989 20)⟩,⟨(R u126 Z1535 126),Z3534,Z7037,(R u126 Z1535 126)⟩⟩,⟨⟨(R u71 Z332 71),Z1968,(R Z5027 u124 124),(R u71 Z332 71)⟩,⟨Z685,(R (R Z2316 u46 46) u61 61),(R (R Z5641 u96 96) u124 124),Z685⟩,⟨(R (R Z1100 u30 30) u54 54),(R u20 Z2686 20),Z6729,(R (R Z1100 u30 30) u54 54)⟩,⟨(R u65 Z1701 65),Z3710,Z7298,(R u65 Z1701 65)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1762 u100 100),Z3806,Z7614⟩,⟨Z440,(R u57 Z2089 57),(R (R (R Z5452 u91 91) u100 100) u124 124),Z440⟩,⟨(R u65 Z851 65),Z2402,(R (R Z5736 u112 112) u124 124),(R u65 Z851 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R u57 Z2948 57) u58 58) u61 61),Z6867,(R (R Z1229 u84 84) u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1826,(R Z4116 u124 124),Z7823⟩,⟨(R u92 (R u76 Z578 76) 92),Z2180,(R (R Z5530 u100 100) u124 124),(R u92 (R u76 Z578 76) 92)⟩,⟨(R (R Z964 u84 84) u91 91),(R u121 Z2548 121),Z5793,(R (R Z964 u84 84) u91 91)⟩,⟨Z1358,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z6959,Z1358⟩⟩,⟨⟨Z298,Z1879,(R Z4660 u112 112),Z298⟩,⟨Z644,Z2243,(R (R Z5606 u96 96) u124 124),Z644⟩,⟨Z1054,Z2666,(R (R Z5841 u112 112) u124 124),Z1054⟩,⟨(R u126 Z1546 126),Z3589,Z7064,(R u126 Z1546 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z1976 u118 118),(R Z5049 u124 124),(R u71 Z363 71)⟩,⟨Z703,Z2325,(R (R Z5661 u100 100) u124 124),Z703⟩,⟨(R Z1124 u118 118),(R (R (R Z2741 u54 54) u55 55) u61 61),Z6779,(R Z1124 u118 118)⟩,⟨Z1712,Z3733,Z7398,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z1813 u100 100),Z3837,Z7639⟩,⟨(R u90 Z476 90),(R u121 Z2117 121),(R Z5478 u91 91),(R u90 Z476 90)⟩,⟨Z864,(R u127 Z2446 127),(R Z5750 u124 124),Z864⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6889,(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1830,(R (R Z4364 u91 91) u124 124),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u76 Z586 76) 92),Z2194,(R Z5564 u124 124),(R u92 (R u76 Z586 76) 92)⟩,⟨(R u20 Z971 20),Z2570,(R Z5805 u124 124),(R u20 Z971 20)⟩,⟨Z1461,(R u64 (R u62 Z3278 62) 64),Z6976,Z1461⟩⟩,⟨⟨(R u71 Z321 71),Z1921,(R Z4935 u124 124),(R u71 Z321 71)⟩,⟨Z650,Z2248,(R (R Z5623 u96 96) u124 124),Z650⟩,⟨Z1073,(R u20 Z2673 20),(R (R Z5850 u112 112) u124 124),Z1073⟩,⟨(R u127 Z1595 127),Z3595,Z7096,(R u127 Z1595 127)⟩⟩,⟨⟨(R u71 Z368 71),(R u71 Z2018 71),(R Z5233 u124 124),(R u71 Z368 71)⟩,⟨(R u71 Z740 71),(R Z2344 u125 125),(R (R Z5673 u100 100) u112 112),(R u71 Z740 71)⟩,⟨(R u71 Z1158 71),Z2764,Z6802,(R u71 Z1158 71)⟩,⟨Z1729,Z3739,Z7470,Z1729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1817,Z3859,Z7714⟩,⟨(R u90 (R u76 Z482 76) 90),(R u121 Z2125 121),(R (R Z5491 u91 91) u112 112),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 Z899 90),(R u64 Z2471 64),(R Z5766 u124 124),(R u90 Z899 90)⟩,⟨(R u121 Z1280 121),(R u57 Z3032 57),Z6919,(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1834,(R Z4432 u96 96),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u76 Z592 76) 92),Z2220,(R Z5579 u124 124),(R u92 (R u76 Z592 76) 92)⟩,⟨(R u20 Z977 20),Z2590,(R Z5814 u124 124),(R u20 Z977 20)⟩,⟨(R Z1495 u125 125),Z3337,Z7005,(R Z1495 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z1949 u46 46) u54 54),(R (R Z4989 u96 96) u124 124),(R u71 Z326 71)⟩,⟨Z663,Z2256,(R (R Z5633 u96 96) u112 112),Z663⟩,⟨Z1079,(R u20 Z2681 20),(R Z5864 u124 124),Z1079⟩,⟨(R u65 Z1694 65),Z3675,Z7173,(R u65 Z1694 65)⟩⟩,⟨⟨(R u1 Z398 1),Z2030,(R (R Z5296 u112 112) u124 124),(R u1 Z398 1)⟩,⟨(R u71 Z748 71),(R u126 Z2380 126),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u71 Z748 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R u127 (R u119 Z2859 119) 127),Z6814,(R u119 (R u71 Z1171 71) 119)⟩,⟨Z1746,Z3778,Z7518,Z1746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1759 u100 100),Z3801,Z7608⟩,⟨(R u65 Z430 65),(R (R Z2081 u100 100) u112 112),(R (R (R Z5441 u91 91) u96 96) u124 124),(R u65 Z430 65)⟩,⟨(R u65 Z845 65),(R u126 Z2394 126),Z5722,(R u65 Z845 65)⟩,⟨(R u20 Z1194 20),(R u119 Z2914 119),Z6861,(R u20 Z1194 20)⟩⟩,⟨⟨(R u65 Z71 65),Z1823,Z3875,Z7808⟩,⟨(R u76 Z523 76),(R (R Z2161 u46 46) u58 58),(R (R Z5506 u91 91) u124 124),(R u76 Z523 76)⟩,⟨(R Z913 u84 84),(R u121 Z2541 121),(R Z5781 u124 124),(R Z913 u84 84)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R u126 Z3209 126),Z6937,(R u92 (R u90 Z1326 90) 92)⟩⟩,⟨⟨Z294,Z1871,(R Z4548 u124 124),Z294⟩,⟨Z631,(R Z2240 u123 123),(R (R (R Z5591 u96 96) u100 100) u112 112),Z631⟩,⟨Z1023,(R Z2635 u55 55),(R Z5833 u124 124),Z1023⟩,⟨(R u126 Z1536 126),Z3572,Z7055,(R u126 Z1536 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z1973 u118 118),(R Z5037 u112 112),(R u71 Z333 71)⟩,⟨Z687,(R (R Z2318 u46 46) u61 61),(R (R Z5645 u96 96) u124 124),Z687⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z2716 u84 84) u100 100) u124 124),Z6735,(R (R Z1101 u30 30) u54 54)⟩,⟨(R u65 Z1703 65),Z3712,Z7303,(R u65 Z1703 65)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1763,Z3830,Z7616⟩,⟨(R u76 Z467 76),(R u57 Z2095 57),(R (R Z5466 u91 91) u112 112),(R u76 Z467 76)⟩,⟨(R u65 Z853 65),(R u127 Z2439 127),(R Z5741 u124 124),(R u65 Z853 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R u121 Z2961 121),Z6874,(R (R Z1233 u84 84) u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1827,(R Z4228 u112 112),Z7825⟩,⟨(R u92 (R u76 Z580 76) 92),(R Z2185 u122 122),(R Z5540 u124 124),(R u92 (R u76 Z580 76) 92)⟩,⟨(R (R Z967 u84 84) u91 91),(R u121 Z2550 121),(R Z5794 u124 124),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1363 u28 28),(R u64 (R u62 Z3275 62) 64),Z6960,(R Z1363 u28 28)⟩⟩,⟨⟨(R u7 Z317 7),Z1902,(R Z4664 u112 112),(R u7 Z317 7)⟩,⟨Z646,Z2244,(R (R Z5610 u96 96) u112 112),Z646⟩,⟨Z1058,Z2667,(R Z5844 u112 112),Z1058⟩,⟨Z1554,Z3591,Z7070,Z1554⟩⟩,⟨⟨(R u71 Z364 71),(R u71 Z2010 71),(R Z5052 u124 124),(R u71 Z364 71)⟩,⟨Z704,Z2330,(R Z5663 u100 100),Z704⟩,⟨(R Z1126 u118 118),(R (R (R Z2743 u54 54) u55 55) u61 61),Z6780,(R Z1126 u118 118)⟩,⟨Z1723,Z3735,Z7412,Z1723⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1814 u100 100),Z3840,Z7705⟩,⟨(R u90 (R u76 Z478 76) 90),(R u121 Z2119 121),(R (R Z5479 u91 91) u124 124),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u20 Z865 20),(R Z2449 u112 112),(R Z5754 u112 112),(R u20 Z865 20)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u57 Z3020 57),Z6892,(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1831,(R Z4396 u112 112),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u76 Z588 76) 92),Z2196,(R Z5569 u112 112),(R u92 (R u76 Z588 76) 92)⟩,⟨(R u20 Z973 20),(R (R Z2581 u54 54) u58 58),Z5808,(R u20 Z973 20)⟩,⟨(R (R Z1469 u30 30) u61 61),(R u64 (R u62 Z3279 62) 64),Z6978,(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z1923,(R (R Z4959 u91 91) u112 112),(R u71 Z322 71)⟩,⟨Z653,Z2250,(R (R Z5625 u96 96) u112 112),Z653⟩,⟨Z1074,(R u20 Z2675 20),Z5854,Z1074⟩,⟨(R (R Z1600 u91 91) u96 96),Z3596,Z7105,(R (R Z1600 u91 91) u96 96)⟩⟩,⟨⟨(R u71 Z369 71),(R u119 (R u71 Z2019 71) 119),(R (R Z5240 u96 96) u112 112),(R u71 Z369 71)⟩,⟨(R u71 Z742 71),(R Z2345 u125 125),(R (R Z5678 u100 100) u124 124),(R u71 Z742 71)⟩,⟨(R u71 Z1163 71),(R (R Z2770 u118 118) u125 125),Z6810,(R u71 Z1163 71)⟩,⟨Z1730,Z3763,Z7483,Z1730⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1819,Z3861,Z7798⟩,⟨(R u90 Z483 90),(R u121 Z2126 121),(R (R (R Z5492 u91 91) u112 112) u124 124),(R u90 Z483 90)⟩,⟨(R u90 Z907 90),(R u57 Z2509 57),(R Z5771 u112 112),(R u90 Z907 90)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R u57 Z3033 57),Z6920,(R u92 (R u90 Z1316 90) 92)⟩⟩,⟨⟨Z267,Z1835,(R (R Z4442 u96 96) u112 112),Z267⟩,⟨(R u76 Z594 76),Z2226,(R Z5582 u124 124),(R u76 Z594 76)⟩,⟨(R u20 Z980 20),Z2596,(R Z5818 u112 112),(R u20 Z980 20)⟩,⟨(R Z1496 u125 125),Z3339,Z7012,(R Z1496 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z1954,(R Z5010 u124 124),(R u71 Z329 71)⟩,⟨(R (R Z676 u30 30) u46 46),Z2259,(R (R Z5634 u96 96) u112 112),(R (R Z676 u30 30) u46 46)⟩,⟨Z1082,(R u20 Z2682 20),(R Z5866 u124 124),Z1082⟩,⟨(R u65 Z1695 65),Z3677,Z7198,(R u65 Z1695 65)⟩⟩,⟨⟨(R u65 Z418 65),Z2041,(R Z5301 u124 124),(R u65 Z418 65)⟩,⟨Z774,(R u126 Z2382 126),(R Z5693 u100 100),Z774⟩,⟨(R u71 Z1172 71),(R u127 (R u119 Z2860 119) 127),Z6835,(R u71 Z1172 71)⟩,⟨Z1755,Z3782,Z7562,Z1755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1760 u100 100),Z3803,Z7610⟩,⟨(R u65 Z431 65),Z2083,(R (R Z5444 u91 91) u100 100),(R u65 Z431 65)⟩,⟨(R u65 Z847 65),(R Z2396 u112 112),(R Z5723 u124 124),(R u65 Z847 65)⟩,⟨Z1212,(R (R Z2930 u118 118) u128 128),Z6864,Z1212⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1824,Z3881,Z7810⟩,⟨(R Z545 u91 91),(R (R Z2162 u46 46) u58 58),(R (R Z5514 u96 96) u112 112),(R Z545 u91 91)⟩,⟨(R u20 Z922 20),(R u121 Z2542 121),(R Z5784 u124 124),(R u20 Z922 20)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),Z6942,(R u92 (R u90 Z1328 90) 92)⟩⟩,⟨⟨Z295,Z1874,(R Z4624 u112 112),Z295⟩,⟨Z635,(R Z2241 u123 123),(R (R (R Z5596 u96 96) u100 100) u124 124),Z635⟩,⟨Z1032,Z2637,(R Z5835 u124 124),Z1032⟩,⟨(R u126 (R u90 Z1544 90) 126),Z3574,Z7056,(R u126 (R u90 Z1544 90) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1974 u118 118),(R (R Z5040 u112 112) u124 124),(R u71 Z361 71)⟩,⟨Z699,(R (R Z2319 u46 46) u61 61),(R (R Z5648 u96 96) u124 124),Z699⟩,⟨Z1103,(R (R (R Z2717 u84 84) u100 100) u124 124),Z6737,Z1103⟩,⟨(R u65 Z1704 65),Z3713,Z7366,(R u65 Z1704 65)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1764 u100 100),Z3833,Z7623⟩,⟨(R u90 (R u76 Z469 76) 90),(R u121 Z2112 121),(R (R Z5471 u91 91) u124 124),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u65 Z854 65),(R u127 Z2443 127),Z5744,(R u65 Z854 65)⟩,⟨Z1235,(R u121 Z2962 121),Z6876,Z1235⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1828,(R Z4248 u124 124),Z7828⟩,⟨(R u92 (R u76 Z582 76) 92),(R Z2186 u122 122),(R Z5549 u124 124),(R u92 (R u76 Z582 76) 92)⟩,⟨(R (R Z968 u84 84) u91 91),(R u121 Z2551 121),(R Z5799 u112 112),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1364 u28 28),(R u64 (R u62 Z3276 62) 64),Z6965,(R Z1364 u28 28)⟩⟩,⟨⟨(R u71 Z318 71),Z1908,(R (R Z4666 u112 112) u124 124),(R u71 Z318 71)⟩,⟨Z647,Z2245,(R (R Z5615 u96 96) u124 124),Z647⟩,⟨Z1064,Z2669,(R (R Z5845 u112 112) u124 124),Z1064⟩,⟨Z1564,Z3593,Z7073,Z1564⟩⟩,⟨⟨(R u71 Z366 71),(R u119 (R u71 Z2013 71) 119),(R Z5054 u124 124),(R u71 Z366 71)⟩,⟨(R u7 Z716 7),Z2336,(R (R Z5665 u100 100) u112 112),(R u7 Z716 7)⟩,⟨(R Z1127 u118 118),(R (R Z2744 u54 54) u61 61),Z6782,(R Z1127 u118 118)⟩,⟨Z1724,Z3737,Z7421,Z1724⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1815 u100 100),Z3841,Z7708⟩,⟨(R u76 Z479 76),(R u121 Z2121 121),(R Z5485 u91 91),(R u76 Z479 76)⟩,⟨(R u20 Z877 20),(R u64 Z2460 64),Z5758,(R u20 Z877 20)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u57 Z3021 57),Z6897,(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1832,Z4408,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u76 Z589 76) 92),Z2207,(R (R Z5570 u112 112) u124 124),(R u92 (R u76 Z589 76) 92)⟩,⟨(R u20 Z974 20),(R (R Z2582 u54 54) u58 58),(R Z5809 u124 124),(R u20 Z974 20)⟩,⟨(R (R Z1470 u30 30) u61 61),(R u64 (R u62 Z3280 62) 64),Z6988,(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z1928,(R (R Z4964 u91 91) u124 124),(R u71 Z324 71)⟩,⟨Z654,Z2253,(R (R Z5630 u96 96) u124 124),Z654⟩,⟨Z1075,(R u20 Z2676 20),(R Z5855 u124 124),Z1075⟩,⟨(R u65 Z1689 65),Z3620,Z7126,(R u65 Z1689 65)⟩⟩,⟨⟨(R u71 Z370 71),(R u71 Z2021 71),(R (R Z5245 u96 96) u124 124),(R u71 Z370 71)⟩,⟨(R u71 Z745 71),(R Z2346 u125 125),(R (R Z5688 u100 100) u112 112),(R u71 Z745 71)⟩,⟨(R u71 Z1167 71),(R u127 (R u119 Z2853 119) 127),Z6811,(R u71 Z1167 71)⟩,⟨Z1743,Z3775,Z7497,Z1743⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1820,Z3862,Z7799⟩,⟨(R u90 Z485 90),(R u121 Z2128 121),(R (R Z5497 u91 91) u124 124),(R u90 Z485 90)⟩,⟨(R u90 Z908 90),(R u57 Z2512 57),(R (R Z5772 u112 112) u124 124),(R u90 Z908 90)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R u57 Z3034 57),Z6923,(R u92 (R u90 Z1317 90) 92)⟩⟩,⟨⟨Z287,Z1836,(R (R Z4444 u96 96) u112 112),Z287⟩,⟨Z599,(R Z2236 u123 123),(R Z5584 u124 124),Z599⟩,⟨(R u20 Z982 20),Z2602,(R (R Z5821 u112 112) u124 124),(R u20 Z982 20)⟩,⟨(R Z1498 u125 125),Z3384,Z7025,(R Z1498 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z1957,(R Z5019 u124 124),(R u71 Z330 71)⟩,⟨Z680,(R u76 Z2272 76),(R (R Z5635 u96 96) u112 112),Z680⟩,⟨Z1088,Z2683,Z6718,Z1088⟩,⟨(R u65 Z1698 65),Z3707,Z7294,(R u65 Z1698 65)⟩⟩,⟨⟨(R u65 Z422 65),Z2059,(R Z5305 u124 124),(R u65 Z422 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R u126 Z2384 126),(R (R Z5696 u100 100) u124 124),(R (R Z808 u96 96) u112 112)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R u119 Z2874 119),Z6856,(R u119 (R u71 Z1174 71) 119)⟩,⟨Z1756,Z3783,Z7584,Z1756⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11636 ok11636)
