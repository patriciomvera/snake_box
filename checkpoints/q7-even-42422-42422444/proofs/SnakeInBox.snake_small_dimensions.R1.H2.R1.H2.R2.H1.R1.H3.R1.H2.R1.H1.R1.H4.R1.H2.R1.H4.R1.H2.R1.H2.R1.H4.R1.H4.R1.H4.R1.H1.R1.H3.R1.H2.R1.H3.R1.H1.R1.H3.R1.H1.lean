import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s23032 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116560312827956) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 112158642536524) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 7969885243834116915238) (lf 13490512069) (lf 13490512069)) (lf 679987)) (node (node (lf 109960827576454) (lf 136355146301546) (lf 109960827576454) (lf 109960827576454)) (node (lf 11611177100) (lf 675614714117668872) (lf 11611177100) (lf 11611177100)) (lf 13758963857) (lf 3211535)) (node (node (lf 12013707411) (lf 136347898544168) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 7010456379322219577356) (lf 135802102669479) (lf 135802102669479)) (lf 48934106603593) (lf 3260741)) (node (node (lf 86322065875085) (lf 918834387998048310) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144030826654) (lf 7305658333195195957270) (lf 864796144030826654) (lf 864796144030826654)) (lf 7181492323) (lf 3252619))) (node (node (node (lf 1204359) (lf 12483035194) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 9150566962934502342742) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646729) (lf 7305793463174249873470) (lf 1646729) (lf 1646729)) (lf 2023543)) (node (node (lf 95118293082253) (lf 864776898818342940) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622121) (lf 7231871349203642138632) (lf 35737416622121) (lf 35737416622121)) (lf 14698569875) (lf 3195163)) (node (node (lf 99516339626117) (lf 7896107278036934131756) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558569) (lf 972854491231944716) (lf 35737953558569) (lf 35737953558569)) (lf 1117012018962530504) (lf 3457357)) (node (node (lf 2080595991) (lf 7896107285733515526202) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 7969876230037792391194) (lf 5033746499) (lf 5033746499)) (lf 195719848296484) (lf 1138784))) (node (node (node (lf 2483134469) (lf 116561923440716) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061861) (lf 125352782102624) (lf 31339370061861) (lf 31339370061861)) (lf 42336231399437) (lf 16712130745)) (node (node (lf 1302673) (lf 1053928083168247836) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 7969822176946659196936) (lf 12282388627) (lf 12282388627)) (lf 9003002018649834406036) (lf 3195179)) (node (node (lf 118208171532435) (lf 1116987273641721900) (lf 118208171532435) (lf 118208171532435)) (node (lf 1414162721943142426) (lf 7305631310497920057364) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 999920078253867210) (lf 3490139)) (node (node (lf 1318945) (lf 1053947874377547840) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 882795691481890852) (lf 55531042054213) (lf 55531042054213)) (lf 1108012517094375590) (lf 112160655638556))) (node (node (node (lf 188423) (lf 128657222615126) (lf 188423) (lf 188423)) (node (lf 129205167022243) (lf 1103503964429336596) (lf 129205167022243) (lf 129205167022243)) (lf 5302214727) (lf 3227907)) (node (node (lf 3288473613) (lf 954873077803057192) (lf 3288473613) (lf 3288473613)) (node (lf 1098977826827436180) (lf 6051198665889813790732) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 135804250415255) (lf 3359031)) (node (node (lf 120409073901723) (lf 963869284760207412) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705591) (lf 972858889278455828) (lf 69823216705591) (lf 69823216705591)) (lf 105785658228184424664121374) (lf 3539303)) (node (node (lf 2885984291) (lf 1035937872303882312) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 6789167522324991524902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1630361895557480490) (lf 786472)))) (node (node (node (node (lf 155655) (lf 126455917625396) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 1053954471447314508) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564270279) (lf 8191327239711350259754) (lf 14564270279) (lf 14564270279)) (lf 2007219)) (node (node (lf 352267) (lf 810733698323644444) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 6125057697579801018376) (lf 4228259887) (lf 4228259887)) (lf 1728595) (lf 3326223)) (node (node (lf 14161207443) (lf 810742497369554988) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 6051252709085342334988) (lf 105015642742935) (lf 105015642742935)) (lf 66526426882121) (lf 3227975)) (node (node (lf 121506840682645) (lf 8486466144289054965814) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738356228129) (lf 7969849206241004863510) (lf 35738356228129) (lf 35738356228129)) (lf 15369789603) (lf 3187075))) (node (node (node (lf 1335435) (lf 109964048269376) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 8486529212276024311894) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 8191327250706466537534) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523800631)) (node (node (lf 6346382602072256233604) (lf 7896161312436369653788) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215841098488869093392) (lf 747672312316477448) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1531272257522516036) (lf 3473693)) (node (node (lf 810733704834072708) (lf 8633995055385167888428) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023593) (lf 6051225691885624573972) (lf 66524816023593) (lf 66524816023593)) (lf 136354006204616) (lf 3391829)) (node (node (lf 6375596055) (lf 900825487046672448) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 7969849211738563002400) (lf 13624713411) (lf 13624713411)) (lf 1099004218327990436) (lf 1032203))) (node (node (node (lf 9463472261) (lf 117661971955796) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1117021358502264928) (lf 1400875) (lf 1400875)) (lf 13758980293) (lf 8523735135)) (node (node (lf 1433739) (lf 94564442800168) (lf 1433739) (lf 1433739)) (node (lf 1482805) (lf 7969849198544423469064) (lf 1482805) (lf 1482805)) (lf 1761367) (lf 3326251)) (node (node (lf 963857191810515078) (lf 9150638997438796218412) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 104466155454634) (lf 738671705970737172) (lf 104466155454634) (lf 104466155454634)) (lf 14832853197) (lf 3318163)) (node (node (lf 10625612834976808796176) (lf 954873078608461896) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377182403) (lf 7969822192339821985828) (lf 125908377182403) (lf 125908377182403)) (lf 2040039) (lf 10469769244))) (node (node (node (lf 1237127) (lf 14630764634) (lf 1237127) (lf 1237127)) (node (lf 8633913990596238000266) (lf 5682227753418909384712) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 7449731143) (lf 3178761)) (node (node (lf 9731940489) (lf 1053952271081603112) (lf 9731940489) (lf 9731940489)) (node (lf 31339772698647) (lf 6789068428839538032652) (lf 31339772698647) (lf 31339772698647)) (lf 135804653068487) (lf 3178809)) (node (node (lf 8043618171440365453450) (lf 1116991671688233012) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96114251522628260181950494) (lf 882786898207604756) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 122610177982670) (lf 3506539)) (node (node (lf 12013838499) (lf 9150620998433449492552) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 972868784883105830) (lf 127007486173379) (lf 127007486173379)) (lf 15772237994) (lf 16643981352)))) (node (node (node (node (lf 286739) (lf 102266795671606) (lf 286739) (lf 286739)) (node (lf 810742502000967812) (lf 1053958868151566420) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 119310502125705) (lf 101162452189232) (lf 119310502125705) (lf 119310502125705)) (lf 1859795)) (node (node (lf 1400971) (lf 8412490002516081475612) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 7231862342004387381256) (lf 7449468971) (lf 7449468971)) (lf 14430150867) (lf 3277077)) (node (node (lf 1220629) (lf 819749696624312364) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 7231844329804901122060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66526963769417) (lf 3490121)) (node (node (lf 990879889489084564) (lf 1053942375477149750) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953567416) (lf 6272613645666841002010) (lf 12953567416) (lf 12953567416)) (lf 15772442819) (lf 3178881))) (node (node (node (lf 1597603) (lf 112163608428616) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 1117012562409160794) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 8191327257303536304202) (lf 120410416455883) (lf 120410416455883)) (lf 16712130791)) (node (node (lf 7527046286980775231620) (lf 8043744272225569259548) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 828737101985349640) (lf 3691421747) (lf 3691421747)) (lf 119311307530437) (lf 3244321)) (node (node (lf 7822230220957683957892) (lf 963864884700430380) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136902151184567) (lf 7231817312605183361044) (lf 136902151184567) (lf 136902151184567)) (lf 1558297154224275482) (lf 3539285)) (node (node (lf 12819112095) (lf 9150539929242110165056) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 747687701318516772) (lf 14161600707) (lf 14161600707)) (lf 13208400238163494748198) (lf 102263909990440))) (node (node (node (lf 10000375941) (lf 126458065109076) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 1117018060370149476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 112713566560397) (lf 1040481)) (node (node (lf 1695879) (lf 94566456066088) (lf 1695879) (lf 1695879)) (node (lf 1387139475112755220) (lf 7969885227341442498568) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 52232641372183) (lf 3244337)) (node (node (lf 1269787) (lf 864790092957876276) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 738671710131486740) (lf 855786745484361882) (lf 855786745484361882)) (lf 14832738461) (lf 3391845)) (node (node (lf 106113677893777) (lf 963880277863219272) (lf 106113677893777) (lf 106113677893777)) (node (lf 7822338331541218279556) (lf 8191237164420267802660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1876169) (lf 136349911810076))) (node (node (node (lf 9740061023700435124228) (lf 16643981408) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131661) (lf 5903624711100845686792) (lf 26941055131661) (lf 26941055131661)) (lf 1827023) (lf 3293449)) (node (node (lf 1187977) (lf 1026937269984591912) (lf 1187977) (lf 1187977)) (node (lf 93694038668630720082395158) (lf 7453151215494289850380) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 9076798002144061571270) (lf 3244351)) (node (node (lf 18143888236557) (lf 1053941277307781172) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 7010456384819777716246) (lf 106115691372719) (lf 106115691372719)) (lf 122609909481630) (lf 3309935)) (node (node (lf 15235080355) (lf 954875277631717452) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489772093574) (lf 7305739406784581795878) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 69826438324303) (lf 116559775957036)))) (node (node (node (node (lf 1138821) (lf 12214599734) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 9150639019429028773972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 972885277557686320) (lf 13490495625) (lf 13490495625)) (lf 2040053)) (node (node (lf 80999653353768227677749252) (lf 810733703289798684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 6272640657369000624136) (lf 11745452199) (lf 11745452199)) (lf 14698602707) (lf 3277079)) (node (node (lf 10182981059645553156100) (lf 9150449846254446313516) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1515577) (lf 7969732107153134878732) (lf 1515577) (lf 1515577)) (lf 119311441764553) (lf 3260747)) (node (node (lf 2214846491) (lf 1053942376819408950) (lf 2214846491) (lf 2214846491)) (node (lf 12953518240) (lf 7969714100451206758426) (lf 12953518240) (lf 12953518240)) (lf 195719848542276) (lf 12214951990))) (node (node (node (lf 1409359877) (lf 13422559304) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 1117012562812010586) (lf 22542605918217) (lf 22542605918217)) (lf 8634004080183119200394) (lf 16577781943)) (node (node (lf 253963) (lf 1053928081825988636) (lf 253963) (lf 253963)) (node (lf 12148170915) (lf 972852292208689160) (lf 12148170915) (lf 12148170915)) (lf 121510599237781) (lf 3260711)) (node (node (lf 10256777031044682629126) (lf 8634058105779951190060) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 6125039689778361270292) (lf 1531963) (lf 1531963)) (lf 121510733373595) (lf 3342681)) (node (node (lf 14966579355) (lf 1116998268757999680) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 7969741127546529169444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16577781927) (lf 10469310492))) (node (node (node (lf 13221666949) (lf 119861129461846) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 1103473178103300116) (lf 102815948431523) (lf 102815948431523)) (lf 14832738445) (lf 794689)) (node (node (lf 7600842271574581133446) (lf 100064014286888) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101716973625493) (lf 972852293685411848) (lf 101716973625493) (lf 101716973625493)) (lf 122610110881991) (lf 3424565)) (node (node (lf 85232590957989897410068490) (lf 918833288486420532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 7305658332095684329492) (lf 35738356211759) (lf 35738356211759)) (lf 53332690001999) (lf 3539301)) (node (node (lf 105563922088080) (lf 9150548940839411433544) (lf 105563922088080) (lf 105563922088080)) (node (lf 1630279) (lf 8191264186018032074788) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 12482723880))) (node (node (node (lf 79174032212100) (lf 15301853284) (lf 79174032212100) (lf 79174032212100)) (node (lf 95119232770189) (lf 7969660047360073564168) (lf 95119232770189) (lf 95119232770189)) (lf 13893214409) (lf 3244301)) (node (node (lf 1812111379) (lf 136347495694376) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957911) (lf 5682272791614206427148) (lf 101717107957911) (lf 101717107957911)) (lf 9076798002144061472918) (lf 3547567)) (node (node (lf 1279039888305586188) (lf 900819987475267638) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 7084410014100092207262) (lf 7231862349700968775702) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 6510338081) (lf 3391859)) (node (node (lf 29140078338083) (lf 963882478899740748) (lf 29140078338083) (lf 29140078338083)) (node (lf 40136939708425) (lf 828753598283710502) (lf 40136939708425) (lf 40136939708425)) (lf 110621361574202983892762670) (lf 126455380754476))))) (node (node (node (node (node (lf 155653) (lf 119858847760436) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 9150611993433217990732) (lf 99517413499043) (lf 99517413499043)) (node (lf 119310502125765) (lf 8191327237512327004198) (lf 119310502125765) (lf 119310502125765)) (lf 1666396739890462770)) (node (node (lf 109960827576452) (lf 15704506474) (lf 109960827576452) (lf 109960827576452)) (node (lf 1433647) (lf 7969669054559328321544) (lf 1433647) (lf 1433647)) (lf 1679505) (lf 3244303)) (node (node (lf 14161191059) (lf 7379508371979579588652) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 7231817308207136849932) (lf 105015642841255) (lf 105015642841255)) (lf 66526426882133) (lf 3342661)) (node (node (lf 121506572230805) (lf 954863185017077814) (lf 121506572230805) (lf 121506572230805)) (node (lf 860289795624386718) (lf 891795194289455126) (lf 860289795624386718) (lf 860289795624386718)) (lf 15504023779) (lf 3375481))) (node (node (node (lf 1335431) (lf 125356808634426) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 1026938369496318038) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270217) (lf 7969876249829001691198) (lf 14564270217) (lf 14564270217)) (lf 8121147479)) (node (node (lf 112711552868493) (lf 900805695837372444) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605737) (lf 7305658325498614562824) (lf 35737416605737) (lf 35737416605737)) (lf 8043744303020015894674) (lf 3244315)) (node (node (lf 117108525670533) (lf 8412616112101741101100) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136297) (lf 7969876222341210996748) (lf 66524279136297) (lf 66524279136297)) (lf 119311374647496) (lf 3490125)) (node (node (lf 4228112411) (lf 1026922978078392378) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 6789149504627947126816) (lf 5570617411) (lf 5570617411)) (lf 15369789637) (lf 15301959780))) (node (node (node (lf 4630618117) (lf 13690994764) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 1053968763756265568) (lf 26940786647049) (lf 26940786647049)) (lf 182524098199620) (lf 16711884985)) (node (node (lf 1433745) (lf 1116978477951549468) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 828737105609293832) (lf 12550824099) (lf 12550824099)) (lf 9002984002601856041108) (lf 3244331)) (node (node (lf 118209782145171) (lf 94566456492076) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911276715) (lf 7969714097152671875092) (lf 105015911276715) (lf 105015911276715)) (lf 999920078253867162) (lf 3162463)) (node (node (lf 35736342749213) (lf 1116998269160849472) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042086981) (lf 891802890870849572) (lf 55531042086981) (lf 55531042086981)) (lf 1892581) (lf 116558702215196))) (node (node (node (lf 319495) (lf 136353804124246) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 1103489671851704356) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 6375989323) (lf 3252619)) (node (node (lf 2214731785) (lf 963880277192015912) (lf 2214731785) (lf 2214731785)) (node (lf 1098979476296204436) (lf 6124985642184786214924) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 122609976631495) (lf 3408183)) (node (node (lf 6862900449933387776138) (lf 981883683269722164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 999880487445331988) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 105785658223678075989245982) (lf 3359083)) (node (node (lf 2886000675) (lf 1053952271081799752) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 828753594659766310) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 129207851638955) (lf 15301640232)))) (node (node (node (node (lf 155659) (lf 128654940913716) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 1117004866230616140) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646791) (lf 882806686598234160) (lf 1646791) (lf 1646791)) (lf 2023651)) (node (node (lf 614411) (lf 1026906483658653724) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 738665108900970504) (lf 7449485359) (lf 7449485359)) (lf 5839167571) (lf 3178773)) (node (node (lf 12013756563) (lf 8412526040109193527340) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 6125039685380314759180) (lf 135802505322663) (lf 135802505322663)) (lf 53332287332425) (lf 3260743)) (node (node (lf 121506840682637) (lf 963870384271835190) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356162593) (lf 8191210135125922136086) (lf 35738356162593) (lf 35738356162593)) (lf 15772475619) (lf 3219847))) (node (node (node (lf 1597579) (lf 12885688384) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 1026938371241181270) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 891820485741428804) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986798679)) (node (node (lf 7526974222789667537028) (lf 8043735265026314502172) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215908654132681342992) (lf 765686706665242632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1531272257522515988) (lf 3522845)) (node (node (lf 954848892909928580) (lf 918828890439909420) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11511308769138242404392) (lf 6125012668180596998164) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 1794139) (lf 3424597)) (node (node (lf 6375858207) (lf 9150503900445091135552) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 7969876233336327274528) (lf 14161584323) (lf 14161584323)) (lf 1892455) (lf 1138814))) (node (node (node (lf 10000343173) (lf 119860995244116) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 128651317035104) (lf 58827831877675) (lf 58827831877675)) (lf 14832738507) (lf 8523604031)) (node (node (lf 1695883) (lf 1026915279751708712) (lf 1695883) (lf 1695883)) (node (lf 1387139475112869924) (lf 8191210127429340741640) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 52232775721031) (lf 3522861)) (node (node (lf 963870385950048390) (lf 1053936879261270060) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 104466155454618) (lf 7305649324896429572116) (lf 104466155454618) (lf 104466155454618)) (lf 14832853149) (lf 3342687)) (node (node (lf 10625756950164884652048) (lf 8634031099575349706824) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377247941) (lf 8191210142822503530532) (lf 125908377247941) (lf 125908377247941)) (lf 1892553) (lf 125354795368476))) (node (node (node (lf 1368199) (lf 15301640288) (lf 1368199) (lf 1368199)) (node (lf 8633913991695749628042) (lf 5903588682303826657288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 7449862223) (lf 3211529)) (node (node (lf 10805715085) (lf 954875276826345512) (lf 10805715085) (lf 10805715085)) (node (lf 34638307680295) (lf 7010429357724455305228) (lf 34638307680295) (lf 34638307680295)) (lf 122609976533143) (lf 3359035)) (node (node (lf 8043618172539877081226) (lf 98964503003188) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405495) (lf 8191246162823429537812) (lf 106115691405495) (lf 106115691405495)) (lf 1004422578034032798) (lf 3539307)) (node (node (lf 15235063971) (lf 9150639012831959007304) (lf 15235063971) (lf 15235063971)) (node (lf 7896134315035445444742) (lf 91266847473702) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 129207784521898) (lf 1032232)))) (node (node (node (node (lf 548883) (lf 105565330604086) (lf 548883) (lf 548883)) (node (lf 1026919682631049378) (lf 1117009263874277460) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13490512009) (lf 972881979022753840) (lf 13490512009) (lf 13490512009)) (lf 1859763)) (node (node (lf 1663115) (lf 774704906270769180) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 7305649318299359805448) (lf 4228243495) (lf 4228243495)) (lf 14698586323) (lf 3162391)) (node (node (lf 46732801187861) (lf 9150404810258172526636) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 7305631306099873546252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12691792317210438565960) (lf 3162443)) (node (node (lf 990878240020267148) (lf 1116992771199860790) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624272032) (lf 7010483408616565243930) (lf 106115624272032) (lf 106115624272032)) (lf 15772442787) (lf 10469212167))) (node (node (node (lf 7158066364012550996100) (lf 116561655005256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 119855223930970) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 999917871914795096) (lf 120410282221763) (lf 120410282221763)) (lf 16712130775)) (node (node (lf 253969) (lf 981870489130188828) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 855758700152225800) (lf 3959857203) (lf 3959857203)) (lf 121510330785941) (lf 3277089)) (node (node (lf 954862087519248516) (lf 8634040091381441675308) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136902151184565) (lf 7305604288900155785236) (lf 136902151184565) (lf 136902151184565)) (lf 1558295504352788506) (lf 3490135)) (node (node (lf 14966595743) (lf 954868682575216704) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 6789149506826970382372) (lf 15235342531) (lf 15235342531)) (lf 15504007367) (lf 128652189450280))) (node (node (node (lf 11074117765) (lf 128657088397396) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 1053968765098475622) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 121509793849485) (lf 1040449)) (node (node (lf 1433759) (lf 98962489376808) (lf 1433759) (lf 1433759)) (node (lf 101716973740197) (lf 891787500392595464) (lf 101716973740197) (lf 101716973740197)) (lf 103367511432038939215151174) (lf 3309873)) (node (node (lf 50031738724379) (lf 7896107282434980642868) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 747678905225494548) (lf 1564735) (lf 1564735)) (lf 1826911) (lf 3424613)) (node (node (lf 864779649745649808) (lf 8412679177889687191624) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8412634141899923931268) (lf 7969885242734605287460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16711983305) (lf 10470015004))) (node (node (node (lf 9740205138888510980100) (lf 1032288) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 6051198663690790535176) (lf 24741897609229) (lf 24741897609229)) (lf 13893198023) (lf 3326217)) (node (node (lf 1319057) (lf 119853210615848) (lf 1319057) (lf 1319057)) (node (lf 93696104730989123407855654) (lf 7969660049559096819724) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8191327264458147414166) (lf 3277119)) (node (node (lf 15944730714125) (lf 1116991672091082804) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 8191048005539336503318) (lf 106115691372703) (lf 106115691372703)) (lf 1004422578034032798) (lf 3342703)) (node (node (lf 12013887651) (lf 954875279644983372) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 7453313359374526644262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13503516619794991923246) (lf 117659287601196)))) (node (node (node (node (lf 1204357) (lf 125356540198966) (lf 1204357) (lf 1204357)) (node (lf 1026919682631049348) (lf 1053958869493825620) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119310502109321) (lf 972886377069330480) (lf 119310502109321) (lf 119310502109321)) (lf 2007269)) (node (node (lf 81000833945388945089052676) (lf 819740902544556060) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 747672308155727880) (lf 12819226795) (lf 12819226795)) (lf 14430134467) (lf 3293463)) (node (node (lf 99516339626131) (lf 864785694911365164) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 6789149493632830849036) (lf 35737953558581) (lf 35737953558581)) (lf 136903762043093) (lf 3342667)) (node (node (lf 2214846487) (lf 1116992771602710582) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 6789149501329412243482) (lf 1597507) (lf 1597507)) (lf 195719848542244) (lf 12483387450))) (node (node (node (lf 2483101701) (lf 125357748158536) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061863) (lf 1035953265466703968) (lf 31339370061863) (lf 31339370061863)) (lf 8634058124478226456714) (lf 16577650871)) (node (node (lf 647199) (lf 1116978477548699676) (lf 647199) (lf 647199)) (node (lf 12148170899) (lf 74774173057032) (lf 12148170899) (lf 12148170899)) (lf 119311307415701) (lf 3309863)) (node (node (lf 10256777044238822162438) (lf 981879285223211052) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576050203) (lf 6272613642368306118676) (lf 34638576050203) (lf 34638576050203)) (lf 122610245066955) (lf 3359067)) (node (node (lf 12819095703) (lf 105561572769856) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 7231889378995314442276) (lf 1613893) (lf 1613893)) (lf 15503777959) (lf 94568469331996))) (node (node (node (lf 13221798021) (lf 14362083414) (lf 13221798021) (lf 13221798021)) (node (lf 129204227498147) (lf 1103486372243030036) (lf 129204227498147) (lf 129204227498147)) (lf 121509793800333) (lf 1729451534196670528)) (node (node (lf 1187857) (lf 864793387331960872) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319140) (lf 5534689831825006821388) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 122610110881943) (lf 3473717)) (node (node (lf 120407060603027) (lf 954862083492184116) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956087) (lf 7969741118750436147220) (lf 69823350956087) (lf 69823350956087)) (lf 69825498701911) (lf 3359079)) (node (node (lf 105563922071696) (lf 963880279876485192) (lf 105563922071696) (lf 105563922071696)) (node (lf 56630687899719) (lf 8191327236412815376420) (lf 56630687899719) (lf 56630687899719)) (lf 61030076604459) (lf 12885426216))) (node (node (node (lf 900799099506311300) (lf 128658296356966) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119165653132) (lf 8191020976244990836744) (lf 95119165653132) (lf 95119165653132)) (lf 1695949) (lf 3260685)) (node (node (lf 1812127763) (lf 8456503336) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 6051225687487578062860) (lf 105015777091751) (lf 105015777091751)) (lf 9076798001593970114710) (lf 3178821)) (node (node (lf 88521223397525) (lf 900819989488533558) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144299327662) (lf 8191093041535610290198) (lf 864796144299327662) (lf 864796144299327662)) (lf 1859683) (lf 3424627)) (node (node (lf 29140078370853) (lf 1026932871938179148) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964745) (lf 8191210143922015158310) (lf 48933166964745) (lf 48933166964745)) (lf 974931) (lf 128654404042796))))) (node (node (node (node (node (lf 286725) (lf 12080382004) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 1026932873683042380) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 828755793683021866) (lf 13490512069) (lf 13490512069)) (lf 2023669)) (node (node (lf 106507) (lf 16644030584) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 5903651732698609958920) (lf 3288719403) (lf 3288719403)) (lf 1646737) (lf 3260687)) (node (node (lf 10403111059) (lf 7527082324569524437036) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 7305604284502109274124) (lf 105015642841239) (lf 105015642841239)) (lf 53332287348809) (lf 3162439)) (node (node (lf 121506572230797) (lf 963870382258569270) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 999881586956959766) (lf 1581121) (lf 1581121)) (lf 15772459235) (lf 3408249))) (node (node (node (lf 1597575) (lf 128655343566906) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 1117010363385905238) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 7969885257028256448574) (lf 1663051) (lf 1663051)) (lf 8121147447)) (node (node (lf 112711552835717) (lf 918820092333621276) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055115281) (lf 7453232278088559411208) (lf 26941055115281) (lf 26941055115281)) (lf 1744981) (lf 3277083)) (node (node (lf 117110136348821) (lf 8633977040986658373676) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953542185) (lf 5682272796012252938260) (lf 35737953542185) (lf 35737953542185)) (lf 1117012018962530504) (lf 3539277)) (node (node (lf 6375596059) (lf 1116994970625966138) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 7969741125347505913888) (lf 6644359235) (lf 6644359235)) (lf 15369789605) (lf 16644137080))) (node (node (node (lf 2483200005) (lf 125358016593996) (lf 2483200005) (lf 2483200005)) (node (lf 31338833158153) (lf 1117019159478976608) (lf 31338833158153) (lf 31338833158153)) (lf 182524098199564) (lf 1121531563521802424)) (node (node (lf 1695889) (lf 900814488306286632) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 7231979435594699227144) (lf 12550824083) (lf 12550824083)) (lf 9003002017000365523092) (lf 3260715)) (node (node (lf 118209782210711) (lf 9150611975841031946284) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015911276699) (lf 6125057704176870785044) (lf 105015911276699) (lf 105015911276699)) (lf 990912328639266970) (lf 3211615)) (node (node (lf 53328528777233) (lf 918844281589432392) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926090784102505085681668) (lf 972867685371478052) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16711999717) (lf 117658213859356))) (node (node (node (lf 581639) (lf 14362329174) (lf 581639) (lf 581639)) (node (lf 8633859947400709554314) (lf 1103483074916057126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 7449731147) (lf 3318163)) (node (node (lf 3288473609) (lf 109957605818408) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 6272559594774731063308) (lf 1499191) (lf 1499191)) (lf 122609976631447) (lf 3473719)) (node (node (lf 8043492070650799079562) (lf 1026919677798645812) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251527134608856825886) (lf 7969876226739257507860) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 122610245099727) (lf 3441003)) (node (node (lf 11208532131) (lf 1117002666804510792) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 891803990382477350) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15772434634) (lf 15435874344)))) (node (node (node (node (lf 286731) (lf 136351522422836) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 963886874932985940) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512009) (lf 909828284765110320) (lf 13490512009) (lf 13490512009)) (lf 2023635)) (node (node (lf 1155211) (lf 6641602571436743295004) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 6789140484234552836104) (lf 3154468903) (lf 3154468903)) (lf 6107603027) (lf 3195157)) (node (node (lf 14161240211) (lf 8486313016404165951532) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 6272613637970259607564) (lf 135801968320663) (lf 135801968320663)) (lf 66526963769429) (lf 3293511)) (node (node (lf 121506572181645) (lf 981884780768084022) (lf 121506572181645) (lf 121506572181645)) (node (lf 35737953509409) (lf 6051252716781923729434) (lf 35737953509409) (lf 35737953509409)) (lf 15504007363) (lf 3416479))) (node (node (node (lf 1335443) (lf 125357211287616) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 1117010363788755030) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385855918090) (lf 8191327254005001420868) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7986798647)) (node (node (lf 7527046280383705464964) (lf 954848889352650780) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681310224) (lf 6789167505832317108232) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1531270608053633044) (lf 3178785)) (node (node (lf 954862087519248530) (lf 954857685445673004) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115288719541) (lf 6272586620770541846548) (lf 106115288719541) (lf 106115288719541)) (lf 52232909840411) (lf 3473749)) (node (node (lf 10805829787) (lf 918839885556187200) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 7969885240535582031904) (lf 15235326147) (lf 15235326147)) (lf 61029808136231) (lf 94567328481320))) (node (node (node (lf 11074084997) (lf 14227865684) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 136347898544224) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 13758980237) (lf 69826438225983)) (node (node (lf 1302663) (lf 1053936877918584872) (lf 1302663) (lf 1302663)) (node (lf 1387139475112869908) (lf 7969876220142187741192) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 52232775720983) (lf 3178801)) (node (node (lf 963870386419851398) (lf 1116987274044571692) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 104466155389082) (lf 7969732111551181389844) (lf 104466155389082) (lf 104466155389082)) (lf 14832804045) (lf 3514795)) (node (node (lf 10625756967207516225552) (lf 954873080621727816) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377182341) (lf 7453367401470543560740) (lf 125908377182341) (lf 125908377182341)) (lf 16711999689) (lf 126454307012636))) (node (node (node (lf 1630343) (lf 15435874400) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 7969624018563054534664) (lf 1417261) (lf 1417261)) (lf 1695947) (lf 3227913)) (node (node (lf 1187981) (lf 1026932871938015272) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 7231790286609372577804) (lf 34638307581975) (lf 34638307581975)) (lf 135804653068439) (lf 3473723)) (node (node (lf 1286173) (lf 1026919679543509044) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 8191327227616722354196) (lf 106115691405487) (lf 106115691405487)) (lf 122610177982622) (lf 3260783)) (node (node (lf 11476983971) (lf 1053952272424058952) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 7010591501604692099110) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 69826438324327) (lf 98967589650476)))) (node (node (node (node (lf 548899) (lf 116560447045686) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 116556689047636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 999903577189630000) (lf 14564270277) (lf 14564270277)) (lf 1728691)) (node (node (lf 1155085) (lf 810733701276532764) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 7969732104954111623176) (lf 7449468967) (lf 7449468967)) (lf 14295916739) (lf 3211543)) (node (node (lf 10182836931262867980292) (lf 819749698637578284) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076626847213796245654) (lf 7969714092754625363980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12691900407449987498068) (lf 3195211)) (node (node (lf 990879889489035404) (lf 100064014630966) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12953567392) (lf 7231844337501482516506) (lf 12953567392) (lf 12953567392)) (lf 8634112179769926238370) (lf 10470121500))) (node (node (node (lf 1089541) (lf 117661166649416) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 1026940570264436826) (lf 26940786663461) (lf 26940786663461)) (lf 129206375243971) (lf 16712130743)) (node (node (lf 385041) (lf 1026906483659112476) (lf 385041) (lf 385041)) (node (lf 12282405043) (lf 891787497708060680) (lf 12282405043) (lf 12282405043)) (lf 117112149942421) (lf 3162407)) (node (node (lf 1237015) (lf 963864886713696300) (lf 1237015) (lf 1237015)) (node (lf 136351858475188) (lf 7969687075554907602964) (lf 136351858475188) (lf 136351858475188)) (lf 122610379350219) (lf 3178841)) (node (node (lf 10671579287) (lf 1026926274868412480) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 7231871364596804927524) (lf 14161633475) (lf 14161633475)) (lf 15504007335) (lf 8456044555))) (node (node (node (lf 13221601413) (lf 136353669906516) (lf 13221601413) (lf 13221601413)) (node (lf 102816082665643) (lf 1117021358905032810) (lf 102816082665643) (lf 102816082665643)) (lf 14832738501) (lf 991329)) (node (node (lf 1695903) (lf 98964502642728) (lf 1695903) (lf 1695903)) (node (lf 101716973740181) (lf 7969903241739952013320) (lf 101716973740181) (lf 101716973740181)) (lf 119311441748167) (lf 3375413)) (node (node (lf 85231410240267290920763402) (lf 900818889976905780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 6789149498030877360148) (lf 35738356244535) (lf 35738356244535)) (lf 53332690034775) (lf 3457381)) (node (node (lf 88521290514576) (lf 8486466154184659615816) (lf 88521290514576) (lf 88521290514576)) (node (lf 8412670170696942895236) (lf 8191246171619522560036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2040009) (lf 11543085096))) (node (node (node (lf 79791760605864921497911300) (lf 126459138850916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 6124985639985762959368) (lf 26941055082509) (lf 26941055082509)) (lf 14966972619) (lf 3178765)) (node (node (lf 1204243) (lf 125351037239336) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 8191020978444014092300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 9076798002144061571222) (lf 3309887)) (node (node (lf 18143888187405) (lf 864791190456238134) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 6125057705276382412822) (lf 105015911309487) (lf 105015911309487)) (lf 6510338137) (lf 3482023)) (node (node (lf 15235113123) (lf 963882476886474828) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 7969822193439333613606) (lf 1646665) (lf 1646665)) (lf 13503584176538449985582) (lf 119858310889516)))) (node (node (node (node (lf 1335429) (lf 12214845494) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 1117009264277127252) (lf 56628540153895) (lf 56628540153895)) (node (lf 1777865) (lf 999907975236206640) (lf 1777865) (lf 1777865)) (lf 2007253)) (node (node (lf 81000834017446539126980612) (lf 7527136358968959959068) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 6789149491433807593480) (lf 12819226791) (lf 12819226791)) (lf 14430134419) (lf 3326231)) (node (node (lf 117108525670547) (lf 7527172396562072010796) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772813353) (lf 7969741114352389636108) (lf 31339772813353) (lf 31339772813353)) (lf 136903762043081) (lf 3375437)) (node (node (lf 4228128799) (lf 864793389479493690) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 7969741122048971030554) (lf 4765294659) (lf 4765294659)) (lf 1603336999258325028) (lf 12886040640))) (node (node (node (lf 4630585349) (lf 136352864600136) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 1053967664244621408) (lf 26940786663433) (lf 26940786663433)) (lf 8634058124478159274122) (lf 2039929)) (node (node (lf 81605370723245044590002182) (lf 85770363469852) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550856883) (lf 7231952413996934955016) (lf 12550856883) (lf 12550856883)) (lf 121510330671253) (lf 3326247)) (node (node (lf 10256777044239291965446) (lf 1026915279752134700) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1414164371814629418) (lf 7010483405318030360596) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 122610245066907) (lf 3440987)) (node (node (lf 14966579351) (lf 1026926276613275712) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 7969759141945038684196) (lf 46734412161093) (lf 46734412161093)) (lf 127008828350631) (lf 100066027552796))) (node (node (node (lf 7231862348606289805445) (lf 125358687682646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129205167038635) (lf 1103489670777962516) (lf 129205167038635) (lf 129205167038635)) (lf 990904631520952460) (lf 3187075)) (node (node (lf 1140957193) (lf 1053944574500093992) (lf 1140957193) (lf 1140957193)) (node (lf 1098979476296319124) (lf 5682263784414951669772) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 135804250415303) (lf 3506485)) (node (node (lf 120409073885339) (lf 954862085505450036) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956063) (lf 8191102047635353419796) (lf 69823350956063) (lf 69823350956063)) (lf 69825364451415) (lf 3408231)) (node (node (lf 1335331) (lf 981894676372734024) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 972867686848200740) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1630363545429098570) (lf 13422362664))) (node (node (node (lf 900799099506311300) (lf 136354877866086) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611226276) (lf 6051207670890045292552) (lf 11611226276) (lf 11611226276)) (lf 1695945) (lf 3293453)) (node (node (lf 10134659219) (lf 125352782102568) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 6125012663782550487052) (lf 105015777091735) (lf 105015777091735)) (lf 1777753) (lf 3195205)) (node (node (lf 88521223397517) (lf 918834385984782390) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144299327646) (lf 747680004737122326) (lf 864796144299327646) (lf 864796144299327646)) (lf 6913040483) (lf 3473779)) (node (node (lf 55528357437477) (lf 1053954470105055308) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166948361) (lf 7305793449980110340134) (lf 48933166948361) (lf 48933166948361)) (lf 974899) (lf 100067638165556))))) (node (node (node (node (node (lf 548869) (lf 125356405981236) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 9150639015030982262860) (lf 125906229436579) (lf 125906229436579)) (node (lf 110514274869385) (lf 972870983906361386) (lf 110514274869385) (lf 110514274869385)) (lf 2007251)) (node (node (lf 221195) (lf 774704900767809564) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 7969714090555602108424) (lf 3288719399) (lf 3288719399)) (lf 113263389507728) (lf 3293455)) (node (node (lf 12013723795) (lf 7822230229749414133804) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 7969687071156861091852) (lf 100617327796375) (lf 100617327796375)) (lf 66526963769431) (lf 3211591)) (node (node (lf 88521223348365) (lf 8412679167994082541622) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356228145) (lf 7305766419586253045782) (lf 35738356228145) (lf 35738356228145)) (lf 15369789635) (lf 3449251))) (node (node (node (lf 1204363) (lf 12483280954) (lf 1204363) (lf 1204363)) (node (lf 127005338427555) (lf 117656200675414) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829979623499) (lf 8191246185913173721150) (lf 58829979623499) (lf 58829979623499)) (lf 8523800679)) (node (node (lf 112711552966797) (lf 918820094346887196) (lf 112711552966797) (lf 112711552966797)) (node (lf 91880723694654925561987088) (lf 7969741112153366380552) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 48933972254741) (lf 3326235)) (node (node (lf 117110136283269) (lf 918828888426643500) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279119913) (lf 8191029990041315360788) (lf 66524279119913) (lf 66524279119913)) (lf 136354006221000) (lf 3375445)) (node (node (lf 4228112407) (lf 7896107289032050409536) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 972865486348222496) (lf 13356277955) (lf 13356277955)) (lf 15369543845) (lf 1106046))) (node (node (node (lf 4630683653) (lf 13691240524) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 126452293746784) (lf 31339370061833) (lf 31339370061833)) (lf 1495237412451287052) (lf 1999068)) (node (node (lf 1302667) (lf 954857684640038952) (lf 1302667) (lf 1302667)) (node (lf 6863008549520194945170) (lf 7305766411889671651336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 9003002018649834291348) (lf 3309867)) (node (node (lf 819742003734659206) (lf 1026915281496997932) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911211163) (lf 6272631656766815633428) (lf 105015911211163) (lf 105015911211163)) (lf 14832853205) (lf 3277151)) (node (node (lf 53330676293661) (lf 918844283602698312) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 7231952429390097743908) (lf 117111747289283) (lf 117111747289283)) (lf 15504023753) (lf 119857237147676))) (node (node (node (lf 1122439) (lf 14630518874) (lf 1122439) (lf 1122439)) (node (lf 8633913991695816810634) (lf 5460866824533992112136) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 6375989319) (lf 3547567)) (node (node (lf 3288604689) (lf 1026930672914726952) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930791) (lf 666609713886167052) (lf 34638441930791) (lf 34638441930791)) (lf 118211661586583) (lf 3522871)) (node (node (lf 8043618172539944263818) (lf 1053941275965521972) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96114251527134608588390430) (lf 8191237155624174780436) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 122610245099679) (lf 3457387)) (node (node (lf 11476967587) (lf 109959619280968) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 909818389160394790) (lf 127008023060679) (lf 127008023060679)) (lf 15772434602) (lf 15704342568)))) (node (node (node (node (lf 548875) (lf 12080627764) (lf 548875) (lf 548875)) (node (lf 125906229436549) (lf 1026937269984690260) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564270279) (lf 972878680487821360) (lf 14564270279) (lf 14564270279)) (lf 2023603)) (node (node (lf 1269899) (lf 774704904257503260) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 7010501413119470108680) (lf 4228243499) (lf 4228243499)) (lf 6107619411) (lf 3227925)) (node (node (lf 7748434236364146507923) (lf 810742499382820908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 7010483400919983849484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66526426865737) (lf 3342663)) (node (node (lf 720662262378037388) (lf 1026920777310273590) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389089) (lf 6125039693076896153626) (lf 106115691389089) (lf 106115691389089)) (lf 15504007331) (lf 3383707))) (node (node (node (lf 1597587) (lf 12885934144) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 1026940568519573594) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 8191327255104513048646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986667575)) (node (node (lf 7527046286980976582794) (lf 954848891365916700) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 7969759126551875895304) (lf 1466419) (lf 1466419)) (lf 1531272257522401300) (lf 3211553)) (node (node (lf 954862087049461892) (lf 954857687458938924) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614297269) (lf 7010456383720266088468) (lf 136901614297269) (lf 136901614297269)) (lf 1558297154224275530) (lf 3490133)) (node (node (lf 10805829783) (lf 954868680561950784) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 972865487824945184) (lf 13624729795) (lf 13624729795)) (lf 13208400242012121219110) (lf 100059182333963))) (node (node (node (lf 13221568645) (lf 125358553464916) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1053967665586847844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 121509793849541) (lf 1040505)) (node (node (lf 1433735) (lf 1116987273641295912) (lf 1433735) (lf 1433735)) (node (lf 1387137825643986964) (lf 882780301137838088) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 48934106488855) (lf 3211569)) (node (node (lf 7896026205551422750854) (lf 9150449850652492824628) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 102816283967642) (lf 8191093040436098662420) (lf 102816283967642) (lf 102816283967642)) (lf 14832803997) (lf 3375461)) (node (node (lf 106113677910173) (lf 8043744296414825070664) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670172896167502018) (lf 7969876235535350530084) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2040037) (lf 128653330300956))) (node (node (node (lf 40134926016521) (lf 15704342624) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131685) (lf 5682263782215928414216) (lf 26941055131685) (lf 26941055131685)) (lf 1695943) (lf 3260681)) (node (node (lf 10805715081) (lf 112158642372648) (lf 10805715081) (lf 10805715081)) (node (lf 65425170161703) (lf 7305577262904345001996) (lf 65425170161703) (lf 65425170161703)) (lf 135804116066455) (lf 3162431)) (node (node (lf 18143888236565) (lf 1035926878798266420) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 5903651740395191353366) (lf 106115691405471) (lf 106115691405471)) (lf 122610177917086) (lf 3285391)) (node (node (lf 12013854883) (lf 1117002667207360584) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 7231952430489609371686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 61030076833839) (lf 100067101294636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117659958689846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 1026937271729553492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1646789) (lf 891820483057057840) (lf 1646789) (lf 1646789)) (lf 1108019663920054450)) (node (node (lf 42334217805837) (lf 8412526031313100505116) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 8191093033839028895752) (lf 7449600047) (lf 7449600047)) (lf 14295916691) (lf 3227927)) (node (node (lf 10182981046450943836164) (lf 864785692898099244) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 7231862344203410636812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12691900403601495457864) (lf 3244363)) (node (node (lf 1302559) (lf 1026920779055136822) (lf 1302559) (lf 1302559)) (node (lf 106115624272032) (lf 7305631313796454940698) (lf 106115624272032) (lf 106115624272032)) (lf 1876069) (lf 1138728))) (node (node (node (lf 872488965) (lf 119860189937736) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 1053962168028708954) (lf 31338833174565) (lf 31338833174565)) (lf 8043708269824413548682) (lf 16577781975)) (node (node (lf 647185) (lf 1035913683048071196) (lf 647185) (lf 647185)) (node (lf 12550840499) (lf 909801896485978120) (lf 12550840499) (lf 12550840499)) (lf 121510599237829) (lf 3227943)) (node (node (lf 10256632915856606773254) (lf 981879283209945132) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 6051252713483388846100) (lf 136352328261814) (lf 136352328261814)) (lf 121510733439179) (lf 3277145)) (node (node (lf 12819095707) (lf 1053947873035288640) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 7305658340891777351716) (lf 15235375299) (lf 15235375299)) (lf 16577781959) (lf 954873077803057159))) (node (node (node (lf 11074183301) (lf 14228111444) (lf 11074183301) (lf 11074183301)) (node (lf 129204361732267) (lf 1103463281961631756) (lf 129204361732267) (lf 129204361732267)) (lf 13758931085) (lf 991297)) (node (node (lf 1695919) (lf 1053942375476805672) (lf 1695919) (lf 1695919)) (node (lf 99517816152213) (lf 8191327221019652587528) (lf 99517816152213) (lf 99517816152213)) (lf 119311441748119) (lf 3391797)) (node (node (lf 85232590831888008332066826) (lf 918833286473154612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 7231871355800711905300) (lf 69823350956091) (lf 69823350956091)) (lf 69825498701915) (lf 3506533)) (node (node (lf 105563922088092) (lf 8634040106774604464200) (lf 105563922088092) (lf 105563922088092)) (node (lf 8412670172896167501956) (lf 7969903257133114802212) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 136354878750920) (lf 12080021544))) (node (node (node (lf 9740205152083120300038) (lf 136354743648356) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1351104630041640972) (lf 666607514862911496) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14966972615) (lf 3195149)) (node (node (lf 1543675923) (lf 128649974775848) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 666609718046916620) (lf 101717107957927) (lf 101717107957927)) (lf 9076770979996205891734) (lf 3350935)) (node (node (lf 1279039888305635348) (lf 7896107283534492270646) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911309471) (lf 738672805482364950) (lf 105015911309471) (lf 105015911309471)) (lf 53332690018337) (lf 3359091)) (node (node (lf 1351717) (lf 8486466156383682871372) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 8191183122324250886182) (lf 48933166964805) (lf 48933166964805)) (lf 13503584176538181550126) (lf 125355869110316)))) (node (node (node (node (lf 1597573) (lf 105565599039546) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 8412697199984778100822) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270217) (lf 999917870841004080) (lf 14564270217) (lf 14564270217)) (lf 2007221)) (node (node (lf 81000834017453136196747268) (lf 8412580074508629049372) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 104465350082726) (lf 7010510420318724866056) (lf 104465350082726) (lf 104465350082726)) (lf 14698569923) (lf 3162395)) (node (node (lf 117110136283283) (lf 7822320301741961707564) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136309) (lf 7969759128750899150860) (lf 66524279136309) (lf 66524279136309)) (lf 136903762026697) (lf 3440973)) (node (node (lf 6375612447) (lf 864793391492759610) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 8191210137324945391642) (lf 5033730115) (lf 5033730115)) (lf 1603336999258325028) (lf 1106016))) (node (node (node (lf 1409392645) (lf 13422805064) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174537) (lf 1117018059967332448) (lf 31338833174537) (lf 31338833174537)) (lf 1679437) (lf 1693419988264353848)) (node (node (lf 1187979) (lf 1026906485403975708) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 7453313342881852227592) (lf 12282388643) (lf 12282388643)) (lf 9003002018649834406084) (lf 3162411)) (node (node (lf 84023517546408279781031942) (lf 1053936877919010860) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629402) (lf 7231844334202947633172) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 122610245001371) (lf 3473755)) (node (node (lf 14966841503) (lf 9150639008433912496192) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 828752495148138532) (lf 55530505183301) (lf 55530505183301)) (lf 135805189808295) (lf 109961632350236))) (node (node (node (lf 73735) (lf 126458199326806) (lf 73735) (lf 73735)) (node (lf 129205167055019) (lf 1103490770289606676) (lf 129205167055019) (lf 129205167055019)) (lf 1695823) (lf 3195139)) (node (node (lf 2214731789) (lf 918844280247222312) (lf 2214731789) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 5903624713299868942348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 119311441649815) (lf 3522869)) (node (node (lf 102815008776339) (lf 8486466143189543338036) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576148511) (lf 765693303735009300) (lf 34638576148511) (lf 34638576148511)) (lf 105784551419033653416149022) (lf 3457383)) (node (node (lf 2617548835) (lf 981894678385999944) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 765703199339659302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1630363545429098538) (lf 14362001448))) (node (node (node (lf 109960357789828) (lf 15436071014) (lf 109960357789828) (lf 109960357789828)) (node (lf 11611226252) (lf 6124994647185017716744) (lf 11611226252) (lf 11611226252)) (lf 1679561) (lf 3162383)) (node (node (lf 10403094675) (lf 128651317035048) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 6272586616372495335436) (lf 101717107859607) (lf 101717107859607)) (lf 53332287348821) (lf 3227973)) (node (node (lf 121506840682651) (lf 9150503894947532996662) (lf 121506840682651) (lf 121506840682651)) (node (lf 864796144299262110) (lf 6789149499130388987926) (lf 864796144299262110) (lf 864796144299262110)) (lf 7181475939) (lf 3506547)) (node (node (lf 55528894308389) (lf 1117004865827766348) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477229061188665412) (lf 7969876236634862157862) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 811091) (lf 109963242962996))))))
set_option maxRecDepth 524288 in
private def p23032 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5222d4c61b0b51131e30e84c68987187426144bf8c3a12fa262c61d098901f6033807c85bb187c16e42e38c3e0b8a16dc61f05b5191630c86449877023c61d4165811e05920b1c08f02c505a6047816887df01b41f743f180da0fc21f5c06d07d5318630f8c6098bf0ebc62f4ceb81e233aa20dc04f083530de0358c369a3b34740384d4d835e32fe0348cbe9a971644019466d8cda1e0436882ac9a93062c3234d4780d206bc0a34d458512039c1c582a687e701b41f94d438ade15c424c85448deb1d2437a4ab784762ada35bc6b70f021bc255bc23f156d1c6e37b871a8d3f1e2434f4d41810a038413a8041013104de07b81369997079410a468580ce013403e40bd8d0a02f2660c04900ce330234bc47101b11996332809c8107013c04146918ede1a42341c05f017a017c34187810d2e332a69fc38b039134f638286688f1b017c3c64d3b899215ca696c06b081634b23bcc7790eb934e61d08d2899ab335405e4d378e0e1c563c587148877024c21d467f80be02f433f87890cd201d40028c729a6b19342b14cdd817a337409c443d812610f2699c2ed0d7532b601b809c8d0f02f434387490ee217da3c6c23d0f1a32b2697cd2f017934c607682809a5f1a0c67b80749a5b16ec1f846898d1202f2695c05f027134a62ed842e995f19fc05e4c73995e08823c6cc7305591de63c687790c05349e67b86d09a4b038c11e82870d7532861c582ac819b034c0668ca0997b19342fb46bb80be33b43a486bb043e00440028cbc99db017c338869b19d9335666a82229a4719341b346f38ede1bca690ccdf0d451b1e3a486c68dff1e0437f4d1f83ce09fa387c6f70e1d199633280bc8d031a0405e4d1d99f20722667c1e5199d346e02f80dd013201cc68cccf70cf1093619d824c9a2f15545204d1581120932689c64f1105344602f80e30336072409b8cdf0d6119f636387490cf9343e327897090a7220444147cf9016214c08987ce9a03340452a4d0d8ca2259a685c6591495342634380bc8e531e343944d0785660b32682c2b30595220632788809a0706dc1c14d018caa292a67fc65714a91a36346878b0cd532c603481bb19610cfe159833e8d7f1e2435f4c7b809a31ea67ec06701e210840404cfb8f021ada67cc6b119ef1e043364cf582de0722678c061017a337409f433f8596324419f46eb8f1e1baa66dc0d5070526fe4df864f138119de3c58676995332a41544cb58c0632d43a746c18f161b0266accdb0d6d1ad60318cf08ccb19fc3c486748cbb1ad435d865d0cca19a43868cd499e71a0c05e4cd599aa01d2384c7810e1133c60f1822099df0e8426883e499b3018466c466380c2039412380bd0cfe1a0c32e86630cd21a5c676c071000604da675c04d18a501e6025807899d3018409b4ce7809601ea672c09319c711b406c4ce199ba02f266cccd90179337e3c0869699bb1a5c66dc7810d0533663428c67026d335e05e868705561b4e33286d299ab001c1ef46e98dd21a4e3c4869299a7018401d80e319a301c4653c0bd194e19a2667c29d00d60bec11546a58ede1a92666c40107a5332e11582e5026d33260d08136998f1e2435a46a18f161a82382c7890e09331605e86a10f161a02661c6ad0395059e0478166998303a403c4cbf81fa051a34cc6990ede1ae265ec13700e232ee34987890cd132e60e481150d5e32de3c5868c996b1e3c3bb421b8122086a62ec09318b932ce33286ba99630bf40a34caf8d7602f4332868684370a6c13342138426007410d416b811e05aa656c1e3043d05ae082816a99570a9c654c0bd0d9a329e3c4867e994b233c32788d0994701ac14e8ca183ca08aa03fc06700fd327e035829d03ca08b2624c01f00620842373c04f18910df6047816a86f70df4069837a8ccf199c3734c9199221baa64ec61d0a36191264dc1ef03e2185a36bc78d0dad326630f8c9889a718ac1ed84d299330ad416e4c978c6a18641988644992b07a40194c9380a60852370c78f0dc132463c786d48ef71dec301472b8f0e1caa647c7270e771e3c39d4c8d8c061cf43c3877a99170d2c1a682c304c91b663c386d88b2b00b4017859499130a6c1314c8785320992642c01b005e0f42641cb2304ea3062640c34b069e31fe04881e70536099263ec4eb09c6043a63dc067084601fa63cc1d703aa06c41c844f9875e13e263bc09308e60ebc21e4c75825200b410b4c738d6a1e243664c71818203142b74c6f88ee06f4275856a8ddf1e243774c6d818a03540ea4c6b80da0fb431b83ea80f7019c077807a98d31c2c633c76f0d3131961f68c638b6616dc30b4c61856e0b6a068c0cb01a200ca0f4c1e903d6185a62fc06d08e60faa62ec4750879316e03380f3083e01ea62cc60b0c2213d25b5c47118ad2c9e5b68b27099e2daa62bc1b30ad531560d781d4883703bc033841b00f51d0e3c4874283b703f409541d783b603040eb4c5380ce108403e44f9812611cc21b44f389f218342794c5183660752623c0930752311a627c46f0adb01b420083a707d915a62b680d50ad131360d98c4b88e215ba624c06701e2106403d4c47889211b421b4c4588de10341f54c43841e081c0194c418c0e30fe2a88646987b07b413147518f1a1d4261dc10d02c930e624a8497006530de0f68299046530d62aa848f0a5d0ffe28283db07fd) (ReplayFast.packedGroup 6 0xe842d683e49c5b16b41f14e2b8116118c3894e2981c2039c5354e27836e0d1c0b14e2583660362711c1e704c5377624c8ddc9c4315fc2cf4e1f80b635e217ac1b103b10bc617885fd05e9387629684289c37015c0974e198bb610aa6abc0471aad17d62ed85f49c2f024414d80d89c2b179c63b468d87fa129c34680729c2703dc07d8adc8d1b1a3408b4e1182160df266ec06119b9383e02d80329c1b163435bc6390c2d0d9e14781e305da089435b83668147028c13f4e0b850a0784137824e9c1306d408280809c0f136423b83f09bf311cc6fc4ce18336338409e4e05836e0d1c14d83789c070d1c6224e0186d60af41a44dff8afa166a099c48b09fe12aa096c133003604b26fec29b070137ee24984be9bf30ebc0a7471d8e9a1d921ebc71d088d0f3e1e7801f07ad37de07680ac9beb1b7c1654df38e42111a6f8c54709260fb26f7c2b7069d1ca639487510b3217fc2544ded892613126f5c2b705c137a60ae81929bcf18ec1894de58922130a6f1c49107d937862c285e49bbf152c6ee471d8ec61c726eec15d0a85376e246873d0e5612aa6ecc4930a81375e09282e09bab09742f3473f8e421cfa6e9c2b3068137460f382649b9f15fc2f04533891a14ca681c29b068e340a354c4450e421aa2386c0630e1a1c246598cf3001a08826e6c08b08ca1c4a6e5c01b042135ee2a4854488070e9c20183ea8ef31de42d74b9f839235ec04c4b7380aa02aa1b4c33b06d12dc65b881a11b952dc65b98b7103522e7a5b9c1a7034606ac5b94dcb834a068c5c54dc987be34f403a4dc7836603cc34b4dc580c213443bf8c69027d04de01f806101be370409b8dc38d2619d26e0c175013136fe144838b06c536f62c585e498370a241c58d090dea0d8a332c0e10882010c3324c179b7a306c1fe8c169b7b0fe41fd8c189b7701240554db9836a04140b1453d8a7a30ea6dbc10b056e058a6dac1b5028d36ce109821505720b726bac3a709d635d26d8c41f00cd352e2c98d4a9b5f15346d6c61d0c8d36ae04681929b530ecc1d886169b4f11640c580aa9b4b11bc0a74da38842019a6d0c2b505b5367e23b83f29b3b0ce41c14d9b897a191a6ccc02d0251365e0398d959a32026a6c9c1bd028d364600d8c529b1f0a446794d8d81ae121a6c5c33b034605526c4c39d07b9361e26481489b0b1ad46c1c6bd1b031bdc2f94d7f829200bc1f54d7d8396026c6bdc6770d5d35e61d583d49aef1a3c33c4d7588ee0faa6b9c69f02ad35c60c486469adf169430b4d2599ee1a3c66f8d2500e535b601b80708cfb039c0ba803f0cf935ae32c81c89ad315341f6467d84e219f26b3c46f07d5359616982169ac711bc2434d6181da063422c80aa9abf173c1094d5d80620f4a6adc6190c8d0cfe19f81149ab3134409f4cc38e26330a6abc4a7022d348609c8d2102ad355626d814c880b0e9c20283d48e671ccc3014d53880a1e426a8c4590c8d34e60788c529a6b0ce41c283789a5703b422b80ac9a530e9c1ea467d813219f41274d25822e140409c4d1b813231e433c4cef81e607521d5c3ad0756185a66ac07119763322370c6e10da9334e0258c52997b104c3424caf81e6121a18bc317029132b633680709943153c32343178c760c42187c30f0c1e0c5a63cccf700e11a0e035868298eb11ac65e4665810a1992639c06318e531960318cd48f2301b4632478d850e1e3232ec0650cb91e3e0cd8cd2849b0224126478b851232823c4c08b1a511e1e0458d388f0311ac69a477f88c633ba3bec0851a351dee2a88c788eeb015c63a4137833604da3b9c19b1a551dc60cd8d248edf0214656407580be01d2038c05f00e101ce02f807280ef017c03b4155810e055210fc063043d0276042809c813f021404f424f8112093a0abc08702ad0566043815887c301941f043df80ca0f7a04cc085013110ae045842a87bb01941ee43e580ca0f921f1c06507c5089603182248443018c110422380c6088a09fc061027d04e603081388277018409d413d80c204f2214c08b085110b6045842c8137021404d42538112094a217c08b085d0946044825080f301a403c47538f0e1dea3a6c7870ea5005e3c080168d1f1e0434747138f1232ba37cc7890e251b7e37c86de8d971be436546ab8df21aaa3a0c74d0e811cce3a687328e5f1d3439747238e9a1c8a388c74d0e211d9e3ba87668ebf1dd43af47218eea1c823aac7750ea919863c786608ec71e3c3b1475b8f1e1d6a37bc6f70ee51d2e37b874a8e731bdc39c47038dee1c0a3a4c7490ee11d1e3b787468e6f1dbc39b46b38ede1aca32fc78b0cbd1bf63c586fc8cb71e4432d46038efe180a3bbc77d0c0519863bb8602802f198400b465f8cbe005a68ec0e300be34726a7c33b03460a3c1b14d2d80be0664072823d007205bc68e4cc981f601846644c9d88de34b2644c6331939321e0488c86988b02446444c3d80da311221bc093086d02c604680b0815b023405642df8c3e0b7a170c61f05c108ae035822a8873024c21c423380d608ca117c06b045d08b6035822c846301ac118426b812209aa131c09104c50996048826484cf024413344c1812230f2134c09104d10fb630e84c0829f01b41f6414780d2051a0a6c06902990206034814e80cf019c04040ab811a02aa054c08d015102be04680ae829701a40a5414980d2)) (q (ReplayFast.packedGroup 6 0x152478ac5430c0e191a18dc31b1725270632889c09e270c7c5c94f118ea61d92787c1ad01b13c2e2a48d5a99c3018467047c982261f22780c5e10e3a166a4d8c64f13613bee77d844d0a923c024a8c6590ca22542780ca851e163c02786c1ed053209aa785c01d003609ac06981629e1303fc0984f078a16143427f89d89e0b142c27f88349e07141c4244f018502079c10b4efb8862024c3cf84831df53bfe509864f14293bf632788bc9df709540b080d89df3203477bc64f101d253e4a7864f12a13ac60738eb09d3f037c74f4e6f810a39ba729c3bf1ca53a9607181ca86cf069c1b34dc5835237121b4c28f06d119f6142867c8f1b03943c6404180823a92315c23f0c5539ae0d28e6a9cbf187472f4e2d88d238b277ac1b30ae1370601f8dc0849b0a3c126478b81ce1e2a3c4c4650f111e1e23087868f0306ac3c0477f80ca1dfa3bec0370ef93b560f78ed4911306e44444ebd83723af2756c03f1d593bce0d781489d0304147404e2981ca38a26eec54b1bb936d60828db49b4f03ac6d3476f81ba1dba778c2b7069114f60dc853c9ac301446b044c185321302777cee3015a3bb600e801f1dd7099406b84389dd316b432e4ee78af2072a772c15d0a8618541a74ee38186031413280310871100e23b84d908051c9613b8725088d3b861a383948e4b1b2c3924edf83ca08aa76ec2bd06213b6e3a6859a9c9f393c6a645198a3212fa76cc02d0036085a76bc0fd003600bc1ea8d7707a53b5617b822e9da707941174ed181ca1972767c61506293b3665d807285eb0e3c17a4e8b856e0d2a6c0c0ed015d35161378d448cbb3a2c32e4b9983c6360258ac3c31c412c1e5838b151731237e1e183c111bd225e01b88969d97107c59d4dbb81d236ea757c1e704293a4e2c780329a370e9c6b34c87869e0e0a5dbc1ed190d225e06e8d1a91232edc11e8eae911b03bc6d8488b81c601c2444c4751d2510d62c884350bc9221e4438889111a07fc448488983f607f444b4887910e222c10088889d9303f417c81469d8f019c03f80c5003e0faa73dc5ad1cf53b162a881949d6305d47584ec38a9a1312760c17d01553aa624684a89d3f00fc75441df83be3a7a75fc52b0ad53af629f81649d77066c0738cdc842308442d44eb985ca38125cfc17501be2e7a583c17502de2c1a75bc1a909a204e275ac449188e3ace6f883d09d6309d404c4eaf84722f0a756c17501be026a755c68f0d453aa60ba8d7c962700fc06f8b129d4f14a4293854d0922131227dc63709f53a9613a809c8e631cc436f82d09d47039411e82870e263374334800300e138e60f18c728d6b38e42d0428d851a1ad2750ccfb04413a7e11a8e849d3b186c61f4e9b8e161c246338cf3001604e274cc6110c1613da74bc12b1d2b187c61f4e938a7e15ba748c2931a653a3e747823904862fa2747cbb9047a2f126bbc54d1bc5302e2258646972f2fbc11e8c0a962705d46bb4b05960a2e5c0b98b12960b05d40b78b04950b186c3234a71871e0762258c4b10a4129be1d0842894d729a45388a6702e229ba534ca6914d605cc5424a6982ea05bc5344d77813635dc08b4e8d8afa134a745c015000a3722744c57d0b312f962a48e3a96eb133c5ba4bb7976e090c5f24e879c72166265acdf51bfd1a6615881ff0afa37fc3168cb4827f089434c813e897312e432347a78ef6191a3cfc79f0ca21e9a5dfc4550c8d1cce2a586468c5708f411c8bbe89a718ac39984d29b7f06746df4e85850e31ca32ec65d04413a0e13582bd06953a060da84df029139fe2a581949cfb0e741fb83dc9cf70a541104e798a9e12fa59dc0491675009600f8025005600c461c84c29cef03440a74e758b7638ca739c4511ce30ea421b4e6f851603846794e6d993608aa735c52d02b139a61c783489b0714fc27c4d81851a0892690c1a101f605bc6904b3b81d201f2152c08b0bb6078c1528d8304410a96152824f1b021b22152c2a5167617ca733c7630da9399640387cb0226213a731c0690292009c06c4e6180d608b401480d89cbf124472ec63b0c2d396e025807e8bfb0f042bf85988bf717ec2fe8b3c9cb30efc2cc4e578362385a72ac3c10e51394e2be85990886394639187569c9f18ec2784e4d8576047c1704e4b8aae14ba724c0a704fd391e54e8bef07f22fc2722cbe117e6176c5fc4e438afe39062cd8df59bea1d625f5c5db17d51de610e87789c7f1474597465b8e26196a580c0cb017e121a57fc72f0c051e9657f8b0106761e9271ec59b1c731d5436d4d53811a024413f4b9385620b325c8c4650d0d2cee3a48d0895f32cdc0b88ae08f4b02340478af916011e863d087a4961b0e0c1ca4aff81222bfc586817102e62cea586caff011a0244572816f16191e8632a87a08f571e8432887aa96df146c30c84910c6637946a984f6967b12ac1668b258dbe1cc257ccb3d05da2c945b7817515f12cf6046808f171e2cac0ba8afc965b07f46ff4aff811a02440478aff172205d45964b0f8afe166a580c08d011e2c0471c8b3d02e62c3a580cb01172538ee30f8646965f18cc3224b01965e05d45804e3982de05c45754b1582e62c52478c29903da08b2475ccbb19d1238647888eb077e23820f9c1f303ea185a71bc61703ea0d3a71ac089050a3422719c1e5045938c623083a107ca34dc2174e2f88ca) (q (ReplayFast.packedGroup 6 0x4c40b081130cae1c7429c834f055e0af44568651127a244445782cd0db61d5458a88c983fe2322457c31d119122b64a389150786233c452c31d11a11c76011813102c210942cc865702261c7445283c3115a38046ad8913056222bc467c2cd0db61c8422148b583363372457c31d119d22b632980231ab62462452cd5b12891c760118d5b1299195e4958651124d166608986550cae193c2cc871d012e29043b5c201078625ca38ec9ad140a38042bf82011c7a1aaa2ccc64f0cae044c48d8947125638042bf83c3122a3a1c789416182c23bdc2e78968842300c400f821084ef16042f685dc82c3008c212871d121615fc1e18957012e111c2cc871e826304c413b8161076f22bc32888ac84ef04c40118a5d076e229413b86cb9436194450842778492109445a8dcf0ed61b2c45c820104ee025c4f9865113e122e64978651125922d650b8651141d2296098872592ba19444ad4131804629741db8249084a04c40b087251133230444ac65111711c960b083d71b9e1d943a686a9110e2c52354c8a70ca222921ebc8bf0ca222d20bcc8990ca222520bbc6551df904c65b3802314ba0edc7768eef176e0924304842502da04c41eb896d022605dc354853902f2241439183c30ed2194449f8201012e1c923b4c94b0bc2025c6f986da8e4727f43288a088d53356c32389491a1a281a2f0c94b0d5226620bbc113049210940bb8539120a05e46e787650ed21b6439185e113f71aac328897d0d52249a355c92b13021aa6100865b85620b3a2bcc9ff0ca2282a0bcc4250c0e05e4328893d012e2bd43248af682f329044a3809715ea15e435481788c9729443288a3e8c0f27ec3288a0482ef0e1412486471a1e181c52f8a5914c2295c6e7854300ca119c042876b02a20d1c355817714b615e406f819f0c960a4c32d4d0f9ab6191c4a28a031a1b025c52b496d92da2da6686897092db109438e8dcf0ed21c8c48583c3088e025c4abc90f0ca22422485c9590ca2255a38ec96d0ca225921ebc249084a0f5c38e8d12920b0af41b5834a8e3b092432a864f1482373c3b2874d128628041008b1487af343c38e864f12b225b404b83c307ae373a38ec90b0e3a24125b3c02313723b8c23685d5090d2976016802f1dd50ede7768a5d006208461db83a90421297621c80d103ea079c2d485d107a1095602980aa8047008c0b0825514b91b8617986e117251bb632b86ec895b1d5c3ac86df0e5e12b41674a5d84fa09fc4f4c053137512b630084ac937703b405549a58e5e12ba4b9cb1504b3394422342558046095412c872b9dfe17fe328865514390956011825504b309642e7846d0872007c2ea82171a62121a18dc653063626522f0c3c30885095612c825500460584395861b0b86191c29c85e1137626942368c3708721744017801f075204c452e8a548bc31cac30d86470a72008c12c85c304aa09240b08425137226942368c3708721744017801f076e0ea424381310b5203cc0fb8399063229744b4897305a21b6c36e87670e5e17842ff85810956291428589e894bb1954327899512d6291c45e8a0111f6279c0898f188e571cac4294a5594aa194452449ab9356194c50545998e9a1662395c02302c226e42368439005e007c1d4813114ba25a439589738226230e461865111751cae21c83a9049210943958a3f13fe29341e18b670c922da2395c65114a2282c6e783c30eca2d9c3958575095d25a64b9865112d1297612c82550492109432a864f12d6280445e8a410786044c6e78a5d0eca191c36c85391e2626944ca4f19843a0ef45ab4f1788da10e238ec3c30e393c5615e8e0c8c130ebc239843882c3152c052c15d1e29028e06780a30047033c2a48d5b0c8e186c01189b8814709fc23d84530c8e10f4304802f069e0d240db81648047152421880930c8e028c303860904fa09fc2a18349014a05841b680d90046085a727ce4f09e53a36159848f1d1933fe0e3886a988315742974a1f88da10f24e1c55b143d26ce00d801f02ca035421e40cf819e310423d844d087a3c5c7258280936326cc32989b0936726cc32b8a1c937f18cc63b8c9709e213cc24d849d087a03540a349bb937e194c67f49b99372195432b864f137526e64dc86530cb229324dcc9c30ca226e2780c5d513cd3bee324852e9d0719444174e4b803e085a6edc48101b1374e24d8032992318cc2784c8f8e5e1d5a620c61b18152706286850f13c5182e308860b09e126f60da810502c926d661a8c8f026526961b58e828e631cc425548258a16376c412499f8c661474278499d8db20b424a7c1130fa520962468e4a904700cc1628779893a185a299c48d0a66323c254471d8afe1c742cc46ed8c9e22820adc6270bda1de2067c9c1019e152462040cf812610cc77d80a70a920924212815102b63c5c13580cf05360a0410688230c8e18644db8825129e374c37687670bc215fc4a8c9510ca619645204951937a19444da494f929e194c32b89a4929f267c328899c904b253c4a8865312d5208e053828103ee0e4418c8f191922209478088229923374c6488d049e33202c4038f018afe3c0238ec71d0bc13c5e0f382809df715240ae8c419882150a4d7c9af0ca6196450a49af935e19444d94d0b83ce16a24e0cefb1e2d26de4db86531a15033e13580cf006526de4e089b69e2f) (ReplayFast.packedGroup 6 0x232213bc51b1921008e13b80230c0d14765188651147112b6017801f025112ae2ae855714490f5e1a7834b05360992011cdaf00450ede2ae8a22859b1b643a682cf059a167a18dc05907a50b4631b8616859b0eec08884c484ef008c10cc5471b59058652682771489008e32b80230896356a098c16104c9008e011872a819f0af41a840a3877a14ca011c0cf0b9e008c05180cf0c3204c410c8895187e181a10cc619084a230461f85c90baa293c5048a531ca627b20b0c5891a15028e06786190262008c2128657187e028c2e7816084230c74165416187ae15fc2ea88870b361d5c39781610ca20b320b0c8bd1166228c246850b078212a2067c02302c2033c10841618262008c06781771df2181c2a8864708da311c23f843d0062007c10c82d102c2192c1008a63078227bc32889e485a3193c32a8a4113ce250c10083c114c5033e011846d019e10ea12cc05b07a9056e38f844282670f0c39440cf8146033c72441318046196c108865b0262008c0998259012e0b44328831b12ce044c0ad899104020ac447b82cf0db61d5459685c914850c6e3288a3c85a3109451b8a4f12e2123408985e10daa1b7439d872f0a5e12ac2ba8a4a84b304c444081311a01056e2128939127e26d44128933124a14744df4133936e04c6011865b0422008c32d82d1076e04cc18d86510226109412c80970a6e04c42bf8201095a0f042cc848d0baa17244bc88e513c20ac40ad45998baa2772098c8f503f6172409845378ca224dc488893d091a0ac4314857f0eee1d4c3b3873d1df6177212cc65102c2192c10084ad078227942bf85cb148a09642cd431b8046196c16883b70266044c2128537012e16642fd857f040212b41e085d513ce0c6c4ef45fb884a290451a8997136a12341588a2b137e13f43558b3c8b33109449d8943128e245424689b50afe0ac449a89bf09fa229425585fb15fd14de0898425147205843258a4d040215fc18dc59b091a1d3c3ab873b0e5e14bc2ba84aa85a3196c01182d10423084450f42d18cb604cc089831b0ca619444a889b9122e15fc1008599059e0b44158863512e90c6e32b865b076e04cc225847f12a21aa429b8201063612b41e089a88d53246c32c8942876f04cc08980230c7a193c32a865b1372250c519848d076e174447d89e703f60c9c2878730876f19543278a411286080425683c113ce044c0b68c77076e172c700890511e2291c4d98f0904262d145a885ad1695196e0b680230146181a099cef70cae112c09946578046181e236843a8263263c51d82b1026209da256c113095a3882302c9a50ead111e0ff88d0812f0af4700836b0c6a0cc45db83108047008c04b85491ab61caa222c2b10595029631c83148047025c2a48a85012e152401180a51ab605da166c57f0b92166c45b82598e9e1d8c13b4023812e15240118d131ab62952011c023012e09642a482cd088a14dc22382010a92356c2bf81130c0a194445789928c0b15fc457899a8637194c32c8943040219643298385022626e418d86db0eaa38841e08f008a6f15fc0898425088e080429b89b90c6a38f4168c2d1059e0c64300864509fa12ac647859a8b3315fc71e45378c8e38041b5860504922edc6e78edd0eca0c644ce44479ab60582222c54911590b36327865514820b344a18201076f15fc0898e3d1e260b4419388d8859b15fc32a864f0c7a250c1008edb084a1d946e782491c0226e212ccef70a9204ce6ad880c82631d9436c82ce812f04c41668133076e04cc3658133012e05e62e7872a812f04cc01184250e4a05e43288a0f0afe22e410089f1012e3b6c38f844482f304cc2128023026205e439289f3143a24bc50b8097040217544e683bf04b238820bcc63d1362193c700895d125e285c4c1857f04020ac418f8e40826704c41668133113204c4166813302f2173c0bbc177118505e60118131059a04cc0bc8425088e14dc2cc86a90c0e19441eb857f04020f0c58a874f0ec61774324821317a20f3c2ea88ba8c0f380445f889b04020ac458a87590dbe253c1674599884a16643038653113e15fc10083c308da2c5421c874f0062007c1d4876304322f4432485dc8c0f228432c88bc8b33229c329889c8a6f224c328888e888f0b34376864f1c02224c45388bf11360804158831f1bea2c52166c54b1dc904ce09982cd0b9e214a166c023026204cc5b48113084a1c8c16680970a6e19444db8e01147a08041e184470e3e264436c865a8a6f044c52783c30ed238044db42cd9296194449f4133804604cc1088f1682c3253432889408267058408981310c12008c21285990cae04cc328871d0a6e14e41a782af057a181c04b876b147e263c46782cd0db61d9c13b85c91475233e18e88f48c0f19444ff860712fa27ec2bf82010c521b6c36a86610eaa122c71089f50782267c4e2471d804604c40b08657084a1664089871d012e1dac456cd5b0c951c76098871d0afe08044568e011ab625fc457c2b11c7a0b3a456cd5b13551c766ad8a028267195c2128023026205842cc81130c121c7429b8539069e0abc15e8133012e1dac4cb86ab059a1b6c39084448d570c7447e41339416281450086ab04021b6c36e87550e5e388409983c113f2267c4e3471d8cae1094011813102c2166438e80970ed6356c528471d9ab6282a32bc4250046)))) (q (q (ReplayFast.packedGroup 6 0x34b45d0489d8c9e19544394327864e1faa44dc27d072a226614d826a8e63143c3278730912f176c12743b5876a10da44ac0531bed220618a83110376052239ec61b1102186c3a6873c91272b04607823d17e91bb606086ec8e4b0a7411645458e4a1512447c477029d220615a8e5c90d70cec3ec485986521faa18bc317061d2096621873b1049211e31c82bf0c2d209608d82dc8e3b00e4039462b81ee22d22c6c58d151a18ac5d945078a0e1c723b5c1fb1a091d9618a81090c2d1d3631d87788e770ae415d8032857f0afc39d405580aa34aa17cc2f90c2d1d0606a814e8c53138426b86168b1b18a42c6473b858200ca38fc471090d0a9614a82a48dab018c751465b8ab62882324c14709e518be72682e1057200ca314c243046a2a72301c12505c5143e301850f0e99180e4f78a1d0a162932287c50f0a1a279a1c4c38707122e9a1aac355104d180641288670aba216a2eecf050cb5167e434855510c916365f1862b156115fe08081030c2d15e62a8845c8acf152c2a040a1814209fa2b2c4f71b2613c229bc57f1cb114c613a88968703030c06083808a5f2ef45eb85db17b9140e1d383ee888f1e1431f444399062f3a213c54f07d90f1e0f38c9282f7163474940238046193c0bd8872863f0f1c26242cd80b60f4c0c8c031042905ee32a8023804621c4011815d8ca222120adc6f90ce90476281885a8147047443540238046028c435802301460476328887880471dac0ae811d02b621bc0ae831f0ad21dac04b81910a9e056c051857f0e56008c433880502f61224300848f1262289c4fa8201084e0b343b285dd0c92167a0bdc17b12fa24444ca8985084e08042ae859e82f715fc158817b0c061d0442d884310e6109c620417b8c5218bc513415d82b621bc051876b02f61cac0ae815b012e17541e78867100a213442184270a5e080429b894284ef14c436a415b8ed6056c08e876b02b606443288097063e1cac40788690baa220c32882771302262c4bd84270acd09de2bf86510562111c42382b10afe194421383bf0aca110c13b871e888f19444e3873b13b510c61008446863f1dac0c8815d092610c20adc6510ed605ec41a872b0baa0c7c434815b0ca215e4441415b8ca222e450d89f3139a08042bf8427077e3b6c0ad431f8ca2257418f8962906b152c6ad473b884e1592297c48d0786109c710874f0e7614bc2a980230786109c1098bcc8ed71cfc329872110e51cfe41587218ca21964417459f84262f622b3c3bf186a1cfc22145658c5e123c41a4191856e049419982dc82bb025c30c815d0a96167c3198ddd093215942b38d430ed60b140a381908bc302f43a3855e823b025c051872b0baa04722cfc15d0b3e18541eb84930a961cac3904277926a080476d411d8c66153c248851b0bc20fb402c83d3023a0e9c13b8d9309ed1c4638887568d97146c6f141918c66182421c84f7003e146c0c8417b856e0ccc36582dd02f60e6241acc8d1869111e223890e904b155c2ad88588eef15fc2ef476b9c6e0f5a2cfc54b02ba377c2a2859f0e4910c60ae8d7b1bbe10c42cf85708e57186461f46d983fa1f5a354c0ef032914ce10e85ae88f311e46ed44a38062128a28ec20108890b2e0ae86d882f336a41f9416187863aa464785a081471aa474e81790b9e05843958853056e14cc16581510ba21474439864f13fe279439880a28a3b28cc327851c8ed313d427b84770add1c8600e802d03211b2e15b83330d9515e64238721107d0c7e328890b12e21c844aa417982f2173c0b041798d5205e43b486551d3a173c2bc851d0ba20c7a3b4c2b71d3a1aa40ae82ca8cb7196c41945018a0220e23b3c0c50ae11d4e06a848685971744165473d8936310a396c10902951c9e24d86168daf32dc38346cb99020b6a298c73b0a611406280885a8cb714144244191825e0642108c2b103f608422ffc34f1bfa0d2a0b0c1610a67152c54244a988ea10e2165c34f06960a6c3b541618ba23be474e876902c2195428e82cb063f1234328865510a627bc28583bd0cb617fc25442cb8caa15e20b0c7691d3a14cc35482cb13261cf45188a49056227fc2138a4d0c52170c52286cb02c10b2e39389dd131a24dc28782b10c4a0c7c31f87850dae0b2c0fd88f28e4f12343278853132a279c3b382b10c4a143c75487270cc216042e18a468e431234213850b077a12a422185ff8e421cb2299ce9d0ea61aa42ff89b910a614742bc8905084e05443988533077a20f20c8c191032603ac05645ff8bfe284a3a9ce9d137224140a887690c9e214c32a8a330ece28043a984270a651dae0988265003a00c41e847698d521caa051c42701451ade30d85830d6d1d9e50083bd13cd1d4e28788388e9b285428889cc8e7b28c42468a128e6321c441e850b10a9167e063859e8e4b11d42b845098a123c1c28388548a13142439887248a132834509850913911cc6281850f13a11ca641f864f10791c964f2850114491b6636c834b03620642161c34b069a02441614723811e02441a645078a0e144441a471d9072142442d46ed818a15aa161c2c3058a00ca36ec08f1b551b660c8819301d60762365c5811e211aae1d484388d53153c542465b9416109c221465783a20e522fdc1fb05951786248851b097d167e06981bf191509de24882768b33155c4e145758402) (q (ReplayFast.packedGroup 6 0xf9e57b846908d611945778af515e2136457989f509b20f9c3048d770b92143c2f8851113d629242858a18854b11941524b1f84f609bc12188c496330e2c38986ad1a121bd417282ff1b7e353c56d833915ba336452180f516052c560cd819d16232b6c1848aea9617051c56d4b09850a09bc4cf8d351a29020626484d101012c1e0088220960b0ce4581c16d02c52bfe0ce82890e252bf6044828f19e52be61d78c3c9583091c57343ab8756383a558c06b14ae266c0388ae1006a079401e803307562bb237bc1bd02911b3e1c681cc8103020456d435d81de368a03dc01b00f50aae2ed82850112382c13786c90d821bdc36786810bea0d741554aa99dbe2b8254cc0891c712a367028adc94c7065c0cf819b15ea2b6c23884db0ae1298611a823d15c233ac5334a5f8b5a11a43848cfb07be005473d46ab88921aaa52ec44915d9296e143806318e6342465481dd03c61d241368ae50be6380c62285d906860f5a52cc1ab03462bd429f8adc94ab34cc56d4a5384862b82528c1bb029a051c26d801b15e60fec69c8a6685eb294456f8d47020a2b740d18aeb071e0e0417a4a51833236d456e4a4f8b5a0e7423483e494970b6c64c8a4780ae04aa1aac81106aa20ba408c811103929162be85b09487038c0e44a3f8182314a4a7c94f10ad1fc63f887bb02261fb251ec01f029d28ee23587128beb0a442fa491199ba2444409c01307b920464088812929f253c40743b981da116438f405d8c260b5416982b905760ee402e8032946f1f843ed81c70f7128ce0858162943f129c1fb8832934b20fc32988288a6b20fc3288838889f113c29a89a485a3124416846dd824a153c36e49c3960e270a479c54d079623ca460cd531182008c3098a1e94630064014821684e709cc1388b48944f2be45944a2596122e340b98b3694470234047818f018e02fc0ec4a2182e62c2a4dfcb05137d287e04980910bd5287654c85db1551286e0b881ca932b12ec1ea45418122023c6f742c7806200bc163449f805e127c6bd89950a81285e770827e84c33184452805704c11dbe68c876e8ffb1ff440ac81502261ef24b2c6550fc124f607b81a90271242629f8c5691eb03dc09d48d391a625940fe89088aeb15d449e81fb11e9284e3828734942334f449f4a0f8cee3ab2506c7370a2f144c32a85169417115c5b94a098cee026a503c1a7114118060ae88708b3f18042cf887286830acc125834084c3097413082148a6718b42994a058c3a3282501c2b11c8527f62e089fd0606185a500c29d194608ac0f782da93ff136462f49fd853a39b219ec353067927ee00e8d5c8e9b1d3401949f989320ed24cfc99b0486267a074c04901d124a62208273125127d62c585e693e703fc081854293e3153c2624519892214624f7c17502de2bf24f6c29d045527962348ee893c3133c48549cd88de0fc24e5c54d098d271e0de8572938b27140b9816f162127165818175172926fe4df8aee936f26dc57149c395e62cd40b88b4293832cc40b88b3e937f2d040b88b32936f2cac0b88b38936b0b641cc499b8076266a4d9c23d0d7126c601583d2935b00dc04c48798c9e21e24d5c0fb027126a60f98262934b11d4738499f9a4e0a9a4cec5b50c2d266e12180709333100468d4997874211841ef4625806e01ca311c6250c4625da355c46d0d55264600d8990932b06e40b14993837a05324c8c02f07a5263e0788db0931b06f4625498b83da0a6411548b7820a22da4c2c473075e0fca4c1c2131996260615a832d00ae0b724bfc70d07be25f6007801518e525ee23585f892f303f40a54975837605324b9c475086d25c630a860f09e925b624e84f692d30cb464c4967865a3682034c06905860414019495b850e3b424abc1ad011e03cc671494d830205924a5c05f1a5d252664d822e8f5b0244046827b0f59251e2dd856c928b00e407c816f01c6055c472807282f33b541f9817900620c04117494388ce39f24a0c0910532036249fc46107420f7249dc4011ae924e607c819902ad099e1fe84411b2d07d6133826303ea179249bc577033e3a9249ac1051d791a3601c868c926706a46ac493181da11b422680ab003e10da497c5850bcd24b607280748597152c165492b97e213445fb4927807e3ac21b4c1a306d1029e053857880830384020491b81be370248cc5471bf5245e14b8c74922b022c5c84913833a306a488c0611d35242e0cd88a08d731ae43378071000a0882482c059190a04aa025c04b00f923ee02c83d091ef0aec16e45119382272c2888a1091e70234049845c8e9b0afc3a640e981d202b21c4c38918260e345d448e58d4219aa408c35710212366236848691a306b41be48cf80b204ba32dc2c106f912ae255865b146123260d8818e8e4f18ec39348c38fd619443f04825841e20922efc5810bda092c3b58e670bbd1de631b87789183023c048834e914f024c45348bf8ade22240df834a917b22f46038b2104e62f1245ec8bd04de09d458f48bd963209c45de48bb88e215c245cc04f00fd1d4e0608752916f06d40a448b583ce09a2193c64f064d229615b82dc866b24141c78e8b0669221645288730caa2212459c0c31b1922be0db837c915b00b46e548a7875200ca452c64f0ca221c2451c46d086d0c9e193880e914303dc09c489f97562ffc5668c1916ca) (ReplayFast.packedGroup 6 0x36406d81c515d62cf4571810515ba2cac07a846105de2bd41d18199074b03cc56f43a3810e31944bf82e514a10bbe0318087034a319405e82e50d4a2ce2175cb3d1651093659e8ae31642094c1268ae508be2cf4571810515ba2cac237847115de2bdc57a85ad034a2a62129c2530f1e299a129c35d15be039c573424d820a2b7412681a504a50936236810515ba021c595845f167a2b8c03180bd0d4a03d40168af1049a09ac19c8e6b04a711c457a424d95e22bdc22f80871656018c344871b1a121d242ec8de1049a14b457a847715de16b42f9424d88be00bc00d842f085a0e841cf843f15de33345764225887a10e42a48542838b041456e81a306a62cf45718107165603d40108027005a01bc57b822501b60364237847108da2bbc57a8af10b5a193429681c50eda1c644bd87870bb22d0c57241c588e22bd42368af10a5a02dc352874702ae15840b681c518da2b7a112caf7020a2b740d18b3d15c6018c0438b2b049a094c68480bd19e632cc3a387090d8a132423c8aef0b5a293c71683e515da0fd400a83a50746089417382ef05d622e4574866114ce1e0c1fd863f15e6190c43e44798992041456e802f0042009c03784eb15ea1e04295852d15e2369423c84f88d8b041456e80871656068c59e8ae300c6094c6848749196600bc3628af5130a16b448a8aee930b19341a98b3d15c6041c0828b2b005a01bc4bd85d916862b945cc82e502991b16129802f1b3e2bbc4c98b3d15c616b40828add010e2cac0d182e50d832c846324253820e0414235846908ca2bd45778af118fa2612126c06f049a18dc31c814c849b16ac57b810515ba068c1a98b3d15c6018c0438109020e2cac07a802f003600b452b86170b16160c5a18ae506a2078c19d86c1049a094c13685db15e21b1405e8a990d4a056410a852b15c231740fe8af50c9a268a362c107020a00bc010802700de117c235846908722bd4577847918fa359a360c087165603d436286c10d4a1a040ac846908ca14ac5778c7715e12d0e1a5826a967b041456e80870212041c5958a5716860b94186830905fe185c5758ae903462d9c57780651696162c57b8b3d1e1a11a4572833b16d2342437a8d4f070e2b9a5b4cf0d15ca006c010802700de036c06c8c5308da299c5788ac10bb623725b3cb43020e042452b830d0c2e00b42de822c8b7f16f42df861696cb295c037814d16a318dc4ce4b4b805a08b25a1c02d04552cae5958af6967b0b04082830906952ce66ce8e6a966f01bc0a44b3582922b6a48ac40b1acd17d604589151a1216ac3a488f10bea2b92599c19b01ea000c7098b031a3924b611e892c96532b8c590ca6115cd245e01e839d08d20fdc2d583df0e1e19cc57380e500e5225e07180728fd70a4444b46cd91e22b8a2b6c0f100cd0f8e2dd8ae2852715b4576406f80de0f8c533406f80de2b8c031819705262bac0d881bb036e06fc56f8adb15ba384c57a80e3010e1b343f58aef133e245c63387730992346c5738aed050e08f451dc03d19a1245e1498aeb037e2bd40db81b115be038c4cf8add010e01bc5718063032e245c05e499f88d62bda48bc06f15c60a1c57347eb85262bac0db8add010e06fc57a81bb15b601bc571819708ce134436a8ae68d9b0fd420b840b15da2bbc01e8ecd1d6d0a4e57387eb15b606bc56f80e3036a2b7404381bd15ea01bc571823d00de2b8c1498063032e1e2c57b8a3b0d991fae0378ae30fd621ae11e8ae68fd701bc57181971d221e3e0728ae68983039c0728adf06ba299a0f6c0e5070e0a244cf836304da09bc5728339098101be03781ed037606f45758af515ee19343f541ed80de2b6c57b83e310d61e3c0f6486b95b601bc0cb80d314ce07b40718b2915e62c8409e8c670cde01dc03883fb00762bbc0f7ce7515c107b656f81b115d606cc57a81ad15ba034c0f6822d045616ac1728af719921a6c3a4891683db2b7c0d88aeb035a2b7403781ef03da21ac5724b2995ee299c071806f032e2ca43c78b350002000c5994b3580de1e3c0718197166a01c400588ea966b017c037819701c61e3c66a8cd115ba0a5c0db8aea9643299c03780d315e613342678af515de06e40d98add15be2bdc0718e750f1e335401d8ae080df0f8c03746878c9a2bd21f1c0c11b4503ee2348af680df034c533806f1c662922037ca6700be065c2d585bb15ee2bbc234806f15b606ec0da81bd035e2bac56e8af515be0a5c326808701c61a1a037caf70b762bbc2348a6707c601bc57a81bf036603ea1f1ca6701a62c8207dc0fb15bd01be57784d115ee16ac0cb82e5027a1a7438783e307ca01bc007801316673364595c28b15cd21ae1a8886a965311a4235846515de2bd4578840913fd0f8e26883e28f1f0b944c58ae505220224069822b03ca2b8400e82310182314c533878f08d216ec57740fb94ce034c07d82e516433b7c52440fb94ce03ec524cae104862b9a3d4c00f15ca0f942d588f081f7299c0718aeb01a6079473a8aef15ee0a5c23480fb15ba06e457a864d09a21ea467046839316022457240fb81f6021c0cb80d30d052866172822a93d716ac14c8ae515ce2bdc03082831c6a1d242fb860981ae034c32685f18ae22bd209fc1a700c20bb409f8cf319e233ec0088224827f002c006813e8a2302240f181df1d0a2b8411e868514cd))) (q (ReplayFast.packedGroup 6 0x2bdc0448b2b15ce13040848adb00c20a7457581a70d121c6c1b480d701ea00b40378d3b04490da609d8add016e2bbc295853f0f0e2bc21b2c13b15ba0434017801b0042009c0168a57045608b42da884686c711d4484435d8042009c03780db0d2d0556016835d15c60d8c14e8a1906ba2b8c1b1829d02122b6c0d480b715de134409d8add021a042c59580f5005a295c499869d0e1e055467880890116003c5728af107ca0d1c2d58f0d0466178c185861682ab00b40aa85ab04590d8e57580b715de03d40848adb06c624cc34e870f19be0d7457181a909a20184595825319e22bf43d4436386ba2b8c57384c105ca042456d81a9016e154c09d8add021a00b4117822b09f627aa1aecae715ee13040848adb035202dc57784d116560d5e2d68a6105590d4615682ef8b5a2bda156c70d12fa0f920e2cc7b14cd04ee57b8253016e2bbc234813b15c6042456d81a1010e01845958d0919662b9c530835d1cf6299c0028cd082ab02dc577810915b603d4010802700de036c06c847108da2bd46e28af08277094c09d8155005a0bbc14c829d15ca2bac57381c505590bbe09d8b4a852711c42b54155816e054607d8aee8277054405b8aef02120084013802d00de04ec14e825304560b94160810f094212740aa845f08ce03643768af482ab042456d81a1010e2cac07a8cd88277094c573810915b616ac5758af70b6a04ec03080b715de11a40d08b2b010e342437a80f519e213241498749005a0ab457281550672098c786826d0bb217e405b8aef08d2042456d81a1010e0184595835719ad05560848adb010e068407a8b2b00c2342437a86810d42244c1b1815515be0e140b681d6855b042456d8087034203d459580611a121bd434086a11b160cec6a7816d12260e140eb8ade85270a64572860906d104ee05b8aef15ee11a40848adb0342021c0308b2b01ea00bc016806f05ca2b9c260822b13161a0434480d715ca1a84387833b02b214ac2f3843d15e20e8473583e51a762bd205bc35114ce0a4c2d5813b05ca042456d8b2b005e295c1b28ae305da0ba45758ae9016e02cc0d4819b03422bd456f8add08ee0e3c085810d1c0a2b9457381e3047a0884663866905de01da05bc36515c62b9c59584c1016e0a4c2d5835114ce08f454c8ae502122b6c09d82ed15d60b9457b8a5b055a021c1c28a8c855b130452d82ad001a3a8436843658b760a4a1a8c413003601fa05bc0b706ca2baa05bc0b714ce0a4c09d82e502122b6c01782ed15c6262c1a84365816e299c22f8293005e008403780f11c2e0d461f38c3c816f02dc14985bb10d62b8a05bc351016e02ec22f82930b56042456d8b2b01ea00bc03b83f507d6132409c8c670d720f8a1a8c02f08be03d405d810915b619a434981390992102c1f542eb95d6385c5724293805e093623782ea827711bc00d840b027601fc533413b95ce1304017840b029e16ac1f58b2b0276319c4d983e28277042456d80f5099204ea112ccf1038b0b94117410995ee2b9c0e280d70212041c017802d14ae0894571824d15de16fc1f98143045d093607a810515ba07141128ae3053a2bac14c8ae506760934260808716560a4c533805f08d202f435281590a561bcc016810702120e8c1a8843915d20e1c1b288db0c9a0e5c23ccc4d15e910e60838109005a0bfc5b2822e8747295c1238ae905fe08bc2dc899c852707140618d90844b2984260824d038a035c0828add010e00bc1128af508d60a4c533835d15de0e8c2d58413029d0e8e1ae8aef0982030c0ef8cbd15c10d7626085ad03be33ac5704293849a018c0828add010e2cac67987091a1232cc037829315de16b473d8c65002a0b941f284c902990a4e126810515ba021c59581c501ae0424083802f14ae0a4c177c3f50f210a4e33f894b0b5600f41494225805e089423482ef15dd089603184c1049a07140828add010e04240838b2b005e34243698cb3044a2bac1d18a6706ba1e2c56f43a3849a018c0828add010e2cac67981c501ae00bc03783a315de16b452f8c6507f60b946aa8af2874713ac1f983eb0b560fd433f422581ae0a6c57281e31cf60894577424d838a035c061810515ba04240838b2b005e02cc0d2819903462bd456f8aeb06ba0a7457b8a6715ce2b8c11e822515de27941fa83fb07f22bcc576871f09b611246bd89c6844b295c2758c6307e50716013802100de093406c83a5044a2bbc57b802f038a11ac57a82ef89d624520e2c10515ba0664126822515de00bc0e285ab05d7102c0a741c5967a2b8c031810515ba021c5958027004201bc12680d901b602f4352822515de0bbc57882eb038a2bac084810701ea00bc52b8c6515320b94572838306720564295843d0bc6185c27785b707e508961778af115ee0bac013802100de093406c80db038a2bac59e8ae300c6041456e808702122cac07a802f0b5a11a40798adf033202f468483a318ca1c3463986a50e922bd411282e5002a17641f285f90aba36740ac42ef95ee1194013802100de093406c80db038a2bac59e8ae300c6041456e8087020e2cac07a843915de0bbc0a18c7d07062bd419c81a5198a39aa177c43915de2bdc23282eb004e0084037824d01b2036c0e28aeb167a2b8c0828add165603d401783f30b560bbc2f8443995ee2cf457185ad05d6009c010806f049a) (q (ReplayFast.packedGroup 6 0xfe452e8486819f2b9c0158ae3050e33f4533823d0982279457b407595ee2b9c0158ae315b60a1c260806f08d20d5c26484d111762bd2035c1a715b600ac57182e505ce0bd2015c02b05322b9457b8ae7098233f4533806b07ea033c5708075048e2ba4205841d082e2bbc5798aed122e04ea03ac3f505322b94044829d15d62bdc14184c119fa299c205841715de2bb4234839d007a01d44a586690356068c0ce870502122bd456e8adf07ba2bc42648362844f102c57740cf8076090c03a86710da60a12035c02b05322b94044829d15d62bdc1418ae719fa299c52b806b15de16ec64e8da51bf20ecc57885eb08ca176c0678ed305ca1c9c76a830715d22b6c0d38662819f2b9467e8a6715c209ec121826e80d700ac14c8ae501120a745758af705062b9c2608cfd14ce017c23480cf00d62bc435583a90892311c2ec892f07a6296402d8d0915c21b1c705406b80560a645728af7019e01ac234829d15d62b9c2608cfd14ce017c11382ab15c1089e0f2805b0b4e3b4c2eb8217021b0ad419782dc819f01ac0158af708d20a74575828315ce130467e8a6700be2bb401e83f9019e2bc4084866900ea090c1238ae115d23b4c17f813b0c862b6c12681a70d0e17d2067ccfd14ce2bb41fc806b00560a645728ae7019e3b4c58f8ae0819f33f45338aed07f200f4035802b15ee11a414c8ae501120a74575828301ae2b9c0678adf021a090c1238ae115d204ec3218ea7090d04362608cfd14ce252c0f18a5908f101ae0158af708d20a645728089053a2bac14180c900d62b9c2608cfd14ce16ac2dc85b50452089c1548af105ee2bb401e839d07f204346e442f793ea1aaa154caf708d22b940448cfd14ce10942ed83a10bd6043446b88e907f22bb41548ae104f609be13788cc8553130467e8a6700be008452b805b0b4e0eac0408217042a0adc574826d11ba0e1c1af8caa821b16ac23484c119fa299c02f802100de295c121824715c22ba40408aed07f2245c1ef8af30e12043467981a715b50936753871e8103016c2d38d65075500ae0358ae7098233f4533805f00de295c6728af1011600ac577808108c20e84121824715c22ba457b8e33199e3b7c17f82f706020a2c2d585b515d62b6c30b81a719e61c241ef83e507ea0fec1fc84c915e62bb432184b0805701ac037846f01b200ac2dd824c810301ac037842501022bd4238894101b22b9457b85db0bd21eca040cae7004201bc57b82a905160e84230808b098233f4533805f004201bc6798d090e121bd4186877f07ca2b6c04082ff06120b945748aeb070e348a186c28b098233f4533805f1b9a19a42d58e3313362b82154c1e303522c2a142c28505510c2e1768b0a85eb0bd45744303993608b2154c26f05510ab61458cf282c70ab40b142f989821b3a147c021166d094e026807e844b067c56f41e3835206ac58840cf95ce0a3c1248089162a038c172806b00be008403780cf0486078c5708b1903ca117c112830300e6094c576805b05f10c0e22f806b004200d401e8aed05f3229c4a38af108c22bba112c38b0cd2089437782ad867236fa129c3f507f20ff44cf8aef15e62bd42dd8e06844b008403786690cde1bbc3598d4f14862c0c56e40cf95ca2c541728ae709820084037825315d60e2c0678225055a0bfc18082f715b62ac459988ea855b2b9c12981e315d5033e5758ae5011e2b74067833b0f61094e1428089162a0b94260802106120bec185830315b62ba4331838d04a61e5c558425388be0b9403786690cde1a4c359813d039a13242ac85f0844b2c5417284c100420ce415e8dbf0de21bd467b8ced15620c3456d41e395ce2ba41c6824703820d4c1cb87da83bf08f42608cf700ed071656d81a714a904ee2348af3051613041fd813b15ca02240e28ae314c227920e2caf307f6333c7698aeb05fe2b6c26781a7122104ee14584c1027623c45308ae282ab0fec1fe8aef189e2bb209dc3fb13ca1b32086c149028e135c27082f882131194382893f099201940458ae7004201bc2608713034e2cd205bc19f1c55008605b8aef01f62bdc57380b715de043457185ad02aa2bd409d835d038a042456d8b2b0042009c53082ad0336371c56f413b838a043457180b715de042456d8b2b0276094c57b85ad027e2bac14d8ae715ca298414686bd0e1e38bc5278af1188e2bb209dcaf704a604ec56e815515ea14fc578852b038a043457180b715de042456d8b2b0b5a04fc7188aeb0bb60a6c57241c584a6042456d84c902aa2bd40108027038a066c56f8dc701ae3bd20e2c10d15c602dc577836915d6071414d8ae715ca2bdc04481e30b5a298474241c589920d940848adb021a2b8c11282e506d22bac05b8aef099e2bcc17783a315ce077c11e81c487470434571813b15ba042456d8061165600b454c8ae51c063814136838519562b9a112c4c904490da60848adb0992043457182ed044b089457b41c5838a2b82112c225021a2b8c05b8aef165616b4360836582aa2bd409d8add0042009c037808b15e211d429f86ed01b108960aa8af502762b7403780d7044a022c578853f0ae50896573810d15c6042456d8061165633cc67d8af7016e2bbc59585ad14c2088a086c22502122b6c1b28ae709820a7457581a702762b74086810b14ae2d444f5422582aa2bd41b2829915ca) (ReplayFast.packedGroup 6 0xd541ad8361103d001e0db88c880070e7c70c40019656001c00180f30001000e5738cfd14ce08f40058ae28003000467e801515e22b7c07d8aef001e2b6c533800d15c6000c3348693198e102c62f8df9099216ac5838772802b119457b400395be0034571800f15b633f4533800715ce000407d8aef01b601c400a840b00062bb46278d1b0b5613244d98c670ee50036006800701862aa467e8a6715ce003400380db018601bc4cd86690ce21afc369802b15ca35140108aea8057003400080fb15de16ec61b400b95ce000467e8a670016294a006c00105ca0034571800f15b6001c67e8a6701e62b7c3b88ae6801b0b9407d8aef0176003c56d800701b633f4533800b15c22b9c4cd86690d2604f42648c9c8017001c0618e7502a1000667e8a6700160004571800d00560bec5608ae8805733f45338ca314910036035800c80430784584400d80160004571800d001e2b6c00380db19fa299c02f8cd1000600ec66c8ae105ca00aa006c02100de295c044808b010e2b945788add068e0df4002c5390c8d0006590800701b62b9c00683850cda2c8400380db19fa299c038806b00020012006cb210016003c56d8007001a00d4002406b800e003c56d803583360e92002cae71642003c56d800701b6031467e8a6700be1c4c6798cd10daa19a467d8005099201dc11083f507b616ac1f88aee801b003c56d800701b633f45338089010e02e45728add1d721aea005cae7001633f4533800d048608f401a8ae103ca2b8a006c00701b633f4533800f15b62bac0d3800d1d222b8a006c00b19fa299c006803b15c200ae0f28007018608aa006c00f15b62bac0d38cfd14ce017c00380db001a334200accfd14ce00f4015400d80162bac0078adb000e030c0448001001a2b9400a8ae103ce00d40158669198e01ac76f8ae280d70bb410f4035800e030c67e8a67047a08ac571402b800e036c67e807114cd0056005800f15b62bac67e8a670486005457182ed0f5d0056341800b95d62b9c00a808715ba002c172800f15b6069c0038cfd14ce008403780f315be0e2c6748d110d3605b437a8162802b0b940078adb034e001c06d8cfd14ce017c3898cf30d5a337c0078adb034e001c06d8cfd14ce017c010806f01e62b7c5738cc90716244c56e8b051485003e147800f15de137c5798ae700562b8c1438cfd14ce08f400380db006a00540aa86b30b561ae201accfd14ce2b9c0158ae303be1ac400ac28f001e2bbc2758af509be2bcc573800701b603cc56f819f0aee0be40e68ae9070a0e2c57582fd0701003e573802b15c60a1c67e8a67047a0a3c26480350cd21c14663800f05de088400a83e0801f00d43348ae700562b8c143828f099233f453383fb15e60bbc26d800f15e900d667e8a6715ce00ac571823d051e132400380db006a2bd426d8af307f601da01ac28719fa299c11e800708ce00d40cf83a4806b001c06d835080572b9c147800701b602fc67e8a67004201bc0a3863b05fe0c1c5748247005619a4558402b80562bbc573806f0042051c1848aeb05120c1c147863b0992295c01a85ab0b6a003c30b84e515e900d6377806f0042051c17f8ae906122bac00380c31c662b8467e8a6705ca001c0f68b15074900ae67e8a6715ce01bc010814705fe2ba4123830915d60c1c147863b05ca001c06d80c3017e13ac57a81e3156219a437781ed03dd003e2338705000e036c67e8a6700be0f9400780f3044a1c4a003c00715de33f45338ae700562b8c11e84c1027e16ac6278aed007a00d463c8716806b01d40038aef08de04fc2d5814f073600d45788af700de01b409d80cf1c2e2b942ed806b085606ae21f8d62827f00d45788af7000e2bbc237806f00da04ec0678e1715ca176c0158ae300d62b9c1438cfd14ce08f46c2413b806a2bc4045800715de11bc035806d15ce00ac571828719fa299c11e84c100de04fc54c813b05d504fe573802b15c60a1c260803515e2022c67e8a6700be01ac0038aef047a16ac6278a3b15d904ee0358ae700562b8c1438cfd14ce08f4260802100de3194172830a819f2bac237806f034e06ac56d8af509d615c203ac007044d00d60038aef00ea001c57785ab081600ac037800715de01b46728ae715ee033c14f8aeb075e024c237806b15c60a1c260802114ae317c63584c9027e2b6c27381f3006600d40678aeb000e2bbc62f806b15ce13040158ae3050e132409f8adb09d62bd432681ab19fa299c11e805f0f6a3342067c00715de0ebc237806b00da33f45338ae700562b8c11e84c100de385c572840b122a37e42d582f7051a14445768cc7007a19a449683fd15e6137c4ff8adb03522bd2035c00715de01ac57b846515e201d62058df880d701bc0038aef00da2bdc2328af108be2b9c0158ae3050e130467e8a67047a01ac0e28aeb1c2e0f9c2058c5e80d7001c577802100de0524275899f15e9001e010806f000e02ec03a4007804201bc00382e51616033c003806b15d600ac571806f03360ba456f8a7115d1001e0158ae305de33f45338ae7047a0a1c1118cc70cd21af438780cf098219741fd8af3004201bc038800714c60f9456f84c902922b6c0d48af5021311c477a40cf804201bc03ac0751b0e0424230846715e2033c57a410995ce00ac571828709820d5c57b40cf88e233f453380cf07ea))))) (q (q (q (ReplayFast.packedGroup 6 0x14ca3a3cabf1586176c556413b82760a02222c1ff08890b462c182d08577183c29482ba8d53019c59d8e5b0d511cf6117801d00fd180e45982308ae7328c4c58ef08ab3180c09285590ae51b463e58cff1059099e06e82668d9f160c36742ef81ba0bba325c8790c9512d625a86d08e77152c6f443ed8a9e0fb21c0c54907010c7e24a831e86630cc41c8472780be334202ec61500b90936319824c84cf010c133435180720d420d3c19f034d1c8e0738afe852b0a544f240698e4601a2386c23d12b519fe33f870c8b330f041df88408a03153471d43b7819214020afcc3b0bfd05062cc83b6821f0b1424e814102be043a38cc9b713de28845c745e3806200bc00f82150bc51c46017849b0ac90aee30a82bb0ac91c3616d82e3024219b20ddc1cf072a06fc0dd84f2879b0b6c16e80b9148d0996069826507991a6e15c869a879b0dbc77843c9879a0f2401946f580b204aa379c65313b51bc607e86f68ddf149c26146d58afe04aa2b3c5671b711b4608188ce838f1f340e3886c8d9f161c1ff46cd890611ec06c46c582920c4a30ec031003e08521dbc3b7145d0e4e0e7839283eb07d42f4448581821d9a152c2a511a911f630e861686ef11f424280d886eb0dd41bb80d8888f049c36242bd857a111c1a5421784fa085c13f46c7837e036227fca4b0446050c27f415382a6341a362c11f00651b0607e831485830b0444046bd81fe04aa35dc30b0aae15744e8421780a6085a0f9c1f304d11ae66d4879084ef123c34c415382a609da355c74f0ec61dda17bc9f305ed06560d7814c832706540c9465b8cb61efa34dc22305c104f60b2813d017237aa28dc79f0a3513fe3cf84fe85f71e7c17d406d8f3e01b2038c79f00e104fe3cf813e82f71e7c0bd46978f3e33921d5c79f075502063cf808080bb1e7c02e468d8f3e208a343c79f12ad1a0e3cf88a68cff1e7c41242298f3e08a2336c79f0e7518be3cf862e857f1e7c15f42c38f3e0b0a331c79f1cad19863cf8e1681b31e7c06c40338f3e00ca32ec79f1871196e08987fe87870f0c4184447916e0c4a17ec2fd12e904ce09984468c9b041c65844a3805a128a313c6090c2d18960e388388c131e7c6a5419591a206522fcc0fd029117d61598cb487db04946eb861507d917ce5ed8ad70472300a2f8cb5314ee08e45a445e382560b822eec189073116fe2a38dec8b6b08e45be45af8a56055a2cec235154d13ee27d8b8a8b2702cc039457599760bd22b9c12513e2185416e457184762a2a2b0c6310c89157e27d8b888927124c61d455980b636ca263c54f098d14ee2ba88d28a23144451345398bb6303228dc08f1e1d1446512817502de2bea286c47313f2317a173c18f00460df2167c2e702260b3a285c53b08ea0ed2280c0c70a820dfa27fc63b09ee3a6430a87270e99133626784cd183913ee27d84d1099a309227dcc27099e30a2277c45b16e513ae1ed89be868b0d7447284b084b7164c12d85e6836f06dc1a28a3289c315f40ff859c876f0edc52044d38aae15544ed43ff87fe3162262c1fd03fe243a139c27300011286250818e8983063c0ca854b115d12c601c888a894339fc0b5449f8a0e20f223cc3691a6e24fa21ec4cb099a2e1a21dc57d1cb110e6282848f0aaa134a219c7ff100a142c4004431874e223a202c01913610ffe4478e9885db00d414e82ec87e7016c2d3840487cf03746b643e39096044c40143e190aa1f44089880c87bf194441543c78ca621ca1d6c6130b810e96480865111f10a262578b2505110b3e59282ce8217042c0b443a3895628e217cc19905f10ab631382ac871b06644a24163807a058a1c3c33314450b4630e82d0870310cc24f436988c229ba186c409061909e613c83c6863f153418f436581ba18921afc4cb12850d760b7893886b7151c6ec411d830e04721abc41f1cb505ae0da816a86ab03b4505435181ee349219dc475117d0b061608764854b0b24218406380c60a92197c3a707621312186c46f195d0c2e4e789df0ab62772183c0eb16e50c062008d6285ff03ac76042fb80ae325217cc0df14350bde094812d00b2246217ac1a113550bbe13889ac85db183476742eb853a08c2174c71107fd093628d824d19110b9e08984ae855b16042f685ae8557186431989f90c2d0aa62ee850110990a7e2a684be853301644ca428f89ee03f42b2428d84620a741a4428985660b3a142c313062a0a74181426f86660b6c3078644849b12446f184bf00b20f4c01783ad074e13c427b81bd028e3b2472f4229856a1cf2113c2131a3e085a110c4db116d000e232800283db07b411088ec844b36a41f54223803a00b4095422191c207b41de88e6843f0b6470d41ef84ea09c45dd41ed91be23820f1c7cd10a2044c40441df81d602ba0e6c4670aee132c1ee8a130a2507162058d62834f118c2bb855e82c70ff449b8cf9112d055607c868c82a3118c70e413f8206374a09ec0ff02c904ee02889ba823b03ac07dc0510155033e2558a4c817300b400d821480ef15346ad40759302259a038c2b505b6379c1048143006501be236844d087501b604984751c4900ee01d887110aa13fc431406b857a196a01dc03b023a213201dc50d1e0500d63068615062500ae069822c80432b5c56c864d15910056104812705c1003e07f894c801b039c156400b9022) (q (ReplayFast.packedGroup 6 0x81c2d3820f0a09033613280b105b20ccc01080cd1c76016c2eb854d0a8e12dc4c882cd13f61a0c6de83550ea61ecc0b28176819b099419985d704ca02c416c8333065a00842938025098618343088127019a07940684127922a1702058c0b104ca0ccc39440b1816200840938daf003a00c44fd862f097a2a12093c0b1004239343d583c91c76099419985d7004236bc058832d097a0b84307861313321d4c2e080d199de04ca058c265066608ac30f802101620074018862f097202c406885890b510346058801d00420994018862f05720ccc18c861f01a212cc71d40d18bae163c6d789190062185c31085b9114606446de8507074902c613283330456099419980210f56125405882810a4e130c6b084be8163099419980210f56111c2eb84951c9a0e1430f85270986246414f812705aa02c4068817b0c2e15a42dc87d08a0f18fc3c287510a0d111e2d486130b0e111a297c8bd0a5e2b34557877715aa29b44948a948a5f305c121852f0ff5149628882390e31141e32788fd11fe14dc47744958c2a1254223c44705c1141632e86ee893f262c497444b993e0e421d6cc6d195d0e5e6368077195d0d9e328883e845708ac24f42fd844a0e5a15bc66d0c0909963c183988457141c28241df95460fdc5504021804207761298e5b00ce259c6f580c3018203bc58640218042187c0ee822b0f0507760ee869b12ce04cc1cc83330a4a14240c8813083bb008430f81dd03be08ae199864701e606dc35d8de10bad077e3c181dd80420e64199852505b214241ca8ccf065a187c323838503ba079c0ef820b041e169c6f08e030e8e112c1b341df83ba142429285d704f236f422583cf1a060d9a0eec9f5125e175a0dbc6bb1b79024e2f385e901261822031c33307310086010806316760a0434d876d1cb6019c19982e11bd6030407785250a1236dc134862280c7008434d81dd00c606dc1328cee836f018c0ee80210d36259c30f82690a4609bc28481b7032214243ea88bd1aa2077a0dbc225045504ce4f68394826325943f4406387320ccc292850903ba008434d89670c3e191c1ca89ed0266018c6f586bd06da358409888bd194a06467478ab90b3a2a52031c1330042259c34d839513da0e6417e83330a4a142430f864703ba09a40c885a900c6184c2c382e10f6a358445e88c5124a3a3c3bb419186aa115445e890505c206dc4e187ba80c7170c4e685250a12187c3238967070a16a43c386130b0e0b846b088bd00c61fbc10e87d4826700844b3869b072a27b41cc82fd06661494284861f0c8e1eac18c81dd070a175c2d58191056e37ac35e83d704ca0db42f18d61068e1b3445e8063107a24744918133123d06461cc83950666149428481dd00421a6c30f8269075a24540c8801f05aa06dc3a38623938622f43dd43ad87320ccc2eb802112ce1a6c1ca89ed0c46183c1d6462387320ccc01089670e52077434d82690bae16ac1ca89ed05fa1494284861f0c8e0e1417085e31ac2018c185c05907a907760108281061638ec0ee8cee86170084140869b0c3e226c3238d611bd5008612980208323359c23783f10b86178a099c623026500860c887c3071e0b4c19685230f5e19f428483850c3e191c0798cef18a2034c0d78753019a1aec6e88d5108aa2f9401089cd0fa220f41858655186230cc60485db13c51f463c382878b3e0a1c56b40218cfa14241c285ab0b8600842f18729122a0a1c3c347c38f0606423e0c8a5070519f6199867c8f5f064410182090f5e38ec3d9cda701e633bc636822504fe121c0d6826b066a1dea3d7c19106661e0e1c881b119dd1dc641d88331062058441b467d8b9e191430783cc83bb11643a94191872a26d41cc83330f5614942848ccf05fa1dc463f83850c3e064400f805b00a6083c2eb87290b56018e3238d670f661e1c1438a8715722a0c5578ad915aa066c0314191936a0e6419987ab0a4a14241ca8ccf05fa1dc40c883850c3e0b243a3872903ba170c4e68787050e2a1c55c8acd150629b453c8e29008e066c0ba80f71971077630f83990666149428487470c8e26d43d582d3072a333c3b8819118fe0e1410a85e303ba359c3d98787050e2a1c55c8a6d155e1ddc33e8a788ee30e5410182090ee20db4104820b0c3e0e541b783850e8e1b3450b83cf06cd1dc630f889904fe1d1e6a889ba82ef270c0bb46bb8896236229cc6bb12290a1e60b82870f5e00dc3b8423f80ae07a430b82fb0b0e08520c8c5a7032108ee11f823b047a1d1a11fc23f180a14e4608423f847e1e0a3dac6470f67112c78b47b191261ec411d823f15711ec6553824717d11e1e3c38aa68f5f039411e8cac8f5307f4548419183220f523cfcca307211e3e017801f02551af615b8deb07ae016435e43679386227c3df87c3077a1f02010caaf154e2a0c564802106cd1e2e60b823d0f0f2ffc1fc8c00844b030c06981d481a316dc6d480d104491aee2db8da889a7091c122823f17610c2e35d830b09a6279a3c1cab71576176c5554781807200dc000477f97be2fac5f34777955e2b642ed8ad48ee728745524771807a2c8a282c8710a0a218a317c7ab0c5d1db672d825305c51d9e72d825311721d9617086150985181622382dc8bfb0f0430285fc8ec7035c66d474d85b60b7402b81da8b7b16f418a45818a422fd2299c5810bda) (ReplayFast.packedGroup 6 0x216c2cf8e8d10cd025e15a8121012e0b7c05c81f39102327c719831301a60522090c2b51b423264090811b199622020f6c51f0c89024e04981ed078e20aa0f6c65901263a0a0e8c7210fc220ac1928804812f088c015c02b0e4a1b04440402b86260c4401585f8812718d42cb831901260ad44b380210172260c71f888081270c641cc85d5063217240e880930b2e084c64b84fd111a091c644809703da1cac2cb83cf047609120f6c4c503fa08dc0ff890d1016240c48382ad1caa1d7204bc319048e32242ea80970b2e084c1c2889d05ca07d439583cf03da16843a786eb03e62de419587d70fb21f541a087e683e7325c4468a91012e18d430c84d703e62eec1c282e507222f04184878d1769091e64b85d5140a148a0fac59703e9074618c83990baa0c64636861905f90006000827304ea2d7a049c3190662074404941f58a76194415241d187260e641c881d106e207d20a2c373028a0c3a049c09306320e62122cbc1048e2a42049cc97111a165c109809304890bf665780f30f4d024e18c85c911e20bf400e802d0125091646182418482134c2b88a888483090411b824515350c5618a87d503fe1fb217ec22d0e4a0bf2195c32b0dd23322198c36b066107d606c846d03e90e4e1b983928583184430a82c087871d446ff42e9877e0ba421d43a59ad20f4c26143a38b220ffa1bfc2b307450c5610086d8814b029407e88808617008418542db856a009c06383b70d8901c631d82b505b6080c64c878f0e9a01c464f8314857b0dac15e403586fe00d21a5c0311c950b166da8147058a0d2a1d1c57d08710c2e327830a8707211442783bd107508ee2cc823a86db0c74222413d827a059a17bc54705ee37c2142c4911c9d050e0a18284866b224415c8a92832706f473141238a9e006c0918192865b171c39843298ede0f9a06ac0d50c910c2e42c882e85bb1f8c194882c859b02340c888bd0f5909be51b826e857730ec4de84f485732244551823515690ade3558b0e853b0a74454848f11550a7e3d882d303210a76246848b1161005600a82db04060ada14ac7990f2a1e943cd4287938a2704000427984e62d1a137ca87174e2ebc5d28bad175638a41fc8294847f37e42f2423381ae08ca11dc833078620ea115c78f0615073e11d822b039d08ee6108ac507f6308a115c3fd07ee2b1a0dbc37b036d082e5c083fb14fd07763128828836f002c0db41cf95920fe461241b78ad2167c61441319a2e28d2067c5450a850286328887e80eb12ac06783a30aaa28b2010c1dd0041018e6d484f6804308ac0318021026225a2010c0630456008471d8399072206240c5827f039e0a6c3e04021814208ac1c88063073201d40e8876300421cac243407580ea2292010c22b00c60e640e782790042187c0db82dd0c2a183c2ac85290e661da20dbc22b00c604c61cc80758c3e35c2031c07504de08ac71d806309061dea03ac26f04560084098896712d201d40db820b1aa636bc2eb863b05720a7a0dbc021026201d44b4896704de08ac31d82b50c3e08ec0db874d065a1b5211dc61f0922047c0f4823f11e608520dbc2b5079904c613787ab050e08ac1cc81b71bf2120c1c881b108f6369421a86cd053a198409841b784de08ac1c88be5073206c41438e3b14020aec45282dd0706184c061829b036e3854098c1310476214a15dc021045609bc1cc82cd0a52353415d805717ca18dc30f8c4d18b21b5211dc23b0efe3914123877285770e645f282db189a25c2143c2cd04de08ac0108be50732313414382ba865b14a436742bb85760b72171c1bf07050b36280826e85730ad430f86d50e9a16f2092c12509e90a7e15a861f0a5213fa143cd4d0a5213ca13ccd4d11ee051a137c22b075a0e62132c837107e155c41c422b8666221210dc3fb137d083e1b087d283cb1494535418587fa29aa0bdc21d0f9904ce4df8a6b07f22714000813302e22cc20bbcdf91bc104ce59f83f91681049e539823514e9049606a8cbe80bb00bc1ea402180ba00841298e5b00fe019c59d8deb00360744058c4c10729017605885270b9e017401080b10a4e03446ad40b180ba0084058888481a3153c2a883ce81630ccc32285cf0c1e1cac16e8125079d017671d80210a9e148c02e80a18b9e221202ec0a100ba00842a880b119320b743cf860f0c2619142eb81270b820e641f48cae816302842ee802081430ccc2eb805d05a6187c3948539065a00842a887530666017416c854f0552152c05880d10406082409980a10cae0e542438da701ae09ac13f40a18aa222640508763090d04ce1698333065a15cc3c3813302fe0cd2099c54b0ad20e141ca828706da09e40c28c8681a315443a9854f0552152c1c280b9112a0b9c6578b6b01ae3b7c3e840b18bae0e144fa8279131615a43e8405d804201742ee82e280bb00842a782a901620b84309860f0c2a37ac13785d70aa2152c30f87531c2203444fe805d0cae1aea068c5510a9e0e142dd81c5032207440f6889e80bb184c30786150f56187c02e89fd019b062c1ca40b184de259c010818d0502062408885d70a9e0aa42a8854b072a02c401186070e52086c45e80cd032216ec29740cd918e232c2fe88cc816327d44c5819103da110c65240218042099419980b10a4e1d9a058c2650f560ccc01080b105b2034411580cc81a3))) (q (ReplayFast.packedGroup 6 0x22c2308cf2821b13dc279849918e101d611a8ab2807709042c6400b801611fc08f82130c3e1ccc08d811f001617542e588f11d5e014c026801f07ea079c08682630246034c06b84370ade1794205841d0c1600ec095889d00e904ae6198c31180630bc60f8ad708ca16b4386410d8236047c00582130baa3abc029805704c204340c78e8b071e26e2086c11f0016079c701810d02fe0e542ea89b8817302e40a08a2a823f1744005c00b1109046e01188b4821b38ec109400b8b9e084c757811f00ae006c0f3800b04c6035c74a84868017043430c8c3f114a17246b1871f0ea6002c0a3811a823f3abc02b810d00a6007c06180c101e63744711818f04c2172439d83471b4a002c1628c710237190c279410b89ca13b40f440c989d2138c0f44081880a26444fd8080818f1a4c38284d108ce204c75b40b9828204c2052c14b029a006c51f4097983e13345c284cb1705024e0498097014a08d415c84cf14fd029654984cf14f9025e4488243047a2dd2049c097099e2ddc2da8a80803310f427d400b80420cdc321800b00420cdc049838705b21b7400c807f005208bc04882a90599024e010833700161504014822f012601dc5804093817e031c0e980c906f2009c0a5801902560a52005c093140a148c0058021066e024c39580b9079e094c30f80a5139a1ccc154813f0b3e2b5c61683f9185d0296052800b00420cdc04980b90e560b6416981f700420aa41658770814b008419b86430042024c30f87330149024e01083370c86002c1698021066e02e430f810b00ee046c00582d9021637c4010833700ee024c16984c30ea6057a085c00b05a602e401083370c3e042c02d86411af1042e00582531da602e401081d7055214d44e68787021628dc368878b159a2b4456c83c10b5a2142085cbab175a0fe4543409380420cdc321800b05a6008419b80b90c3e024c0858077023726444fd86410755042e12c83cf0702029615481b68127002c129802102862692005c021066e042c005864307d9002e0858021066e002c72d88b90c861d92005c021066e190c08580a50eca37c41aa8deb139a008405c811b1ad2125c0b481d70ad20dec005859f01262f2c56582431829046e1aa89cd132227ec09f8169045e075c1bd800b0b3e047c04940a58216187c6cd810b00420cdc03b875305aa273408d80b9123204ec09e85ff0149042e01083370c3e042c39582a90a461d4c323854b030637ac0db41838a960b540c185ff036d04fe376871e821715b409f811b00420cdc05c8523055200840eb8deb0d360b8411781cf1ab627342a4810b03b105ee0bd87bc83b3187c14f8d510125073e29183cf02872734052413f8172008430f8e5b04561e3c11183ef045e075c15485230c8e35840c8826e823f2f2c565823917f5046e01089a4819f262c13d405d80360172065ccc1050102e601085cf066d02961bd800b039d025e15c8bc281271f743ef87e509d61ee2038c54b019d00d630682c080572fc42338bf6802b00ac09f80bf018e00540388093012e0edc15a83190c720b6c16885830c361adc2a080350c521e740ec832d0711025e04985c50029024e15a802b0196032406380bf004e0c6473083b7062d01c609f802b063200a404b87a0802b00ac00a87a2805700ac2e18070805704fc18c80710056368464c8057040e050c1144071805604fc00a831912a2259c01080b9012500ae01585c3002a01c401585c9023d01c609f89690042259c01582b5063202e4052402b827e0ad418c802b1b42326408d81f30c6a2212015c0710ba204fc185860100e204fc18c8635056a326401582071b4101c609f81ed002a0c64038811f85ba21da038c2b50c6a01c464c811f03e636820f6c319027e259c0f68203002a025c32541ed80420ad400a8319079a192c28f8c9683a30a1c4e183f7137d050e30d86110b0e18ec15f8143006505862c482050b5105762568024806b0bb401a413f864e057409f887082bb04fc0ae414580b600ca09fc0150b9e028a090c22d09460c0a052c639014902e62e5844a8127051401082b50c760c441b88376802b221400a85970632024c00c80291b42354c10a409782c225a2049c0930b2e005451880bf0032314c06480290b9208b412040938f2e0052038c2b5012e326401582031b41005618c80150172024c31a8c991b42080c15a8120802b172400a83190172024c64c8da104060744426820902220ad431a8619005604fc038811b0c8a189c27e88390bfa21ba0e8c3190126005405c8c991b42080c0b08209056a18d430c81d1027e1724322807109fa046c31389af0222194441f85fd1105074618c86350a4619120b0c2b50c6a0084090ce3f0b9a00aa05cc5d503a2005418c86350c8a172427e83910662230c0f680b9100a165c0ff884d104208ec421828902c21f2441a8866817302e409087fe83db0dcc1b886cc824319444ae896f07823a243ab872f095e3aa44a7883512c502e60ff83670ca221fc41388571bfe0acc1e082cf0eae1f4c39788351d5221a200ac093063202e415a8c99002a00c415a86351912172401540b98c6a0c640f681d1063218d42e4864509fa322410c82bd024207d405c896a83eb07d44aa896f12c20ba46d7895883eb20fc43f8865104e0dfc43441218632322410c8651100a02e643688211072) (q (ReplayFast.packedGroup 6 0x233a02bc0570bad009e264802717e22fd402e8a9d01fa115c2248b1b03862fca07ec02717e20fec021803311f60ea45f981c3127e2c6c385811d16e61acc5d1816d126e1c7c5fb405d80b200cc03e4029804e2fc4021810301fa03fc6428b7f1736068401484c905ea337c63386b100ba2fd427b86330a1e04bc54e8ce71746115c58d817101be194c0e4412f8cde0fec1b2845716350176014804300ba14a453286330203168c2bf4029808603f45bf802717e20164014852317e900a601984cf02560fec0f4402780b2010c5328d29074e0f4421f81ed1736009c37a802d01ea040407e8b7f0052160c3bc857f0c6214242c0402983420e9c6fc83ef029e223c0bb8bf30992035c22f8bf705ea14b434a86a10e2a0564216833904d63912013c04300b20e9c694812f0052009c2e18e76825f04bc02180591a52168c1d38a650afe16dc1f78633110904be02180591a520e9c09741ed80860164694808f01fe0e9c37a812f8cfe04ba0f5c4cb099e2fdc3788b7e81cb334c54e4043806603940f58bef03da2fcc1cf80431ac61c7c5fb835b03ee0d5c723826483ef2fdc5f884a517ea0fdc26581cd02560a145d1404383d607b45f98043083a24640f9404387ea2fbc1cf84a5099214646b08b1b008611041e286fb0e061c14339893f06ca2fc42068a9c83db0394019846d090e07b40fac41d17e907ce2b4859f17ed07b6072803308da121c0f584fd123210dc1da84f9005e12fc5f881ed0992133c2658b7f0dee2fda0f6cd6116362fc41fa8bef08422a745fc836508d219a43828e7c83d712f404c41e980fa2a720f3cbb3153a2f8c01d82750651070e1fd80f082170fec26780f194220d92072c54d0131036e03980c981ca2f8a05fcbf50846027601980668133299432340578b4e00ea020c40f09ba135435c403791722fba019cbf901e22a740768b1b006e036c06480411c8e01cc0208bf108d200cc5fb8be3051603c454e805f01da2c6c04280f31746036c334809d0e2606645cd404180822fd40198bf709b21212019cbe3051603c454e805f01da2c6c01b808501e62e8c06d846b033e1a0438986770d5a1c9c0198b5502ea246c15181c8806703cc5d1819f01da2c6c04280f1153a11ac06d8be3051601045fa80c917de017c7378cf7083a026472381eb017e299402b810b16fe079c26484d509ba3aec0f480f500660ebc0e18da883cf299448a89cd18be0ec463181c397e60b5c332826d1891042e06280c109be35fa04cc365153901060648bef17c60a2c0788a9d00be03b458d8037010a03cc5d180db07fa225c334804117ee11ac0cf87128083036c07880ed163603cc5d180c917de2a7401b83fd112e010433786b30cd619dc67b805f17c603140618a65013a2e6c0b8819904ce0bbc04d8099039239bc5f98be1087e09b41c584690a16388c5f68bf106860ebc2058790813b19ac33b866901922fbc5f1828b01e22a7402f80ed163600dc04280f31746036c08587230e262fb40cd8b7f020a02742208bf30a7e24d40b5816d05de05161a38be0813b027404d827102da389c5f0410b81b603c40768b1b01e62e8c0648bef008219ac33b80c5017e2994234846517e22fcc1d78d830a7e10fc2408ead0dda37e46358b5509c616cc2bf82fa808319c4369866b0cee33dc5f1828b153a017c01d8bb3124e01046a0827516aa11040b68171054e2fcc5cd81c301fe39bc75e846b17ed03265f1828b01e22a7402f80ed163600dc04280f31746036c53280c917e211a40a28bf507f6225c334866b0ce21c8c38986770da62fb40cf819903362fdc5cd8b7f02162ecc6a08275038600ec153410b820a02fc6c988b70c760c1408583aa828b03245f8846917c60a2c0788a9d00be03b458d808501e62e8c06d841503ce1a0433b81eb00b600dc2d381450c3a09b404e891b087e2d5425d816883d7021454e803700761c9a0f3c0f31746067c0cc819b17ee07665cd822116fd074e26d8b7e828b0f4c14c843f1d5a2d52064cbe3051603c454e80ed163600dc04280f31746036c06280bf14ca10041d3899918d61324064840309be13545fb8b7f08d6067c3938ebb007603d40f48144819326642648401018a0e9c6358c4f17c60a2c0788a9d01da2c6c01b808501e62e8c53281d31aea2dfc064846517e61124623815f0a562e6c69085c306362d52064c19b09920e9c06d80bf0e4e3aec01d80f5019205120e9c0f1153a03cc5d18bf509922f8c145805f01da2c6c04280db01822fdc2bb846b033e330c2f0816d02e214ac15d8b9a839f0acc1008b0f0496390c3a783190dd60cf41c841b781c6330a0c1c4f109e612746a3417f8cb620ca0b4c5a7079d024e0498190803300642af415f8a7e25ca0a1c0df1dcd050623886c68003000413c413d803a3662044c0891b1d04ee29585688263153c126412b8256254c01086f3134d04ae4ed812b0262173c4e94131826207fc4714131826204ec4d0813d0bea275209dc131027a276c4ea857d0282275c2f688e303fe166c15b874f04921d6c29989771c0204ea0a0c9db0276238c4ed812b0b2e0b2409e89d5027e248459687590dbe14741988976827f097413e821703d63752098c13111c504f64ed864f0b92276209dc653134d04c600a831d12ed04ae32789d882471e04039411f903a194440c411b80ca) (ReplayFast.packedGroup 6 0x2fd4019826d001a007c0248053086e12a454e8bb30a56176402f83fd071a2e8c036828304ae2f840f0824f0d86005c1ce821517e100360218bef004e2c6c01980ab02da00345d1818b013100360058b5517ea00145cd80f91aae1a3c00681bd01e1010e532844f0c8d001653280050066009c58d804317ee11342368bf500162d544988e7309f210dc0be8bef17e20e6c5d184a707ee0732021c44d0a7e06e40af806f005e007c2c8837d1baa02b2013c027174604745fb8149004e2e8c08e8bf700162d540ba8bf501f2066407881bd001a1a3c6ab810317de1abc62386a10b5d0036358800c804f2fd40058b55004e2a7406e809d17e20fec1b281c3173605cc0aa804301f62fba0e1c027153a2fd404e8bf107f60d943378737084a085c5fb800b16aa14fc6238b6b17de13242538516813b1094013821717ee2a745fa809d029322245cd409d875e03740058b5502e605540f581c317dd009e013807d881a0272013c00b02b22fc45fa8421009e2dfc267800b16aa0fdc1048026809f2fd40058b55006606bc03e801b009e05245f78de5143d08262538a0d0e150476212821700162d5401f8bf50066037c0cf81750aee35f40e5843f023a1ac45f7870906be2fc42068208842f2a7406e81c4842b00cc205844d041311cc243420799822c6a102c4730066102462f81e90d2a19dc1028ba3027304e42434205861a11340708b1a8407102420681c597e6002c5aa8a9d007200cc2368203090e0fd403986690e0a105c0198bf517de0d7c0e28bf084072994605420187fa07f6253883283ef002c5aa803908da11bc5f98bf107f6132c508807283db0ea475984f883d7002c5aa803f06ca003c21f84f902be14ac0218b9a83d3002c5aa84c909be24f45bf41dd953a2ecc5f1803b0a61076e2248162810700cc04141c387ea11cc0198449090d068e042800b16aa00cc07b81a919ba228414186950a3619dc7568ba28087002c5aa817301f219a4335869f0cee010c0ab418780162d545cd8173153a03745f7815517ea11b40c0c41d195d010e0058b5502e600cc0d281a317ee2fb423a8663008505de76289bc8287002c5aa817501be2dfc0cd8143087e3ab474f867b0d6635aa0a1cb7f02ee1a3c0a1800b16aa03dc0ba86e717de355c5fa841f02e300cc6b1817082ef050c0058b55006619e4756843f08822fbc20c830102e31c7c49541438336002c5aa81750066242c34a8cdf0cee1ac4756843f08822fbc20c871f02862fda03cc00b16aa113409c8b1b0cf219ec33b808501be337c3598171173601e47408af916fe1324485417181be002c5aa8175033235ac17c407980162d5403c81b90a7e0a4c26484db12162dfa03ccbf100ca002c5aa803317ee00ac0cf80790d0222841418b7f036a1a5a0b1c46d00661074243410380162d540b780f917ea040c6ab8a9d02b304745f7413980162d5421f844d025f3ab458d400d97c6002c5aa80f903321a8c0ab852b00661a5c5fc80e701ca072c5f6829b025e2fd40068bf1075e102463b8e150b163692006c199010e0194234800c825f311c5f7800b16aa03e423680f11aae15dc3458bf70e0a15ac63784c917e211a473e411d8752013c20c8eb48207002c5aa80f101c624dc0aa8bf717de24ec6238bf10a560fec1c640f18332002c5aa80f916fe03c454e80e306a205543518bef02ae03ee2958c4681e3002c5bf8b5501f21b9c5f78d570d161a4c4f082f517e2132457c40e581ce34fa070c0e117c5036e1af86d71aad01e626484d1116e2dfa02ec4111afd00f601e889680a31b9c54e404397c201061778be280532fe41458be2804f0e741fb83dd08d22fe2007c36501ba3652005c00f02da009c1fa80291636108454e8be30efa09b413a82711766002c5f04029823a003e00780330052113407d40298066039458d804117de009c1fa83650cd21c1420e840b17ea2fc45fc8469005239f2007c02703ea00cc0078079153a01045f78bf3073e009c1fa840b17e211840218b1b06ca110407886690992132c37c8bf7085211c40de8ebe80872fcc013840b17e211840208bef0066003c03c8a9d007a017c04583f5011a010c0b6818703022e8c5cd80e3112e058c0cc866917ee1c4c23881bd00970a0c06c404380a2010c0ed800f97e601045f7802707ea00cc5bf841d081610845fa8bf1153a133c01e804b01e224fc58d870b0e1e03ec6338673087e0bd444b847917362e8c29581ad001d012e0208bef007a009c1fa816d04ce2c6c0c3818117462e6c2ba88968083105c01340138e0a1a4c1ee8013027100a626481ea804f040c02180290a4613240138bef0066012c54e803d00ba29940208bf101b619a43828d89127e117c5f98c0b090d0106291804b08de1f742e485cf008200ec6d282d70695040e0818ba30066012c0138a651c8e1e9c6b141038066012c02e80270086040c0978e470b921e3c6d2412f820604bc01081dd0f7d04be08180430259040e0148357153a038c081811d831a0262081c02717de00a41ab8a9d007a05b402e8033163603f404d867919ee0d9472385c91ac637e42bc40fd806610fc220875311661a5c5f9405d8052010c294402997ea010c3988b2f17ea010c15440278052010c01382a917e900a601380430a45009e021802700520f3c2e78528805300a402180591d2e)))) (q (q (ReplayFast.packedGroup 6 0xf43738a9d01c6017c015800517e6000c231819f0116021c5f8808907b600a40db8d090ab61d242fb8bf8811300a40028bf307421b9c54e80e300be000c231819f0116046c34086890e121c543a583e5085e158c2f68bf8810f137c4cc4083953a038c0058b5500be00ac0028bf30006118c0cf808b0a5a0d141ae86a50d3e02f435681c900df0a845f1405193322fc201ec02b00de2e6c047803d036a014403cc00517e6000c231819f00162d54019805f0072038c03986690cde1c1437c80b70d660a0c0e580d908de2fe45f883a1127e265c2aa85ef085d00f6001800b16aa2dfc3738a9d0072038c03986690d26031c01e406f800600145f9800b16aa14b41c68050807b242c5f8803789922662015c00b16aa05b40ba83551635000e0028bf3000611945fc402780162d545fa84a7000a2fcc5bf80f71676002602a8b1a80072fe40018bed033a00145f9808b00162d5414b800917de00ac58d803f01be009c028805f00dd009e0058b5500562c6c0ba80df00122fbc0018bed052e06740138bf517ee00145f9808b07ea00dc54e805f07f633cc5f883511aea2dfa01bc3f5001200da015c00917de009c5fa803d00f200ac54e407980660fec5f88457060100f60018bed052e06740028bf30116002c5aa803d153a017c01c80e300df329c44b403d80122fbc5fb803308e2115c20c84868013000c5f68297033a009c5fa800517e6022c0058b550776129c0088a9d007a0184004806516fe2fc402a8b1b005601bc21f8dbb098e10343db406f800a2fcc1cf800b16aa011c1e286fb0e021be43488429022e14ac0b6816f137a2e6a02ac441162500f60028bf30116009c5fa800317da067414b8011153a002c5aa803d00562c6c06f84410083283c340403d800a2fcc045802717ea000c5f6819d052e004454e803d01be081a01ec00517e6022c0ce829700222a741cf800b16aa129c0238cf31b9a1bfc35683c5087e110458d8dbb02da03945f1401180be0ff40718ca70079000e0138bf517ee00145f9800b16aa00cc0df84710cc22f840088bef008e129c1cf8003153a017c1fe80e3007a19a43358cf70df21bf41e28441163602345fc80890f1206640cd852b17362dfc0b5810506ea364a001cbf900222fdc0df803308e219840028bf317c2176c5f7803317c610846758bb31c161b2438d8003087e121a008c05117ee06fc01984710cc22f840138bf5000a2fcc045800b16aa038c00883fb17e22fe44cc893b052213243158b7e8023002c5aa803917ee06fc01984710cc22f8444b866b0cee004458d8175008100463358cb70cd21afc67b80e300162d5401c805f037e00cc238866117c20d4c0028bf3011a01541aa814104da05b45fc8e4505062f8c3f5808904a2382c0088199067d00ae1fa8b3a804f00ac5fb841d000a2fcc0138bf108c20194045800b16aa00cc2388487087e020c723807917c62fe4073828b00de1a02041cbf708e21074019848708aa0262015cbf7083a002c5aa80330056020c54e803901c601cc335867708e2121c21f8457025d020e015841d010500ae20e802b010b037c0718b1b00872cec54e402b88e200145f9802717e211841d0841d0056010c357869500162d54032808b006601e4340828303262dfc07b8ce9010a023406c814103722fb45cd835919e90216019802b08e2002c5aa8bef008e00145f9802717e211841d0841d008619ac0398a9d00ca022c03c86810506064c0a18b1a80f306640cd81d880df19dc756806d96762c6a021c715000a2fcc0198471090e10fc09d84288057009c5f8800517e6002c5aa84c909b624fc0378b7e804f00cc005800f89b211dc204848707d6381c2b48549065e00362e48520800b00140068409008627fc5fb400d80562c6c0138ba300162d540ba800d17de011c0028163087e01e454e8e47001d010e0138ba308da0014019840900da07a434a8677027100ae021802a80df31a4485402b82c60012013c005004e2c6c236844d0301009e002898f004e132404a8085000a002c5aa8033153a03740378173173600ac23984d909be146c5fb8b7f050603dc0d48cdd08d62fe2015ca9d099200345f7800500162d545f88e47024619a438286931b1202ec01588a103a501be54e80dd00162d540068bef008e00140378e47001e107407e406f804e002c5aa800d17de011c002830d09b210fc5fb809b1b8607a2013c00d000a263c01383f518be391a013c00b000a00345aa8027173605cc4c78a9d17de011c007843f030d009e042800b16aa009c5bf80f706c62fdc0d48687050601b45f8802b09a2038466e406d800a109462f82050405014e75b84d10d3a1c3c6c44027820a3bca006c1db000b002c0138b1b00a60124036800517de114420381ec800b01bc0b6806d075e11cc0028b9b001a2fdc0d2800b16aa03e40138b1b17ea355c345869f02ae14ac226843680df009c58d8053009200cc037406d804e2c6c0298049006601b4037c44d015501b60068bf717ea2fc4029800b16aa00145cd80f902da036c0ac4053801a2fdc2128a9d01920712006c00d004e2c6c021c4530131003623a800b16aa00145cd80f9004e2c6c5fa803300862fbc00680af015a03a40b6801f153a355c0aa84370d1602cc2958d72801b002c5aa804317de011c23a8005173603e404380271636) (q (ReplayFast.packedGroup 6 0x2a740088e471a922c6c1fa816d140a05a40ee401180162d54008800517e62fc449f870f0ce6009e064871c802f000c5d18009035e00cc0ea401180062e8c00481af006600440ea401397ea002c21382a8802313240018ba3001206bc532814d116e00d403881f280132fc45bf80110012133c05f4009802200240058b5516fe00145f98bf100062e8c013893f00261a5438a867706d214ac00b8bf70a5a2e6c020816d02fa2c6c01f80e1013501060018ba3035a0fd403d8164802f2fc40028bf3074211845bf8009004e004c34a8715085632dc33b893f07ea00440058b5501ee01940018ba3011600cc5328e450d0a2ecc022865f0082005c0b6811503f2027c6a48b1a8083000c5d18033072211c433140178006075c5d14013800a2fcc5f88b7f0012009c49f83f507421184008800b16aa03dc032808b006623d417a8a0705ca2e6c5f6868517660114009842b0e2e005c0f08d0317c1004e0028012804f002c5aa800517e60e8423087070e161c54633842b11ea0bd450382e517362fb4009cd031c8900465bf8bf1000a2fcc0058b55153a00e40138011002624fa008c0270022002c5aa8a9d00122dfc07b800517e62fc41d0846101160fd45fc802b17ee06a475b86950d3a1c54387842b07ca17bc01ec0c919b900ae0198a65177e1c7a013cb7f17e2000c5d184c909a204245fb401180162d5454e8b7f01ee00145f98bf108c2000c5d18bef1c8e014c0138bf709920422004c00b16aa2dfc07b800517e62fc42308033087e00245f784411636004454e8e4700a62fdc38f8027099e07d2013c0471b12004e385870f18ce19cc2c988a08023002c5aa80f7000a2fcc2308003174601246dd82ff18b605b45cd8bf503420fdc2678d5700261a2a004cb7f087e2fc401980091636009c54e84190e3e2fdc0d480e100062e8c0138a9d08362fd4267800b16aa03dc0028bf308c2022c0084027800a2fcc013810b17e9009e06e800b16aa03dc0028bf308c2022c01984150e3e05c45fb81a9002300a466e400980062e8c5328d4906a9000e001819f000a2fcc0058b5500562fbc0238029002200241fa841f08122a745f880e300e633dc08d4009802200a40158bef0006067c0028bf300162d5401e800900862c6c06f84411d5a009c33c86750cee155466f80b70082242c02f8bf116fe2a7423781e9036a0172021c0110056010c5f8804b1d96391a025c02900162d540158bef008e000c0cf800517e6021408d870919ee012a004c009005200145f9802b17de0e7c0058b55008e000c231819f00a22c6c0218bf1010a046c020870919ee1c5421483bd009701cc49f804b1539010e0198a65008501461cf84411d5a056c21440439aa2358a020c029000a2fcc0018463033e022c03280850d0100f6004800517e600ac5f7839f0006002c5aa8b9b0a5a0d74353871b02a211041de8b1b071a010a004c00b16aa00ac5f78047000600145f98009173603e40b7852d00a2045a013c4411d3d00260158bef000a2fcc0058b55001206d43a98b7f01ee015458d804100162d5407b8061087e00a40028bf300562fbc1cf800308c6067c0458cdd0d021324268871517e210a46b385550aba0c7c50a4009802200a40058b5500562fbc023800517e6000c231819f0116009c004803d1636010402b8a9d00be33cc67b8cdf00e6391c23781e9001a0fc202bc03d00d901060718042807b00a40158bef000a2fcc0018463033e022c0058b5501be05d42208793008100265f7800517e6002c5aa80330b7e124c0b28ec3003603d40558008804f023c01e8a05004d00f60b680110052002c5aa802b17de011c0028bf30006118c0cf808b00662a7402f80e30e4e01e46798e470d1e337c0f48d630232359c05382c9189200ea013c02b17de00145f9802708f62cec58d84411081009e01580050066121c2a88b3b08b90046014800517e600ac5f7800308c6067c0e0808b00162d540198a6517ea129c0088a9d00ae2e6c047803d0a5601ac01381b5137a131c03783f717e211bc06c88b31aa205da037c00317ea15dc4e4406b800a2fcc045802b17de000c231819f0052004454e800b16aa129c1cf83f5081a07345f8403d800a2fcc045802b17de000c231819f00522fd40088a9d00162d54253857700de1cd403583f5007a144a035cbf500de1cd40058b55000a2fcc001802b17de015c5cd808b08c6067c0148011153a129c2bb839f0066009c03581a70a261d141fb871517e206ac214406b836a154c0028a650992132c7048bf108de359c1f883b11c1a3c542b3806a80df00145f9808b00562fbc0018463033e00a40088a9d073e00cc38286f90e860d7c21481a717e210fc01e8d6280af03e40b7852d1aae0146755835c8097000c26580be807b103420f8bf109962fd2015c003033e002c5aa802b007a2dfc025890b19be319c358866f00a202d40e486e7153a01bc2584051800600f45bf804b00162d5407b800517e6118c0458ebb17c5012e26484d100a100f601e83f5005600145f9800308c6067c045800b16aa29943738a9d00be00e407180831736023c0da804b17ea021c0448bf10a560e844de816b011a1c9c0db811b0aaa1c241f285ab00ae191c2e780d0811b2fe414b8291028a2fb2025c0e300be00145f9800308c6067c04580330aee07dc02581b68113) (ReplayFast.packedGroup 6 0x32c41ca40598e82051a029c0030666015c027cda50b9e0d2a026c287030a270a021c20f0f7900ae01280070056313c00188b90c660ccc64b803d14ea2d6c5ac83fb0a6900ae0038003066600ac2b6806d0a6900f6029812c805700ac01ac06700fe031451e402b8a6a36942568b5714ea0ff45ad4025939a325c0018319102e217c316833300220874012804f006a04ac015856d00d900d61a98817186e3b54432834900bd00ae0018319066600440038c97102e00945c986db0ebe1d5442f862d043a013c1dd84e110ba00ac24f88650a662182015c0031172325c40b812b066600ac01a8a7507f62d6201ac353095a0164094886501fe0d84161804a805718645ad812d0c820f2c021402590be325c0018817043a001c3e28333002204ac0888113109215b4012802b009a0d5401a8b1d02ea05cc5d28b9d035a008a01acc371da600fc45e87f2804b0fbc28180248057000c003812b0f8a04441998011022621242b68df110be325c40b821d0c7a00f4015838f032a2dac5b8886500c200d41054061992e0894118405f86c2012a015c00302561f1408883330022044c424856d192e00f40158355009b01b44e58602807b000c09587c502220ccc0088113109215b464b863d1c12008c06981970462082c432803591421a7439c86510a2900ae088821b14d1008e6f881651876006c01785cf0749007e23e85a30749001e0018333192e007c2e4800712be262439589f70baa04ac2e7802b1451001e00f85d50e56008c00380351ab6018c1ca803909e500d62ea85c90079001e01185c90baa00d464b80070ec6053a011c5d50b92017a003c5d50b92001c6ad802300c5001e31985c90baa00d427b804d000e017e0118d5a800f17242ea803507fe000c2e7833300be084c64b82eb0262001c0c885e50866012c43a887b039e1fe202fc003071e17542e781310c66172401a8da51ab6008c031896d09e601840c6821f0501013624c850d12e613ca00fc5d50e56007c30c86470b56008c026805f00c7325c31981bb197e051c24e84f100720ee4250405f809a000c2d58023000e173c09883cf0c6613cc4b6803900c2087c02f4061877202c202fc5ab192e06241ca82eb066a064429a806b0b5a01b2026c5ab007b00d46d24023806a369401e80230a9618cc026849d12da2634278404d8a9618cc64b85650c22179431985650c2a1844155833b01a900f646080350c66173c0018333192e186409f8da5037600f40a384f3021a1c7a01ec02d0036165434640358c66173c0018333192e1864388834b076636a41638d5b047e008c13e82810686033200fc5ab006a356c001801f00fe325c018822f0666153c154803b8b9e0d2c0c840359ab615b42a585cf000616ac395812b07de356c2a782a9192e1864068864111660484036878b043a2b342cc8986800f17540018c971982002c01a80671cb61aa403f838f000e03140c7854b003a006c00f8db51c060b9c21b803d0bd500ce140804d044d000e2ea8021002201bc16486450c1a15845978c970baa173c46180030552130c0318e790eea017c01d40038066230c0308561192e000c08f40339186173c64b881b00660182037c5cf0baa0e441cc8d5b03620344677406d8f0e077c1fe83fb17f901ae0358c2b07f62b3a035c3f707fa2b4a032c3ef07e200c411940638986339c1cc40618ac221b42b080a08067158464b821d063a00ca02fc2eb0721000e10e831d03fe000c7698bc880bb132476983ef0f162a0c56b84d115a1015e2f88127048608f45a2405587b22912029c491051d011e5538acd14f22a0c5368047033604dc5cf821d038d01466bb80811bc9013e15886e08097209c3288820809333f43f882131b0222741f085c900922a445e08b1703de23c45da823d1185012673283f5047501160c8833507f62a7c03a8a8e80870164256812902020c6a020c54f1ab500fe76980ce807b162c1d1403981e61c7a01bc49b00c500d632b806680670e44175800280570efc0ff86b506d900a60ff83c2804f06544ba8394802f0dbc1ca4005862a0012009c651103900464028651101d003e2e78e64801b2d3c5ae823914f5002e12980ca8013175401040058fee201c0fd87e28007000c20580088007004454e8009000a2fcc045800b16aa005c5f78003099200345fb8463001e0ff45fa84df16fe03dc0d480290079003e0068bf70006002c5aa8011153a002400781e918ce19bc013400f8006005c5f7800b16aa2fd46f281fc801b000c00b8bef00222a74004800b16aa13642718bf509860802001c00900062e8c005803300560fac1d8800d006a2fdc0d9800f00260752006c00900560fac1d883f1002e2fbc0088a9d00062e8c00583fd17ea0c34761800c806b002401583eb003e004454e80031746299401a83651636369c3234035825600145f98463006a005c5f7839f0cd21be4214855d107d00d60048033035500ae2378008802f002401b80090066358c0198009006a2c6c4cc846f00062e8c005843f00562dfc043801707e600440f3402b8066002401a8b1b08de00145f98bf908ca00e40158bf68073004454e80dd00162d5401c81a9034622845cd869502e6282201ac4571ac5005e6bb8cae802301f4004c00317462fc40048011131e1084027401194ca2a740088e47177e29940018ba3002e))) (q (ReplayFast.packedGroup 6 0xc8439f4007800e0042001c003002a2072001c6510005001e003831d002a004a003c31d0007005440c40018b9217542b685cf000e002c007800b0002132464b800d0baa22cc11880170032356c0018333042609b40038ed91c36325c00588b30462000426489cd0ea60aa4461853500ba1e2c01c84710ad60ee4543854b008d006664b80010992002c00685d5139a22cc11880931185005e00084c90006001c15488c3066600ea006c14d0baa1d4a003c041000e000c199800b001a016c2d3834b0baa0f4a006c5d500060ccc0ae800b075a173c0018333000e1dd429a8011002e0bdc00588c30002132464b89e90ea6359c2e4802303a20032003c0030666005c17b88c30002132464b80070b3e006c4bc8019003a173c00f401b85ee13242cf84c30c221cb42d4801f16f62f6c00e84cf00362f5200fc01103fe028a00eca9716f62f6c5e884cf07fa2f5420585348037104c76340198baa396a006c7cb0f8e1f3413b87bc800f1b9c0018333002e0bdc00d801d0c82172464b800300021324006800b11860ccc30c894904620bac00384b50186034c112801902ce2dcc2cf804b012e010c53582430a21003630c85bb0019007600d86e71186000426489990125006e00084c9192e009a00bc0010992356c2a38568801b08c406b81788017000c19980110baa002c395801700ee230c00084c900060ccc64b82a9001a172400d8b4d0ffa078c0bf83db043a2f4c0328bb8803707ec3f88b61048608d453c873d16b5003600183331abd002e2e7800b00ee175400685c9000600042648c9706663b640a5834b04b20aa478588c30ad2017429a400d80060ccc66082530ba600ca005cf0b0e56005c03b88c3000213240018333192e0034052800b0ba6104c2e6801b1cca1ff400f869903c5006e00084c90ad2230c00e8b2703fe02e2006cf0b0e56005c03b8001099215a400084c9192e00342e982a90036262c13e401b91860004264859f0be5003600d88c3000213240018333192e009400e81ff01722db400682a90b9a096c1174025899239943fe81ff003e1a640f185cd0552167c5ed401f8992123c1f1829c8037230c00084c900060ccc18c8c97003600740ff80b914f6090c5b1401d800213242cf8b4e803739943fe87cf03fe280a00bc07700060ccc395812c801f17541e74001918617240004007986e3b5414640018baa001c0018333192e00940008111003a003c1298017003637940f1817f0ffa0874027806c8037169c02d8226802f003c076825508b2356a007c017022218cc64b800f00361b2c6f284ef0182051c083801e8037003c00e8003002e0ccc64b81e302fe1ff409a86330006330419983190c320874316801b072a0d4c658801105e2127408386e30dca185c014875f0af639942d885a307b201b200dc0eb18a9003e3198003002e04441998319192e00c40f18011102a0874158862d001e1d743b080290cce399417986cf150a0d4c2d4839508b60c1a007c003066618cc088803103c6325c00888150c5a0ac410e831900360e541a982f30dc600a4007401b8c66000c00b8333022200c40f180eb00060ccc2e7806f00aa399200bc281022218cc0018333192e005c01887f1002200ac36d82111029005e0018c9700be186464b8003066618cc00e8017006a36d40488111005a006c0178107021e007c1eb807f00d21a340bf825f071e16140f28ed7110e1b340244035822200dc01a802d003600bc24e801f04c609a403f87f102fe035c0c8814f0c2e0cd42c283fb07ee399476b87a8806b36d46a381471962034c0608535009626a403384e703ca010c02240178c66000c1998319192e005c6da8035006e012c02f81110c66007c3f8803d0021007e24e802f0036007c6f240378c2a041c16380590ac900d61a7864d0699005e088863300060ccc18c80310fe2004401e804b002e0abc01a85fa802f18cc00186191cd2005c1a7803707fe185c24c8c3a807b1dac01ac6db00571d5401540318922379427b843109e900ae0f18b2d001d0076088800306660c6464b8c371daa08bc1758ed304620074016803103e20d2406180d301ae00d40a3803f16de253c0f187f10bce1f3c00885df009500060128633000e000c1998319192e00ac61b8ed5045e0bac7698231003a00b4018813d0692030c06980d7028e053c27b84f3091212642a98035007e0004008804b0f76054c3fa403584fa02a2015c0250c66001c0018333192e18640158035009a00f4028856509ee041c0314051893a325c0018d5b00be0ee4279403d992e000c3198333007a014c02b404d992e000c1998633007a014c30c805700c201bc02684f309e21854035404d80060ccc3198c97007a1c4402885a700e222b42b2853d009901c631985a50b4e325c38886191aa60584106827f072a1a3414d82e280a3000c1998633192e18641098ed900a209fc1ca82591c4e0132037c633192e31440c1404d8a6a01340bd406b8c3218cc64b80030666018c24e805e80c7018c2b24061807a015c0608061028e127408380639ade3b62030c0c100ae13dc30a8499092230ec031853500c205ea031c5a71c3d0186079813280a722e459d806700fe0304077801b0aca126461d853503a205ea01ac0250c66001c0018333192e018401a805280c312b4096814f111e1244092405f9a8e) (q (ReplayFast.packedGroup 2 0x432183990f06221439588850b9e003c00683cf0012002c461800300222f1c0028399000e0a02008c88500061724129844b172e2af2007c8850002147c5028397110a0004321839880130024442400d8baa2212005c3830b2e08ea003cd490c322212001c8c3000e002c01085d500060c8c300400b8006) (ReplayFast.packedGroup 0 0x30002196443940038ca6000a000c001105d000e1ef8001910a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23032 : (runProg 6 (evenMask 217) (s23032,get4 s23032 0) p23032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h104 h112 h116 h120 h125 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have good : Claims4 f s23032 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4789 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,(R (R Z5737 u112 112) u127 127),Z882,Z882⟩,⟨(R u104 Z1845 104),Z7614,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4899 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z6753 u88 88),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,(R u104 Z2069 104),Z3384⟩,⟨⟨(R u65 Z421 65),(R (R Z5192 u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,Z6923,Z1376,Z1376⟩,Z2244,Z3637⟩,⟨⟨Z683,(R Z5463 u127 127),Z683,Z683⟩,⟨(R Z1604 u127 127),Z7220,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u57 Z2518 57),Z3854⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4819 u12 12) u76 76) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,Z5794,Z940,Z940⟩,⟨(R u116 (R u104 Z1863 104) 116),Z7769,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,Z3018⟩,⟨⟨Z287,(R Z4990 u127 127),Z287,Z287⟩,⟨Z1187,Z6810,Z1187,Z1187⟩,(R u121 Z2128 121),Z3443⟩,⟨⟨Z483,Z5249,Z483,Z483⟩,⟨Z1399,(R Z6988 u88 88),Z1399,Z1399⟩,(R Z2289 u112 112),Z3675⟩,⟨⟨(R u7 Z716 7),Z5523,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z7373,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z4024 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4849 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z981,(R (R Z5842 u112 112) u127 127),Z981,Z981⟩,Z1931,(R u116 Z3106 116)⟩,⟨⟨(R u71 Z320 71),(R Z5053 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),Z6844,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2185,Z3519⟩,⟨⟨Z532,(R Z5296 u112 112),Z532,Z532⟩,⟨(R (R Z1472 u30 30) u61 61),Z7075,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2342 u125 125),Z3739⟩,⟨⟨Z758,(R Z5649 u127 127),Z758,Z758⟩,⟨Z1726,(R Z7514 u88 88),Z1726,Z1726⟩,(R Z2665 u119 119),(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4872 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1067,Z6158,Z1067,Z1067⟩,(R u7 Z1990 7),Z3321⟩,⟨⟨(R u7 Z337 7),(R Z5128 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1339 u94 94),Z6887,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2225,Z3572⟩,⟨⟨Z641,(R Z5389 u127 127),Z641,Z641⟩,⟨Z1566,(R Z7124 u88 88),Z1566,Z1566⟩,Z2425,Z3792⟩,⟨⟨(R u1 Z817 1),(R Z5688 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,Z7568,Z1789,Z1789⟩,(R (R Z2744 u54 54) u61 61),(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4794 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z907,(R Z5749 u127 127),Z907,Z907⟩,⟨(R u104 Z1849 104),Z7682,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4905 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z6793,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2083,Z3390⟩,⟨⟨(R u65 Z428 65),(R Z5201 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z6932,Z1384,Z1384⟩,Z2250,Z3645⟩,⟨⟨Z691,Z5476,Z691,Z691⟩,⟨Z1612,Z7261,Z1612,Z1612⟩,(R u121 Z2542 121),Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4826 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,Z5802,Z961,Z961⟩,⟨Z1893,Z7791,Z1893,Z1893⟩,(R u57 Z3031 57)⟩,⟨⟨Z294,Z5012,Z294,Z294⟩,⟨(R Z1205 u56 56),(R Z6817 u119 119),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R Z2157 u46 46) u58 58),Z3455⟩,⟨⟨(R Z487 u76 76),Z5264,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1412,Z7054,Z1412,Z1412⟩,(R (R Z2294 u76 76) u112 112),Z3708⟩,⟨⟨(R u7 Z723 7),(R Z5597 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z7457,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2611 u118 118),(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4859 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5848 u112 112),Z1023,Z1023⟩,(R u104 Z1951 104),(R u64 Z3219 64)⟩,⟨⟨(R u71 Z325 71),(R (R Z5066 u84 84) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1288,Z6852,Z1288,Z1288⟩,Z2189,Z3525⟩,⟨⟨(R Z541 u76 76),Z5308,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7084 u88 88),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u126 Z2382 126),Z3756⟩,⟨⟨(R Z779 u12 12),(R Z5665 u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1746,Z7527,Z1746,Z1746⟩,(R u120 (R u116 Z2697 116) 120),(R (R (R Z4744 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1074,Z6715,Z1074,Z1074⟩,(R u7 Z1996 7),Z3351⟩,⟨⟨(R u71 Z361 71),(R Z5134 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1349,Z6891,Z1349,Z1349⟩,Z2232,Z3581⟩,⟨⟨Z650,(R Z5401 u112 112),Z650,Z650⟩,⟨Z1579,(R Z7151 u119 119),Z1579,Z1579⟩,(R (R Z2448 u112 112) u127 127),Z3808⟩,⟨⟨(R u65 Z845 65),Z5700,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,(R Z7584 u88 88),Z1803,Z1803⟩,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z4766 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4799 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z911 u84 84),(R Z5770 u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1853,(R (R Z7696 u88 88) u119 119),Z1853,Z1853⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4931,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),Z6798,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2112 121),Z3417⟩,⟨⟨Z440,(R Z5215 u112 112),Z440,Z440⟩,⟨Z1389,Z6938,Z1389,Z1389⟩,Z2259,Z3658⟩,⟨⟨(R Z701 u94 94),(R Z5490 u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z7295,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,(R u121 Z2550 121),Z3887⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4838 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R Z5821 u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,Z7837,Z1899,Z1899⟩,(R u121 Z3046 121)⟩,⟨⟨Z298,Z5021,Z298,Z298⟩,⟨(R u57 Z1239 57),(R Z6829 u88 88),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2164,Z3471⟩,⟨⟨Z491,(R Z5278 u112 112),Z491,Z491⟩,⟨Z1427,Z7060,Z1427,Z1427⟩,(R (R Z2318 u46 46) u61 61),Z3715⟩,⟨⟨(R u71 Z739 71),Z5615,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z7490 u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2637 u52 52),(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4863 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1047,(R Z5862 u127 127),Z1047,Z1047⟩,Z1957,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u71 Z329 71),(R (R Z5072 u84 84) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6865,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2207,Z3547⟩,⟨⟨Z599,(R Z5351 u127 127),Z599,Z599⟩,⟨(R Z1499 u125 125),(R Z7094 u119 119),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 Z2394 126),Z3776⟩,⟨⟨Z798,(R Z5673 u112 112),Z798,Z798⟩,⟨Z1760,Z7543,Z1760,Z1760⟩,(R u120 (R u116 Z2704 116) 120),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4887 u12 12) u76 76) u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1079,Z6733,Z1079,Z1079⟩,(R u104 (R u71 Z2012 71) 104),Z3357⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5151 u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1362,Z6895,Z1362,Z1362⟩,Z2236,Z3609⟩,⟨⟨Z654,(R Z5414 u127 127),Z654,Z654⟩,⟨Z1584,Z7179,Z1584,Z1584⟩,(R (R Z2452 u112 112) u127 127),Z3824⟩,⟨⟨(R u65 Z853 65),(R Z5710 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1816,Z7590,Z1816,Z1816⟩,Z2839,(R (R Z4774 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4806 u12 12) u76 76) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z915,Z5784,Z915,Z915⟩,⟨(R u104 Z1857 104),(R Z7708 u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z268,(R Z4951 u127 127),Z268,Z268⟩,⟨(R u71 Z1167 71),Z6806,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2121 121),Z3427⟩,⟨⟨(R Z466 u12 12),Z5245,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1394,Z6955,Z1394,Z1394⟩,Z2270,Z3666⟩,⟨⟨(R u7 Z707 7),(R Z5505 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),Z7303,(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4842 u12 12) u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R Z5837 u127 127),Z973,Z973⟩,Z1920,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z308 7),(R Z5038 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1270 121),(R Z6835 u88 88),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2175,Z3503⟩,⟨⟨(R Z515 u12 12),Z5288,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1447,Z7069,Z1447,Z1447⟩,Z2330,Z3732⟩,⟨⟨(R u71 Z746 71),(R Z5636 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z7497,Z1706,Z1706⟩,(R u116 Z2648 116),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4868 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,Z6118,Z1054,Z1054⟩,(R u104 Z1965 104),(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u71 Z333 71),(R (R Z5101 u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1328,(R Z6880 u119 119),Z1328,Z1328⟩,Z2220,Z3566⟩,⟨⟨Z625,(R Z5372 u127 127),Z625,Z625⟩,⟨Z1558,Z7100,Z1558,Z1558⟩,Z2406,Z3783⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5678,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1765,Z7554,Z1765,Z1765⟩,Z2719,(R (R (R Z4754 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4893 u12 12) u76 76) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1108,Z6744,Z1108,Z1108⟩,(R u104 Z2057 104),Z3375⟩,⟨⟨(R u1 Z392 1),(R (R Z5176 u84 84) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1370,Z6901,Z1370,Z1370⟩,Z2240,Z3620⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5447 u112 112),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1600,Z7207,Z1600,Z1600⟩,(R u64 Z2464 64),Z3835⟩,⟨⟨Z869,(R Z5724 u127 127),Z869,Z869⟩,⟨Z1822,(R Z7596 u119 119),Z1822,Z1822⟩,Z2851,(R (R Z4779 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4791 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,Z5741,Z895,Z895⟩,⟨Z1846,Z7627,Z1846,Z1846⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4900 u12 12) u76 76) u127 127),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1129,Z6760,Z1129,Z1129⟩,(R u120 (R u104 Z2072 104) 120),Z3385⟩,⟨⟨(R u65 Z422 65),Z5196,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,Z6924,Z1378,Z1378⟩,Z2245,Z3641⟩,⟨⟨Z685,(R Z5472 u127 127),Z685,Z685⟩,⟨(R Z1605 u127 127),(R Z7241 u88 88),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 Z2535 121),Z3858⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4820 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,(R Z5796 u112 112),Z942,Z942⟩,⟨(R u116 Z1864 116),Z7772,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u57 Z3021 57)⟩,⟨⟨Z289,(R Z5001 u127 127),Z289,Z289⟩,⟨Z1193,Z6811,Z1193,Z1193⟩,Z2131,Z3445⟩,⟨⟨Z484,Z5252,Z484,Z484⟩,⟨Z1403,Z7012,Z1403,Z1403⟩,(R (R Z2290 u76 76) u112 112),Z3677⟩,⟨⟨(R u7 Z719 7),(R Z5576 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),Z7413,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u116 Z2589 116),(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4852 u12 12) u76 76) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R Z5843 u112 112),Z982,Z982⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),(R u116 Z3117 116)⟩,⟨⟨(R u71 Z321 71),(R Z5056 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R Z6847 u119 119),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2186,Z3521⟩,⟨⟨Z535,(R (R Z5297 u112 112) u127 127),Z535,Z535⟩,⟨Z1484,Z7078,Z1484,Z1484⟩,(R Z2344 u125 125),Z3750⟩,⟨⟨Z761,(R Z5652 u127 127),Z761,Z761⟩,⟨Z1729,(R Z7515 u88 88),Z1729,Z1729⟩,(R u120 (R u116 Z2693 116) 120),(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4874 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,Z6370,Z1070,Z1070⟩,(R u7 Z1992 7),Z3322⟩,⟨⟨(R u7 Z339 7),(R Z5129 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1340 u94 94),Z6888,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2226,Z3574⟩,⟨⟨Z646,(R Z5396 u127 127),Z646,Z646⟩,⟨Z1574,(R Z7125 u88 88),Z1574,Z1574⟩,Z2427,Z3801⟩,⟨⟨(R u1 Z823 1),(R Z5689 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,(R Z7578 u88 88),Z1790,Z1790⟩,Z2764,(R (R (R Z4762 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4795 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,(R Z5752 u127 127),Z908,Z908⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z7689 u88 88),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4915 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z6795 u88 88),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2086 57),Z3412⟩,⟨⟨(R u65 Z430 65),Z5202,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,Z6933,Z1385,Z1385⟩,Z2253,Z3647⟩,⟨⟨Z693,(R Z5480 u127 127),Z693,Z693⟩,⟨Z1614,Z7262,Z1614,Z1614⟩,(R u121 Z2544 121),Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4831 u12 12) u76 76) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R Z5806 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,(R Z7802 u119 119),Z1894,Z1894⟩,(R u57 Z3032 57)⟩,⟨⟨Z295,Z5013,Z295,Z295⟩,⟨(R Z1206 u56 56),(R Z6818 u88 88),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R (R Z2159 u46 46) u58 58),Z3458⟩,⟨⟨(R Z488 u76 76),(R Z5267 u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1419 u12 12),Z7055,(R Z1419 u12 12),(R Z1419 u12 12)⟩,Z2295,Z3710⟩,⟨⟨(R u7 Z725 7),Z5606,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z7464,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2613,(R (R (R Z4048 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4860 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R (R Z5849 u112 112) u127 127),Z1032,Z1032⟩,(R u104 Z1952 104),(R u64 Z3221 64)⟩,⟨⟨(R u71 Z326 71),(R Z5067 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6853,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2194,Z3534⟩,⟨⟨(R Z543 u76 76),(R Z5309 u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7088,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u126 Z2384 126),Z3757⟩,⟨⟨(R Z780 u12 12),Z5668,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1755,Z7536,Z1755,Z1755⟩,(R u120 (R u116 Z2698 116) 120),(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4883 u12 12) u76 76) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1075,Z6716,Z1075,Z1075⟩,(R u7 Z1997 7),Z3352⟩,⟨⟨(R u71 Z362 71),(R Z5138 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1352,Z6892,Z1352,Z1352⟩,Z2233,Z3589⟩,⟨⟨Z651,(R (R Z5402 u112 112) u127 127),Z651,Z651⟩,⟨Z1580,Z7155,Z1580,Z1580⟩,(R Z2449 u112 112),Z3809⟩,⟨⟨(R u65 Z847 65),Z5703,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1813,(R (R Z7587 u88 88) u119 119),Z1813,Z1813⟩,(R (R Z2771 u119 119) u125 125),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4800 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z912 u84 84),(R Z5772 u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u116 Z1854 116),(R Z7701 u88 88),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4936 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z6799,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2115 121),Z3422⟩,⟨⟨Z459,Z5220,Z459,Z459⟩,⟨Z1390,Z6939,Z1390,Z1390⟩,(R Z2264 u12 12),Z3661⟩,⟨⟨(R Z703 u94 94),(R Z5492 u112 112),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7298,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u121 Z2551 121),(R (R Z3973 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4839 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R Z5822 u112 112) u127 127),Z969,Z969⟩,⟨Z1902,(R Z7850 u119 119),Z1902,Z1902⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z304 7),(R Z5035 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R Z6830 u88 88),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2169,Z3472⟩,⟨⟨(R Z492 u76 76),Z5281,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1433,Z7061,Z1433,Z1433⟩,(R (R Z2320 u46 46) u61 61),Z3722⟩,⟨⟨(R u71 Z740 71),(R Z5616 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z7491,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2642 116),(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4864 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R Z5865 u127 127),Z1049,Z1049⟩,Z1959,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u71 Z330 71),(R (R Z5081 u84 84) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1316,(R Z6868 u119 119),Z1316,Z1316⟩,Z2210,Z3550⟩,⟨⟨Z609,Z5354,Z609,Z609⟩,⟨Z1553,(R Z7096 u88 88),Z1553,Z1553⟩,Z2401,Z3778⟩,⟨⟨(R Z805 u76 76),Z5674,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1761,Z7548,Z1761,Z1761⟩,(R u116 Z2706 116),(R (R (R Z4750 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R (R Z4888 u12 12) u76 76) u112 112) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1082,Z6734,Z1082,Z1082⟩,(R u71 Z2016 71),Z3359⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5165 u84 84) u112 112),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1363,Z6897,Z1363,Z1363⟩,Z2237,Z3610⟩,⟨⟨Z657,(R Z5417 u127 127),Z657,Z657⟩,⟨Z1585,Z7185,Z1585,Z1585⟩,(R Z2453 u127 127),Z3825⟩,⟨⟨(R u65 Z854 65),(R Z5716 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1817,Z7591,Z1817,Z1817⟩,(R Z2848 u56 56),(R (R Z4775 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4807 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z916 u84 84),(R Z5785 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1859,(R Z7714 u88 88),Z1859,Z1859⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z269,(R Z4965 u127 127),Z269,Z269⟩,⟨(R u71 Z1169 71),(R Z6807 u88 88),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2123 121),Z3428⟩,⟨⟨Z472,(R Z5246 u127 127),Z472,Z472⟩,⟨Z1395,Z6961,Z1395,Z1395⟩,Z2271,Z3670⟩,⟨⟨(R u7 Z710 7),(R Z5508 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z7322,Z1659,Z1659⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4843 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z975,(R Z5838 u112 112),Z975,Z975⟩,Z1921,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z315 7),(R Z5040 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1271 121),(R (R Z6838 u88 88) u119 119),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2177,Z3505⟩,⟨⟨(R Z517 u12 12),(R Z5291 u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1461,Z7070,Z1461,Z1461⟩,Z2332,Z3733⟩,⟨⟨(R u71 Z748 71),(R (R Z5637 u112 112) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z7504,Z1712,Z1712⟩,(R u116 Z2649 116),(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4869 u12 12) u76 76) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1056,Z6134,Z1056,Z1056⟩,Z1968,(R u64 (R Z3289 u56 56) 64)⟩,⟨⟨Z334,(R Z5102 u84 84),Z334,Z334⟩,⟨(R Z1336 u94 94),Z6884,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2222,Z3568⟩,⟨⟨Z632,(R Z5375 u112 112),Z632,Z632⟩,⟨Z1560,Z7103,Z1560,Z1560⟩,Z2407,Z3784⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5679 u127 127),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1773,Z7561,Z1773,Z1773⟩,Z2735,(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4894 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1123 u88 88) u94 94),Z6745,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,(R u120 (R u104 Z2059 104) 120),Z3376⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5177 u84 84) u112 112) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,Z6918,Z1372,Z1372⟩,Z2241,Z3632⟩,⟨⟨Z679,(R Z5453 u127 127),Z679,Z679⟩,⟨(R Z1601 u127 127),Z7212,(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2507,Z3837⟩,⟨⟨Z875,(R Z5732 u112 112),Z875,Z875⟩,⟨Z1827,Z7602,Z1827,Z1827⟩,(R u57 Z2940 57),(R (R Z4780 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4792 u12 12) u76 76) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R Z5742 u127 127),Z897,Z897⟩,⟨(R u116 Z1847 116),(R Z7633 u88 88),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z6764,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u120 (R u104 Z2075 104) 120),Z3386⟩,⟨⟨(R u65 Z424 65),Z5197,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z6925,Z1379,Z1379⟩,Z2247,Z3642⟩,⟨⟨Z687,(R Z5474 u112 112),Z687,Z687⟩,⟨Z1606,(R Z7245 u88 88),Z1606,Z1606⟩,(R u121 Z2538 121),Z3859⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4822 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R Z5800 u112 112),Z943,Z943⟩,⟨Z1871,Z7778,Z1871,Z1871⟩,(R u57 Z3022 57)⟩,⟨⟨Z292,(R Z5005 u112 112),Z292,Z292⟩,⟨Z1194,Z6812,Z1194,Z1194⟩,Z2136,Z3446⟩,⟨⟨Z485,Z5254,Z485,Z485⟩,⟨Z1405,Z7037,Z1405,Z1405⟩,(R Z2292 u76 76),Z3679⟩,⟨⟨(R u7 Z720 7),(R Z5586 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),Z7419,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u116 Z2590 116),(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4853 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z984,(R Z5845 u112 112),Z984,Z984⟩,(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z3120 u128 128)⟩,⟨⟨(R u71 Z322 71),(R Z5061 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),Z6848,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2187,Z3522⟩,⟨⟨Z538,Z5301,Z538,Z538⟩,⟨Z1485,Z7082,Z1485,Z1485⟩,(R Z2346 u125 125),Z3752⟩,⟨⟨Z773,(R Z5656 u112 112),Z773,Z773⟩,⟨Z1734,(R Z7518 u88 88),Z1734,Z1734⟩,(R u116 Z2694 116),(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1072,Z6410,Z1072,Z1072⟩,(R u7 Z1993 7),Z3326⟩,⟨⟨(R u7 Z340 7),(R (R Z5131 u84 84) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,Z6889,Z1341,Z1341⟩,Z2228,Z3577⟩,⟨⟨Z647,(R Z5397 u112 112),Z647,Z647⟩,⟨Z1577,Z7148,Z1577,Z1577⟩,Z2438,Z3805⟩,⟨⟨(R u65 Z840 65),(R Z5691 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,(R Z7581 u88 88),Z1791,Z1791⟩,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z4763 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4797 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R Z5754 u112 112),Z909,Z909⟩,⟨(R u104 Z1851 104),(R Z7691 u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4921,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z6796,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2089 57),Z3413⟩,⟨⟨(R u65 Z431 65),Z5203,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,Z6934,Z1387,Z1387⟩,Z2254,Z3649⟩,⟨⟨Z696,(R Z5481 u112 112),Z696,Z696⟩,⟨Z1623,Z7293,Z1623,Z1623⟩,(R u121 Z2547 121),Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4832 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R Z5816 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1895,Z7812,Z1895,Z1895⟩,(R u57 Z3033 57)⟩,⟨⟨Z296,(R Z5014 u112 112),Z296,Z296⟩,⟨(R Z1207 u56 56),Z6819,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R (R Z2161 u46 46) u58 58),Z3469⟩,⟨⟨(R Z489 u76 76),(R Z5270 u112 112),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1421,Z7056,Z1421,Z1421⟩,Z2310,Z3712⟩,⟨⟨(R u71 Z733 71),(R Z5607 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z7470,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2632,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4861 u12 12) u76 76) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R (R Z5852 u112 112) u127 127),Z1044,Z1044⟩,(R u104 Z1954 104),Z3231⟩,⟨⟨(R u71 Z327 71),(R Z5069 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6859,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2196,Z3545⟩,⟨⟨(R Z544 u76 76),(R Z5312 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7091,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u126 Z2391 126),Z3763⟩,⟨⟨(R Z783 u12 12),(R Z5671 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1758,Z7540,Z1758,Z1758⟩,(R u116 Z2700 116),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4884 u12 12) u76 76) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,Z6727,Z1076,Z1076⟩,(R u104 (R u71 Z2007 71) 104),Z3353⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5142 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1358,Z6893,Z1358,Z1358⟩,Z2234,Z3594⟩,⟨⟨Z652,(R Z5407 u127 127),Z652,Z652⟩,⟨Z1581,Z7167,Z1581,Z1581⟩,(R (R Z2450 u112 112) u127 127),Z3822⟩,⟨⟨(R u65 Z849 65),(R Z5704 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,Z7588,Z1814,Z1814⟩,Z2836,(R (R Z4768 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4803 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R (R Z5773 u112 112) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1855 104),(R Z7702 u88 88),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u121 Z2963 121)⟩,⟨⟨Z247,(R Z4945 u112 112),Z247,Z247⟩,⟨(R u7 Z1148 7),Z6802,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2117 121),Z3424⟩,⟨⟨(R Z461 u12 12),(R Z5221 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1391,Z6942,Z1391,Z1391⟩,(R Z2265 u12 12),Z3663⟩,⟨⟨(R Z704 u94 94),(R (R Z5493 u112 112) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z7299,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,Z2556,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4840 u12 12) u76 76),Z35,Z35⟩,⟨Z971,(R Z5827 u127 127),Z971,Z971⟩,Z1903,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z305 7),(R Z5036 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1265 121),(R Z6832 u88 88),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2171,Z3498⟩,⟨⟨Z493,(R Z5284 u127 127),Z493,Z493⟩,⟨(R (R Z1444 u76 76) u84 84),Z7064,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,Z2323,Z3725⟩,⟨⟨(R u71 Z742 71),(R Z5632 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z7493,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2643 116),(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4866 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1051,(R Z5871 u127 127),Z1051,Z1051⟩,(R u104 Z1961 104),(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u71 Z331 71),(R (R Z5087 u84 84) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1317,Z6870,Z1317,Z1317⟩,Z2217,Z3563⟩,⟨⟨Z620,(R Z5362 u127 127),Z620,Z620⟩,⟨Z1554,Z7097,Z1554,Z1554⟩,Z2402,Z3780⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5675,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1762,Z7549,Z1762,Z1762⟩,(R u120 (R u116 Z2709 116) 120),(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4889 u12 12) u76 76),Z164,Z164⟩,⟨Z1088,Z6735,Z1088,Z1088⟩,(R u71 Z2018 71),Z3372⟩,⟨⟨Z387,(R (R Z5172 u84 84) u112 112),Z387,Z387⟩,⟨Z1366,Z6898,Z1366,Z1366⟩,Z2238,Z3611⟩,⟨⟨Z663,(R Z5436 u112 112),Z663,Z663⟩,⟨Z1590,Z7202,Z1590,Z1590⟩,(R u64 Z2460 64),Z3830⟩,⟨⟨(R u65 Z856 65),(R Z5718 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z7593,Z1818,Z1818⟩,(R Z2849 u56 56),(R (R Z4776 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R Z5788 u127 127),Z926,Z926⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z7715 u88 88),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z270,Z4980,Z270,Z270⟩,⟨(R u71 Z1172 71),Z6808,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2125 121),Z3430⟩,⟨⟨Z473,Z5247,Z473,Z473⟩,⟨Z1396,Z6967,Z1396,Z1396⟩,Z2276,Z3671⟩,⟨⟨(R u7 Z713 7),(R Z5514 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z7328,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2584 u52 52) u58 58),(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4847 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R Z5839 u112 112),Z976,Z976⟩,Z1923,Z3071⟩,⟨⟨(R u7 Z317 7),(R (R Z5041 u112 112) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1274 121),Z6840,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2180,Z3506⟩,⟨⟨(R Z518 u12 12),(R Z5292 u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7073,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2334,Z3737⟩,⟨⟨(R u71 Z749 71),(R Z5642 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z7508,Z1723,Z1723⟩,Z2655,(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z4870 u12 12) u76 76),Z87,Z87⟩,⟨Z1058,Z6138,Z1058,Z1058⟩,(R Z1975 u118 118),Z3318⟩,⟨⟨(R u7 Z335 7),(R Z5111 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1337 u94 94),Z6885,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2223,Z3569⟩,⟨⟨Z635,(R Z5381 u127 127),Z635,Z635⟩,⟨Z1563,Z7104,Z1563,Z1563⟩,Z2413,Z3786⟩,⟨⟨Z811,(R Z5680 u112 112),Z811,Z811⟩,⟨Z1787,(R Z7563 u119 119),Z1787,Z1787⟩,(R (R Z2740 u54 54) u61 61),(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4896 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z6750,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,(R u120 (R u104 Z2062 104) 120),Z3378⟩,⟨⟨(R u65 Z415 65),(R (R Z5182 u84 84) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,Z6919,Z1373,Z1373⟩,Z2242,Z3633⟩,⟨⟨Z680,(R Z5457 u112 112),Z680,Z680⟩,⟨(R Z1602 u127 127),(R Z7216 u88 88),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u57 Z2509 57),Z3839⟩,⟨⟨Z877,(R Z5734 u112 112),Z877,Z877⟩,⟨Z1833,Z7605,Z1833,Z1833⟩,(R u57 Z2941 57),(R (R Z4784 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4793 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,Z5748,Z899,Z899⟩,⟨Z1848,(R Z7639 u88 88),Z1848,Z1848⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z6789,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R u104 Z2078 104) u112 112),Z3388⟩,⟨⟨(R u65 Z427 65),Z5198,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,Z6928,Z1381,Z1381⟩,Z2248,Z3644⟩,⟨⟨Z689,Z5475,Z689,Z689⟩,⟨Z1611,Z7258,Z1611,Z1611⟩,(R u121 Z2541 121),Z3861⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z956,(R (R Z5801 u112 112) u127 127),Z956,Z956⟩,⟨Z1879,Z7779,Z1879,Z1879⟩,(R u57 Z3029 57)⟩,⟨⟨Z293,(R Z5011 u127 127),Z293,Z293⟩,⟨Z1203,Z6814,Z1203,Z1203⟩,Z2151,Z3449⟩,⟨⟨Z486,(R Z5261 u112 112),Z486,Z486⟩,⟨Z1409,Z7050,Z1409,Z1409⟩,(R (R Z2293 u76 76) u112 112),Z3707⟩,⟨⟨(R u7 Z722 7),Z5589,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z7440 u88 88),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2602 116),(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z987,(R (R Z5846 u112 112) u127 127),Z987,Z987⟩,(R (R Z1949 u46 46) u54 54),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z324 71),(R Z5063 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1282,Z6849,Z1282,Z1282⟩,Z2188,Z3524⟩,⟨⟨(R Z540 u76 76),(R Z5302 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1487,Z7083,Z1487,Z1487⟩,(R u126 Z2380 126),Z3754⟩,⟨⟨Z774,(R Z5662 u127 127),Z774,Z774⟩,⟨Z1743,Z7523,Z1743,Z1743⟩,(R u116 Z2695 116),(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4876 u12 12) u76 76) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1073,Z6713,Z1073,Z1073⟩,(R u7 Z1995 7),Z3339⟩,⟨⟨(R u7 Z342 7),(R Z5132 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1346,(R Z6890 u88 88),Z1346,Z1346⟩,Z2230,Z3579⟩,⟨⟨Z649,(R Z5399 u112 112),Z649,Z649⟩,⟨Z1578,Z7149,Z1578,Z1578⟩,Z2440,Z3806⟩,⟨⟨(R u65 Z843 65),(R (R Z5692 u112 112) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,(R Z7582 u88 88),Z1799,Z1799⟩,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z4764 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z910,(R Z5768 u112 112),Z910,Z910⟩,⟨(R u116 Z1852 116),(R Z7693 u88 88),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4930 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z6797,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2095 57),Z3415⟩,⟨⟨Z436,(R Z5207 u127 127),Z436,Z436⟩,⟨Z1388,Z6937,Z1388,Z1388⟩,Z2256,Z3651⟩,⟨⟨(R Z699 u94 94),(R Z5488 u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1638,Z7294,Z1638,Z1638⟩,(R u121 Z2548 121),Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R Z5817 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,Z7827,Z1897,Z1897⟩,(R u57 Z3034 57)⟩,⟨⟨Z297,(R Z5020 u127 127),Z297,Z297⟩,⟨Z1235,Z6825,Z1235,Z1235⟩,(R (R Z2162 u46 46) u58 58),Z3470⟩,⟨⟨(R Z490 u76 76),(R Z5276 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1424,Z7059,Z1424,Z1424⟩,(R (R Z2316 u46 46) u61 61),Z3713⟩,⟨⟨(R u71 Z736 71),(R Z5610 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z7485 u119 119),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2635 u52 52),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4862 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R Z5859 u127 127),Z1046,Z1046⟩,Z1955,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u71 Z328 71),(R Z5071 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6862 u119 119),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2198,Z3546⟩,⟨⟨Z545,Z5350,Z545,Z545⟩,⟨(R (R Z1498 u94 94) u125 125),Z7092,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u126 Z2393 126),Z3775⟩,⟨⟨Z787,Z5672,Z787,Z787⟩,⟨Z1759,Z7542,Z1759,Z1759⟩,(R u120 (R u116 Z2703 116) 120),(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,(R (R (R Z4885 u12 12) u76 76) u112 112),Z160,Z160⟩,⟨Z1077,Z6732,Z1077,Z1077⟩,(R u104 (R u71 Z2010 71) 104),Z3355⟩,⟨⟨(R u71 Z365 71),(R (R Z5147 u84 84) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1359,Z6894,Z1359,Z1359⟩,Z2235,Z3606⟩,⟨⟨Z653,(R Z5411 u127 127),Z653,Z653⟩,⟨Z1582,Z7173,Z1582,Z1582⟩,(R (R Z2451 u112 112) u127 127),Z3823⟩,⟨⟨(R u65 Z851 65),(R Z5707 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,Z7589,Z1815,Z1815⟩,Z2838,(R (R Z4769 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4804 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z914 u84 84),(R Z5778 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z7705 u88 88),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z267,Z4946,Z267,Z267⟩,⟨(R u7 Z1149 7),Z6803,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2119 121),Z3425⟩,⟨⟨(R Z462 u12 12),(R Z5240 u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1392,Z6951,Z1392,Z1392⟩,(R Z2266 u12 12),Z3665⟩,⟨⟨Z705,(R Z5498 u127 127),Z705,Z705⟩,⟨(R (R Z1657 u88 88) u128 128),Z7300,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,Z2560,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4841 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z972,(R Z5834 u127 127),Z972,Z972⟩,Z1919,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z306 7),(R Z5037 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1268 121),(R Z6833 u88 88),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2173,Z3501⟩,⟨⟨(R Z514 u12 12),(R Z5285 u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7068,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2326,Z3729⟩,⟨⟨(R u71 Z745 71),(R Z5634 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z7494,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2647 116),Z4473⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1053,Z6030,Z1053,Z1053⟩,(R u104 Z1963 104),(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u71 Z332 71),(R Z5098 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1322,Z6878,Z1322,Z1322⟩,Z2219,Z3564⟩,⟨⟨Z621,(R Z5366 u112 112),Z621,Z621⟩,⟨Z1557,Z7099,Z1557,Z1557⟩,Z2404,Z3782⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z5676,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1764,Z7553,Z1764,Z1764⟩,(R u116 (R Z2716 u84 84) 116),(R (R (R Z4752 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4892 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6737 u88 88),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u71 Z2021 71),Z3373⟩,⟨⟨(R u1 Z389 1),(R (R Z5174 u84 84) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,(R Z6900 u119 119),Z1369,Z1369⟩,Z2239,Z3613⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5445,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1591,(R Z7204 u88 88),Z1591,Z1591⟩,Z2461,Z3833⟩,⟨⟨Z864,Z5720,Z864,Z864⟩,⟨Z1820,Z7594,Z1820,Z1820⟩,(R Z2850 u56 56),(R (R Z4778 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4813 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,Z5790,Z938,Z938⟩,⟨(R u104 Z1862 104),(R Z7727 u88 88),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z272,Z4985,Z272,Z272⟩,⟨(R (R Z1177 u88 88) u119 119),Z6809,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,(R u121 Z2126 121),Z3441⟩,⟨⟨Z476,Z5248,Z476,Z476⟩,⟨Z1398,Z6978,Z1398,Z1398⟩,Z2282,Z3674⟩,⟨⟨(R u7 Z714 7),(R Z5520 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z7367,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2585 u54 54) u58 58),(R (R (R Z4022 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z978,(R Z5841 u112 112),Z978,Z978⟩,Z1924,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u71 Z318 71),(R Z5046 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),Z6842,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2183,Z3517⟩,⟨⟨Z519,(R Z5294 u112 112),Z519,Z519⟩,⟨(R (R Z1470 u30 30) u61 61),Z7074,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2336,Z3738⟩,⟨⟨(R u71 Z751 71),Z5648,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R Z7512 u88 88),Z1724,Z1724⟩,Z2659,(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4871 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1064,Z6142,Z1064,Z1064⟩,Z1977,Z3319⟩,⟨⟨(R u7 Z336 7),(R Z5127 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1338,Z6886,Z1338,Z1338⟩,Z2224,Z3570⟩,⟨⟨Z637,Z5385,Z637,Z637⟩,⟨Z1565,(R Z7107 u88 88),Z1565,Z1565⟩,Z2423,Z3789⟩,⟨⟨(R u1 Z814 1),(R Z5686 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R Z7567 u88 88),Z1788,Z1788⟩,(R (R Z2741 u54 54) u61 61),(R (R (R Z4759 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4897 u12 12) u76 76) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z6751,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,(R u120 (R u104 Z2068 104) 120),Z3382⟩,⟨⟨(R u65 Z418 65),(R (R Z5189 u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,Z6920,Z1375,Z1375⟩,Z2243,Z3635⟩,⟨⟨Z682,Z5462,Z682,Z682⟩,⟨(R Z1603 u127 127),Z7217,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u57 Z2512 57),Z3840⟩,⟨⟨Z879,(R Z5736 u112 112),Z879,Z879⟩,⟨(R (R Z1839 u40 40) u52 52),Z7608,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u57 Z2945 57),(R (R Z4787 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23032 ok23032)
